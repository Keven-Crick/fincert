"""`fincert verify`: independent, fail-closed verification of a certificate bundle.

This module imports nothing from the encoders or the runner. It has its own CNF parser, its own
evaluators (AP sums; bitmask graph checks with a branch-and-bound triangle-free search; string-lex
canonical-form check) and its own re-derivation of the case plan from SPEC.json. It re-runs the
verified checker `cake_lpr` on every UNSAT case and trusts no verdict string stored in the bundle.

Bundles of the `indep` family are handed to the separate verifier `fincert/indep_check.py`.

Levels: L0 integrity (SHA256SUMS: no missing, changed or unlisted file); L1 witnesses; L2 coverage
(exact case plan, cube units, dual-encoding agreement); L3 every UNSAT case re-checked by cake_lpr.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import resource
import signal
import subprocess
import tempfile
import time

def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def parse_cnf(path):
    nv = nc = None
    cls = []
    cur = []
    with open(path, "rb") as f:
        for raw in f:
            ln = raw.decode("ascii").strip()
            if not ln or ln.startswith("c"):
                continue
            if ln.startswith("p"):
                _, fmt, a, b = ln.split()
                assert fmt == "cnf"
                nv, nc = int(a), int(b)
                continue
            for tok in ln.split():
                x = int(tok)
                if x == 0:
                    cls.append(tuple(cur))
                    cur = []
                else:
                    assert abs(x) <= nv
                    cur.append(x)
    assert not cur and nc == len(cls)
    return nv, cls


def ap_ok(n, k, l, w):
    if not isinstance(w, str) or len(w) != n or set(w) - set("+-"):
        return False
    v = [1 if c == "+" else -1 for c in w]
    d = 1
    while (k - 1) * d <= n - 1:
        for s in range(0, n - (k - 1) * d):
            if abs(sum(v[s + t * d] for t in range(k))) >= l:
                return False
        d += 1
    return True


def gpairs(n):
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            out.append((i, j))
    return out


def masks_from_bits(n, bits):
    if not isinstance(bits, str) or len(bits) != n * (n - 1) // 2 or set(bits) - set("01"):
        return None
    M = [0] * n
    for (i, j), b in zip(gpairs(n), bits):
        if b == "1":
            M[i] |= 1 << j
            M[j] |= 1 << i
    return M


def has_k4(n, M):
    for a in range(n):
        for b in range(a + 1, n):
            if not M[a] >> b & 1:
                continue
            c3 = M[a] & M[b] & ~((1 << (b + 1)) - 1)
            while c3:
                c = (c3 & -c3).bit_length() - 1
                c3 &= c3 - 1
                if M[a] & M[b] & M[c] & ~((1 << (c + 1)) - 1):
                    return True
    return False


def max_trifree(n, M):
    """Branch and bound for the largest vertex set spanning no triangle."""
    best = [0]

    def rec(v, chosen, size):
        if size + (n - v) <= best[0]:
            return
        if v == n:
            best[0] = max(best[0], size)
            return
        ok = True
        nb = M[v] & chosen
        x = nb
        while x:
            u = (x & -x).bit_length() - 1
            x &= x - 1
            if M[u] & nb:
                ok = False
                break
        if ok:
            rec(v + 1, chosen | (1 << v), size + 1)
        rec(v + 1, chosen, size)

    rec(0, 0, 0)
    return best[0]


def bitstring(n, M, perm=None):
    p = perm or list(range(n))
    return "".join("1" if M[p[i]] >> p[j] & 1 else "0" for (i, j) in gpairs(n))


def split_positions(n, m, mode):
    """Independent re-derivation of the engine's cube split pair indices."""
    allp = gpairs(n)
    if mode == "tail":
        t = 1
        while t * (t - 1) < 2 * m:
            t += 1
        return [q for q, (i, j) in enumerate(allp) if i >= n - t and j >= n - t][:m]
    return [q for q, (i, j) in enumerate(allp) if i != 0][:m]


def er_ok(n, k, bits, delta, tkind, m, cid, mode="row1"):
    M = masks_from_bits(n, bits)
    if M is None or has_k4(n, M) or max_trifree(n, M) > k:
        return False
    if delta is not None:
        deg = [bin(x).count("1") for x in M]
        if deg[0] != delta or min(deg) < delta:
            return False
        for v in range(1, n):
            if bool(M[0] >> v & 1) != (v >= n - delta):
                return False
        if tkind == "all":
            tr = [(a, b) for a in range(1, n) for b in range(a + 1, n)]
        elif tkind == "adj":
            tr = [(a, a + 1) for a in range(1, n - 1)]
        else:
            tr = []
        base = bitstring(n, M)
        for (a, b) in tr:
            p = list(range(n))
            p[a], p[b] = b, a
            if bitstring(n, M, p) < base:   # same length 0/1 strings: lexicographic = numeric
                return False
    if cid is not None:
        pos = split_positions(n, m, mode)
        val = int("".join(bits[t] for t in pos), 2) if m else 0
        if val != cid:
            return False
    return True


def scan_lean(text):
    t = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    t = re.sub(r"--[^\n]*", " ", t)
    pats = {"sorry": r"\bsorry\b", "admit": r"\badmit\b", "axiom": r"(?m)^\s*axiom\b",
            "native_decide": r"\bnative_decide\b", "ofReduceBool": r"\bofReduceBool\b",
            "trustCompiler": r"\btrustCompiler\b", "unsafe": r"\bunsafe\b", "implemented_by": r"implemented_by",
            "extern": r"@\[extern"}
    return sorted(k for k, p in pats.items() if re.search(p, t))


def expected_plan(spec):
    """Independent re-derivation: {(claim, enc): [case descriptors in order]} plus cube groups."""
    plan, cubes = {}, {}
    fam, P = spec["plugin"], spec.get("params", {})
    for cl in spec["claims"]:
        for enc in spec.get("encodings", ["A", "B"]):
            if fam == "ap176":
                plan[(cl["id"], enc)] = [("mono", None)]
            elif cl.get("split") == "delta":
                plan[(cl["id"], enc)] = [("delta", d) for d in cl.get("deltas", list(range(cl["n"])))]
            else:
                plan[(cl["id"], enc)] = [("mono", None)]
        if cl.get("cubes") and fam == "ap176":
            for enc in cl["cubes"].get("encodings", ["A"]):
                cubes[(cl["id"], enc)] = cl["cubes"]["m"]
    return plan, cubes


def run_cake(cake, heap, stack, as_mb, cnf, lrat, timeout_s=3600):
    lim = as_mb * 1024 * 1024

    def pre():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))

    with tempfile.TemporaryDirectory() as td:
        op = os.path.join(td, "o")
        t0 = time.monotonic()
        with open(op, "wb") as fo, open(os.devnull, "wb") as fe:
            p = subprocess.Popen([cake, "--CML_HEAP_SIZE=%d" % heap, "--CML_STACK_SIZE=%d" % stack, cnf, lrat],
                                 stdout=fo, stderr=fe, preexec_fn=pre)
            try:
                rc = p.wait(timeout=timeout_s)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc = None
        out = open(op, "rb").read().decode("ascii", "replace")
    lines = [x.strip() for x in out.splitlines() if x.startswith("s ")]
    return {"rc": rc, "verdict": lines[-1] if lines else None, "s": round(time.monotonic() - t0, 3)}


def load_evidence(bundle):
    """Read everything the judge needs from the extracted bundle directory."""
    ev = {"sums": {}, "actual": {}, "files": {}, "errors": []}
    sp = os.path.join(bundle, "SHA256SUMS")
    if not os.path.isfile(sp):
        ev["errors"].append("SHA256SUMS missing")
    else:
        for ln in open(sp):
            ln = ln.rstrip("\n")
            if not ln:
                continue
            h, rel = ln.split("  ", 1)
            ev["sums"][rel] = h
    for root, _d, fs in os.walk(bundle):
        for fn in fs:
            rel = os.path.relpath(os.path.join(root, fn), bundle)
            if rel != "SHA256SUMS":
                ev["actual"][rel] = sha_file(os.path.join(bundle, rel))
    ev["spec"] = json.load(open(os.path.join(bundle, "SPEC.json")))
    ev["rows"] = json.load(open(os.path.join(bundle, "cases.json")))["cases"]
    for r in ev["rows"]:
        fp = os.path.join(bundle, r.get("cnf", ""))
        if r.get("kind") in ("cube", "mono") and os.path.isfile(fp) and ev["spec"]["plugin"] == "ap176":
            nv, cls = parse_cnf(fp)
            m = r.get("m", 0) if r["kind"] == "cube" else 0
            body = cls[:-m] if m else cls
            ev["files"][r["id"]] = {"tail_units": [list(c) for c in cls[-m:]] if m else [],
                                    "body_sha256": hashlib.sha256(json.dumps([nv, [list(c) for c in body]]).encode()).hexdigest()}
    return ev


def judge(ev, tx):
    """Pure function of the evidence. Returns (failures, conclusions)."""
    F, concl = [], []
    spec, rows, sums, actual = ev["spec"], ev["rows"], ev["sums"], ev["actual"]
    F += ev.get("errors", [])
    # L0 integrity
    for rel, h in sums.items():
        if actual.get(rel) != h:
            F.append("L0 file missing or changed: " + rel)
    for rel in actual:
        if rel not in sums:
            F.append("L0 unlisted file: " + rel)
    ids = [r.get("id") for r in rows]
    if len(set(ids)) != len(ids):
        F.append("L2 duplicate case id")
    for r in rows:
        if sums.get(r.get("cnf")) != r.get("cnf_sha256"):
            F.append("L0 cnf sha mismatch " + str(r.get("id")))
        if r.get("status") == "UNSAT" and sums.get(r.get("lrat")) != r.get("lrat_sha256"):
            F.append("L0 lrat sha mismatch " + str(r.get("id")))
    fam, P = spec["plugin"], spec.get("params", {})
    claims = {c["id"]: c for c in spec["claims"]}

    def sat_ok(r):
        if fam == "ap176":
            return ap_ok(r["n"], r["k"], r["l"], r.get("witness"))
        return er_ok(r["n"], r["k"], r.get("witness"), r.get("delta"), r.get("tkind", "none"), 0, None)

    def certified(r):
        t = tx.get(r["id"])
        return r.get("status") == "UNSAT" and t is not None and t["rc"] == 0 and t["verdict"] == "s VERIFIED UNSAT"

    # per-row checks (L1, L3)
    for r in rows:
        st = r.get("status")
        if st == "SAT" and not sat_ok(r):
            F.append("L1 witness fails independent evaluator " + r["id"])
        if st == "UNSAT" and not certified(r):
            F.append("L3 UNSAT not re-certified by cake_lpr " + r["id"])
        if st not in ("SAT", "UNSAT", "TIMEOUT"):
            F.append("bad status %s %s" % (r.get("id"), st))
    # L2 coverage against the independently re-derived plan
    plan, cubes = expected_plan(spec)
    outcome = {}
    for (cid, enc), want in plan.items():
        got = [r for r in rows if r.get("claim") == cid and r.get("enc") == enc and r.get("kind") in ("mono", "delta")]
        sig = [(r["kind"], r.get("delta")) for r in got]
        cl = claims[cid]
        if cl["kind"] == "UNSAT":
            if sig != want:
                F.append("L2 coverage %s/%s: got %s" % (cid, enc, sig))
            ok = sig == want and all(certified(r) for r in got)
        else:
            ok = bool(got) and sig == want[:len(sig)] and got[-1].get("status") == "SAT" and sat_ok(got[-1]) \
                and all(r.get("status") != "SAT" for r in got[:-1])
            if not ok:
                F.append("L2 SAT claim %s/%s not established" % (cid, enc))
        for r in got:
            want_n = cl["n"]
            want_k = cl.get("k", P.get("k"))
            if r["n"] != want_n or r["k"] != want_k or (fam == "ap176" and r.get("l") != P.get("l")):
                F.append("L2 case parameters differ from SPEC " + r["id"])
        outcome[(cid, enc)] = ok
    for (cid, enc), m in cubes.items():
        got = [r for r in rows if r.get("claim") == cid and r.get("enc") == enc and r.get("kind") == "cube"]
        if sorted(r.get("cid") for r in got) != list(range(1 << m)):
            F.append("L2 cube cover %s/%s" % (cid, enc))
        base = [r for r in rows if r.get("claim") == cid and r.get("enc") == enc and r.get("kind") == "mono"]
        bsha = ev["files"].get(base[0]["id"], {}).get("body_sha256") if base else None
        for r in got:
            fi = ev["files"].get(r["id"])
            want_units = [[(v if (r["cid"] >> (m - v)) & 1 else -v)] for v in range(1, m + 1)]
            if fi is None or fi["tail_units"] != want_units:
                F.append("L2 cube units wrong " + r["id"])
            elif fi["body_sha256"] != bsha:
                F.append("L2 cube body differs from the claim's mono CNF " + r["id"])
            if not certified(r):
                F.append("L3 cube not certified " + r["id"])
    # dual-encoding agreement on every claim
    for cid in claims:
        vals = [v for (c, e), v in outcome.items() if c == cid]
        if not vals or not all(vals):
            F.append("claim not established in every encoding: " + cid)
    # conclusions (only if the claim holds in every encoding)
    for cid, cl in claims.items():
        if all(v for (c, e), v in outcome.items() if c == cid):
            if fam == "ap176":
                concl.append("N(%d,%d) %s %d" % (P["k"], P["l"], ">=" if cl["kind"] == "SAT" else "<=",
                                                 cl["n"] + 1 if cl["kind"] == "SAT" else cl["n"]))
            else:
                if cl["kind"] == "SAT":
                    concl.append("f34(%d) <= %d (witness)" % (cl["n"], cl["k"]))
                else:
                    concl.append("f34(%d) >= %d (delta split; soundness: lean/FincertF34.lean f34_bridge)" % (cl["n"], cl["k"] + 1))
    return F, concl


def verify(bundle, cake=None, heap=4096, stack=1024, as_mb=12288, level="L3"):
    if json.load(open(os.path.join(bundle, "SPEC.json"))).get("plugin") == "indep":
        from .indep_check import verify_indep
        return verify_indep(bundle, cake, heap, stack, as_mb, level)
    ev = load_evidence(bundle)
    tx = {}
    if level == "L3":
        if not cake or not os.path.isfile(cake):
            return {"verdict": "FAIL", "failures": ["L3 requested but no cake_lpr binary given"]}
        for r in ev["rows"]:
            if r.get("status") == "UNSAT" and r.get("lrat"):
                tx[r["id"]] = run_cake(cake, heap, stack, as_mb, os.path.join(bundle, r["cnf"]),
                                       os.path.join(bundle, r["lrat"]))
    else:
        for r in ev["rows"]:
            if r.get("status") == "UNSAT":
                tx[r["id"]] = {"rc": 0, "verdict": "s VERIFIED UNSAT"}   # below L3: checker not replayed
    F, concl = judge(ev, tx)
    return {"schema": "fincert.verify.v1", "level": level, "failures": F[:200], "n_failures": len(F),
            "conclusions": concl, "checker_runs": len(tx),
            "checker_s": round(sum(t.get("s", 0) for t in tx.values()), 3),
            "cake_lpr_sha256": sha_file(cake) if cake and os.path.isfile(cake) else None,
            "verdict": ("PASS@" + level) if not F else "FAIL"}
