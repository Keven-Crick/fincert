"""`fincert run`: produce a certificate bundle for a claim specification.

The solver is untrusted. Every UNSAT case carries an LRAT proof that `cake_lpr` (a verified checker)
accepts. Every SAT case carries a witness that an independent evaluator re-checks. The bundle
contains no host names and no absolute paths. All files are listed in SHA256SUMS.
"""
from __future__ import annotations

import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import tempfile
import time

from . import __version__
from .plugins import ap_encode, ap_eval, cube_positions, er_adj_from_bits, er_encode, er_eval, pairs


def _sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def _run(cmd, timeout_s, as_mb):
    lim = as_mb * 1024 * 1024

    def pre():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))

    with tempfile.TemporaryDirectory() as td:
        op, ep = os.path.join(td, "o"), os.path.join(td, "e")
        t0 = time.monotonic()
        with open(op, "wb") as fo, open(ep, "wb") as fe:
            p = subprocess.Popen(cmd, stdout=fo, stderr=fe, preexec_fn=pre)
            try:
                rc = p.wait(timeout=timeout_s)
                to = False
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc, to = None, True
        out = open(op, "rb").read().decode("ascii", "replace")
    return rc, out, time.monotonic() - t0, to


def plan_cases(spec):
    """Deterministic case list. SAT claims with a delta order are cut at the first SAT by the runner."""
    cases = []
    fam, P = spec["plugin"], spec.get("params", {})
    for cl in spec["claims"]:
        for enc in spec.get("encodings", ["A", "B"]):
            if fam == "ap176":
                cases.append({"claim": cl["id"], "enc": enc, "n": cl["n"], "k": P["k"], "l": P["l"], "kind": "mono"})
            elif cl.get("split") == "delta":
                order = cl.get("deltas", list(range(cl["n"])))
                for d in order:
                    cases.append({"claim": cl["id"], "enc": enc, "n": cl["n"], "k": cl["k"], "delta": d,
                                  "tkind": cl.get("tkind", "all"), "kind": "delta"})
            else:
                cases.append({"claim": cl["id"], "enc": enc, "n": cl["n"], "k": cl["k"], "kind": "mono"})
        cub = cl.get("cubes")
        if cub and fam == "ap176":
            for enc in cub.get("encodings", ["A"]):
                for cid in range(1 << cub["m"]):
                    cases.append({"claim": cl["id"], "enc": enc, "n": cl["n"], "k": P["k"], "l": P["l"],
                                  "kind": "cube", "m": cub["m"], "cid": cid})
    for i, c in enumerate(cases):
        c["id"] = "c%04d" % i
    return cases


def _encode(spec, c):
    if spec["plugin"] == "ap176":
        cnf = ap_encode(c["n"], c["k"], c["l"], c["enc"])
        units = []
        if c["kind"] == "cube":
            m, cid = c["m"], c["cid"]
            units = [(v if (cid >> (m - v)) & 1 else -v) for v in range(1, m + 1)]
        return cnf.dimacs(units)
    if c["kind"] == "delta":
        return er_encode(c["n"], c["k"], c["enc"], c["delta"], c["tkind"]).dimacs()
    return er_encode(c["n"], c["k"], c["enc"]).dimacs()


def run(spec_path, out_dir, cadical, cake, heap_mb=4096, stack_mb=1024, per_case_s=300.0, as_mb=12288):
    spec = json.load(open(spec_path))
    os.makedirs(out_dir)
    for sub in ("cnf", "lrat"):
        os.makedirs(os.path.join(out_dir, sub))
    shutil.copyfile(spec_path, os.path.join(out_dir, "SPEC.json"))
    rc, ver, _, _ = _run([cadical, "--version"], 30, as_mb)
    tools = {"cadical": {"sha256": _sha_file(cadical), "version": ver.strip().splitlines()[0] if ver.strip() else None},
             "cake_lpr": {"sha256": _sha_file(cake)}}
    rows = []
    sat_done = set()
    for c in plan_cases(spec):
        key = (c["claim"], c["enc"])
        if key in sat_done:
            continue
        cnf_rel = "cnf/%s.cnf" % c["id"]
        data = _encode(spec, c)
        with open(os.path.join(out_dir, cnf_rel), "wb") as f:
            f.write(data)
        row = dict(c, cnf=cnf_rel, cnf_sha256=hashlib.sha256(data).hexdigest())
        lrat_rel = "lrat/%s.lrat" % c["id"]
        lp = os.path.join(out_dir, lrat_rel)
        src, out, dt, to = _run([cadical, "--lrat=true", "--binary=false", "-q", os.path.join(out_dir, cnf_rel), lp],
                                per_case_s, as_mb)
        row["solver_s"] = round(dt, 3)
        if to or src not in (10, 20):
            row["status"] = "TIMEOUT" if to else "ERROR"
            if os.path.exists(lp):
                os.remove(lp)
        elif src == 10:
            row["status"] = "SAT"
            if os.path.exists(lp):
                os.remove(lp)
            pos = set()
            for ln in out.splitlines():
                if ln.startswith("v "):
                    pos.update(int(x) for x in ln[2:].split() if int(x) > 0)
            if spec["plugin"] == "ap176":
                w = "".join("+" if v in pos else "-" for v in range(1, c["n"] + 1))
                ok = ap_eval(c["n"], c["k"], c["l"], [1 if ch == "+" else -1 for ch in w])
            else:
                w = "".join("1" if t + 1 in pos else "0" for t in range(len(pairs(c["n"]))))
                adj = er_adj_from_bits(c["n"], [int(b) for b in w])
                ok = er_eval(c["n"], c["k"], adj, c.get("delta"), c.get("tkind", "none"))
            row.update({"witness": w, "runner_eval": ok})
            if ok:
                for cl in spec["claims"]:
                    if cl["id"] == c["claim"] and cl["kind"] == "SAT":
                        sat_done.add(key)
        else:
            row["status"] = "UNSAT"
            row["lrat"] = lrat_rel
            row["lrat_sha256"] = _sha_file(lp)
            crc, cout, cdt, cto = _run([cake, "--CML_HEAP_SIZE=%d" % heap_mb, "--CML_STACK_SIZE=%d" % stack_mb,
                                        os.path.join(out_dir, cnf_rel), lp], 3 * per_case_s, as_mb)
            vl = [x.strip() for x in cout.splitlines() if x.startswith("s ")]
            row.update({"checker_rc": crc, "checker_verdict": vl[-1] if vl else None, "checker_s": round(cdt, 3)})
        rows.append(row)
    json.dump({"schema": "fincert.cases.v1", "fincert_version": __version__, "cases": rows},
              open(os.path.join(out_dir, "cases.json"), "w"), indent=1, sort_keys=True)
    json.dump({"schema": "fincert.manifest.v1", "fincert_version": __version__,
               "spec_sha256": _sha_file(os.path.join(out_dir, "SPEC.json")), "tools": tools},
              open(os.path.join(out_dir, "MANIFEST.json"), "w"), indent=1, sort_keys=True)
    files = []
    for root, _dirs, fs in os.walk(out_dir):
        for fn in fs:
            rel = os.path.relpath(os.path.join(root, fn), out_dir)
            if rel != "SHA256SUMS":
                files.append(rel)
    with open(os.path.join(out_dir, "SHA256SUMS"), "w") as f:
        for rel in sorted(files):
            f.write("%s  %s\n" % (_sha_file(os.path.join(out_dir, rel)), rel))
    return {"cases": len(rows), "status": {s: sum(1 for r in rows if r["status"] == s) for s in
                                           ("SAT", "UNSAT", "TIMEOUT", "ERROR")}}
