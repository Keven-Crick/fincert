"""Independent verifier for `indep` bundles (Borsuk partition lower bounds). Imports nothing from the producer.

Checks, all from the extracted bundle files (no stored verdict is trusted):
  L0 every file matches SHA256SUMS (no missing, changed or unlisted file); case rows match SHA256SUMS;
  G  exact LDL^T certificate: G == L diag(D) L^T entrywise over Q / Q(sqrt m), every D_k > 0, unit pivot structure
     (L[piv_k][k] = 1, L[piv_j][k] = 0 for j < k), number of columns = the claimed dimension;
  P  provenance (construction g24): the G_2(4) graph is srg(416,100,36,20) with the pinned DIMACS sha256, the Gram
     entries are 96I+24A-6J up to scaling, and for d = 63 the extra point is recomputed from the graph partition;
  E  the diameter graph recomputed from G (exact maximum of G_ii+G_jj-2G_ij, all > 0) equals the bundle's edge list;
  L2 every anchor CNF is re-encoded here (own encoder) and must be byte-identical (sha256); TRIVIAL anchors are
     re-derived; both encodings A and B must cover every planned anchor exactly once; own search for alpha;
  L3 every UNSAT row is re-checked by cake_lpr.
Python 3 standard library only.
"""
import hashlib
import itertools
import json
import os
import resource
import signal
import subprocess
import tempfile
import time
from fractions import Fraction as F

def h_bytes(b):
    return hashlib.sha256(b).hexdigest()


def h_file(p):
    with open(p, "rb") as f:
        return h_bytes(f.read())


# ---------------------------------------------------------------- exact numbers as (a, b, m): a + b sqrt(m)
def dec(e):
    a = F(int(e[0]), int(e[1]))
    b = F(int(e[2]), int(e[3]))
    return (a, b, int(e[4]))


def nadd(x, y):
    m = x[2] or y[2]
    return (x[0] + y[0], x[1] + y[1], m)


def nsub(x, y):
    m = x[2] or y[2]
    return (x[0] - y[0], x[1] - y[1], m)


def nmul(x, y):
    m = x[2] or y[2]
    if x[2] and y[2] and x[2] != y[2]:
        raise ValueError("radicand")
    return (x[0] * y[0] + x[1] * y[1] * m, x[0] * y[1] + x[1] * y[0], m)


def nsign(x):
    a, b, m = x
    if b == 0:
        return (a > 0) - (a < 0)
    if m <= 0:
        raise ValueError("irrational part without radicand")
    if a == 0:
        return (b > 0) - (b < 0)
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    t = a * a - b * b * m
    if t == 0:
        return 0
    return (1 if a > 0 else -1) if t > 0 else (1 if b > 0 else -1)


def neq(x, y):
    return x[0] == y[0] and x[1] == y[1]


ZERO = (F(0), F(0), 0)


def num(v, m=0):
    return (F(v), F(0), m)


# ---------------------------------------------------------------- graph
def parse_dimacs(b):
    n, adj = None, None
    for ln in b.decode("ascii").splitlines():
        f = ln.split()
        if not f or f[0] == "c":
            continue
        if f[0] == "p":
            n = int(f[2])
            adj = [set() for _ in range(n)]
        elif f[0] == "e":
            u, v = int(f[1]) - 1, int(f[2]) - 1
            adj[u].add(v)
            adj[v].add(u)
    return n, adj


def srg_check(n, adj):
    if {len(a) for a in adj} != {100} or n != 416:
        return False
    for i in range(n):
        for j in range(i + 1, n):
            c = len(adj[i] & adj[j])
            if c != (36 if j in adj[i] else 20):
                return False
    return True


def comps_of(adj, S):
    S = set(S)
    left, out = set(S), []
    while left:
        s = min(left)
        comp, st = {s}, [s]
        while st:
            v = st.pop()
            for w in adj[v]:
                if w in S and w not in comp:
                    comp.add(w)
                    st.append(w)
        left -= comp
        out.append(sorted(comp))
    out.sort(key=lambda c: (len(c), c[0]))
    return out


# ---------------------------------------------------------------- own CNF encoder (byte-identical to the producer's)
def encode(n, nbr, v, kmax, side):
    if side == "A":
        cand = [u for u in range(v + 1, n) if u not in nbr[v]]
    else:
        cand = [u for u in range(v) if u not in nbr[v]]
    m = len(cand)
    if m < kmax:
        return None, cand
    cls = []
    for a in range(m):
        for b in range(a + 1, m):
            if cand[b] in nbr[cand[a]]:
                cls.append((-(a + 1), -(b + 1)))
    top = [m]

    def fresh():
        top[0] += 1
        return top[0]
    if side == "A":
        x = [-(i + 1) for i in range(m)]          # "false" literals; at most K of them true
        K = m - kmax
        if K < m:
            if K == 0:
                cls.extend((-l,) for l in x)
            else:
                reg = {}
                for i in range(m - 1):
                    for j in range(1, K + 1):
                        reg[i, j] = fresh()
                cls.append((-x[0], reg[0, 1]))
                cls.extend((-reg[0, j],) for j in range(2, K + 1))
                for i in range(1, m - 1):
                    cls.append((-x[i], reg[i, 1]))
                    cls.append((-reg[i - 1, 1], reg[i, 1]))
                    for j in range(2, K + 1):
                        cls.append((-x[i], -reg[i - 1, j - 1], reg[i, j]))
                        cls.append((-reg[i - 1, j], reg[i, j]))
                    cls.append((-x[i], -reg[i - 1, K]))
                cls.append((-x[m - 1], -reg[m - 2, K]))
    else:
        def tot(ls):
            if len(ls) == 1:
                return [ls[0]]
            mid = len(ls) // 2
            P, Q = tot(ls[:mid]), tot(ls[mid:])
            R = [fresh() for _ in range(len(P) + len(Q))]
            for k in range(1, len(R) + 1):
                for i in range(len(P) + 1):
                    j = k - 1 - i
                    if 0 <= j <= len(Q):
                        c = [-R[k - 1]]
                        if i < len(P):
                            c.append(P[i])
                        if j < len(Q):
                            c.append(Q[j])
                        cls.append(tuple(c))
            return R
        R = tot([i + 1 for i in range(m)])
        cls.append((R[kmax - 1],))
    body = "p cnf %d %d\n" % (top[0], len(cls)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
    return body.encode(), cand


def indep(nbr, S):
    return len(set(S)) == len(S) and all(b not in nbr[a] for a, b in itertools.combinations(S, 2))


def alpha_capped(n, nbr, cap):
    """Own max-independent search (set-based), stops at cap+1."""
    best = [0, []]

    def go(cands, chosen):
        if len(chosen) > best[0]:
            best[0], best[1] = len(chosen), list(chosen)
            if best[0] > cap:
                return True
        if len(chosen) + len(cands) <= best[0]:
            return False
        cl = sorted(cands)
        for i, v in enumerate(cl):
            rest = {u for u in cl[i + 1:] if u not in nbr[v]}
            if go(rest, chosen + [v]):
                return True
        return False
    go(set(range(n)), [])
    return best[0], best[1]


# ---------------------------------------------------------------- checks
def gram_entry_ok(G, L, D, i, j):
    s = ZERO
    for k in range(len(D)):
        a, b = L[i][k], L[j][k]
        if (a[0] or a[1]) and (b[0] or b[1]):
            s = nadd(s, nmul(nmul(a, D[k]), b))
    return nsign(nsub(s, G[i][j])) == 0


def check_ldl(G, L, D, piv):
    n, r = len(G), len(D)
    if any(nsign(d) <= 0 for d in D):
        return False, "D_NOT_POSITIVE"
    if any(len(row) != r for row in L) or len(L) != n or len(piv) != r or len(set(piv)) != r:
        return False, "SHAPE"
    for k in range(r):
        if not neq(L[piv[k]][k], num(1)):
            return False, "UNIT"
        for j in range(k):
            if L[piv[j]][k][0] or L[piv[j]][k][1]:
                return False, "TRAPEZOID"
    LD = [[nmul(L[i][k], D[k]) for k in range(r)] for i in range(n)]
    for i in range(n):
        Xi = LD[i]
        for j in range(i, n):
            Yj = L[j]
            a = F(0)
            b = F(0)
            m = 0
            for k in range(r):
                x, y = Xi[k], Yj[k]
                if x[1] or y[1]:
                    m = x[2] or y[2]
                    a += x[0] * y[0] + x[1] * y[1] * m
                    b += x[0] * y[1] + x[1] * y[0]
                elif x[0] and y[0]:
                    a += x[0] * y[0]
            if nsign(nsub((a, b, m or G[i][j][2]), G[i][j])) != 0:
                return False, "PRODUCT_%d_%d" % (i, j)
    return True, "OK"


def dgraph(G):
    n = len(G)
    best, d2 = None, {}
    for i in range(n):
        for j in range(i + 1, n):
            v = nsub(nadd(G[i][i], G[j][j]), nadd(G[i][j], G[i][j]))
            if nsign(v) <= 0:
                return None, None
            d2[i, j] = v
            if best is None or nsign(nsub(v, best)) > 0:
                best = v
    return best, sorted(p for p, v in d2.items() if nsign(nsub(v, best)) == 0)


def provenance(case, labels, G, gadj):
    """Gram vs graph; case 63 p-row recomputed from the graph partition."""
    def g0(u, v):
        return 90 if u == v else (18 if v in gadj[u] else -6)
    core = [x for x in labels if x != "p"]
    for a, u in enumerate(core):
        for b, v in enumerate(core):
            if not neq(G[a][b], num(g0(u, v))):
                return False
    if case == 65:
        return sorted(core) == list(range(416))
    Cset = set(core)
    if case == 64:
        Bc = [v for v in range(416) if v not in Cset]   # = B2 u B3
        comps = comps_of(gadj, Bc)
        return len(core) == 352 and [len(c) for c in comps] == [32, 32]
    if labels[-1] != "p" or len(core) != 320:
        return False
    B = [v for v in range(416) if v not in Cset]
    comps = comps_of(gadj, B)
    if [len(c) for c in comps] != [32, 32, 32]:
        return False
    B1 = comps[0]
    b = B1[0]
    m = 222
    t = (F(-1, 13), F(1, 13), m)
    zz = F(g0(b, b)) - F(2 * sum(g0(b, y) for y in B1), 32) + F(sum(g0(y, w) for y in B1 for w in B1), 1024)
    np_ = len(core)
    for a, c in enumerate(core):
        zc = F(g0(b, c)) - F(sum(g0(y, c) for y in B1), 32)
        if not neq(G[a][np_], nmul(t, num(zc, m))) or not neq(G[np_][a], G[a][np_]):
            return False
    return neq(G[np_][np_], nmul(nmul(t, t), num(zz, m)))


def run_cake(cake, heap, stack, as_mb, cnf, lrat, timeout_s=600):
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
    vl = [x.strip() for x in out.splitlines() if x.startswith("s ")]
    return {"rc": rc, "verdict": vl[-1] if vl else None, "s": round(time.monotonic() - t0, 3)}


def load_evidence(bundle):
    ev = {"sums": {}, "actual": {}, "errors": []}
    sp = os.path.join(bundle, "SHA256SUMS")
    if not os.path.isfile(sp):
        ev["errors"].append("SHA256SUMS missing")
    else:
        for ln in open(sp):
            ln = ln.rstrip("\n")
            if ln:
                h, rel = ln.split("  ", 1)
                ev["sums"][rel] = h
    for root, _d, fs in os.walk(bundle):
        for fn in fs:
            rel = os.path.relpath(os.path.join(root, fn), bundle)
            if rel != "SHA256SUMS":
                ev["actual"][rel] = h_file(os.path.join(bundle, rel))
    ev["spec"] = json.load(open(os.path.join(bundle, "SPEC.json")))
    ev["rows"] = json.load(open(os.path.join(bundle, "cases.json")))["cases"]
    gj = json.load(open(os.path.join(bundle, "gram.json")))
    ev["labels"] = gj["labels"]
    ev["G"] = [[dec(e) for e in row] for row in gj["gram"]]
    lj = json.load(open(os.path.join(bundle, "ldl.json")))
    ev["L"] = [[dec(e) for e in row] for row in lj["L"]]
    ev["D"] = [dec(e) for e in lj["D"]]
    ev["piv"] = lj["piv"]
    dj = json.load(open(os.path.join(bundle, "diameter.json")))
    ev["diam2"] = dec(dj["diam2"])
    ev["edges"] = sorted(tuple(e) for e in dj["edges"])
    gp = os.path.join(bundle, "g24.dimacs")
    ev["g24"] = open(gp, "rb").read() if os.path.isfile(gp) else None
    return ev


def judge(ev, tx):
    """Pure function of the evidence and the checker transcripts tx[id]. Returns (failures, conclusions, detail)."""
    Fl, concl, det = list(ev.get("errors", [])), [], {}
    sums, actual, spec, rows = ev["sums"], ev["actual"], ev["spec"], ev["rows"]
    for rel, h in sums.items():
        if actual.get(rel) != h:
            Fl.append("L0 file missing or changed: " + rel)
    for rel in actual:
        if rel not in sums:
            Fl.append("L0 unlisted file: " + rel)
    P = spec.get("params", {})
    if spec.get("plugin") != "indep":
        Fl.append("SPEC plugin is not indep")
        return Fl, concl, det
    kmax, stride, offset, dim = int(P["kmax"]), int(P.get("stride", 1)), int(P.get("offset", 0)), int(P["dim"])
    G, L, D, piv = ev["G"], ev["L"], ev["D"], ev["piv"]
    n = len(G)
    ok, why = check_ldl(G, L, D, piv)
    det.update({"n": n, "rank": len(D), "ldl": why})
    if not ok or len(D) != dim:
        Fl.append("G LDL certificate: %s (rank %d, claimed %d)" % (why, len(D), dim))
    if P.get("construction") == "g24":
        gb = ev.get("g24")
        if gb is None or h_bytes(gb) != P.get("g24_dimacs_sha256"):
            Fl.append("P G_2(4) DIMACS missing or sha differs from the pinned value")
            gadj = None
        else:
            gn, gadj = parse_dimacs(gb)
            if not srg_check(gn, gadj):
                Fl.append("P G_2(4) graph is not srg(416,100,36,20)")
        if gadj is not None and not provenance(int(P["case"]), ev["labels"], G, gadj):
            Fl.append("P Gram does not match the G_2(4) construction")
    diam2, edges = dgraph(G)
    if edges is None or edges != ev["edges"] or not neq(ev["diam2"], diam2):
        Fl.append("E diameter graph differs from the recomputed one")
    edges = edges or []
    det["n_dg_edges"] = len(edges)
    nbr = [set() for _ in range(n)]
    for i, j in edges:
        nbr[i].add(j)
        nbr[j].add(i)
    planned = [v for v in range(n) if v % stride == offset]
    by = {}
    for r in rows:
        k = (r.get("v"), r.get("enc"))
        if k in by:
            Fl.append("L2 duplicate row %s" % (k,))
        by[k] = r
    if set(by) != {(v, e) for v in planned for e in "AB"}:
        Fl.append("L2 rows do not match the planned anchors x {A, B}")
    cov = {"A": 0, "B": 0}
    unsat = 0
    for v in planned:
        for side in ("A", "B"):
            r = by.get((v, side))
            if r is None:
                continue
            body, cand = encode(n, nbr, v, kmax, side)
            if body is None:
                if r.get("status") == "TRIVIAL" and r.get("m") == len(cand):
                    cov[side] += 1
                else:
                    Fl.append("L2 trivial anchor not re-derived " + str(r.get("id")))
                continue
            if r.get("status") != "UNSAT":
                Fl.append("L2 anchor not UNSAT %s (%s)" % (r.get("id"), r.get("status")))
                continue
            if h_bytes(body) != r.get("cnf_sha256") or sums.get(r.get("cnf")) != r.get("cnf_sha256"):
                Fl.append("L2 CNF differs from the re-encoded one " + str(r.get("id")))
                continue
            if not r.get("lrat") or sums.get(r["lrat"]) != r.get("lrat_sha256"):
                Fl.append("L0 LRAT sha mismatch " + str(r.get("id")))
                continue
            t = tx.get(r.get("id"))
            if t is None or t.get("rc") != 0 or t.get("verdict") != "s VERIFIED UNSAT":
                Fl.append("L3 UNSAT not re-certified by cake_lpr " + str(r.get("id")))
                continue
            unsat += 1
            cov[side] += 1
    a, wit = alpha_capped(n, nbr, kmax)
    full = stride == 1 and cov["A"] == n and cov["B"] == n
    det.update({"coverage": {"planned": len(planned), "A": cov["A"], "B": cov["B"]}, "full_coverage": full,
                "unsat_certified": unsat, "alpha_search": {"capped": a, "witness": wit}})
    if a > kmax:
        Fl.append("L2 independent set larger than kmax found by the verifier's own search")
    bound = n > (dim + 1) * kmax
    if spec.get("expect_counterexample") and not bound:
        Fl.append("bound n > (d+1)k does not hold")
    if not Fl:
        if full:
            concl.append("X embeds in R^%d (exact PSD Gram of rank %d, n = %d)" % (dim, len(D), n))
            concl.append("alpha(diameter graph) <= %d (encoding A and encoding B independently)" % kmax)
            if a == kmax and indep(nbr, wit):
                concl.append("alpha(diameter graph) = %d (witness)" % kmax)
            concl.append("every partition into parts of smaller diameter has >= %d parts" % (-(-n // kmax)))
            if bound:
                concl.append("n = %d > (d+1)k = %d: counterexample to Borsuk's conjecture in R^%d" % (n, (dim + 1) * kmax, dim))
        else:
            concl.append("calibration shard (stride %d, offset %d): no alpha conclusion" % (stride, offset))
    return Fl, concl, det


def verify_indep(bundle, cake=None, heap=4096, stack=1024, as_mb=12288, level="L3"):
    ev = load_evidence(bundle)
    tx = {}
    for r in ev["rows"]:
        if r.get("status") != "UNSAT":
            continue
        if level == "L3":
            if not cake or not os.path.isfile(cake):
                return {"verdict": "FAIL", "failures": ["L3 requested but no cake_lpr binary given"]}
            if r.get("cnf") and r.get("lrat") and ev["sums"].get(r["lrat"]) == ev["actual"].get(r["lrat"]):
                tx[r["id"]] = run_cake(cake, heap, stack, as_mb, os.path.join(bundle, r["cnf"]),
                                       os.path.join(bundle, r["lrat"]))
        else:
            tx[r["id"]] = {"rc": 0, "verdict": "s VERIFIED UNSAT"}   # below L3: checker not replayed
    Fl, concl, det = judge(ev, tx)
    return {"schema": "fincert.verify.v1", "plugin": "indep", "level": level, "failures": Fl[:200],
            "n_failures": len(Fl), "conclusions": concl, "detail": det,
            "checker_runs": len(tx) if level == "L3" else 0,
            "checker_s": round(sum(t.get("s", 0) for t in tx.values()), 3),
            "cake_lpr_sha256": h_file(cake) if cake and os.path.isfile(cake) else None,
            "verdict": ("PASS@" + level) if not Fl else "FAIL"}
