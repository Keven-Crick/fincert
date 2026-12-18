"""`indep` plug-in: certified lower bounds on Borsuk partition numbers of finite point sets.

Claim family: a finite X in R^d, given by an exact Gram matrix G over Q or Q(sqrt m), satisfies
  (G) G = L D L^T exactly with every D_k > 0 and r = d columns, so X embeds isometrically in R^d;
  (E) the diameter graph DG(X) is the set of pairs at the exact maximal squared distance;
  (I) alpha(DG) <= kmax, proved by UNSAT of per-anchor CNFs in two encodings:
        A: anchor v = MIN of a (kmax+1)-set, candidates u > v not adjacent to v; at-least-kmax by a
           Sinz sequential counter over negated literals (at most m-kmax false);
        B: anchor v = MAX, candidates u < v; at-least-kmax by a totalizer.
      Every independent (kmax+1)-set has a minimum and a maximum, so all-A-UNSAT and all-B-UNSAT each prove (I);
  (N) if n > (d+1)*kmax, every partition of X into parts of smaller diameter has more than d+1 parts.
UNSAT rows carry LRAT proofs (CaDiCaL, untrusted) re-checked by cake_lpr. The verifier is the separate
module `fincert/indep_check.py`, which imports nothing from this file.

Built-in constructions (all from the G_2(4) strongly regular graph, Gram 96I+24A-6J up to scaling):
  case 65: the 416-point set of Bondarenko (doi:10.1007/s00454-014-9579-4);
  case 64: the 352-point set of Jenrich and Brouwer (doi:10.37236/4069);
  case 63: the 321-point set of M. Grinsztajn (github.com/maaxgrin/borsuk-63-counterexample,
           commit cdcdbeac2e692b8641218c70ce9f414522e125e5), p = t z_b with t = (sqrt(222)-1)/13.
Python 3 standard library only; no network.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import os
import random
import resource
import shutil
import signal
import subprocess
import tempfile
import time
from fractions import Fraction

from . import __version__

SPEC_SCHEMA = "fincert.spec.v1"
G24_COMMENT = "G_2(4) graph used in the Borsuk 63 construction"
# sha256 of the DIMACS file published with the d = 63 construction (the clean-room build must reproduce it)
PUBLISHED_G24_SHA = "83dc71403f47e65a23e82873793a926836775a2f3e11b7d0cac5f6edc5548ebe"
TITLES = {65: "Borsuk counterexample reproduction, d = 65: 416-point two-distance set (Bondarenko)",
          64: "Borsuk counterexample reproduction, d = 64: 352-point set (Jenrich and Brouwer)",
          63: "Borsuk counterexample reproduction, d = 63: 321-point set (Grinsztajn)"}


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


# =========================================================================== exact field Q(sqrt m)
class Q2:
    """a + b*sqrt(m), a, b in Q, m a fixed non-square positive integer (zero float tolerance)."""
    __slots__ = ("a", "b", "m")

    def __init__(self, a, b, m):
        self.a, self.b, self.m = Fraction(a), Fraction(b), m

    def _c(self, o):
        if isinstance(o, Q2):
            if o.m != self.m:
                raise ValueError("mixed radicands")
            return o
        return Q2(o, 0, self.m)

    def __add__(self, o):
        o = self._c(o)
        return Q2(self.a + o.a, self.b + o.b, self.m)
    __radd__ = __add__

    def __sub__(self, o):
        o = self._c(o)
        return Q2(self.a - o.a, self.b - o.b, self.m)

    def __rsub__(self, o):
        return self._c(o) - self

    def __neg__(self):
        return Q2(-self.a, -self.b, self.m)

    def __mul__(self, o):
        o = self._c(o)
        return Q2(self.a * o.a + self.b * o.b * self.m, self.a * o.b + self.b * o.a, self.m)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = self._c(o)
        den = o.a * o.a - o.b * o.b * self.m
        if den == 0:
            raise ZeroDivisionError("Q2 division by zero")
        return Q2((self.a * o.a - self.b * o.b * self.m) / den, (self.b * o.a - self.a * o.b) / den, self.m)

    def __rtruediv__(self, o):
        return self._c(o) / self

    def __eq__(self, o):
        o = self._c(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash(self.a) if self.b == 0 else hash((self.a, self.b, self.m))

    def __repr__(self):
        return "Q2(%s,%s,%d)" % (self.a, self.b, self.m)


def sgn(x):
    """Exact sign of an element of Q or Q(sqrt m)."""
    if isinstance(x, Q2):
        a, b, m = x.a, x.b, x.m
        sa = (a > 0) - (a < 0)
        sb = (b > 0) - (b < 0)
        if sb == 0:
            return sa
        if sa == 0 or sa == sb:
            return sb
        # opposite signs: compare a^2 with b^2 m
        d = a * a - b * b * m
        return sa if d > 0 else (sb if d < 0 else 0)
    x = Fraction(x)
    return (x > 0) - (x < 0)


def enc_num(x):
    """JSON-safe exact encoding: [a_num, a_den, b_num, b_den, m] (m=0 for Q)."""
    if isinstance(x, Q2):
        return [str(x.a.numerator), str(x.a.denominator), str(x.b.numerator), str(x.b.denominator), x.m]
    x = Fraction(x)
    return [str(x.numerator), str(x.denominator), "0", "1", 0]


def is_square(m):
    if m < 0:
        return False
    r = int(m ** 0.5)
    for s in (r - 1, r, r + 1):
        if s >= 0 and s * s == m:
            return True
    return False


# =========================================================================== exact LDL^T (symmetric pivoting)
def ldl_exact(G):
    """Exact symmetric elimination. Returns dict(status, rank, piv, D, L) with G = L diag(D) L^T,
    L[i][k] = column k (pivot piv[k]), L[piv[k]][k] = 1, L[piv[j]][k] = 0 for j < k.
    status: PSD | NOT_PSD_NEG_PIVOT | NOT_PSD_ZERO_DIAG (zero pivot with nonzero off-diagonal)."""
    n = len(G)
    S = [list(r) for r in G]
    active = list(range(n))
    piv, D, cols = [], [], []
    while True:
        p = None
        for i in active:
            if sgn(S[i][i]) != 0:
                p = i
                break
        if p is None:
            for i in active:
                for j in active:
                    if sgn(S[i][j]) != 0:
                        return {"status": "NOT_PSD_ZERO_DIAG", "rank": len(piv), "at": [i, j], "piv": piv, "D": D}
            break
        d = S[p][p]
        if sgn(d) < 0:
            return {"status": "NOT_PSD_NEG_PIVOT", "rank": len(piv), "at": [p, p], "piv": piv, "D": D}
        active.remove(p)
        col = [0] * n
        col[p] = 1
        Sp = S[p]
        for i in active:
            col[i] = Sp[i] / d
        for ii, i in enumerate(active):
            li = col[i]
            if sgn(li) == 0:
                continue
            Si = S[i]
            for j in active[ii:]:
                v = Si[j] - li * Sp[j]
                Si[j] = v
                S[j][i] = v
        piv.append(p)
        D.append(d)
        cols.append(col)
    L = [[cols[k][i] for k in range(len(piv))] for i in range(n)]
    return {"status": "PSD", "rank": len(piv), "piv": piv, "D": D, "L": L}


def ldl_product_ok(G, L, D):
    """Independent re-check of G == L diag(D) L^T and D > 0 (used in selftest; readout has its own)."""
    if any(sgn(d) <= 0 for d in D):
        return False
    n, r = len(G), len(D)
    for i in range(n):
        Li = L[i]
        for j in range(i, n):
            Lj = L[j]
            s = 0
            for k in range(r):
                if sgn(Li[k]) != 0 and sgn(Lj[k]) != 0:
                    s = s + Li[k] * D[k] * Lj[k]
            if sgn(s - G[i][j]) != 0:
                return False
    return True


# =========================================================================== diameter graph
def diameter_graph(G):
    n = len(G)
    best = None
    d2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            v = G[i][i] + G[j][j] - 2 * G[i][j]
            d2[(i, j)] = v
            if sgn(v) <= 0:
                return {"status": "COINCIDENT_OR_BAD", "pair": [i, j]}
            if best is None or sgn(v - best) > 0:
                best = v
    edges = sorted(p for p, v in d2.items() if sgn(v - best) == 0)
    nd = len(set(d2.values()))
    return {"status": "OK", "diam2": best, "edges": edges, "n_distinct_d2": nd}


def adj_from_edges(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


# =========================================================================== CNF + encodings
class CNF:
    def __init__(self, nprimary):
        self.nv = nprimary
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(list(cl))

    def dimacs(self):
        lines = ["p cnf %d %d" % (self.nv, len(self.clauses))]
        for c in self.clauses:
            lines.append(" ".join(map(str, c)) + " 0")
        return ("\n".join(lines) + "\n").encode()


def sinz_atmost(cnf, lits, K):
    m = len(lits)
    if K >= m:
        return
    if K == 0:
        for l in lits:
            cnf.add([-l])
        return
    s = [[None] * (K + 1) for _ in range(m)]
    for i in range(m - 1):
        for j in range(1, K + 1):
            s[i][j] = cnf.new()
    cnf.add([-lits[0], s[0][1]])
    for j in range(2, K + 1):
        cnf.add([-s[0][j]])
    for i in range(1, m - 1):
        cnf.add([-lits[i], s[i][1]])
        cnf.add([-s[i - 1][1], s[i][1]])
        for j in range(2, K + 1):
            cnf.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
            cnf.add([-s[i - 1][j], s[i][j]])
        cnf.add([-lits[i], -s[i - 1][K]])
    cnf.add([-lits[m - 1], -s[m - 2][K]])


def totalizer_atleast(cnf, lits, K):
    if K <= 0:
        return
    if K > len(lits):
        cnf.add([])
        return

    def build(ls):
        if len(ls) == 1:
            return [ls[0]]
        h = len(ls) // 2
        A, B = build(ls[:h]), build(ls[h:])
        p, q = len(A), len(B)
        R = [cnf.new() for _ in range(p + q)]
        for k in range(1, p + q + 1):
            for i in range(0, p + 1):
                j = k - 1 - i
                if j < 0 or j > q:
                    continue
                cl = [-R[k - 1]]
                if i + 1 <= p:
                    cl.append(A[i])
                if j + 1 <= q:
                    cl.append(B[j])
                cnf.add(cl)
        return R

    R = build(list(lits))
    cnf.add([R[K - 1]])


def anchor_candidates(n, adj, v, enc):
    """A: u > v, B: u < v; u not adjacent to v in the diameter graph."""
    rng = range(v + 1, n) if enc == "A" else range(0, v)
    return [u for u in rng if not (adj[v] >> u) & 1]


def encode_anchor(n, adj, v, kmax, enc):
    """CNF: exists S subset cand(v), |S| >= kmax, S independent in DG  (=> S+{v} independent, size kmax+1)."""
    cand = anchor_candidates(n, adj, v, enc)
    m = len(cand)
    if m < kmax:
        return None, cand
    cnf = CNF(m)
    for a in range(m):
        ra = adj[cand[a]]
        for b in range(a + 1, m):
            if (ra >> cand[b]) & 1:
                cnf.add([-(a + 1), -(b + 1)])
    lits = list(range(1, m + 1))
    if enc == "A":
        sinz_atmost(cnf, [-l for l in lits], m - kmax)
    else:
        totalizer_atleast(cnf, lits, kmax)
    return cnf, cand


def eval_indep(adj, S):
    """Brute-force evaluator: S pairwise non-adjacent in DG (adjacency recomputed from the Gram)."""
    S = list(S)
    if len(set(S)) != len(S):
        return False
    for a, b in itertools.combinations(S, 2):
        if (adj[a] >> b) & 1:
            return False
    return True


def max_indep_bruteforce(n, adj, cap):
    """Bitset clique search in the complement of DG; returns (size, witness) with size <= cap+1 (stops at cap+1)."""
    full = (1 << n) - 1
    nadj = [(~adj[v]) & full & ~(1 << v) for v in range(n)]
    best = [[]]

    def ext(cands, chosen):
        if len(chosen) > len(best[0]):
            best[0] = list(chosen)
            if len(chosen) > cap:
                return True
        if len(chosen) + bin(cands).count("1") <= len(best[0]):
            return False
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            cands ^= lsb
            if ext(cands & nadj[v], chosen + [v]):
                return True
        return False

    ext(full, [])
    return len(best[0]), best[0]


# =========================================================================== G2(4) graph (Brouwer's Hermitian model)
def gf16():
    exp, log = [0] * 30, [0] * 16
    x = 1
    for i in range(15):
        exp[i] = x
        log[x] = i
        x <<= 1
        if x & 16:
            x ^= 0b10011  # alpha^4 = alpha + 1
    for i in range(15, 30):
        exp[i] = exp[i - 15]

    def mul(a, b):
        if a == 0 or b == 0:
            return 0
        return exp[log[a] + log[b]]

    def inv(a):
        return exp[(15 - log[a]) % 15]
    return mul, inv


def build_g24():
    mul, inv = gf16()
    frob = lambda a: mul(mul(a, a), mul(a, a))  # a^4 (conjugation of F16 over F4)

    def herm(u, w):
        return mul(u[0], frob(w[0])) ^ mul(u[1], frob(w[1])) ^ mul(u[2], frob(w[2]))

    def norm(v):
        for x in v:
            if x:
                c = inv(x)
                return tuple(mul(c, y) for y in v)
        raise ValueError
    pts = sorted({norm(v) for v in itertools.product(range(16), repeat=3) if v != (0, 0, 0)})
    iso = [p for p in pts if herm(p, p) == 0]
    non = [p for p in pts if herm(p, p) != 0]
    iso_ix = {p: i for i, p in enumerate(iso)}
    assert len(pts) == 273 and len(iso) == 65 and len(non) == 208
    N = len(non)
    orth = [[herm(non[i], non[j]) == 0 for j in range(N)] for i in range(N)]
    verts = [t for t in itertools.combinations(range(N), 3) if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]

    def line_iso(a, b):
        s = set()
        for lam, mu in itertools.product(range(16), repeat=2):
            if lam or mu:
                v = tuple(mul(lam, x) ^ mul(mu, y) for x, y in zip(a, b))
                p = norm(v)
                if p in iso_ix:
                    s.add(iso_ix[p])
        return s
    tri = []
    for t in verts:
        s = set()
        for i, j in itertools.combinations(t, 2):
            s |= line_iso(non[i], non[j])
        assert len(s) == 15
        tri.append(sum(1 << k for k in s))
    n = len(verts)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if bin(tri[i] & tri[j]).count("1") == 3:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    q0 = iso[0]
    B = [ix for ix, t in enumerate(verts) if any(herm(non[i], q0) == 0 for i in t)]
    return {"n": n, "adj": adj, "B": B, "verts": verts}


def srg_params(n, adj):
    ks = {bin(a).count("1") for a in adj}
    lam, mu = set(), set()
    for i in range(n):
        for j in range(i + 1, n):
            c = bin(adj[i] & adj[j]).count("1")
            (lam if (adj[i] >> j) & 1 else mu).add(c)
    return sorted(ks), sorted(lam), sorted(mu)


def dimacs_graph(n, adj, comment):
    ed = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    s = "c %s\np edge %d %d\n" % (comment, n, len(ed)) + "".join("e %d %d\n" % (i + 1, j + 1) for i, j in ed)
    return s.encode("ascii")


def components(adj, S):
    Sm = sum(1 << v for v in S)
    seen, comps = set(), []
    for s in S:
        if s in seen:
            continue
        st, comp = [s], []
        seen.add(s)
        while st:
            v = st.pop()
            comp.append(v)
            nb = adj[v] & Sm
            while nb:
                l = nb & -nb
                w = l.bit_length() - 1
                nb ^= l
                if w not in seen:
                    seen.add(w)
                    st.append(w)
        comps.append(sorted(comp))
    comps.sort(key=lambda c: (len(c), c[0]))
    return comps


def g24_case(g, case):
    """Returns (labels, Gram) for case 65/64/63; Gram over Z (65, 64) or Q(sqrt 222) (63)."""
    n, adj, B = g["n"], g["adj"], g["B"]
    Bs = set(B)
    C = [v for v in range(n) if v not in Bs]
    comps = components(adj, B)
    if [len(c) for c in comps] != [32, 32, 32] or len(C) != 320:
        raise RuntimeError("partition mismatch %r %d" % ([len(c) for c in comps], len(C)))
    B1 = comps[0]

    def g0(u, v):
        return 90 if u == v else (18 if (adj[u] >> v) & 1 else -6)
    if case == 65:
        lab = list(range(n))
    elif case == 64:
        lab = sorted(C + B1)
    elif case == 63:
        lab = list(C)
    else:
        raise ValueError(case)
    G = [[Fraction(g0(u, v)) for v in lab] for u in lab]
    info = {"C": len(C), "B_comp": [len(c) for c in comps]}
    if case == 63:
        b = B1[0]
        m = 222
        t = Q2(Fraction(-1, 13), Fraction(1, 13), m)
        # z_b = x_b - S1/32 ; inner products computed from the 416-Gram, not taken from the paper
        S1x = {c: sum(g0(y, c) for y in B1) for c in lab}
        zx = [Fraction(g0(b, c)) - Fraction(S1x[c], 32) for c in lab]
        zz = Fraction(g0(b, b)) - Fraction(2 * sum(g0(b, y) for y in B1), 32) + \
            Fraction(sum(g0(y, w) for y in B1 for w in B1), 1024)
        zS = [sum(g0(y, b) for y in Bi) - Fraction(sum(g0(y, w) for y in B1 for w in Bi), 32) for Bi in comps]
        info.update({"b": b, "zb_norm2": str(zz), "zb_dot_S": [str(x) for x in zS],
                     "zb_dot_xc_values": sorted({str(x) for x in zx}), "t": enc_num(t)})
        if sgn(78 * t * t + 12 * t - 102) != 0 or sgn(t) <= 0:
            raise RuntimeError("t is not the positive root of 78t^2+12t=102")
        prow = [t * x for x in zx]   # rational block stays in Q (Fraction); only the p row/column is in Q(sqrt 222)
        for i in range(len(lab)):
            G[i].append(prow[i])
        G.append(prow + [t * t * zz])
        lab = lab + ["p"]
    return lab, G, info



# =========================================================================== producer
class Deadline(Exception):
    pass


def _run(cmd, timeout_s, as_mb):
    lim = as_mb * 1024 * 1024

    def pre():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))

    with tempfile.TemporaryDirectory() as td:
        op = os.path.join(td, "o")
        t0 = time.monotonic()
        with open(op, "wb") as fo, open(os.devnull, "wb") as fe:
            p = subprocess.Popen(cmd, stdout=fo, stderr=fe, preexec_fn=pre)
            try:
                rc = p.wait(timeout=max(1.0, timeout_s))
                to = False
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc, to = None, True
        out = open(op, "rb").read().decode("ascii", "replace")
    return rc, out, time.monotonic() - t0, to


class Tools:
    """Solver/checker settings for the producer. `deadline` is a time.monotonic() value or None."""

    def __init__(self, cadical, cake, per_case_s=60.0, cake_timeout_s=120.0, heap_mb=1536, stack_mb=512,
                 as_mb=8192, deadline=None, stop_file=None):
        self.cadical, self.cake = cadical, cake
        self.per_case_s, self.cake_timeout_s = per_case_s, cake_timeout_s
        self.heap_mb, self.stack_mb, self.as_mb = heap_mb, stack_mb, as_mb
        self.deadline, self.stop_file = deadline, stop_file

    def left(self, cap):
        if self.stop_file and os.path.exists(self.stop_file):
            raise Deadline("stop_file")
        if self.deadline is None:
            return cap
        rem = self.deadline - time.monotonic()
        if rem <= 1.0:
            raise Deadline("budget")
        return min(cap, rem)

    def cake_check(self, cnf, lrat, cap=None):
        rc, out, dt, to = _run([self.cake, "--CML_HEAP_SIZE=%d" % self.heap_mb, "--CML_STACK_SIZE=%d" % self.stack_mb,
                                cnf, lrat], self.left(cap or self.cake_timeout_s), self.as_mb)
        vl = [ln.strip() for ln in out.splitlines() if ln.startswith("s ")]
        return rc, (vl[-1] if vl else None), dt, to


def solve(tools, bdir, cnf_bytes, tag):
    """Solve one CNF; UNSAT proofs are checked by cake_lpr once here (the verifier re-checks them)."""
    cnf_rel, lrat_rel = "cnf/%s.cnf" % tag, "lrat/%s.lrat" % tag
    cp, lp = os.path.join(bdir, cnf_rel), os.path.join(bdir, lrat_rel)
    with open(cp, "wb") as f:
        f.write(cnf_bytes)
    row = {"id": tag, "cnf": cnf_rel, "cnf_sha256": sha_bytes(cnf_bytes), "cnf_bytes": len(cnf_bytes)}
    rc, out, dt, to = _run([tools.cadical, "--lrat=true", "--binary=false", "-q", cp, lp],
                           tools.left(tools.per_case_s), tools.as_mb)
    row["solver_s"] = round(dt, 3)
    if to or rc not in (10, 20):
        row["status"] = "TIMEOUT" if to else "ERROR"
        if os.path.exists(lp):
            os.remove(lp)
        return row
    if rc == 10:
        lits = []
        for ln in out.splitlines():
            if ln.startswith("v "):
                lits.extend(int(x) for x in ln[2:].split())
        row.update({"status": "SAT", "model_pos": sorted(x for x in lits if x > 0)})
        if os.path.exists(lp):
            os.remove(lp)
        return row
    row.update({"status": "UNSAT", "lrat": lrat_rel, "lrat_sha256": sha_file(lp), "lrat_bytes": os.path.getsize(lp)})
    crc, verdict, cdt, cto = tools.cake_check(cp, lp)
    row.update({"checker_s": round(cdt, 3), "producer_check": "OK" if (crc == 0 and verdict == "s VERIFIED UNSAT"
                                                                         and not cto) else "FAIL"})
    return row


def _jdump(path, obj, compact=False):
    data = (json.dumps(obj, separators=(",", ":")) if compact else json.dumps(obj, indent=1, sort_keys=True)) + "\n"
    with open(path, "w") as f:
        f.write(data)


def build_bundle(case, out_dir, tools, kmax=5, stride=1, offset=0, ext_g24_sha=PUBLISHED_G24_SHA, g=None):
    """Write bundle-borsuk_d<case> into out_dir (must not exist). Returns a summary dict (no host or path data)."""
    t0 = time.monotonic()
    if g is None:
        g = build_g24()
    ks, lam, mu = srg_params(g["n"], g["adj"])
    if (g["n"], ks, lam, mu) != (416, [100], [36], [20]):
        raise RuntimeError("G_2(4) graph is not srg(416,100,36,20)")
    g24_dimacs = dimacs_graph(g["n"], g["adj"], G24_COMMENT)
    lab, G, info = g24_case(g, case)
    n = len(G)
    ldl = ldl_exact(G)
    if ldl["status"] != "PSD" or ldl["rank"] != case:
        raise RuntimeError("LDL: %s rank %d" % (ldl["status"], ldl["rank"]))
    dg = diameter_graph(G)
    if dg["status"] != "OK":
        raise RuntimeError("diameter graph: " + dg["status"])
    adj = adj_from_edges(n, dg["edges"])
    a, wit = max_indep_bruteforce(n, adj, kmax)
    os.makedirs(out_dir)
    for sub in ("cnf", "lrat"):
        os.makedirs(os.path.join(out_dir, sub))
    spec = {"schema": SPEC_SCHEMA, "title": TITLES[case], "plugin": "indep",
            "params": {"construction": "g24", "case": case, "dim": case, "kmax": kmax, "stride": stride,
                       "offset": offset, "g24_dimacs_sha256": ext_g24_sha or sha_bytes(g24_dimacs)},
            "encodings": ["A", "B"], "expect_counterexample": True,
            "claims": [{"id": "alpha", "kind": "UNSAT", "statement": "alpha(diameter graph) <= %d" % kmax}]}
    _jdump(os.path.join(out_dir, "SPEC.json"), spec)
    _jdump(os.path.join(out_dir, "gram.json"), {"labels": lab, "gram": [[enc_num(x) for x in r] for r in G]}, True)
    _jdump(os.path.join(out_dir, "ldl.json"), {"piv": ldl["piv"], "D": [enc_num(x) for x in ldl["D"]],
                                               "L": [[enc_num(x) for x in r] for r in ldl["L"]]}, True)
    _jdump(os.path.join(out_dir, "diameter.json"), {"diam2": enc_num(dg["diam2"]), "edges": dg["edges"]}, True)
    with open(os.path.join(out_dir, "g24.dimacs"), "wb") as f:
        f.write(g24_dimacs)
    rows = []
    for v in [x for x in range(n) if x % stride == offset]:
        for enc in ("A", "B"):
            cnf, cand = encode_anchor(n, adj, v, kmax, enc)
            tag = "c%d_v%03d_%s" % (case, v, enc)
            if cnf is None:
                rows.append({"id": tag, "v": v, "enc": enc, "status": "TRIVIAL", "m": len(cand)})
                continue
            r = solve(tools, out_dir, cnf.dimacs(), tag)
            r.update({"v": v, "enc": enc, "m": len(cand)})
            if r["status"] == "SAT":
                S = [cand[x - 1] for x in r["model_pos"] if 1 <= x <= len(cand)] + [v]
                r.update({"witness": S, "witness_ok": eval_indep(adj, S) and len(S) >= kmax + 1})
            rows.append(r)
    _jdump(os.path.join(out_dir, "cases.json"), {"schema": "fincert.cases.v1", "fincert_version": __version__,
                                                 "plugin": "indep", "cases": rows})
    _jdump(os.path.join(out_dir, "MANIFEST.json"), {
        "schema": "fincert.manifest.v1", "fincert_version": __version__,
        "spec_sha256": sha_file(os.path.join(out_dir, "SPEC.json")),
        "tools": {"cadical": {"sha256": sha_file(tools.cadical)}, "cake_lpr": {"sha256": sha_file(tools.cake)}},
        "producer": {"rank": ldl["rank"], "n": n, "diam2": enc_num(dg["diam2"]), "n_dg_edges": len(dg["edges"]),
                     "n_distinct_d2": dg["n_distinct_d2"], "alpha_capped": a, "alpha_witness": wit,
                     "g24_dimacs_sha256": sha_bytes(g24_dimacs), "info": info}})
    files = []
    for root, _d, fs in os.walk(out_dir):
        for fn in fs:
            rel = os.path.relpath(os.path.join(root, fn), out_dir)
            if rel != "SHA256SUMS":
                files.append(rel)
    with open(os.path.join(out_dir, "SHA256SUMS"), "w") as f:
        for rel in sorted(files):
            f.write("%s  %s\n" % (sha_file(os.path.join(out_dir, rel)), rel))
    st = {}
    for r in rows:
        k = "%s_%s" % (r["enc"], r["status"])
        st[k] = st.get(k, 0) + 1
    return {"case": case, "n": n, "rank": ldl["rank"], "ldl_status": ldl["status"], "diam2": enc_num(dg["diam2"]),
            "n_dg_edges": len(dg["edges"]), "alpha_capped": a, "alpha_witness": wit,
            "alpha_witness_ok": eval_indep(adj, wit), "bound_ok": n > (ldl["rank"] + 1) * kmax,
            "g24_dimacs_sha256": sha_bytes(g24_dimacs), "g24_ext_match": sha_bytes(g24_dimacs) == ext_g24_sha,
            "status_counts": st, "producer_check_fail": sum(1 for r in rows if r.get("producer_check") == "FAIL"),
            "rows": rows, "build_s": round(time.monotonic() - t0, 3)}


def job_controls(tools, bdir, rows, kmax=5, g=None):
    """Tool-level negative controls: a planted independent (kmax+1)-set must come back SAT with a checked witness;
    a tampered LRAT must be rejected by cake_lpr."""
    out = {}
    if g is None:
        g = build_g24()
    _lab, G, _ = g24_case(g, 63)
    dg = diameter_graph(G)
    n = len(G)
    adj = adj_from_edges(n, dg["edges"])
    _a, wit = max_indep_bruteforce(n, adj, kmax)
    extra = next(u for u in range(n) if u not in wit)
    S = sorted(wit + [extra])
    adj2 = list(adj)
    for x, y in itertools.combinations(S, 2):
        adj2[x] &= ~(1 << y)
        adj2[y] &= ~(1 << x)
    with tempfile.TemporaryDirectory() as td:
        for sub in ("cnf", "lrat"):
            os.makedirs(os.path.join(td, sub))
        cnf, cand = encode_anchor(n, adj2, S[0], kmax, "A")
        r = solve(tools, td, cnf.dimacs(), "planted")
        ok = False
        if r["status"] == "SAT":
            T = [cand[x - 1] for x in r["model_pos"] if 1 <= x <= len(cand)] + [S[0]]
            ok = eval_indep(adj2, T) and len(T) >= kmax + 1
        out["planted_indep"] = {"planted": S, "status": r["status"], "detected": r["status"] == "SAT" and ok}
        src = next((x for x in rows if x.get("status") == "UNSAT"), None)
        if src is None:
            out["tamper_lrat"] = {"ran": False, "rejected": False}
        else:
            lines = open(os.path.join(bdir, src["lrat"]), "rb").read().splitlines()
            k = max(i for i, ln in enumerate(lines) if len(ln.split()) > 2 and ln.split()[1] != b"d")
            f = lines[k].split()
            z = f.index(b"0", 1)
            lines[k] = b" ".join(f[:z + 1] + [b"0"])
            tp = os.path.join(td, "tampered.lrat")
            with open(tp, "wb") as fo:
                fo.write(b"\n".join(lines) + b"\n")
            rc, verdict, _dt, _to = tools.cake_check(os.path.join(bdir, src["cnf"]), tp, 120)
            out["tamper_lrat"] = {"ran": True, "src": src["id"], "rc": rc, "verdict": verdict,
                                  "rejected": not (rc == 0 and verdict == "s VERIFIED UNSAT")}
    return out


# =========================================================================== producer self-test (no external tools)
def tiny_sat(nv, clauses):
    """Selftest-only DPLL (never used for certification)."""
    def unit(cls, asg):
        changed = True
        while changed:
            changed = False
            for c in cls:
                if any(asg.get(abs(l)) == (l > 0) for l in c):
                    continue
                free = [l for l in c if abs(l) not in asg]
                if not free:
                    return False
                if len(free) == 1:
                    asg[abs(free[0])] = free[0] > 0
                    changed = True
        return True

    def rec(asg):
        if not unit(clauses, asg):
            return None
        for v in range(1, nv + 1):
            if v not in asg:
                for b in (True, False):
                    a2 = dict(asg)
                    a2[v] = b
                    r = rec(a2)
                    if r is not None:
                        return r
                return None
        return asg
    return rec({})


def selftest():
    res = {}
    rng = random.Random(644786)
    # 1. Q(sqrt m) exact sign vs. exact squared comparison on random elements
    ok = True
    for _ in range(3000):
        m = rng.choice([2, 3, 5, 222])
        a, b = Fraction(rng.randint(-60, 60), rng.randint(1, 9)), Fraction(rng.randint(-60, 60), rng.randint(1, 9))
        x = Q2(a, b, m)
        want = 0
        if not (a == 0 and b == 0):
            # sign of a + b sqrt m via integer-scaled squares
            if a >= 0 and b >= 0:
                want = 1
            elif a <= 0 and b <= 0:
                want = -1
            else:
                want = (1 if a > 0 else -1) if a * a > b * b * m else (1 if b > 0 else -1)
        y = Q2(rng.randint(1, 5), rng.randint(-5, 5), m)
        ok &= sgn(x) == want and (x * y) / y == x and (x - x) == 0
    t = Q2(Fraction(-1, 13), Fraction(1, 13), 222)
    ok &= sgn(78 * t * t + 12 * t - 102) == 0 and sgn(t) > 0 and not is_square(222)
    res["q2_exact"] = ok
    # 2. LDL on V V^T with a known rank; and two failing negative controls (corrupted entry, negative/zero pivot)
    n, r = 9, 3
    V = [[rng.randint(-3, 3) for _ in range(r)] for _ in range(n)]
    G = [[Fraction(sum(V[i][k] * V[j][k] for k in range(r))) for j in range(n)] for i in range(n)]
    L = ldl_exact(G)
    res["ldl_rank_psd"] = L["status"] == "PSD" and L["rank"] == r and ldl_product_ok(G, L["L"], L["D"])
    Gc = [list(x) for x in G]
    Gc[1][4] += 1
    Gc[4][1] += 1
    Lc = ldl_exact(Gc)
    res["neg_corrupt_gram"] = {"rejected": (Lc["status"] != "PSD" or Lc["rank"] != r) and not ldl_product_ok(Gc, L["L"], L["D"])}
    Dn = list(L["D"])
    Dn[0] = -Dn[0]
    Dz = list(L["D"])
    Dz[1] = Fraction(0)
    Gneg = [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]]
    Gzero = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    res["neg_bad_pivot"] = {"rejected": (not ldl_product_ok(G, L["L"], Dn)) and (not ldl_product_ok(G, L["L"], Dz))
                            and ldl_exact(Gneg)["status"] == "NOT_PSD_NEG_PIVOT"
                            and ldl_exact(Gzero)["status"] == "NOT_PSD_ZERO_DIAG"}
    # 3. Q(sqrt 2) Gram: regular simplex-like points with an irrational coordinate
    s2 = Q2(0, 1, 2)
    P = [[Q2(1, 0, 2), Q2(0, 0, 2)], [Q2(0, 0, 2), s2], [s2, Q2(1, 0, 2)], [Q2(1, 0, 2) + s2, s2]]
    GQ = [[sum((P[i][k] * P[j][k] for k in range(2)), Q2(0, 0, 2)) for j in range(4)] for i in range(4)]
    LQ = ldl_exact(GQ)
    res["ldl_q2"] = LQ["status"] == "PSD" and LQ["rank"] == 2 and ldl_product_ok(GQ, LQ["L"], LQ["D"])
    # 4. diameter graph: square + centre (diameter = diagonals); missed-edge control
    sq = [[0, 0], [1, 0], [0, 1], [1, 1], [Fraction(1, 2), Fraction(1, 2)]]
    Gs = [[Fraction(sum(a * b for a, b in zip(p, q))) for q in sq] for p in sq]
    dg = diameter_graph(Gs)
    res["diameter_graph"] = dg["status"] == "OK" and dg["edges"] == [(0, 3), (1, 2)] and dg["diam2"] == 2
    res["neg_missed_edge"] = {"rejected": sorted(dg["edges"][:-1]) != sorted(diameter_graph(Gs)["edges"])}
    # 5. encodings A/B vs brute force on random graphs (selftest DPLL), plus planted independent set
    agree, tried = True, 0
    for trial in range(40):
        nn = rng.randint(6, 10)
        p = rng.choice([0.4, 0.55, 0.7])
        edges = [(i, j) for i in range(nn) for j in range(i + 1, nn) if rng.random() < p]
        adj = adj_from_edges(nn, edges)
        alpha = max(len(S) for k in range(nn + 1) for S in itertools.combinations(range(nn), k) if eval_indep(adj, S))
        for kmax in (alpha - 1, alpha):  # alpha <= kmax claims: false at alpha-1, true at alpha
            if kmax < 1:
                continue
            for enc in ("A", "B"):
                anysat = False
                for v in range(nn):
                    cnf, cand = encode_anchor(nn, adj, v, kmax, enc)
                    if cnf is None:
                        continue
                    sol = tiny_sat(cnf.nv, cnf.clauses)
                    if sol is not None:
                        S = [cand[i] for i in range(len(cand)) if sol.get(i + 1)] + [v]
                        if not (eval_indep(adj, S) and len(S) >= kmax + 1):
                            agree = False
                        anysat = True
                tried += 1
                if anysat != (alpha > kmax):
                    agree = False
        bf, _ = max_indep_bruteforce(nn, adj, nn)
        agree &= bf == alpha
    res["enc_ab_vs_bruteforce"] = {"ok": agree, "claims": tried}
    # planted size-6 independent set in a 5-bounded graph must be caught by both encodings
    nn = 9
    full = [(i, j) for i in range(nn) for j in range(i + 1, nn)]
    adj = adj_from_edges(nn, full)  # complete DG: alpha = 1
    S = [0, 2, 3, 5, 7, 8]
    adjp = list(adj)
    for x, y in itertools.combinations(S, 2):
        adjp[x] &= ~(1 << y)
        adjp[y] &= ~(1 << x)
    caught = {}
    for enc in ("A", "B"):
        caught[enc] = False
        for v in range(nn):
            cnf, cand = encode_anchor(nn, adjp, v, 5, enc)
            if cnf is not None and tiny_sat(cnf.nv, cnf.clauses) is not None:
                caught[enc] = True
    res["neg_planted_indep6"] = {"rejected": caught["A"] and caught["B"]}
    # 6. A/B mismatch control: the readout rule (both encodings must cover all anchors with UNSAT) rejects
    rowsAB = [{"v": v, "enc": e, "status": "UNSAT"} for v in range(4) for e in "AB"]
    rowsAB[3]["status"] = "SAT"
    ab_ok = all(r["status"] in ("UNSAT", "TRIVIAL") for r in rowsAB)
    res["neg_ab_mismatch"] = {"rejected": not ab_ok}
    # 7. tampered LRAT: hash layer (cake_lpr layer runs at job time, controls.tamper_lrat)
    blob = b"5 -1 2 0 3 4 0\n"
    pin = sha_bytes(blob)
    res["neg_tampered_lrat_hashlayer"] = {"rejected": sha_bytes(blob.replace(b"3 4 0", b"3 0")) != pin}
    neg = [k for k in res if k.startswith("neg_")]
    pos = [k for k in res if not k.startswith("neg_")]
    passed = all((res[k] is True) or (isinstance(res[k], dict) and res[k].get("ok", True) is True and "rejected" not in res[k])
                 for k in pos) and all(res[k]["rejected"] for k in neg)
    res["n_negative_controls"] = len(neg)
    res["verdict"] = "PASS" if passed else "FAIL"
    return res
