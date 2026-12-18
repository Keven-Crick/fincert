"""Problem plugins. Each family has two independently written CNF encoders (A, B) and a brute-force evaluator.

ap176:        +-1 colourings of {1..n} with no k-term arithmetic progression of |sum| >= l (Erdos #176 numbers N(k,l)).
erdos_rogers: K4-free graphs on [n] in which every (k+1)-set spans a triangle (Erdos-Rogers function f_{3,4}).
              Optional canonical-form constraints: vertex 0 of minimum degree delta, its neighbours the suffix
              [n-delta, n), and code(G) <= code(G o (a b)) for transpositions of [1,n) (see lean/FincertF34.lean).
"""
from __future__ import annotations

import itertools

from .cnf import CNF, lex_le, sinz_atmost, totalizer_atleast


def ap_list(n, k):
    out = []
    for d in range(1, (n - 1) // (k - 1) + 1 if k > 1 else 1):
        for s in range(1, n - (k - 1) * d + 1):
            out.append([s + i * d for i in range(k)])
    return out


def ap_bounds(k, l):
    hi = -(-(k + l) // 2)          # forbid #plus >= hi
    lo = (k - l) // 2              # forbid #plus <= lo  <=> #minus >= k-lo
    return hi, k - lo


def ap_encode(n, k, l, enc):
    cnf = CNF(n)
    hi, mhi = ap_bounds(k, l)
    for ap in ap_list(n, k):
        if enc == "A":
            if hi <= k:
                for sub in itertools.combinations(ap, hi):
                    cnf.add([-x for x in sub])
            if mhi <= k:
                for sub in itertools.combinations(ap, mhi):
                    cnf.add(list(sub))
        else:
            sinz_atmost(cnf, list(ap), hi - 1)
            sinz_atmost(cnf, [-x for x in ap], mhi - 1)
    return cnf


def ap_eval(n, k, l, signs):
    """signs: list of +1/-1 of length n (index 0 -> position 1)."""
    if len(signs) != n:
        return False
    for ap in ap_list(n, k):
        if abs(sum(signs[x - 1] for x in ap)) >= l:
            return False
    return True


def pairs(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def pid_map(n):
    return {p: t for t, p in enumerate(pairs(n))}


def swp(a, b, x):
    return b if x == a else (a if x == b else x)


def transpositions(n, kind):
    if kind == "none":
        return []
    if kind == "adj":
        return [(a, a + 1) for a in range(1, n - 1)]
    return [(a, b) for a in range(1, n) for b in range(a + 1, n)]


def cube_positions(n, m, mode="row1"):
    """row1: first m pair indices not in row 0. tail: first m pairs (row-major) among the last t vertices."""
    if mode == "row1":
        return [t for t, (i, j) in enumerate(pairs(n)) if i >= 1][:m]
    if mode == "tail":
        t = 0
        while t * (t - 1) // 2 < m:
            t += 1
        if t > n - 1:
            raise ValueError("m too large for tail cubes")
        return [q for q, (i, j) in enumerate(pairs(n)) if i >= n - t][:m]
    raise ValueError("cubepos")


def er_encode(n, k, enc, delta=None, tkind="none", m=0, cid=None):
    P = pairs(n)
    pm = pid_map(n)
    E = lambda i, j: 1 + pm[(min(i, j), max(i, j))]
    cnf = CNF(len(P))
    tris = list(itertools.combinations(range(n), 3))
    tv = {}
    for (a, b, c) in tris:
        es = (E(a, b), E(a, c), E(b, c))
        v = cnf.new((lambda es: lambda asg: all(asg[x] for x in es))(es))
        tv[(a, b, c)] = v
        for x in es:
            cnf.add([-v, x])
        if enc == "A":
            cnf.add([v] + [-x for x in es])
    # K4-free
    if enc == "A":
        for q in itertools.combinations(range(n), 4):
            cnf.add([-E(x, y) for x, y in itertools.combinations(q, 2)])
    else:
        for (a, b, c) in tris:
            for d in range(c + 1, n):
                cnf.add([-E(a, b), -E(a, c), -E(b, c), -E(a, d), -E(b, d), -E(c, d)])
    # every (k+1)-set spans a triangle
    if k + 1 <= n:
        for S in itertools.combinations(range(n), k + 1):
            cnf.add([tv[t] for t in itertools.combinations(S, 3)])
    units = []
    if delta is not None:
        for v in range(1, n):
            units.append(E(0, v) if v >= n - delta else -E(0, v))
        for v in range(1, n):
            inc = [E(v, u) for u in range(n) if u != v]
            if delta > 0:
                if enc == "A":
                    sinz_atmost(cnf, [-x for x in inc], (n - 1) - delta)
                else:
                    totalizer_atleast(cnf, inc, delta)
        for (a, b) in transpositions(n, tkind):
            X, Y = [], []
            for (i, j) in P:
                i2, j2 = swp(a, b, i), swp(a, b, j)
                if (min(i2, j2), max(i2, j2)) == (i, j):
                    continue
                X.append(E(i, j))
                Y.append(E(i2, j2))
            lex_le(cnf, X, Y, enc)
    if cid is not None:
        pos = cube_positions(n, m)
        for r, t in enumerate(pos):
            bitv = (cid >> (m - 1 - r)) & 1
            units.append((t + 1) if bitv else -(t + 1))
    for u in units:
        cnf.add([u])
    return cnf


def er_code(n, adj):
    c = 0
    for (i, j) in pairs(n):
        c = 2 * c + (1 if adj[i][j] else 0)
    return c


def er_relabel(n, adj, a, b):
    return [[adj[swp(a, b, i)][swp(a, b, j)] for j in range(n)] for i in range(n)]


def er_eval(n, k, adj, delta=None, tkind="none", m=0, cid=None, cmode="row1"):
    """Brute-force semantic check, independent of the CNF."""
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] != adj[j][i]:
                return False
    for q in itertools.combinations(range(n), 4):
        if all(adj[x][y] for x, y in itertools.combinations(q, 2)):
            return False
    if k + 1 <= n:
        for S in itertools.combinations(range(n), k + 1):
            if not any(adj[a][b] and adj[a][c] and adj[b][c] for a, b, c in itertools.combinations(S, 3)):
                return False
    if delta is not None:
        deg = [sum(1 for j in range(n) if adj[v][j]) for v in range(n)]
        if deg[0] != delta or any(deg[v] < delta for v in range(n)):
            return False
        if any(adj[0][v] != (v >= n - delta) for v in range(1, n)):
            return False
        c0 = er_code(n, adj)
        for (a, b) in transpositions(n, tkind):
            if c0 > er_code(n, er_relabel(n, adj, a, b)):
                return False
    if cid is not None:
        P = pairs(n)
        val = 0
        for t in cube_positions(n, m, cmode):
            val = 2 * val + (1 if adj[P[t][0]][P[t][1]] else 0)
        if val != cid:
            return False
    return True


def er_adj_from_bits(n, bits):
    adj = [[False] * n for _ in range(n)]
    for t, (i, j) in enumerate(pairs(n)):
        adj[i][j] = adj[j][i] = bool(bits[t])
    return adj

