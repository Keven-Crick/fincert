"""`fincert selftest`: negative controls for the verifiers. Each tampered bundle must FAIL.

No external tools are needed. The evidence is synthetic but shaped exactly like a real bundle:
G01-G16 use the claim N(3,3) = 9 (a witness at n = 8, UNSAT at n = 9 under two encodings, plus four
cubes); I01-I08 use an `indep` bundle for the vertices of the unit cube in R^3 (diameter graph = the
four long diagonals, alpha = 4), checked by fincert/indep_check.py.
"""
from __future__ import annotations

import copy

from . import indep_check as ic
from .verify import judge, scan_lean


def _base():
    spec = {"plugin": "ap176", "params": {"k": 3, "l": 3}, "encodings": ["A", "B"],
            "claims": [{"id": "lower", "kind": "SAT", "n": 8},
                       {"id": "upper", "kind": "UNSAT", "n": 9, "cubes": {"m": 2, "encodings": ["A"]}}]}
    rows, sums, files, tx = [], {}, {}, {}

    def add(row, lrat=False):
        i = "c%04d" % len(rows)
        row["id"] = i
        row["cnf"] = "cnf/%s.cnf" % i
        row["cnf_sha256"] = "%064x" % (len(rows) + 1)
        sums[row["cnf"]] = row["cnf_sha256"]
        if lrat:
            row["lrat"] = "lrat/%s.lrat" % i
            row["lrat_sha256"] = "%064x" % (1000 + len(rows))
            sums[row["lrat"]] = row["lrat_sha256"]
            tx[i] = {"rc": 0, "verdict": "s VERIFIED UNSAT"}
        rows.append(row)
        return i

    for enc in ("A", "B"):
        add({"claim": "lower", "enc": enc, "n": 8, "k": 3, "l": 3, "kind": "mono", "status": "SAT", "witness": "++--++--"})
    for enc in ("A", "B"):
        i = add({"claim": "upper", "enc": enc, "n": 9, "k": 3, "l": 3, "kind": "mono", "status": "UNSAT"}, lrat=True)
        files[i] = {"tail_units": [], "body_sha256": "body-" + enc}
    for cid in range(4):
        i = add({"claim": "upper", "enc": "A", "n": 9, "k": 3, "l": 3, "kind": "cube", "m": 2, "cid": cid,
                 "status": "UNSAT"}, lrat=True)
        files[i] = {"tail_units": [[1 if cid & 2 else -1], [2 if cid & 1 else -2]], "body_sha256": "body-A"}
    for rel in ("SPEC.json", "cases.json", "MANIFEST.json"):
        sums[rel] = "f" * 64
    ev = {"spec": spec, "rows": rows, "sums": sums, "actual": dict(sums), "files": files, "errors": []}
    return ev, tx


def controls():
    res = {}
    ev, tx = _base()
    F, concl = judge(ev, tx)
    res["positive_control"] = "PASS" if (not F and concl == ["N(3,3) >= 9", "N(3,3) <= 9"]) else "FAIL"

    def neg(name, mut):
        e, t = _base()
        mut(e, t)
        res[name] = "FAIL" if judge(e, t)[0] else "PASS"

    def row(e, cid):
        return e["rows"][cid]

    neg("G01_sat_row_empty_witness", lambda e, t: row(e, 0).update(witness=""))
    neg("G02_unsat_row_flipped_sat_empty", lambda e, t: row(e, 2).update(status="SAT", witness=""))
    neg("G03_missing_case", lambda e, t: e["rows"].pop(3))
    neg("G04_duplicate_case_id", lambda e, t: e["rows"].append(copy.deepcopy(row(e, 4))))
    neg("G05_hole_hidden_by_duplicate", lambda e, t: e["rows"].__setitem__(6, dict(copy.deepcopy(row(e, 5)), id="c0099")))
    neg("G06_checker_rc_nonzero", lambda e, t: t.__setitem__("c0002", {"rc": 1, "verdict": "s VERIFIED UNSAT"}))
    neg("G07_checker_verdict_missing", lambda e, t: t.__setitem__("c0003", {"rc": 0, "verdict": None}))
    neg("G08_cnf_sha_mismatch", lambda e, t: row(e, 2).update(cnf_sha256="0" * 64))
    neg("G09_witness_violates_spec", lambda e, t: row(e, 0).update(witness="++++++++"))
    neg("G10_dual_disagreement", lambda e, t: row(e, 1).update(status="TIMEOUT"))
    neg("G11_cube_units_wrong", lambda e, t: e["files"]["c0005"].update(tail_units=[[-1], [-2]]))
    neg("G12_unlisted_file", lambda e, t: e["actual"].__setitem__("extra.txt", "a" * 64))
    neg("G13_listed_file_changed", lambda e, t: e["actual"].__setitem__("cases.json", "b" * 64))
    neg("G14_cube_body_differs", lambda e, t: e["files"]["c0006"].update(body_sha256="other"))
    neg("G15_case_params_differ", lambda e, t: row(e, 2).update(n=10))
    bad = ["theorem t : False := by sorry", "theorem t : 1 = 1 := by native_decide", "axiom bad : False",
           "@[implemented_by foo] def g := 1"]
    good = "/- sorry in a comment -/\ntheorem t : 1 + 1 = 2 := by decide -- native_decide in a comment\n"
    res["G16_lean_scanner"] = "FAIL" if all(scan_lean(x) for x in bad) and not scan_lean(good) else "PASS"
    ok_i = _indep_controls(res)
    ok = res.pop("positive_control") == "PASS" and ok_i and all(v == "FAIL" for v in res.values())
    return ok, res


def _ldl_q(G):
    """Fixture-only exact LDL^T over Q (diagonal pivoting); the verifier never uses it."""
    from fractions import Fraction
    n = len(G)
    S = [[Fraction(x) for x in r] for r in G]
    act, piv, D, cols = list(range(n)), [], [], []
    while True:
        p = next((i for i in act if S[i][i] != 0), None)
        if p is None:
            break
        d = S[p][p]
        act.remove(p)
        col = [Fraction(0)] * n
        col[p] = Fraction(1)
        for i in act:
            col[i] = S[p][i] / d
        for i in act:
            for j in act:
                S[i][j] -= col[i] * S[p][j]
        piv.append(p)
        D.append(d)
        cols.append(col)
    return piv, D, [[cols[k][i] for k in range(len(piv))] for i in range(n)]


def _indep_base():
    from fractions import Fraction
    pts = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    G = [[Fraction(sum(a * b for a, b in zip(p, q))) for q in pts] for p in pts]
    piv, D, L = _ldl_q(G)
    q = lambda x: ic.dec([str(Fraction(x).numerator), str(Fraction(x).denominator), "0", "1", 0])
    n, kmax = 8, 4
    edges = sorted((i, j) for i in range(n) for j in range(i + 1, n) if all(a != b for a, b in zip(pts[i], pts[j])))
    nbr = [set() for _ in range(n)]
    for i, j in edges:
        nbr[i].add(j)
        nbr[j].add(i)
    spec = {"plugin": "indep", "params": {"construction": "explicit", "dim": 3, "kmax": kmax}, "encodings": ["A", "B"]}
    rows, sums, tx = [], {}, {}
    for v in range(n):
        for enc in ("A", "B"):
            body, cand = ic.encode(n, nbr, v, kmax, enc)
            tag = "v%03d_%s" % (v, enc)
            if body is None:
                rows.append({"id": tag, "v": v, "enc": enc, "status": "TRIVIAL", "m": len(cand)})
                continue
            r = {"id": tag, "v": v, "enc": enc, "status": "UNSAT", "m": len(cand), "cnf": "cnf/%s.cnf" % tag,
                 "cnf_sha256": ic.h_bytes(body), "lrat": "lrat/%s.lrat" % tag, "lrat_sha256": "%064x" % (v * 2 + 7)}
            sums[r["cnf"]], sums[r["lrat"]] = r["cnf_sha256"], r["lrat_sha256"]
            tx[tag] = {"rc": 0, "verdict": "s VERIFIED UNSAT"}
            rows.append(r)
    for rel in ("SPEC.json", "cases.json", "MANIFEST.json", "gram.json", "ldl.json", "diameter.json"):
        sums[rel] = "e" * 64
    ev = {"spec": spec, "rows": rows, "sums": sums, "actual": dict(sums), "errors": [], "labels": list(range(n)),
          "G": [[q(x) for x in r] for r in G], "L": [[q(x) for x in r] for r in L], "D": [q(x) for x in D],
          "piv": piv, "diam2": q(3), "edges": edges, "g24": None}
    return ev, tx


def _indep_controls(res):
    ev, tx = _indep_base()
    F, concl, det = ic.judge(ev, tx)
    pos = (not F and det.get("rank") == 3 and det.get("full_coverage") and det.get("unsat_certified", 0) > 0
           and "alpha(diameter graph) = 4 (witness)" in concl)

    def neg(name, mut):
        e, t = _indep_base()
        mut(e, t)
        res[name] = "FAIL" if ic.judge(e, t)[0] else "PASS"

    def corrupt(e, t):
        x = e["G"][0][7]
        e["G"][0][7] = e["G"][7][0] = (x[0] + 1, x[1], x[2])

    def first_unsat(e, enc=None):
        return next(r for r in e["rows"] if r["status"] == "UNSAT" and (enc is None or r["enc"] == enc))

    neg("I01_corrupt_gram_entry", corrupt)
    neg("I02_negative_pivot", lambda e, t: e["D"].__setitem__(0, (-e["D"][0][0], e["D"][0][1], e["D"][0][2])))
    neg("I03_zero_pivot", lambda e, t: e["D"].__setitem__(-1, ic.ZERO))
    neg("I04_missed_diameter_edge", lambda e, t: e["edges"].pop())
    neg("I05_independent_set_above_kmax", lambda e, t: e["spec"]["params"].update(kmax=3))
    neg("I06_encoding_ab_mismatch", lambda e, t: first_unsat(e, "B").update(status="SAT"))
    neg("I07_tampered_lrat", lambda e, t: e["actual"].__setitem__(first_unsat(e)["lrat"], "d" * 64))
    neg("I08_checker_rejects_proof", lambda e, t: t.__setitem__(first_unsat(e)["id"], {"rc": 1, "verdict": None}))
    return pos
