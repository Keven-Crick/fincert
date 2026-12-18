"""`fincert selftest`: negative controls for the verifier. Each tampered bundle must FAIL.

No external tools are needed. The evidence is synthetic but shaped exactly like a real bundle for
the claim N(3,3) = 9: a witness at n = 8, UNSAT at n = 9 under two encodings, plus four cubes.
"""
from __future__ import annotations

import copy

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
    ok = res.pop("positive_control") == "PASS" and all(v == "FAIL" for v in res.values())
    return ok, res
