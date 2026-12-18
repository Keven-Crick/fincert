#!/usr/bin/env python3
"""Regenerate a Borsuk bundle and compare it with the shipped proof manifest (Python 3.11+, stdlib only).

Usage: python3 -I -B repro/regen_borsuk.py --case 63 --out DIR --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr

Builds bundle-borsuk_d<case> with `fincert indep-build`, then compares every anchor's status, CNF sha256 and
LRAT sha256 with repro/borsuk_proof_manifest.json. CNF hashes must match exactly (they depend only on fincert).
LRAT hashes match only with the same CaDiCaL build; a different build gives different but still checkable
proofs, so the script then reports the bundle's own `fincert verify --level L3` verdict as well.
"""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--case", type=int, required=True, choices=[65, 64, 63])
    ap.add_argument("--out", required=True)
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--cake-lpr", required=True)
    a = ap.parse_args(argv)
    run = [sys.executable, "-I", "-B", os.path.join(ROOT, "run_fincert.py")]
    bdir = os.path.join(a.out, "bundle-borsuk_d%d" % a.case)
    if subprocess.run(run + ["indep-build", "--case", str(a.case), "--out", bdir, "--cadical", a.cadical,
                             "--cake-lpr", a.cake_lpr], stdout=subprocess.DEVNULL).returncode != 0:
        print(json.dumps({"verdict": "FAIL", "why": "build"}))
        return 2
    man = json.load(open(os.path.join(HERE, "borsuk_proof_manifest.json")))
    want = {p["id"]: p for p in man["bundles"]["bundle-borsuk_d%d" % a.case]["proofs"]}
    got = {r["id"]: r for r in json.load(open(os.path.join(bdir, "cases.json")))["cases"]}
    res = {"anchors": len(want), "missing_or_extra": sorted(set(want) ^ set(got))[:20], "status_diff": 0,
           "cnf_diff": 0, "lrat_diff": 0}
    for k in set(want) & set(got):
        w, g = want[k], got[k]
        res["status_diff"] += w["status"] != g["status"]
        res["cnf_diff"] += w.get("cnf_sha256") != g.get("cnf_sha256")
        res["lrat_diff"] += w.get("lrat_sha256") != g.get("lrat_sha256")
    p = subprocess.run(run + ["verify", bdir, "--cake-lpr", a.cake_lpr, "--level", "L3"], capture_output=True, text=True)
    res["verify"] = json.loads(p.stdout).get("verdict") if p.stdout else None
    res["byte_identical"] = not (res["missing_or_extra"] or res["status_diff"] or res["cnf_diff"] or res["lrat_diff"])
    ok = not (res["missing_or_extra"] or res["status_diff"] or res["cnf_diff"]) and res["verify"] == "PASS@L3"
    res["verdict"] = "PASS" if ok else "FAIL"
    print(json.dumps(res, indent=1, sort_keys=True))
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
