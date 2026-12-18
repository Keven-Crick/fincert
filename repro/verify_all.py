#!/usr/bin/env python3
"""Zero-argument reproduction check for the fincert 0.2.0 release (Python 3.11+, stdlib only).

Default (no tools needed, a few seconds):
  1. `fincert selftest`: 16 negative controls must FAIL and the positive control must PASS.
  2. `fincert verify --level L2` on both included bundles: integrity (SHA256SUMS), witnesses
     (independent evaluators), exact case coverage, cube units and dual-encoding agreement; and on
     every Borsuk bundle (bundle-borsuk_d63/64/65, shipped as separate archives) that has been
     extracted into repro/bundles/: exact LDL^T, diameter graph, re-encoded CNFs, both encodings.
     `--require-borsuk` makes a missing Borsuk bundle a failure.
  3. Static scan of lean/*.lean (no sorry/admit/axiom/native_decide/...) and the archived Lean
     receipt in repro/ (verdict PASS, standard axioms only).
Full replay (L3): `python3 -I -B repro/verify_all.py --cake-lpr /path/to/cake_lpr` re-runs the
verified checker cake_lpr on every UNSAT proof.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

from fincert.selftest import controls  # noqa: E402
from fincert.verify import scan_lean, verify  # noqa: E402

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BORSUK = ("bundle-borsuk_d63", "bundle-borsuk_d64", "bundle-borsuk_d65")


def main(argv):
    cake = argv[argv.index("--cake-lpr") + 1] if "--cake-lpr" in argv else None
    bdir = os.path.join(HERE, "bundles")
    level = "L3" if cake else "L2"
    out = {"level": level, "failures": []}
    ok, res = controls()
    out["selftest"] = "PASS" if ok else "FAIL"
    if not ok:
        out["failures"].append("selftest")
    out["bundles"] = {}
    names = ["bundle-n6_4", "bundle-f34_13"]
    for b in BORSUK:
        if os.path.isdir(os.path.join(bdir, b)):
            names.append(b)
        elif "--require-borsuk" in argv:
            out["failures"].append(b + ": not extracted")
    for b in names:
        rep = verify(os.path.join(bdir, b), cake, level=level)
        out["bundles"][b] = {"verdict": rep["verdict"], "conclusions": rep.get("conclusions"),
                             "n_failures": rep.get("n_failures")}
        if rep["verdict"] != "PASS@" + level:
            out["failures"].append(b + ": " + "; ".join(rep.get("failures", [])[:5]))
    lean_dir = os.path.join(ROOT, "lean")
    for fn in sorted(os.listdir(lean_dir)):
        if fn.endswith(".lean"):
            bad = scan_lean(open(os.path.join(lean_dir, fn), encoding="utf-8").read())
            if bad:
                out["failures"].append("lean forbidden tokens in %s: %s" % (fn, bad))
    rec = json.load(open(os.path.join(HERE, "lean_verification_receipt.json")))
    if rec.get("verdict") != "PASS" or rec.get("exit_code") != 0 or rec.get("nonstandard_axioms") \
            or rec.get("forbidden_tokens_in_code"):
        out["failures"].append("lean receipt not clean")
    for run in rec.get("runs", []):
        for mod in run.get("modules", []):
            for ax in mod.get("axioms", {}).values():
                if not set(a.strip() for a in ax.split(",") if a.strip()) <= STANDARD:
                    out["failures"].append("nonstandard axiom in receipt: " + mod.get("file", "?"))
    out["verdict"] = ("PASS@" + level) if not out["failures"] else "FAIL"
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not out["failures"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
