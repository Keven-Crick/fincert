"""Command line: selftest | run | verify."""
from __future__ import annotations

import argparse
import json
import sys


def main(argv=None):
    ap = argparse.ArgumentParser(prog="fincert", description="Certify finite claims; verify certificate bundles.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest", help="run the verifier's negative controls (no external tools)")
    r = sub.add_parser("run", help="produce a certificate bundle for a SPEC.json")
    r.add_argument("spec")
    r.add_argument("--out", required=True)
    r.add_argument("--cadical", required=True)
    r.add_argument("--cake-lpr", required=True)
    r.add_argument("--per-case-s", type=float, default=300.0)
    r.add_argument("--heap-mb", type=int, default=4096)
    r.add_argument("--stack-mb", type=int, default=1024)
    r.add_argument("--as-mb", type=int, default=12288)
    v = sub.add_parser("verify", help="independently verify a bundle directory")
    v.add_argument("bundle")
    v.add_argument("--cake-lpr")
    v.add_argument("--level", default="L3", choices=["L0", "L1", "L2", "L3"])
    v.add_argument("--heap-mb", type=int, default=4096)
    v.add_argument("--stack-mb", type=int, default=1024)
    v.add_argument("--as-mb", type=int, default=12288)
    v.add_argument("--json")
    a = ap.parse_args(argv)
    if a.cmd == "selftest":
        from .selftest import controls
        ok, res = controls()
        print(json.dumps({"selftest": "PASS" if ok else "FAIL", "controls": res}, indent=1, sort_keys=True))
        return 0 if ok else 2
    if a.cmd == "run":
        from .run import run
        print(json.dumps(run(a.spec, a.out, a.cadical, a.cake_lpr, a.heap_mb, a.stack_mb, a.per_case_s, a.as_mb)))
        return 0
    from .verify import verify
    rep = verify(a.bundle, a.cake_lpr, a.heap_mb, a.stack_mb, a.as_mb, a.level)
    txt = json.dumps(rep, indent=1, sort_keys=True)
    if a.json:
        open(a.json, "w").write(txt + "\n")
    print(txt)
    return 0 if rep["verdict"].startswith("PASS") else 2


if __name__ == "__main__":
    sys.exit(main())
