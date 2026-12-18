"""Command line: selftest | run | verify | indep-build."""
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
    b = sub.add_parser("indep-build", help="produce a Borsuk certificate bundle (indep plug-in) for d = 65, 64 or 63")
    b.add_argument("--case", type=int, required=True, choices=[65, 64, 63])
    b.add_argument("--out", required=True)
    b.add_argument("--cadical", required=True)
    b.add_argument("--cake-lpr", required=True)
    b.add_argument("--kmax", type=int, default=5)
    b.add_argument("--stride", type=int, default=1)
    b.add_argument("--offset", type=int, default=0)
    b.add_argument("--per-case-s", type=float, default=60.0)
    b.add_argument("--heap-mb", type=int, default=1536)
    b.add_argument("--stack-mb", type=int, default=512)
    b.add_argument("--as-mb", type=int, default=8192)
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
    if a.cmd == "indep-build":
        from .indep import Tools, build_bundle
        t = Tools(a.cadical, a.cake_lpr, a.per_case_s, 3 * a.per_case_s, a.heap_mb, a.stack_mb, a.as_mb)
        s = build_bundle(a.case, a.out, t, a.kmax, a.stride, a.offset)
        s.pop("rows")
        print(json.dumps(s, indent=1, sort_keys=True))
        return 0 if s["bound_ok"] and not s["producer_check_fail"] else 2
    from .verify import verify
    rep = verify(a.bundle, a.cake_lpr, a.heap_mb, a.stack_mb, a.as_mb, a.level)
    txt = json.dumps(rep, indent=1, sort_keys=True)
    if a.json:
        open(a.json, "w").write(txt + "\n")
    print(txt)
    return 0 if rep["verdict"].startswith("PASS") else 2


if __name__ == "__main__":
    sys.exit(main())
