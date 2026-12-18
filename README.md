# fincert 0.1.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25390355.svg)](https://doi.org/10.5281/zenodo.25390355) · **Zenodo (PDF + archive):** [10.5281/zenodo.25390355](https://zenodo.org/records/25390355) (Concept DOI: [10.5281/zenodo.25390354](https://doi.org/10.5281/zenodo.25390354)) · **Writeup:** [kevencrick.com/p/fincert/](https://kevencrick.com/p/fincert/)

**fincert** turns a finite claim ("there is no object of size n with property P") into a
certificate bundle that anyone can re-check without trusting the solver that produced it.

- **Author:** Keven Crick (ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **License:** Apache-2.0
- **Requires:** Python ≥ 3.11 (standard library only). To produce or fully re-check bundles you
  also need CaDiCaL (MIT) and `cake_lpr` (BSD-3-Clause; part of CakeML). To re-check the Lean
  files you need Lean 4.37.0 (Apache-2.0). None of these tools is bundled.

## What is checked, and by whom

| Level | Meaning | Checked by |
|---|---|---|
| L0 | every file matches `SHA256SUMS`; no file is missing or unlisted | `fincert verify` |
| L1 | every SAT case carries a witness that an independent evaluator accepts | `fincert verify` |
| L2 | the case list is exactly the plan derived from `SPEC.json`; cubes cover all assignments; both encodings agree | `fincert verify` |
| L3 | every UNSAT case has an LRAT proof accepted by `cake_lpr`, re-run at verification time | `cake_lpr` (formally verified checker) |
| L4 | the case split (symmetry breaking) is sound | Lean 4.37.0 kernel: `lean/FincertF34.lean`, theorem `f34_bridge` |

The solver is never trusted. The verifier shares no code with the encoders or the runner.
`docs/TRUST.md` lists what remains trusted, namely that the CNF generators encode the stated
predicate, and how that is mitigated.

## Quick start

```sh
python3 -I -B run_fincert.py selftest                     # 16 negative controls, no tools needed
python3 -I -B run_fincert.py verify BUNDLE_DIR --cake-lpr /path/to/cake_lpr --level L3
python3 -I -B run_fincert.py run specs/n6_4.json --out BUNDLE_DIR --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

## Included examples (independent reproductions of known values; no new results are claimed)

- `specs/n6_4.json`: N(6,4) = 42 for Erdős Problem 176 (published value: doi:10.5281/zenodo.25375106).
  Witness at n = 41; UNSAT at n = 42 under two encodings, plus a 16-cube split.
- `specs/f34_13.json`: f₃,₄(13) = 7 for the Erdős–Rogers function (a known value, OEIS A403071).
  Witness at k = 7; UNSAT at k = 6 in every canonical δ-case under two encodings.

See `docs/NOTES.md` for calibration notes, including a documented feasibility negative for f₃,₄(20).

## Technical Note & Fail-Closed Replay

- **Technical Note:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `0.1.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--cake-lpr /path/to/cake_lpr` for L3 LRAT replay)
