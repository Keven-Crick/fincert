# fincert 0.2.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25395376.svg)](https://doi.org/10.5281/zenodo.25395376) · **Zenodo (PDF + archive):** [10.5281/zenodo.25395376](https://zenodo.org/records/25395376) (Concept DOI: [10.5281/zenodo.25390354](https://doi.org/10.5281/zenodo.25390354)) · **Writeup:** [kevencrick.com/p/fincert/](https://kevencrick.com/p/fincert/)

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
| L2 | the case list is exactly the plan derived from `SPEC.json`; cubes cover all assignments; both encodings agree (for `indep`: exact LDLᵀ, diameter graph and re-encoded CNFs) | `fincert verify` |
| L3 | every UNSAT case has an LRAT proof accepted by `cake_lpr`, re-run at verification time | `cake_lpr` (formally verified checker) |
| L4 | the case split (symmetry breaking) is sound | Lean 4.37.0 kernel: `lean/FincertF34.lean`, theorem `f34_bridge` |

The solver is never trusted. The verifier shares no code with the encoders or the runner.
`docs/TRUST.md` lists what remains trusted, namely that the CNF generators encode the stated
predicate, and how that is mitigated.

## Quick start

```sh
python3 -I -B run_fincert.py selftest                     # 24 negative controls, no tools needed
python3 -I -B run_fincert.py verify BUNDLE_DIR --cake-lpr /path/to/cake_lpr --level L3
python3 -I -B run_fincert.py run specs/n6_4.json --out BUNDLE_DIR --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
python3 -I -B run_fincert.py indep-build --case 63 --out BUNDLE_DIR --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

## Included examples (reproductions of released values and one re-certification; no new results are claimed)

- `specs/n6_4.json`: N(6,4) = 42 for Erdős Problem 176. This is a re-certification of the author's own same-day record (doi:10.5281/zenodo.25375106), not an independent reproduction of externally published work.
  Witness at n = 41; UNSAT at n = 42 under two encodings, plus a 16-cube split.
- `specs/f34_13.json`: f₃,₄(13) = 7 for the Erdős–Rogers function (a known value, OEIS A403071).
  Witness at k = 7; UNSAT at k = 6 in every canonical δ-case under two encodings.

## New in 0.2.0: the `indep` plug-in and Borsuk counterexample certificates (reproduction only)

The `indep` plug-in (`fincert/indep.py`, verified by the separate `fincert/indep_check.py`) certifies lower
bounds on Borsuk partition numbers of finite point sets: an exact Gram matrix over Q or Q(√m) with an exact
LDLᵀ factorization (PSD, rank d), the exact diameter graph, and α(diameter graph) ≤ k proved as per-anchor
UNSAT in two encodings (A: Sinz counter, B: totalizer), each proof re-checked by `cake_lpr`.

It reproduces the three known finite counterexamples to Borsuk's conjecture built from the G₂(4) graph.
**No new Borsuk bound is claimed; all credit for the constructions and results belongs to their authors.**

| d | Points | Construction | Certified |
|---|---|---|---|
| 65 | 416 | A. Bondarenko, doi:10.1007/s00454-014-9579-4 (arXiv:1305.2584) | α = 5, b ≥ 84 |
| 64 | 352 | T. Jenrich and A. E. Brouwer, doi:10.37236/4069 (see also the preprint by T. Jenrich alone, arXiv:1308.0206) | α = 5, b ≥ 71 |
| 63 | 321 | M. Grinsztajn, github.com/maaxgrin/borsuk-63-counterexample, commit cdcdbeac2e692b8641218c70ce9f414522e125e5 (committed 2026-05-27) | α = 5, b ≥ 65 |

The three bundles hold 2,077 UNSAT proofs, all verified by `cake_lpr`, and 101 trivial anchors (about
0.125 CPU-hours on one core). They are shipped as separate archives
(`fincert-0.2.0-bundle-borsuk_d63.tar.gz`, `..._d64.tar.gz`, `..._d65.tar.gz`); extract them into
`repro/bundles/` and run `python3 -I -B repro/verify_all.py --cake-lpr /path/to/cake_lpr --require-borsuk`.
`repro/borsuk_proof_manifest.json` lists the sha256 of every CNF and LRAT, and `repro/regen_borsuk.py`
regenerates and re-checks any bundle with a pinned CaDiCaL.

- **Context (compact sets):** the record table teorth/optimizationproblems, problem 28a (commit
  cbeeeacc5cd42ff0add9d3ce9b89ab1fde87fc1e), lists a claimed compact (not finite) counterexample in dimension d = 9 (9*, pending maintainer
  confirmation), so d = 63 is specifically the finite / two-distance record. For the d = 9 entry we did a
  desk review only: source hygiene PASS and the formal statement is faithful; we did not build it and did
  not run Comparator (skipped under a single-core compute cap).
- **Earlier certificate for the d = 63 set:** Konz published an exact-arithmetic certificate over Q and Q(√222) of the same 321-point set, cross-checked against an independent CP-SAT solve (web report nickk124.github.io/borsuk, Internet Archive snapshot, last updated 2026-12-11). The contribution here is the cake_lpr-verified L3 bundle format, not the certificate itself.
- **Pipeline lineage:** certified SAT/Lean pipelines precede this tool: Kirchweger, Manrique and Szeider, SAT modulo symmetries with Lean (doi:10.1007/978-3-032-32589-1_8); Subercaseaux et al., formal verification of the empty hexagon number (ITP 2024, doi:10.4230/LIPIcs.ITP.2024.35); Li, Duggan, Bright and Ganesh, verified Ramsey R(3,8)/R(3,9) certificates (IJCAI 2025, doi:10.24963/ijcai.2025/292); Cruz-Filipe et al., LRAT (CADE 2017, doi:10.1007/978-3-319-63046-5_14).
- **Prior work:** no prior independent cake_lpr-verified L3 certificate bundle for the d = 63 finite set
  was found in dated searches of arXiv, Zenodo, and GitHub (December 18, 2026); absence of a hit does not
  establish global priority.
- The d = 63 construction is cited by its repository commit because it has no DOI or arXiv identifier; a
  related arXiv submission (arXiv:2608.12561v2) was withdrawn on 2026-08-14.

See `docs/NOTES.md` for calibration notes, including a documented feasibility negative for f₃,₄(20).

## Technical Note & Fail-Closed Replay

- **Technical Note:** `latex/main.tex`, `latex/addendum_v020.tex` and `latex/references.bib` (Version `0.2.0`, Apache-2.0; the PDF is distributed with the release archive)
- **Changes:** `CHANGELOG.md`. Version 0.1.0: doi:10.5281/zenodo.25390355.
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--cake-lpr /path/to/cake_lpr` for L3 LRAT replay)
