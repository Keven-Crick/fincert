# Changelog

## 0.2.0 (2026-12-18)

### Added

- **`indep` plug-in:** certified lower bounds for Borsuk partitions of finite point sets.
  - Exact Gram matrix over Q or Q(sqrt m), with an exact LDL^T factorization that certifies the matrix is PSD and has rank d. This proves the set embeds in R^d.
  - Exact diameter graph.
  - alpha(diameter graph) <= k, proved as per-anchor UNSAT in two independent encodings: A (minimum anchor, Sinz sequential counter) and B (maximum anchor, totalizer). Anchors with fewer than k candidates are TRIVIAL and are re-derived.
  - Brute-force witness evaluator, and an independent re-implementation used for verification (`fincert/indep_check.py`).
  - 8 new negative controls in `fincert selftest`, bringing the total to 24: corrupted Gram, negative or zero pivot, missed diameter edge, planted independent set, encoding A/B mismatch, and tampered LRAT. The planted-set and tampered-LRAT controls each run at two levels, engine and checker.
- **Certificate bundles that reproduce the three known finite G2(4)-derived counterexamples to Borsuk's conjecture.** This is reproduction only; no new bound is claimed.
  - d = 65, 416 points: Bondarenko, doi:10.1007/s00454-014-9579-4, arXiv:1305.2584.
  - d = 64, 352 points: Jenrich and Brouwer, doi:10.37236/4069, arXiv:1308.0206.
  - d = 63, 321 points: M. Grinsztajn, github.com/maaxgrin/borsuk-63-counterexample at commit cdcdbeac2e692b8641218c70ce9f414522e125e5 (committed 2026-05-27).
  - Together they hold 2,077 UNSAT proofs, every one re-checked by cake_lpr (aead83bc), plus 101 trivial anchors. Producing them took about 0.125 CPU-h on one core.
- `repro/regen_borsuk.py` and `repro/borsuk_proof_manifest.json` (CNF and LRAT sha256 for every proof).
- Technical-note addendum `latex/addendum_v020.tex`.
- `CHANGELOG.md`.

### Changed

- Technical note, trusted-base section: the anchor theorems for the `AlphaTriLe` threshold mutants and the K3 `k3_fixture` mutants are now described separately.
- Technical note, availability table: it now lists only artifacts that ship with this version. Version 0.1.0 is cited by DOI 10.5281/zenodo.25390355.
- `repro/verify_all.py` also verifies the Borsuk bundles when they have been extracted. It still defaults to L2; pass `--cake-lpr` for L3.
- Docs (PLUGINS, TRUST, NOTES), README, CITATION.cff and Zenodo metadata are updated for 0.2.0.

### Unchanged

- Lean files, the N(6,4) and f_{3,4}(13) bundles, the Lean verification receipt, the licence (Apache-2.0) and the trusted base (cake_lpr plus exact stdlib Python).
