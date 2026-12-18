# Writing a plugin

A plugin family supplies:

- **`encode_A(params)` and `encode_B(params)`:** two independently written CNF generators over the same
  primary variables.
- **`evaluate(params, assignment)`:** a brute-force check of the predicate, used for witnesses and
  cross-checks.
- **The verifier's own evaluator:** written separately in `fincert/verify.py`, so that the verifier does
  not import the plugin.
- **For symmetry breaking:** a Lean theorem showing that the case split loses no solutions (see
  `lean/FincertDescent.lean`, `canonical_form`, which is generic for any property of simple graphs that
  is invariant under relabelling).

The two built-in families, `ap176` and `erdos_rogers`, are in `fincert/plugins.py`.
