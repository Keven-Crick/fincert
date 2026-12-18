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

## The `indep` family (0.2.0)

`fincert/indep.py` certifies lower bounds on Borsuk partition numbers of finite point sets. Its pieces map
onto the plugin contract as follows:

- **Encodings A and B:** for every anchor vertex v of the diameter graph, A asks for an independent
  (k+1)-set whose minimum is v (Sinz sequential counter) and B for one whose maximum is v (totalizer).
  All-UNSAT in either encoding proves α ≤ k; both are shipped and checked.
- **Evaluator:** a bitset branch-and-bound search for independent sets (`max_indep_bruteforce`), used for
  the α ≥ k witness and for decoding any SAT model.
- **Verifier:** `fincert/indep_check.py`, written separately with its own number type for Q(√m), its own
  LDLᵀ product check, diameter-graph recomputation, CNF encoder (byte-identical output required) and
  independent-set search. It imports nothing from `fincert/indep.py`.
- **Exact algebra:** the Gram matrix is over Q, or over Q(√m) for one irrational point (d = 63, m = 222);
  signs in Q(√m) are decided exactly, so no floating point is involved anywhere.

`fincert indep-build --case {65,64,63}` builds the bundles shipped with 0.2.0.
