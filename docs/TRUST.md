# Trusted base and how it is mitigated

1. **`cake_lpr`.** It is formally verified in HOL4/CakeML. We trust its proof, the HOL4 kernel, the
   CakeML compiler correctness theorem, and the operating system.
2. **The Lean 4.37.0 kernel.** It checks `lean/FincertDescent.lean` and `lean/FincertF34.lean`. Both use pure
   core with no imports, no `sorry`, no `native_decide`, and standard axioms only (`propext`,
   `Classical.choice`, `Quot.sound`).
3. **Encoding fidelity (not formally verified).** This is the claim that the DIMACS file for a case
   encodes exactly the stated predicate. Three mitigations:
   - every plugin has two independently written encoders (A, B), and a claim is certified only if both
     agree;
   - both encoders are cross-checked against a brute-force evaluator, on every graph or colouring for
     small sizes and with all primary variables fixed;
   - boundary controls: a SAT witness one size below each UNSAT claim, and reproduction of
     independently published values.
4. **The verifier.** It is about 400 lines of Python, shares no code with the encoders, and
   `fincert selftest` exercises its negative controls.

## The Lean bridge

`f34_bridge` (in `lean/FincertF34.lean`) proves the following. Suppose that, for every δ < n and every
cube value c, there is no graph that satisfies `Spec n k`, has minimum degree δ at vertex 0, has the
neighbours of 0 exactly equal to `[n-δ, n)`, and is lexicographically minimal under every
transposition of `[1, n)`. Then no graph on n vertices satisfies `Spec n k`.

The proof is a descent on a natural number. It does not enumerate isomorphism classes.

Anchor theorems pin the numeric constants of the specification, and specification-mutation testing
checks that the statements are not vacuous.
