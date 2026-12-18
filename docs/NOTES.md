# Calibration notes

## Cube splitting under lex-leader symmetry breaking

The canonical form requires code(G) ≤ code(G ∘ (a b)) for transpositions of [1, n), with the adjacency
bits read in row-major order, most significant bit first. This forces the early row-1 bits towards 0.

Cubing on the first row-1 edge bits is therefore degenerate. One cube (all zeros) carries almost all
of the search, and every other cube is refuted at once.

Cubing on pairs among the last vertices, which lie inside the neighbourhood of vertex 0, spreads the
work. For example, at n = 19, k = 8, δ = 5, most sampled cubes took 55–116 s each.

## Feasibility negative: f₃,₄(20)

The value f₃,₄(20) ∈ {9, 10} (OEIS A403071) was open when this was written. We estimated what it would
cost to certify the NO direction (no K4-free graph on 20 vertices with every 10-set spanning a
triangle) with this pipeline.

All measurements below are lower bounds, with timeouts counted at their caps:

| n, k | Measurement |
|---|---|
| (13, 6) | 0.7 s in total |
| (15, 7) | 57 s in total |
| (19, 8), δ = 5 | more than 900 s as a single case; split into cubes, at least 76 s per cube on average and about 280 MB of LRAT per cube |
| (19, 8), δ = 7 | 8 of 10 sampled cubes took more than 120 s |

- **Growth:** at least ×3.7 per added vertex.
- **Projected cost for f₃,₄(20), dual encoding plus checking:** at least 46 CPU-hours and at least
  260 GB of LRAT per encoding. That exceeded our budget, so we did not attempt the run.
- **We make no claim about the value of f₃,₄(20).**

## Borsuk bundles (0.2.0): sizes and cost

Per-anchor cost on one core (CaDiCaL plus one `cake_lpr` check at build time, and one more at verification):

| d | UNSAT proofs | CNF total | LRAT total | Solver | Checker |
|---|---|---|---|---|---|
| 65 | 795 | 55.1 MB | 735.0 MB | 68 s | 44 s |
| 64 | 672 | 33.2 MB | 336.6 MB | 35 s | 24 s |
| 63 | 610 | 23.6 MB | 161.2 MB | 21 s | 16 s |

LRAT proofs are ASCII and compress about 3.8× with gzip, so the bundles are shipped as separate `.tar.gz`
archives rather than inside the source tree.
