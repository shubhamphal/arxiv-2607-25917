# Lifting Completely Independent Spanning Trees from Hypercubes to Dual-Cubes

Lean 4 / Mathlib formalization resolving Conjecture 1 (Section 5) of Mohammed
Lalou, Nader Mbarek, Abdallah Skender, and Olivier Togni, *Constructing two
completely independent spanning trees in dual-cubes*
(<https://arxiv.org/abs/2607.25917>, 2026), together with quantitative diameter
bounds, iterated and recursive lifts, Hamming-syndrome constructions, and
bipartite parity obstructions.

## Main Formalized Results

All public definitions and theorems live in `Arxiv260725917.lean` under
namespace `Arxiv260725917`, with sole Mathlib import
`Mathlib.Combinatorics.SimpleGraph.Acyclic`:

- **Resolution of Conjecture 1 and quantitative XOR-translation lift**
  (`dualCube_cist_of_hypercube_cist`, `dualCube_cist_of_hypercube_cist_all`,
  `dualCube_cist_lift_with_structure`): for every `n >= 1` and `k >= 2` (and
  all `k >= 1`), if `Q_n` admits `k` completely independent spanning trees
  (CISTs), then the `(n + 1)`-dimensional dual-cube `F_{n + 1}` also admits `k`
  CISTs; for `n >= 2`, the lifted family preserves every internal-vertex
  fraction (`|I_i'| = 2^{n + 1} |I_i|`) and satisfies
  `diam(T_i') <= (2n + 2) D + 2n` whenever each `diam(T_i) <= D`.
- **Hasunuma characterization, affine-span dichotomy, and sharp bipartite Cayley
  diameter** (`hasunuma_cist_iff`, `hypercube_core_affine_dichotomy`,
  `hypercube_cist_cores_generate`, `bipCayley_spanning_tree_diameter`,
  `bipCayley_diameter_sharp`): core-and-leaf CIST equivalence, full `F_2^n`
  generation by XOR differences of every spanning-tree internal core in `Q_n`
  (`n >= 2`), and the sharp `2n` spanning-tree diameter theorem for connected
  bipartite Cayley graphs `BipCay(F_2^n, S)`.
- **Abelian Cayley-cluster, iterated dual-cube, and all-`k` recursive lifts**
  (`cayleyClusterDual_cist_lift`, `iteratedDualCube_cist_lift`,
  `dualCube_recursive_four_copy_lift`): lift of `k` CISTs from `Q_n` (`n >= 2`)
  to every `r`-fold iterated dual-cube `F_{n + 1}^{(r)}`, and an alternating
  four-copy recursion from `F_m` to `F_{m + t}` (`m >= 2`, `k >= 2`, `t >= 1`)
  whose diameter increases by `6` per dimension after an initial `+2`.
- **Hamming-syndrome construction and linear growth**
  (`hypercube_cist_monotone`, `hypercube_syndrome_cists`,
  `dualCube_syndrome_cists_and_unbounded`): explicit construction of `2^r`
  CISTs in `Q_n` for `n >= 4 * 2^r - 3` and in `F_m` for `m >= 4 * 2^r - 2`,
  yielding `floor((m + 3) / 8)` CISTs in `F_m` for all `m >= 6`, unbounded CIST
  multiplicity in dual-cubes, and `4` CISTs in `F_14`.
- **Upper bounds, bipartite obstructions, and small dimensions**
  (`hypercube_and_dualCube_degree_bounds`, `bipartite_regular_cist_obstruction`,
  `even_hypercube_and_dualCube_obstructions`,
  `hypercube_ge_four_and_dualCube_ge_five_two_cists`,
  `exact_small_cist_classification`): degree ceilings `floor(n / 2)` and
  `floor(m / 2)`, nonexistence of `r` CISTs in `2r`-regular bipartite graphs
  with part size `M` satisfying `M mod r >= 2` (`r >= 2`), two CISTs in all
  `Q_n` (`n >= 4`) and `F_m` (`m >= 5`), and exact maximum CIST counts for
  `Q_1, ..., Q_6` and `F_1, F_2, F_3, F_5`.

## Repository Layout

- `Arxiv260725917.lean` -- self-contained Lean 4 formalization (`17` public
  definitions and inductive predicates, `19` exported theorems, `0` `sorry`,
  axioms strictly `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution
  harness for independent verification with `comparator`.
- `paper/arxiv_2607_25917.tex`, `paper/arxiv_2607_25917.pdf` -- 19-page AMS
  companion paper.
- `formalization.yaml` -- structured metadata and theorem-alignment manifest.

## Building

With `elan` installed (toolchain `leanprover/lean4:v4.35.0-rc2` from
`lean-toolchain`):

```sh
lake exe cache get
lake build
```

## License

Apache License 2.0 (see `LICENSE`).
