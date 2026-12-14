# APPLES: distance-based phylogenetic placement, in Lean

[![CI](https://github.com/formal-phylogenetics/lean4-apples/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-apples/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Metin Balaban, Shahab Sarmashghi and Siavash Mirarab (2020), "APPLES:
Scalable Distance-Based Phylogenetic Placement with or without Alignments",
[Systematic Biology 69(3):566–578](https://doi.org/10.1093/sysbio/syz063), with its online
appendix. APPLES places a query sequence on a backbone tree with branch lengths, given the
query's distances to the leaves: it chooses the edge, the pendant length and the attachment point
that minimize a weighted least-squares error. Theorem 1 says that this problem is solved in time and
memory linear in the number `n` of leaves.

Every claim that the paper makes is stated, and proved or refuted, with no `sorry` and no assumed
result: Theorem 1, for the algorithm of its proof written as a program in a unit-cost semantics
with time and memory; Lemmas 2 to 5; the imposition of the constraints on the branch lengths; and
the claims of the running text and of the appendix's proofs. The claims that the paper takes from
other works are not formalized. The statements that are false as printed are proved in corrected
form: Eq. (3) of Lemma 2 at the root, Eq. (S2) of Lemma 3 (a misprint), the eigenvalues of the
Hessian in the proof of Lemma 5 and the Jukes–Cantor correction. Every proof follows the paper's,
except a step of Theorem 1's proof, where the paper's step is not linear on trees of unbounded
degree.

This paper belongs to the hub
[lean4-phylo-placement](https://github.com/formal-phylogenetics/lean4-phylo-placement), on
phylogenetic placement, in the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Background and Notations: trees, distances, Eq. (1), `S'(0, u) = \|g(u)\|` | proved |
| Problem Statement: the placement tree `P(u, x₁, x₂)`, LSPP, "`P` induces `T`" | proved |
| The number of placements, `2n − 3` | proved for binary trees; at most `2n − 3` on phylogenetic trees (E3) |
| The naive `Θ(n²)` algorithm | proved, for a program that optimizes each edge from scratch |
| Theorem 1: LSPP in `Θ(n)` time and memory | proved, for the program [`apples`](palomar/Apples/Challenge.lean#L302), on phylogenetic trees, with the sum over the siblings in Eq. (4) taken from the parent's row (E6) |
| Lemma 2: Eqs. (3) and (4), two traversals in `Θ(n)` | proved; Eq. (3) corrected at the root (E4) |
| Lemma 3: Eqs. (S1) and (S2), constant time | proved; Eq. (S2) corrected (E8) |
| Lemma 4: Eq. (5), `det H = 4R'S'` | proved |
| Lemma 5: convexity, and the optimal boundary points | proved; the eigenvalues in its proof corrected (E12) |
| Minimum evolution, hybrid | proved: ME is the least pendant length; the hybrid selection in `O(n log log n)` comparisons |
| Evaluation: the delta error, Eq. (6), `Δe ≥ 0` | proved, with a de novo placement of positive delta error |
| The Jukes–Cantor correction, the fits of Figs. 3 and 4 | proved; the printed correction lacks its sign (E2) |
| The experiments | not formalized |

## Main results

The statements of record are the theorems of the Challenge,
[`palomar/Apples/Challenge.lean`](palomar/Apples/Challenge.lean), in the namespace `ApplesChallenge`. The Challenge imports only
Mathlib, and its definitions are those of [`Apples/Defs.lean`](Apples/Defs.lean), copied by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py) (its module docstring explains each one).
[`palomar/Apples/Solution.lean`](palomar/Apples/Solution.lean) proves each of them, under the same name, from the library.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`ApplesChallenge.theorem1`](palomar/Apples/Challenge.lean#L428) | on a phylogenetic tree with `n` leaves, given in post-order, with `k = 0` or all distances positive, the program [`apples`](palomar/Apples/Challenge.lean#L302) returns a placement of least error, with between `n` and `(900 + 6k) n` operations and between `n` and `36 n` memory cells |
| Lemma 2 | [`ApplesChallenge.lemma2_eq3`](palomar/Apples/Challenge.lean#L359), [`ApplesChallenge.lemma2_eq3_leaf`](palomar/Apples/Challenge.lean#L367), [`ApplesChallenge.lemma2_eq4`](palomar/Apples/Challenge.lean#L376), [`ApplesChallenge.lemma2_eq4_base`](palomar/Apples/Challenge.lean#L386) | the recursions of Eqs. (3) and (4) and their boundary conditions; Eq. (3) at every node that is not a leaf and at the root for `b ≥ 1` |
| Lemma 3 | [`ApplesChallenge.lemma3`](palomar/Apples/Challenge.lean#L393) | Eq. (S2), the error of a placement from `S(·, ·, u)`, `R(·, ·, u)` and `l(u)`, with the coefficients `R'`, `S'` of the squares |
| Lemma 4 | [`ApplesChallenge.lemma4`](palomar/Apples/Challenge.lean#L406) | a minimizer satisfies Eq. (5) |
| Lemma 5 | [`ApplesChallenge.lemma5`](palomar/Apples/Challenge.lean#L418) | `Q(P(u, x₁, x₂))` is convex in `(x₁, x₂)` |
| Fig. 1, Eq. (S1) | [`ApplesChallenge.place_isRootedAtLeaf`](palomar/Apples/Challenge.lean#L344), [`ApplesChallenge.place_dist`](palomar/Apples/Challenge.lean#L350) | `P(u, x₁, x₂)` is a tree rooted at the leaf `1`, with the distances from `q` that Fig. 1 shows |
| Notation | [`ApplesChallenge.dist_parent`](palomar/Apples/Challenge.lean#L332), [`ApplesChallenge.dist_add_of_isAncestor`](palomar/Apples/Challenge.lean#L338) | the distance of the definitions is the length of the path |

### Also proved in the library

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 2 | [`lemma2_time`](Apples/Algorithm/Cost.lean#L166), [`sum_card_siblings_star`](Apples/Algorithm/Lemma2.lean#L324), [`sPass_time`](Apples/Algorithm/Cost.lean#L96), [`le_sPass_time`](Apples/Algorithm/Cost.lean#L125) | the two traversals in `Θ(n)`; Eq. (4)'s sibling sums on a star; the time `Θ(b²n)` in `b` |
| Lemma 3 | [`evalQ_spec`](Apples/Algorithm/Lemma3.lean#L141) | the error of a placement in constant time |
| Lemma 4 | [`det_pos`](Apples/Algorithm/Lemma4.lean#L254), [`existsUnique_iff_det_ne_zero`](Apples/Algorithm/Lemma4.lean#L378), [`hasDerivAt_Q_line_of_normal`](Apples/Algorithm/Lemma4.lean#L221) | one solution exactly when `H` has full rank; the solution is a stationary point |
| Lemma 5 | [`isMinOn_solveEdge`](Apples/Algorithm/Lemma5.lean#L276), [`det_hessian_sub`](Apples/Algorithm/Lemma5.lean#L150), [`mem_boundary_of_isMinOn_box`](Apples/Algorithm/Lemma5.lean#L369), [`isMinOn_solveEdgeBox`](Apples/Algorithm/Lemma5.lean#L491) | the solution of Eq. (5) is the minimizer; the Hessian's eigenvalues; the optimal boundary points |
| pp. 568–569 | [`RootedTree.card_edges_of_binary`](Apples/Description/Counts.lean#L121), [`naive_time`](Apples/Algorithm/Naive.lean#L414), [`isMinOn_length_iff`](Apples/Algorithm/MinimumEvolution.lean#L27), [`hybrid_selection_time`](Apples/Algorithm/Hybrid.lean#L197) | `2n − 3` placements; the naive algorithm; minimum evolution; the hybrid selection |
| p. 571 | [`deltaError_nonneg`](Apples/Benchmark/DeltaError.lean#L43), [`deltaError_denovo_pos`](Apples/Benchmark/DeltaError.lean#L110) | `Δe ≥ 0`, and a de novo placement with `Δe > 0` |
| Refutations | [`lemma2_eq3_root_counterexample`](Apples/Algorithm/Lemma2.lean#L125), [`lemma3_printed_counterexample`](Apples/Algorithm/Lemma3.lean#L198), [`det_pos_of_k_eq_zero`](Apples/Algorithm/Lemma4.lean#L407), [`det_ne_zero_of_neg`](Apples/Algorithm/Lemma4.lean#L423), [`zero_rule_counterexample`](Apples/Algorithm/Lemma4.lean#L437), [`apples_time_pathTree`](Apples/Algorithm/DegreeTwo.lean#L98) | E4, E8, E10, E11 and the need for phylogenetic trees (E3) |

## What the audit found

| | Finding |
| --- | --- |
| E4 | Eq. (3) of Lemma 2 is false at the root `1` for `b = 0`: it misses the root's own term `δ_q1^a`. |
| E8 | Eq. (S2) of Lemma 3 prints `R(−k, 1, u)` and `S(−k, 1, u)` as the coefficients of the squares, for `R'(−k, u)` and `S'(−k, u)`. |
| E6 | Eq. (4) sums over the siblings: constant time per node only on trees of bounded degree (`m(m − 1)` terms on a star). |
| E9 | Theorem 1's proof takes the optimum on an edge from Lemma 4, a necessary condition, and does not cite Lemma 5, which makes it sufficient. |
| E10, E11 | "No solution iff some `δ_qi ≤ 0`" fails for `k = 0`, and for `k ≥ 1` with a negative distance; the rule for a zero distance is not optimal for `k = 0`. |
| E12 | The Hessian's eigenvalues in Lemma 5's proof are `4R'`, `4S'`, not `2R'`, `2S'`. |
| E3 | "`2n − 3` placements" holds for binary trees, and Theorem 1's `Θ(n)` needs a tree with no node of degree two. |
| E1, E2 | The NP-completeness of least squares is cited to the wrong paper; the Jukes–Cantor correction lacks its minus sign. |

Every result holds as the paper uses it. The full list, with the typos, is in
[Section 3 of the report](docs/Apples/REPORT.md#3-errors-and-gaps-in-the-paper). Every proof follows the paper's,
except a step of Theorem 1's proof:
[Section 7 of the report](docs/Apples/REPORT.md#7-departures-from-the-papers-proofs) gives what the paper does, what Lean does and why.

## Trust

- `lake build` passes, and prints only the `sorry`s of the Challenge's statements. There is no
  `sorry`, `axiom`, `native_decide` or `implemented_by` in [`Apples/`](Apples) or in the Solution.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks every declaration of the project and of the libraries it requires,
  including private and generated ones, against [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound),
  and writes the routes of the proofs.
- [`scripts/route_check.py`](scripts/route_check.py) compares those routes with the paper's, in
  [`docs/Apples/paper_routes.tsv`](docs/Apples/paper_routes.tsv); [`docs/Apples/route_differences.tsv`](docs/Apples/route_differences.tsv) records every difference, with its
  reason.
- Comparator checks that the Solution proves exactly the Challenge's statements, under Lean's kernel
  and NanoDa.
- The running time and memory are those of a program in a unit-cost semantics, which is CSLib's
  time monad; the cost of each step is declared in the program, and checked by reading it.
- No person has reviewed the proofs. Independent agents reviewed the statements, the proofs, the
  findings and the account of the literature ([`docs/Apples/CREDITS.md`](docs/Apples/CREDITS.md)).

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4), at `v4.37.0-rc1`.
- [CSLib](https://github.com/leanprover/cslib), at its release `v4.37.0-rc1`: its time monad
  `TimeM`, to which the cost semantics is tied, and merge sort with its bound on comparisons.
- [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics), the library of
  the collection, and [lean4-phylo-placement](https://github.com/formal-phylogenetics/lean4-phylo-placement),
  the library of the papers on placement, required by the collection's conventions.

Each is pinned by commit in [`lakefile.toml`](lakefile.toml).

## Palomar

[`palomar/Apples/`](palomar/Apples) has the files of a Palomar entry: the Challenge, which imports only Mathlib, the
Solution, [`palomar/Apples/comparator.json`](palomar/Apples/comparator.json), which names them and the theorems, and
[`palomar/Apples/formalization.yaml`](palomar/Apples/formalization.yaml), the entry's metadata. CI checks that the Challenge's copy of the
definitions is the block of [`Apples/Defs.lean`](Apples/Defs.lean) (`python3 scripts/sync_challenge_defs.py --check`).
The workflow [`palomar_preflight_apples.yml`](.github/workflows/palomar_preflight_apples.yml) runs
Palomar's preflight on demand.

## Building

From the root of the repository:

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloPlacement                              # the libraries the audit reads
lake env lean scripts/Audit.lean                                     # axioms and dependencies
python3 scripts/route_check.py check docs/Apples/paper_routes.tsv --accept docs/Apples/route_differences.tsv
python3 scripts/sync_challenge_defs.py --check                       # the Challenge's copy of the definitions
lake env lake comparator --config=palomar/Apples/comparator.json     # Comparator; needs bubblewrap
python3 scripts/linkify_docs.py                                      # the documents' links to the code
```

The toolchain is Lean `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Folder | Content |
| --- | --- |
| [`Apples/Basic/`](Apples/Basic) | General mathematics, in Mathlib's namespaces; [its README](Apples/Basic/README.md) says where each part could go |
| [`Apples/External/`](Apples/External) | Empty: the paper's proofs cite no result ([its README](Apples/External/README.md)) |
| [`Apples/Defs.lean`](Apples/Defs.lean) | The definitions of the Challenge: the backbone, paths and distances, `S` and `R`, the placement tree, the error of Eq. (2), the cost semantics and the program of Theorem 1 |
| [`Apples/Description/`](Apples/Description) | Background and Notations, the Problem Statement, the counts of nodes and placements, the Jukes–Cantor correction |
| [`Apples/Algorithm/`](Apples/Algorithm) | Lemmas 2 to 5, the program and its costs, Theorem 1, the naive algorithm, minimum evolution and the hybrid, the bridge to CSLib |
| [`Apples/Benchmark/`](Apples/Benchmark) | The delta error of Eq. (6), the fits of Figs. 3 and 4 |
| [`palomar/Apples/`](palomar/Apples) | The Challenge, the Solution, the Comparator configuration and the metadata |
| [`docs/Apples/`](docs/Apples) | [The report](docs/Apples/REPORT.md), [the credits](docs/Apples/CREDITS.md), the routes of the proofs and the reviewed differences |
| [`scripts/`](scripts) | The audit, the route check, the copy of the definitions into the Challenge, the links and the tables |

## Related work

- The optimum on one edge, with its constraints, was computed in constant time from four sums by
  Makarenkov and Leclerc ([J. Classif. 16:3–26, 1999](https://doi.org/10.1007/s003579900040)),
  inside a stepwise construction of trees; the paper does not cite it. The error of the optimum in
  constant time (Lemma 3), the convexity (Lemma 5) and the computation of the sums for every edge
  of a given tree by two traversals (Lemma 2, Theorem 1) are the paper's.
- Least-squares criteria: Cavalli-Sforza and Edwards (1967), Fitch and Margoliash (1967); least
  squares on a fixed tree: Bryant and Waddell (1998); minimum evolution placement: Desper and
  Gascuel (2002), PhyClass (2015).
- Since the paper: APPLES-2 (2022) changes the weights and runs the dynamic program on an induced
  tree, MISA (2020) places the two parts of a mixture, and DEPP, C-DEPP and kf2vec place learned
  distances. No later work that corrects the paper was found.
- No other formalization of least-squares placement was found.

[Section 10 of the report](docs/Apples/REPORT.md#10-the-paper-in-the-literature) has the sources and
the search.

## What's next

See [Section 11 of the report](docs/Apples/REPORT.md#11-whats-next).

## Credits

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization.
- Written by Claude Opus 5.5 in Claude Code, with sub-agents of the same model, following the skill
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) (version 4.8.1), on
  2026-12-13: 2.5 hours to the complete report.
- No person has reviewed the proofs; independent agents checked the statements, the proofs, the
  findings and the literature.
- [`docs/Apples/CREDITS.md`](docs/Apples/CREDITS.md) has the procedure and the figures.

## License

Apache-2.0 ([`LICENSE`](LICENSE)).
