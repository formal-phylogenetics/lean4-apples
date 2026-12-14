# Audit of the paper and the formalization

Paper: Metin Balaban, Shahab Sarmashghi, Siavash Mirarab, *APPLES: Scalable Distance-Based
Phylogenetic Placement with or without Alignments*, Systematic Biology 69(3):566–578 (2020),
<https://doi.org/10.1093/sysbio/syz063>, with its online appendix (Supplementary Appendix 1,
"Proofs and derivations", Dryad <https://doi.org/10.5061/dryad.78nf7dq>). The paper has no TeX
source: the audit was made against the published PDF and the appendix, whose lines are numbered
(768 onward). Page numbers are the journal's; "line" refers to the appendix. The labels in
backticks are this formalization's (`docs/Apples/paper_routes.tsv`).

Status of the formalization:

- Every mathematical claim of the paper and of its appendix is stated and proved: Theorem 1 and
  Lemmas 2 to 5, Eqs. (S1) and (S2), the claims of the running text and of the appendix's proofs,
  and the captions of Figs. 3 and 4 (Section 9 lists what is not a claim).
- The paper's proofs cite no result from the literature. The standard facts they use (Fermat's
  rule, convexity from a positive semidefinite Hessian, the binomial theorem) are Mathlib's or are
  proved in `Apples/Basic/`.
- Theorem 1's running time and memory are proved for the algorithm written as a program in a
  unit-cost semantics (`Apples.Run`), which is CSLib's time monad with the cost `(time, space)`.
- No `sorry` outside the Challenge, no `axiom`; `scripts/Audit.lean` checks that every declaration
  of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The Challenge `palomar/Apples/Challenge.lean` states Lemmas 2 to 5 and Theorem 1 with the
  definitions they need in Mathlib's vocabulary; Comparator accepts the Solution.
- Two statements of the paper are false as printed and are formalized in corrected form: Eq. (3)
  of Lemma 2 at the root (E4) and Eq. (S2) of Lemma 3 (E8, a misprint).
- Every proof follows the paper's, except one step of Theorem 1's proof (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E4: Eq. (3) is false at the root `1` for `b = 0`. E8: the quadratic coefficients of Eq. (S2) are misprinted. E10: "no solution iff `δ_qi ≤ 0` for some `i`" fails in its "if" direction. E12: the eigenvalues of the Hessian in Lemma 5's proof are those of `H`, not of `2H`. |
| Gaps | E6: Lemma 2's constant time per node holds for Eq. (4) only on trees of bounded degree. E7: the dynamic program's time is `Θ(b²n)`, not `Θ(bn)`. E9: Theorem 1's proof uses Lemma 4 without showing that a minimizer exists. E11: the rule for a zero distance is not optimal for `k = 0`. |
| Missing hypotheses | E3: the paper's trees are phylogenetic (no node of degree two), and "`2n − 3` placements" holds only for binary trees. |
| Overstatement | E5: the hybrid selection's `Θ(n log log n)` holds as the cost of a selection, not as a bound on the task. |
| Citations | E1: the NP-completeness of least squares is cited to the wrong paper. E2: the Jukes–Cantor correction lacks its minus sign. |
| Typos | E13. |
| Redundant hypotheses | None. |
| Use of cited results | No cited result is used in a proof. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

None: the paper's proofs cite no result.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A minimum of a differentiable function has zero partial derivatives | Lemma 4's proof, "we take the derivative of Eq. S1 … and set it equal to zero" | `IsLocalMin.hasDerivAt_eq_zero` (Mathlib), in `Apples.lemma4` |
| A function with a positive semidefinite Hessian is convex | Lemma 5's proof | `Matrix.PosSemidef.convexOn_quadratic` (`Apples/Basic/Analysis/Convex/Quadratic.lean`), for the quadratic `Q` |
| A local minimum of a convex function is a global minimum | Lemma 5's use for the constraints, p. 568 | Mathlib, in `Apples.mem_boundary_of_isMinOn_box` |
| Cramer's rule for a 2 × 2 system | Lemma 4 and Theorem 1 | `Apples.normal_iff` |
| The binomial theorem | Lemma 2's proof | `add_pow` (Mathlib), in `Apples.sum_mul_add_pow` |
| Merge sort makes at most `n ⌈log₂ n⌉` comparisons | the selection of the hybrid criterion (Section 6) | CSLib's `Cslib.Algorithms.Lean.TimeM.mergeSort_time` |

### Does the paper use each cited result correctly?

No cited result is used in a proof. The citations that give context are not formalized
(Section 9): the NP-completeness of least-squares tree fitting (Day and Sankoff 1987, which is the
wrong reference, E1), the statistical consistency of corrected distances (Felsenstein 2003), the
weighting schemes of Cavalli-Sforza and Edwards (1967), Beyer et al. (1974) and Fitch and
Margoliash (1967), and the minimum evolution placement of Desper and Gascuel (2002).

## 3. Errors and gaps in the paper

### E1. The NP-completeness of least squares (p. 567)

"Finding argmin_T Q*(T) is NP-Complete (Day and Sankoff 1987)." The reference list gives Day and
Sankoff, *Computational complexity of inferring phylogenies from chromosome inversion data*,
J. Theoret. Biol. 124(2):213–218 (1987), which is about inversion data. The NP-completeness of
least-squares tree fitting is W. H. E. Day, *Computational complexity of inferring phylogenies from
dissimilarity matrices*, Bull. Math. Biol. 49(4):461–467 (1987). A citation that gives context; no
proof uses it, and it is not formalized.

### E2. The Jukes–Cantor correction (p. 567)

"`¾ ln(1 − 4/3 h)` is the corrected hamming distance under the Jukes and Cantor (1969) model." The
correction is `−¾ ln(1 − 4h/3)`, the inverse of the proportion `¾ (1 − e^{−4d/3})` of differing
sites at distance `d` (`Apples.jcDist_jcP`, `Apples.jcP_jcDist`). The printed formula is negative
for every `0 < h < ¾` (`Apples.printed_jc_neg`).

### E3. The trees of the paper and the number of placements (p. 567–568)

The paper defines its tree as "a weighted connected acyclic undirected graph" and its children
`c(u)` and siblings `sib(u)` for any degrees, then says that "the number of possible placements of
`q` is `2n − 3`". That is the number of edges of a binary tree with `n` leaves
(`Apples.RootedTree.card_edges_of_binary`). A phylogenetic tree with a node of degree four or more
has fewer edges, at most `2n − 3` (`Apples.RootedTree.card_edges_le`). A tree with nodes of
degree two has more, without bound in `n`, and then no algorithm that reads every edge runs in time
`Θ(n)`: Theorem 1 needs the tree to be phylogenetic, as the formalization states it
(`Apples.RootedTree.IsPhylogenetic`; Section 4). The results hold as the paper means them, on
phylogenetic trees of any degrees.

### E4. Eq. (3) at the root (Lemma 2, p. 568; appendix lines 776–784)

Eq. (3) is stated for every `u ∉ L ∖ {1}`, which includes the root `1`. There `g(1) = L` and
`S(a, 0, 1) = Σ_{i ∈ L} δ_qi^a`, while the right-hand side is `S(a, 0, 1') = Σ_{i ≠ 1} δ_qi^a`: the
term `δ_q1^a` of the root is missing (`Apples.lemma2_eq3_root_zero`). On the tree with two leaves
and `δ = 1`, `S'(0, 1) = 2` and the right-hand side is `1`
(`Apples.lemma2_eq3_root_counterexample`). The appendix's proof begins "Since `u` is not a leaf",
which excludes the root. For `b ≥ 1` the root's term is `δ_q1^a · 0^b = 0`, and Eq. (3) holds. The
formalization states Eq. (3) at every node that is not a leaf, and at the root for `b ≥ 1`
(`Apples.lemma2_eq3`). The value at the root is never used, and the lemma's conclusion, that the
values `S(a, b, u)` for `u ≠ 1` and `R(a, b, u)` are computed by two traversals, holds.

### E5. The selection of the hybrid criterion (p. 569)

"we first select the top `log₂(n)` edges with minimum `Q(P(u, x₁, x₂))` values (this requires
`Θ(n log log n)` time)". The paper does not describe the selection. Read as the cost of a selection
from above, it holds (Section 6). As a bound from below on the task it would not: the `m` smallest
of `N` values can be found with `O(N)` comparisons, by linear-time selection and a sort of the `m`
values found.

### E6. The cost of Eq. (4) (Lemma 2, appendix lines 785–789)

"A post-order traversal on T* can compute S(a,b,u), and a subsequent pre-order traversal can
compute R(a,b,u), both in constant time and using constant memory per node." Eq. (4) sums over the
siblings of `u`: its right-hand side has `1 + |sib(u)|` terms for each `j`, a constant on binary
trees (`Apples.siblings_of_binary`) but not in general. The sibling terms number
`Σ_w |c(w)|(|c(w)| − 1)` in all (`Apples.sum_card_siblings`), that is `m(m − 1)` on the star with `m`
leaves below the child of the root (`Apples.sum_card_siblings_star`): quadratic in `n`. The sum
over the siblings is `S(a, b, p(u))` less the term of `u` (`Apples.lemma2_eq4_parent`, from
Eq. (3) at `p(u)`), which takes constant time on any tree. The formalization's program computes it
so (Section 7), and Theorem 1 holds on every phylogenetic tree.

### E7. The time of the dynamic program in `b` (Lemma 2, appendix lines 787–789)

"Thus, time and memory complexity of this dynamic programming is `Θ(bn)`, which translates to
`Θ(n)` in least squares setting, where `b ≤ 2`." The memory is `Θ(bn)`: a row holds one entry for
each `b' ≤ b` (`Apples.sPass_space`). The time of the recursions as written is `Θ(b²n)`: the entry
`b'` is a sum of `b' + 1` terms (`Apples.sPass_time`, `Apples.le_sPass_time`). For `b ≤ 2` both are
`Θ(n)`, which is what the lemma claims.

### E8. Eq. (S2) (Lemma 3, appendix line 792)

The printed quadratic terms are `(x₁ + x₂)² R(−k, 1, u)` and `(x₁ + l(u) − x₂)² S(−k, 1, u)`.
Expanding Eq. (S1), the coefficient of each square is the sum of the weights: `R'(−k, u)` and
`S'(−k, u)`. Only this reading agrees with Lemma 4's matrix `H` and Lemma 5's Hessian, which use
`R'(−k, u)` and `S'(−k, u)`. On the tree with two leaves, with `δ = 1`, `k = 0` and the placement
`x₁ = x₂ = 0`, the error is `1` and the printed right-hand side is `0`
(`Apples.lemma3_printed_counterexample`). An obvious misprint, with one reading: the formalization
states the corrected Eq. (S2) (`Apples.lemma3`), and Lemma 3 holds.

### E9. The optimum on an edge exists (Theorem 1's proof, appendix lines 809–811)

"we first optimize `Q(P(u, x₁, x₂))` for all `u ∈ V ∖ {1}`. By Lemma 4, this task requires only
constant time after the precomputations." Lemma 4 says that a minimizer satisfies Eq. (5): it
identifies the optimum only once a minimizer is known to exist, and the paper does not show that one
does. It does, when every weight is defined (`k = 0`, or every `δ_qi > 0`): by Eq. (S2), at the
solution `x̂` of Eq. (5),
`Q(y) − Q(x̂) = R'(−k, u)((y₁ − x̂₁) + (y₂ − x̂₂))² + S'(−k, u)((y₁ − x̂₁) − (y₂ − x̂₂))²`
(`Apples.Q_sub_Q_of_normal`) with `R'`, `S' > 0`, so the sets `{Q ≤ c}` are bounded; they are
closed, and a minimizer exists (`Apples.exists_isMin_Q`). The formalization then follows the
paper: by Lemma 4 the minimizer solves Eq. (5), whose solution is unique, and it is the point that
the algorithm computes (`Apples.isMinOn_solveEdge`). Theorem 1 holds.

### E10. "No solution iff `δ_qi ≤ 0`" (Theorem 1's proof, appendix lines 813–814)

"Note that the system of equations (shown in Lemma 4) will not have a solution iff `δ_qi ≤ 0` for
some `i`." The "only if" holds: when every `δ_qi > 0`, `det H = 4R'(−k, u) S'(−k, u) > 0`
(`Apples.det_pos`). The "if" does not: for `k = 0` every weight is `1`, `R'(0, u)` and `S'(0, u)`
count leaves, and the system has one solution whatever the distances, zero ones included
(`Apples.det_pos_of_k_eq_zero`, with `Apples.existsUnique_iff_det_ne_zero`). For `k ≥ 1` a weight
`δ_qi^{−k}` is not defined at `δ_qi = 0`. Theorem 1 is not affected.

### E11. The rule for a zero distance (Theorem 1's proof, line 815; Lemma 4's proof, lines 803–806)

When some `δ_qi = 0`, "we make `q` sister to `i`", placing `q` on the pendant edge of `i` with
`x₁ = 0` and `x₂ = l(i)`, at distance `0` from `i` (`Apples.RootedTree.place_dist_self_leaf`). For
`k ≥ 1` the error is then not defined, and the rule is a convention. For `k = 0` the error is
defined and the rule need not be optimal: on the tree with two leaves, with `δ_q0 = 3` and
`δ_q1 = 0`, it gives error `4`, and the placement `x₁ = 1`, `x₂ = 2` gives `0`
(`Apples.zero_rule_counterexample`). Theorem 1 holds for `k = 0` with any distances: the
formalization's program solves Eq. (5), which has one solution then (E10), and does not use the rule
(`Apples.theorem1`).

### E12. The eigenvalues of the Hessian (Lemma 5's proof, line 817)

"Eigenvalues of the Hessian matrix of `Q(P(u, x₁, x₂))` are `2R'(−k, u)` and `2S'(−k, u)`." The
Hessian is `2H` (`Apples.hessian_fst_fst`, `Apples.hessian_fst_snd`, `Apples.hessian_snd_snd`), with
eigenvalues `4R'(−k, u)` and `4S'(−k, u)` (`Apples.det_hessian_sub`); `2R'` and `2S'` are the
eigenvalues of `H`. Their sign, which is what the proof uses, is the same, and Lemma 5 holds.

### E13. Typos

- Line 778: "given the condition `u ≠ 1`" is the condition `u ∉ {1, 1'}` of Eq. (4).
- Line 780: "For `u ∉ L ∖ {1}`, since `d_ii = 0`, we have `S(a, b, u) = 0`" is for `u ∈ L ∖ {1}`.
- Line 787: "`a` and `b` are both no more than `k`": `−k ≤ a ≤ 2 − k` and `b ≤ 2` (Lemma 3).
- Line 812: "each node is processed in linear time" is constant time, as the conclusion needs.
- Line 819: "`P(u, x₁, x₂)` is a convex function of `x₁` and `x₂`" is `Q(P(u, x₁, x₂))`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 1, `Θ(n)` | the tree is phylogenetic: no node of degree two | subdividing an edge `N` times leaves `n` unchanged and makes the program's work grow with `N` (`Apples.apples_time` is `Θ(N)` in the number `N` of nodes) | `Apples.RootedTree.IsPhylogenetic` |
| "`2n − 3` placements" | the tree is binary | a star with `m ≥ 3` leaves below the child of the root has `m + 1` leaves and `m + 1` edges, not `2m − 1` | `Apples.RootedTree.card_edges_of_binary`; `Apples.RootedTree.card_edges_le` in general |

## 5. Redundant hypotheses

None of the paper's statements carries a hypothesis that its proof does not use.

## 6. How the formalization reads the paper

- **The backbone.** `T*` is a `RootedTree V` on a finite type of nodes, given by the parent of each
  node and the length of the edge above it (`Apples.RootedTree`), with the root its own parent; its
  defining property is `RootedTree.IsTree` (every node reaches the root), and `T*` is rooted at a
  leaf, its root having one child (`RootedTree.IsRootedAtLeaf`). The leaves are the root and the
  nodes with no child, and are their own labels. `RootedTree.dist` is the path length: the sum of
  the lengths of the edges on exactly one of the two paths to the root
  (`Apples.RootedTree.dist_parent`, `Apples.RootedTree.dist_add_of_isAncestor`).
- **The placement tree.** `P(u, x₁, x₂)` is a `RootedTree` on the nodes of `T` and two new nodes `t`
  and `q` (`RootedTree.place`), and its distances are computed by the same definition, so that
  Eq. (S1) is a theorem (`Apples.RootedTree.place_dist`). A placement is a node `u` other than the
  root, naming the edge `(p(u), u)`, with any reals `x₁`, `x₂`: Theorem 1 is about this problem,
  LSPP, as the proof's use of Lemma 4 reads it, and the constraints `0 ≤ x₁`, `0 ≤ x₂ ≤ l(u)` are
  imposed after Lemma 5 (`Apples.isMinOn_solveEdgeBox`).
- **The weights.** `w_qi = δ_qi^{−k}` is defined when `k = 0` or `δ_qi > 0`. The theorems that use
  the weights assume `k = 0 ∨ ∀ i ∈ L, 0 < δ_qi`. In Lean `0 ^ a = 0` for an integer `a < 0`;
  Lemma 5 holds for every `δ_qi ≥ 0`, as its proof says.
- **`S` and `R`.** `S(a, b, u)` is one definition for all `b`, with `S(a, 0, u) = S'(a, u)` since
  `d⁰ = 1` (`Apples.S`, `Apples.R`).
- **Running time and memory.** Theorem 1's algorithm is the program `Apples.apples`, written in
  the semantics `Apples.Run`: a computation returns its value, the number of elementary operations
  it performs and the number of memory cells it allocates. One unit is charged for an arithmetic
  operation, a comparison, a test, a read of the input or of a table entry, a write and a step of a
  loop, and `|a| + 1` for a power `δ^a`; the tables hold `18` cells per node. The tree is given in
  post-order, as a Newick string lists its nodes (`Apples.IsPostorder`). `Θ(n)` is read as explicit
  bounds: between `n` and `(900 + 6k) n` operations, and between `n` and `36 n` cells. `Run` is
  CSLib's time monad `TimeM` with the cost `ℕ × ℕ` (`Apples.Run.toTimeM`).
- **The naive algorithm** (`txt:naive`) is the program `Apples.naive`, which computes the
  distances from `u` and `p(u)` by a traversal and sums Eq. (2)'s terms over the leaves on each
  edge.
- **The hybrid selection** (`txt:hybrid`) is read as a bound from above on the comparisons of a
  selection of the `⌈log₂ n⌉` smallest errors among at most `2n` edges (`Apples.smallest`, by
  blocks and CSLib's merge sort, `Apples.hybrid_selection_time`); the paper does not say how it
  selects them.
- **The delta error** (Eq. (6)) is defined from the bipartitions of the true tree, each given by
  its side away from the leaf `1`, restricted to `L` for `T*|_L` (`Apples.deltaError`). `Δe ≥ 0`
  holds for any family of bipartitions of the true tree (`Apples.deltaError_nonneg`).
- **The Jukes–Cantor model** enters only through the proportion `¾ (1 − e^{−4d/3})` of differing
  sites at distance `d` (`Apples.jcP`), as Jukes and Cantor give it.

Corrected statements: Eq. (3) at the root (E4) and Eq. (S2) (E8).

Some Lean statements hold more generally than the paper states them: `Apples.isMinOn_length_iff`
(the minimum evolution criterion), `Apples.RootedTree.place_length` and
`Apples.RootedTree.place_dist_node` do not need the backbone to be a tree, and
`Apples.deltaError_nonneg` holds for any family of bipartitions of the true tree.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 1, the pre-order traversal of Lemma 2 | Eq. (4), with the sum over the siblings of `u`, in constant time per node | Eq. (4) with the sum over the siblings taken as `S(a, b, p(u))` less the term of `u` (`Apples.lemma2_eq4_parent`), in `Apples.rPass` | The paper's step is not constant time on trees of unbounded degree, and Theorem 1's `Θ(n)` fails with it on stars; the repair keeps the traversal and Eq. (4) | E6 |

Every other proof follows the paper's. The route check confirms that each proof uses the results
that the paper's proof cites, except the differences recorded, with their reasons, in
`docs/Apples/route_differences.tsv`.

## 8. What each result depends on

From `scripts/Audit.lean`: no result uses a result from prior work, and every declaration of the
library depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| S'(0, u) = \|g(u)\| | `Apples.S_zero_zero` | – |
| JC69 correction, p. 567 | `Apples.printed_jc_neg` | – |
| P induces T: lengths | `Apples.RootedTree.place_dist_node` | – |
| P induces T: topology | `Apples.RootedTree.place_clusters_restrict` | – |
| 2n - 3 placements (binary) | `Apples.RootedTree.card_edges_of_binary` | – |
| At most 2n - 3 placements | `Apples.RootedTree.card_edges_le` | – |
| Naive algorithm: LSPP | `Apples.naive_val` | – |
| Naive algorithm: Θ(n²) | `Apples.naive_time` | – |
| Thm 1 | `Apples.theorem1` | – |
| Thm 1 needs phylogenetic trees | `Apples.apples_time_pathTree` | – |
| Lemma 2, Eq. (3) | `Apples.lemma2_eq3` | – |
| Lemma 2, Eq. (3), leaves | `Apples.lemma2_eq3_leaf` | – |
| Lemma 2, Eq. (3) at the root | `Apples.lemma2_eq3_root_counterexample` | – |
| Lemma 2, Eq. (4) | `Apples.lemma2_eq4` | – |
| Lemma 2, Eq. (4), base | `Apples.lemma2_eq4_base` | – |
| Lemma 2, sibling terms | `Apples.sum_card_siblings_star` | – |
| Lemma 2, time | `Apples.lemma2_time` | – |
| Lemma 2, Θ(b²n) | `Apples.le_sPass_time` | – |
| Eq. (S1) | `Apples.Q_eq_S1` | – |
| Lemma 3, Eq. (S2) | `Apples.lemma3` | – |
| Lemma 3, Eq. (S2) as printed | `Apples.lemma3_printed_counterexample` | – |
| Error in constant time | `Apples.evalQ_spec` | – |
| Lemma 4 | `Apples.lemma4` | – |
| det H > 0 | `Apples.det_pos` | – |
| Unique solution iff full rank | `Apples.existsUnique_iff_det_ne_zero` | – |
| No solution iff δ ≤ 0: k = 0 | `Apples.det_pos_of_k_eq_zero` | – |
| Zero-distance rule, k = 0 | `Apples.zero_rule_counterexample` | – |
| Solution outside the constraints | `Apples.solveEdge_counterexample` | – |
| Lemma 5 | `Apples.lemma5` | – |
| Lemma 5, eigenvalues | `Apples.det_hessian_sub` | – |
| Optimal boundary points | `Apples.mem_boundary_of_isMinOn_box` | – |
| Optimal boundary points: procedure | `Apples.isMinOn_solveEdgeBox` | – |
| ME is argmin x₁ | `Apples.isMinOn_length_iff` | – |
| Hybrid: O(n log log n) | `Apples.hybrid_selection_time` | – |
| Eq. (6): Δe ≥ 0 | `Apples.deltaError_nonneg` | – |
| De novo Δe > 0 | `Apples.deltaError_denovo_pos` | – |
| Fig. 3 | `Apples.fig3_log` | – |
| Fig. 4 | `Apples.fig4_log` | – |
| Fig. 4, error | `Apples.fig4_log_error` | – |

The route check (`scripts/route_check.py`) finds that every proof uses the results that the paper's
proof cites, except the differences recorded, each with its reason, in
`docs/Apples/route_differences.tsv`: the departure of Section 7, and steps that the paper leaves
implicit (Lemma 5's Hessian is that of Eq. (S1); the constraints use Lemmas 3 and 4; the delta error
uses that `P` induces `T`; the naive algorithm's count of edges goes through the count of nodes).

## 9. Not formalized

- The experiments: the benchmarks, their data sets and every empirical comparison (pp. 569–576,
  Appendices 2 to 4).
- The citations that give context (Section 2): the NP-completeness of least-squares fitting (E1),
  the statistical consistency of corrected distances, and the statements about Desper and Gascuel's
  algorithm in the Discussion, which concern another method.
- The remark that a method's time "cannot theoretically be less than `O(k)` as all queries need to
  be read" (p. 574), about EPA-ng.

## 10. The paper in the literature

## 11. What's next

### Open directions

- **The paper's own questions** (Discussion, p. 576) are experimental: combining APPLES with other
  alignment-free distances, computing log-det or GTR distances from genome skims, scaling to many
  queries, and estimating model parameters on the backbone. None is a mathematical statement.
- **Accuracy under noisy distances.** With exact tree distances the least-squares placement has
  error `0` at the true placement, which is then optimal; how far the distances may be from tree
  distances before the optimal edge changes, as a function of the shortest edge and of the weights
  `δ^{−k}`, is not studied in the paper (the analogue of the safety radius of distance methods).
- **Consistency from sequences.** For distances corrected under a model (the paper's JC69, E2), the
  sequence length that makes the least-squares placement correct with high probability.
- **Many queries.** The paper places each query independently. Placing several queries jointly,
  with each one able to attach to the others' edges, is a least-squares fitting problem whose
  complexity the paper does not address.

### Simpler proofs

- **The optimum on an edge, without calculus.** Eq. (S2) gives, at the solution `x̂` of Eq. (5),
  `Q(y) − Q(x̂) = R'((y₁ − x̂₁) + (y₂ − x̂₂))² + S'((y₁ − x̂₁) − (y₂ − x̂₂))²`. This shows at once that
  a minimizer exists, that it is unique and that it is the solution of Eq. (5): it would replace
  the derivatives of Lemma 4 and the convexity of Lemma 5 for the unconstrained problem. The
  identity is checked in Lean (`Apples.Q_sub_Q_of_normal`); the formalization uses it only for the
  existence of a minimizer, and follows the paper through Lemma 4.
- **Convexity without the Hessian.** By Eq. (S1), `Q(P(u, x₁, x₂))` is a sum of nonnegative
  multiples of squares of affine functions of `(x₁, x₂)`, each convex: Lemma 5 needs no Hessian. On
  paper only; the formalization follows the paper's argument through the Hessian.
- **Eq. (4) from the parent's row.** The sum over the siblings in Eq. (4) is `S(a, b, p(u))` less
  the term of `u`, which gives Lemma 2's recursions in constant time per node on every tree.
  Checked in Lean (`Apples.lemma2_eq4_parent`), and used by the program (Section 7).
- **The hybrid selection in linear time.** The `⌈log₂ n⌉` smallest errors are found in `O(n)`
  comparisons by linear-time selection and a sort of the values selected (E5). On paper only.

### The formalization

- `Apples/Basic/` holds `Finset.sum_symmDiff` and `Matrix.PosSemidef.convexOn_quadratic`, which
  depend only on Mathlib and could be contributed to it (`Apples/Basic/README.md`).
- The rooted trees given by parents (`Apples.RootedTree`) are a representation that the papers on
  placement share; with a bridge to the split families of lean4-phylogenetics
  (`Phylogenetics.IsUnrootedTree`), they could move to the library of the placement papers.
- The cost semantics is CSLib's time monad (`Apples.Run.toTimeM`); the costs of folds
  (`Apples/Algorithm/RunLemmas.lean`) could be contributed to CSLib.
- The Jukes–Cantor proportion of differing sites is taken as Jukes and Cantor give it
  (`Apples.jcP`); deriving it from the model's rate matrix belongs to the collection's sequence
  models.
- The minimum evolution insertion of Desper and Gascuel (2002), which the paper compares with
  its own, and the divide-and-conquer placement of APPLES-2 are natural next formalizations.
