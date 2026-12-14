# Audit of the paper and the formalization

Paper: Metin Balaban, Shahab Sarmashghi, Siavash Mirarab, *APPLES: Scalable Distance-Based
Phylogenetic Placement with or without Alignments*, Systematic Biology 69(3):566–578 (2020),
<https://doi.org/10.1093/sysbio/syz063>, with its online appendix (Supplementary Appendix 1,
"Proofs and derivations", Dryad <https://doi.org/10.5061/dryad.78nf7dq>). The paper has no TeX
source: the audit was made against the published PDF and the appendix, whose lines are numbered
(768 onward). Page numbers are the journal's; "line" refers to the appendix. The labels in
backticks are this formalization's ([`docs/Apples/paper_routes.tsv`](paper_routes.tsv)).

Status of the formalization:

- Every claim that the paper and its appendix make is stated, and proved or refuted: Theorem 1 and
  Lemmas 2 to 5, Eqs. (S1) and (S2), the claims of the running text and of the appendix's proofs,
  and the captions of Figs. 3 and 4. The claims that the paper takes from other works, which none
  of its proofs uses, are not formalized (Section 9).
- The paper's proofs cite no result from the literature. The standard facts they use (Fermat's
  rule, convexity from a positive semidefinite Hessian, the binomial theorem) are Mathlib's or are
  proved in [`Apples/Basic/`](../../Apples/Basic).
- Theorem 1's running time and memory are proved for the algorithm written as a program in a
  unit-cost semantics ([`Apples.Run`](../../palomar/Apples/Challenge.lean#L182)), which is CSLib's time monad with the cost `(time, space)`.
- No `sorry` outside the Challenge, no `axiom`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration
  of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge [`palomar/Apples/Challenge.lean`](../../palomar/Apples/Challenge.lean) states Lemmas 2 to 5 and Theorem 1 with the
  definitions they need in Mathlib's vocabulary; Comparator accepts the Solution.
- The statements that are false as printed are formalized in corrected form: the Jukes–Cantor
  correction (E2), Eq. (3) of Lemma 2 at the root (E4), Eq. (S2) of Lemma 3 (E8, a misprint) and
  the eigenvalues of the Hessian in Lemma 5's proof (E12). "No solution iff some `δ_qi ≤ 0`" is
  proved in its "only if" direction and refuted in the other (E10), and the rule for a zero
  distance is shown not to be optimal for `k = 0` (E11).
- Every proof follows the paper's, except the step of Theorem 1's proof that Section 7 describes.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E4: Eq. (3) is false at the root `1` for `b = 0`. E8: the quadratic coefficients of Eq. (S2) are misprinted. E10: "no solution iff `δ_qi ≤ 0` for some `i`" fails in its "if" direction. E12: the eigenvalues of the Hessian in Lemma 5's proof are those of `H`, not of `2H`. |
| Gaps | E6: Lemma 2's constant time per node holds for Eq. (4) only on trees of bounded degree. E7: the dynamic program's time is `Θ(b²n)`, not `Θ(bn)`. E9: Theorem 1's proof takes the optimum on an edge from Lemma 4, a necessary condition, and does not cite Lemma 5, which makes it sufficient. E11: the rule for a zero distance is not optimal for `k = 0`. |
| Missing hypotheses | E3: Theorem 1's `Θ(n)` needs the tree to be phylogenetic (no node of degree two), which the paper does not say, and "`2n − 3` placements" holds only for binary trees. |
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
| A minimum of a differentiable function has zero partial derivatives | Lemma 4's proof, "we take the derivative of Eq. S1 … and set it equal to zero" | `IsLocalMin.hasDerivAt_eq_zero` (Mathlib), in [`Apples.lemma4`](../../Apples/Algorithm/Lemma4.lean#L201) |
| A function with a positive semidefinite Hessian is convex | Lemma 5's proof | [`Matrix.PosSemidef.convexOn_quadratic`](../../Apples/Basic/Analysis/Convex/Quadratic.lean#L21) ([`Apples/Basic/Analysis/Convex/Quadratic.lean`](../../Apples/Basic/Analysis/Convex/Quadratic.lean)), for the quadratic `Q` |
| A local minimum of a convex function is a global minimum | Lemma 5's use for the constraints, p. 568 | Mathlib, in [`Apples.mem_boundary_of_isMinOn_box`](../../Apples/Algorithm/Lemma5.lean#L369) |
| Cramer's rule for a 2 × 2 system | Lemma 4 and Theorem 1 | [`Apples.normal_iff`](../../Apples/Algorithm/Lemma4.lean#L265) |
| The binomial theorem | Lemma 2's proof | `add_pow` (Mathlib), in [`Apples.sum_mul_add_pow`](../../Apples/Algorithm/Lemma2.lean#L49) |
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
dissimilarity matrices*, Bull. Math. Biol. 49(4):461–467 (1987). Finding the argmin is an
optimization problem, NP-hard in the sense that its decision version is NP-complete. A citation that
gives context; no proof uses it, and it is not formalized.

### E2. The Jukes–Cantor correction (p. 567)

"`¾ ln(1 − 4/3 h)` is the corrected hamming distance under the Jukes and Cantor (1969) model." The
correction is `−¾ ln(1 − 4h/3)`, the inverse of the proportion `¾ (1 − e^{−4d/3})` of differing
sites at distance `d` ([`Apples.jcDist_jcP`](../../Apples/Description/JukesCantor.lean#L31), [`Apples.jcP_jcDist`](../../Apples/Description/JukesCantor.lean#L36)). The printed formula is negative
for every `0 < h < ¾` ([`Apples.printed_jc_neg`](../../Apples/Description/JukesCantor.lean#L44)).

### E3. The trees of the paper and the number of placements (pp. 567–568)

The paper defines its tree as "a weighted connected acyclic undirected graph" and its children
`c(u)` and siblings `sib(u)` for any degrees, then says that "the number of possible placements of
`q` is `2n − 3`". That is the number of edges of a binary tree with `n` leaves
([`Apples.RootedTree.card_edges_of_binary`](../../Apples/Description/Counts.lean#L121)). A phylogenetic tree with a node of degree four or more
has fewer edges, at most `2n − 3` ([`Apples.RootedTree.card_edges_le`](../../Apples/Description/Counts.lean#L113)). A tree with nodes of
degree two has more, without bound in `n`, and then no algorithm that reads every edge runs in time
`Θ(n)`: Theorem 1 needs the tree to be phylogenetic, as the formalization states it
([`Apples.RootedTree.IsPhylogenetic`](../../palomar/Apples/Challenge.lean#L106); Section 4). The results hold as the paper means them, on
phylogenetic trees of any degrees.

### E4. Eq. (3) at the root (Lemma 2, p. 568; appendix lines 776–784)

Eq. (3) is stated for every `u ∉ L ∖ {1}`, which includes the root `1`. There `g(1) = L` and
`S(a, 0, 1) = Σ_{i ∈ L} δ_qi^a`, while the right-hand side is `S(a, 0, 1') = Σ_{i ≠ 1} δ_qi^a`: the
term `δ_q1^a` of the root is missing ([`Apples.lemma2_eq3_root_zero`](../../Apples/Algorithm/Lemma2.lean#L118)). On the tree with two leaves
and `δ = 1`, `S'(0, 1) = 2` and the right-hand side is `1`
([`Apples.lemma2_eq3_root_counterexample`](../../Apples/Algorithm/Lemma2.lean#L125)). The appendix's proof begins "Since `u` is not a leaf",
which excludes the root. For `b ≥ 1` the root's term is `δ_q1^a · 0^b = 0`, and Eq. (3) holds. The
formalization states Eq. (3) at every node that is not a leaf, and at the root for `b ≥ 1`
([`Apples.lemma2_eq3`](../../Apples/Algorithm/Lemma2.lean#L101)). The value at the root is never used, and the lemma's conclusion, that the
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
trees ([`Apples.siblings_of_binary`](../../Apples/Algorithm/Lemma2.lean#L220)) but not in general. The sibling terms number
`Σ_w |c(w)|(|c(w)| − 1)` in all ([`Apples.sum_card_siblings`](../../Apples/Algorithm/Lemma2.lean#L230)), that is `m(m − 1)` on the star with `m`
leaves below the child of the root ([`Apples.sum_card_siblings_star`](../../Apples/Algorithm/Lemma2.lean#L324)): quadratic in `n`. The sum
over the siblings is `S(a, b, p(u))` less the term of `u` ([`Apples.lemma2_eq4_parent`](../../Apples/Algorithm/Lemma2.lean#L203), from
Eq. (3) at `p(u)`), which takes constant time on any tree. The formalization's program computes it
so (Section 7), and Theorem 1 holds on every phylogenetic tree.

### E7. The time of the dynamic program in `b` (Lemma 2, appendix lines 787–789)

"Thus, time and memory complexity of this dynamic programming is `Θ(bn)`, which translates to
`Θ(n)` in least squares setting, where `b ≤ 2`." The memory is `Θ(bn)`: a row holds one entry for
each `b' ≤ b` ([`Apples.sPass_space`](../../Apples/Algorithm/Cost.lean#L114)). The time of the recursions as written is `Θ(b²n)`: the entry
`b'` is a sum of `b' + 1` terms ([`Apples.sPass_time`](../../Apples/Algorithm/Cost.lean#L96), [`Apples.le_sPass_time`](../../Apples/Algorithm/Cost.lean#L125)). For `b ≤ 2` both are
`Θ(n)`, which is what the lemma claims.

### E8. Eq. (S2) (Lemma 3, appendix line 792)

The printed quadratic terms are `(x₁ + x₂)² R(−k, 1, u)` and `(x₁ + l(u) − x₂)² S(−k, 1, u)`.
Expanding Eq. (S1), the coefficient of each square is the sum of the weights: `R'(−k, u)` and
`S'(−k, u)`. Only this reading agrees with Lemma 4's matrix `H` and Lemma 5's Hessian, which use
`R'(−k, u)` and `S'(−k, u)`. On the tree with two leaves, whose edge has length `1`, with `δ = 1`,
`k = 0` and the placement `x₁ = x₂ = 0`, the error is `1` and the printed right-hand side is `0`
([`Apples.lemma3_printed_counterexample`](../../Apples/Algorithm/Lemma3.lean#L198)). An obvious misprint, with one reading: the formalization
states the corrected Eq. (S2) ([`Apples.lemma3`](../../Apples/Algorithm/Lemma3.lean#L105)), and Lemma 3 holds.

### E9. The optimum on an edge (Theorem 1's proof, appendix lines 809–811)

"we first optimize `Q(P(u, x₁, x₂))` for all `u ∈ V ∖ {1}`. By Lemma 4, this task requires only
constant time after the precompuations." Lemma 4 says that a minimizer satisfies Eq. (5), which has
one solution (lines 801–802): a minimizer, if there is one, is that solution. The proof needs the
converse, that the solution is a minimizer, and does not give it. The paper's own lemmas do. Eq. (5)
is the vanishing of the partial derivatives of Eq. (S1), as Lemma 4's proof derives it, so its
solution is a stationary point ([`Apples.hasDerivAt_Q_line_of_normal`](../../Apples/Algorithm/Lemma4.lean#L221)); `Q` is convex by Lemma 5,
and a stationary point of a convex function is a minimizer ([`Apples.isMinOn_solveEdge`](../../Apples/Algorithm/Lemma5.lean#L276)). The
formalization proves it so, and the route of Theorem 1 includes Lemma 5 (Section 8). Theorem 1
holds.

### E10. "No solution iff `δ_qi ≤ 0`" (Theorem 1's proof, appendix lines 813–814)

"Note that the system of equations (shown in Lemma 4) will not have a solution iff `δ_qi ≤ 0` for
some `i`." The "only if" holds: when every `δ_qi > 0`, `det H = 4R'(−k, u) S'(−k, u) > 0`
([`Apples.det_pos`](../../Apples/Algorithm/Lemma4.lean#L254)). The "if" does not: for `k = 0` every weight is `1`, `R'(0, u)` and `S'(0, u)`
count leaves, and the system has one solution whatever the distances, zero ones included
([`Apples.det_pos_of_k_eq_zero`](../../Apples/Algorithm/Lemma4.lean#L407), with [`Apples.existsUnique_iff_det_ne_zero`](../../Apples/Algorithm/Lemma4.lean#L378)). For `k ≥ 1` a weight
`δ_qi^{−k}` is not defined at `δ_qi = 0`, and a negative distance can leave one solution: for
`k = 1`, on the tree with two leaves, with `δ_q1 = −1` and `δ_q2 = 1`, `det H = −4`
([`Apples.det_ne_zero_of_neg`](../../Apples/Algorithm/Lemma4.lean#L423)). Theorem 1 is not affected.

### E11. The rule for a zero distance (Theorem 1's proof, lines 814–815; Lemma 4's proof, lines 803–806)

When some `δ_qi = 0`, "we make `q` sister to `i`", placing `q` on the pendant edge of `i` with
`x₁ = 0` and `x₂ = l(i)`, at distance `0` from `i` ([`Apples.RootedTree.place_dist_self_leaf`](../../Apples/Description/Placement.lean#L404)). For
`k ≥ 1` the error is then not defined, and the rule is a convention. For `k = 0` the error is
defined and the rule need not be optimal. On the tree with two leaves, the root `1` and the leaf `2`
below an edge of length `1`, with `δ_q1 = 3` and `δ_q2 = 0`, the rule gives error `4`; the placement
`x₁ = x₂ = 1` on the same edge, which satisfies the constraints, gives `2`, and the placement
`x₁ = 1`, `x₂ = 2` gives `0` ([`Apples.zero_rule_counterexample`](../../Apples/Algorithm/Lemma4.lean#L437)). Theorem 1 holds for `k = 0` with
any distances: the formalization's program solves Eq. (5), which has one solution then (E10), and
does not use the rule ([`Apples.theorem1`](../../Apples/Algorithm/Theorem1.lean#L48)).

### E12. The eigenvalues of the Hessian (Lemma 5's proof, line 817)

"Eigenvalues of the Hessian matrix of `Q(P(u, x₁, x₂))` are `2R'(−k, u)` and `2S'(−k, u)`." The
Hessian is `2H` ([`Apples.hessian_fst_fst`](../../Apples/Algorithm/Lemma5.lean#L74), [`Apples.hessian_fst_snd`](../../Apples/Algorithm/Lemma5.lean#L97), [`Apples.hessian_snd_snd`](../../Apples/Algorithm/Lemma5.lean#L120)), with
eigenvalues `4R'(−k, u)` and `4S'(−k, u)` ([`Apples.det_hessian_sub`](../../Apples/Algorithm/Lemma5.lean#L150)); `2R'` and `2S'` are the
eigenvalues of `H`. Their sign, which is what the proof uses, is the same, and Lemma 5 holds.

### E13. Typos

- p. 571, Eq. (6): `T*` denotes the true tree, while p. 567 defines `T*` as the backbone rooted at
  the leaf `1`.
- p. 574: "cannot theoretically be less than `O(k)`" is a lower bound, `Ω(k)`.
- p. 577, the reference list: "Sankof D." is Sankoff.
- Line 777: "given the condition `u ≠ 1`" is the condition `u ∉ {1, 1'}` of Eq. (4).
- Line 780: "For `u ∉ L ∖ {1}`, since `d_ii = 0`, we have `S(a, b, u) = 0`" is for `u ∈ L ∖ {1}`.
- Line 787: "`a` and `b` are both no more than `k`": `−k ≤ a ≤ 2 − k` and `b ≤ 2` (Lemma 3).
- Line 811: "precompuations".
- Line 812: "each node is processed in linear time" is constant time, as the conclusion needs.
- Line 819: "`P(u, x₁, x₂)` is a convex function of `x₁` and `x₂`" is `Q(P(u, x₁, x₂))`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 1, `Θ(n)` | the tree is phylogenetic: no node of degree two | on the path with two leaves and `m` nodes of degree two, `n = 2` and the program performs at least `436 (m + 2) − 628` operations ([`Apples.apples_time_pathTree`](../../Apples/Algorithm/DegreeTwo.lean#L98)) | [`Apples.RootedTree.IsPhylogenetic`](../../palomar/Apples/Challenge.lean#L106) |
| "`2n − 3` placements" | the tree is binary | a star with `m ≥ 3` leaves below the child of the root has `m + 1` leaves and `m + 1` edges, not `2m − 1` | [`Apples.RootedTree.card_edges_of_binary`](../../Apples/Description/Counts.lean#L121); [`Apples.RootedTree.card_edges_le`](../../Apples/Description/Counts.lean#L113) in general |

## 5. Redundant hypotheses

None of the paper's statements carries a hypothesis that its proof does not use.

## 6. How the formalization reads the paper

- **The backbone.** `T*` is a `RootedTree V` on a finite type of nodes, given by the parent of each
  node and the length of the edge above it ([`Apples.RootedTree`](../../palomar/Apples/Challenge.lean#L70)), with the root its own parent; its
  defining property is [`RootedTree.IsTree`](../../palomar/Apples/Challenge.lean#L86) (every node reaches the root), and `T*` is rooted at a
  leaf, its root having one child ([`RootedTree.IsRootedAtLeaf`](../../palomar/Apples/Challenge.lean#L102)). The leaves are the root and the
  nodes with no child, and are their own labels. [`RootedTree.dist`](../../palomar/Apples/Challenge.lean#L115) is the path length: the sum of
  the lengths of the edges on exactly one of the two paths to the root
  ([`Apples.RootedTree.dist_parent`](../../Apples/Description/Notation.lean#L418), [`Apples.RootedTree.dist_add_of_isAncestor`](../../Apples/Description/Notation.lean#L424)).
- **The placement tree.** `P(u, x₁, x₂)` is a [`RootedTree`](../../palomar/Apples/Challenge.lean#L70) on the nodes of `T` and two new nodes `t`
  and `q` ([`RootedTree.place`](../../palomar/Apples/Challenge.lean#L144)), and its distances are computed by the same definition, so that
  Eq. (S1) is a theorem ([`Apples.RootedTree.place_dist`](../../Apples/Description/Placement.lean#L373)). A placement is a node `u` other than the
  root, naming the edge `(p(u), u)`, with any reals `x₁`, `x₂`: Theorem 1 is about this problem,
  LSPP, as the proof's use of Lemma 4 reads it, and the constraints `0 ≤ x₁`, `0 ≤ x₂ ≤ l(u)` are
  imposed after Lemma 5 ([`Apples.isMinOn_solveEdgeBox`](../../Apples/Algorithm/Lemma5.lean#L491)).
- **The weights.** `w_qi = δ_qi^{−k}` is defined when `k = 0` or `δ_qi > 0`. The theorems that use
  the weights assume `k = 0 ∨ ∀ i ∈ L, 0 < δ_qi`. In Lean `0 ^ a = 0` for an integer `a < 0`, which
  drops the term of a zero distance; with this convention Lemma 5 holds for every `δ_qi ≥ 0`
  ([`Apples.lemma5`](../../Apples/Algorithm/Lemma5.lean#L210)), while in the paper the weight of a zero distance is not defined for `k ≥ 1`.
- **`S` and `R`.** `S(a, b, u)` is one definition for all `b`, with `S(a, 0, u) = S'(a, u)` since
  `d⁰ = 1` ([`Apples.S`](../../palomar/Apples/Challenge.lean#L163), [`Apples.R`](../../palomar/Apples/Challenge.lean#L168)).
- **Running time and memory.** Theorem 1's algorithm is the program [`Apples.apples`](../../palomar/Apples/Challenge.lean#L302), written in
  the semantics [`Apples.Run`](../../palomar/Apples/Challenge.lean#L182): a computation returns its value, the number of elementary operations
  it performs and the number of memory cells it allocates. One unit is charged for an arithmetic
  operation, a comparison, a test, a read of the input or of a table entry, a write and a step of a
  loop, and `|a| + 1` for a power `δ^a`; the tables hold `18` cells per node. The tree is given in
  post-order, as a Newick string lists its nodes ([`Apples.IsPostorder`](../../palomar/Apples/Challenge.lean#L210)). `Θ(n)` is read as explicit
  bounds: between `n` and `(900 + 6k) n` operations, and between `n` and `36 n` cells. `Run` is
  CSLib's time monad `TimeM` with the cost `ℕ × ℕ` ([`Apples.Run.toTimeM`](../../Apples/Algorithm/CostModel.lean#L29)).
- **The naive algorithm** (`txt:naive`) is the program [`Apples.naive`](../../Apples/Algorithm/Naive.lean#L67), which computes the
  distances from `u` and `p(u)` by a traversal and sums Eq. (2)'s terms over the leaves on each
  edge.
- **The hybrid selection** (`txt:hybrid`) is read as a bound from above on the comparisons of a
  selection of the `⌈log₂ n⌉` smallest errors among at most `2n` edges ([`Apples.smallest`](../../Apples/Algorithm/Hybrid.lean#L57), by
  blocks and CSLib's merge sort, [`Apples.hybrid_selection_time`](../../Apples/Algorithm/Hybrid.lean#L197)); the paper does not say how it
  selects them.
- **The delta error** (Eq. (6)) is defined from the bipartitions of the true tree, each given by
  its side away from the leaf `1`, restricted to `L` for `T*|_L` ([`Apples.deltaError`](../../Apples/Benchmark/DeltaError.lean#L38)). `Δe ≥ 0`
  holds for any family of bipartitions of the true tree ([`Apples.deltaError_nonneg`](../../Apples/Benchmark/DeltaError.lean#L43)).
- **The Jukes–Cantor model** enters only through the proportion `¾ (1 − e^{−4d/3})` of differing
  sites at distance `d` ([`Apples.jcP`](../../Apples/Description/JukesCantor.lean#L24)), as Jukes and Cantor give it.

Corrected statements: Eq. (3) at the root (E4) and Eq. (S2) (E8).

Some Lean statements hold more generally than the paper states them: [`Apples.isMinOn_length_iff`](../../Apples/Algorithm/MinimumEvolution.lean#L27)
(the minimum evolution criterion), [`Apples.RootedTree.place_length`](../../Apples/Description/Placement.lean#L389) and
[`Apples.RootedTree.place_dist_node`](../../Apples/Description/Placement.lean#L312) do not need the backbone to be a tree, and
[`Apples.deltaError_nonneg`](../../Apples/Benchmark/DeltaError.lean#L43) holds for any family of bipartitions of the true tree.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 1, the pre-order traversal of Lemma 2 | Eq. (4), with the sum over the siblings of `u`, in constant time per node | Eq. (4) with the sum over the siblings taken as `S(a, b, p(u))` less the term of `u` ([`Apples.lemma2_eq4_parent`](../../Apples/Algorithm/Lemma2.lean#L203)), in [`Apples.rPass`](../../palomar/Apples/Challenge.lean#L260) | The paper's step is not constant time on trees of unbounded degree, and Theorem 1's `Θ(n)` fails with it on stars; with the sum taken from the parent's row, the traversal and Eq. (4) are the paper's | E6 |

Every other proof follows the paper's. The route check confirms that each proof uses the results
that the paper's proof cites, except the differences recorded, with their reasons, in
[`docs/Apples/route_differences.tsv`](route_differences.tsv).

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean): no result uses a result from prior work, and every declaration of the
library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| S'(0, u) = \|g(u)\| | [`Apples.S_zero_zero`](../../Apples/Description/Notation.lean#L465) | none |
| JC69 correction, p. 567 | [`Apples.printed_jc_neg`](../../Apples/Description/JukesCantor.lean#L44) | none |
| P induces T: lengths | [`Apples.RootedTree.place_dist_node`](../../Apples/Description/Placement.lean#L312) | none |
| P induces T: topology | [`Apples.RootedTree.place_clusters_restrict`](../../Apples/Description/Placement.lean#L442) | none |
| 2n − 3 placements (binary) | [`Apples.RootedTree.card_edges_of_binary`](../../Apples/Description/Counts.lean#L121) | none |
| At most 2n − 3 placements | [`Apples.RootedTree.card_edges_le`](../../Apples/Description/Counts.lean#L113) | none |
| Naive algorithm: LSPP | [`Apples.naive_val`](../../Apples/Algorithm/Naive.lean#L322) | none |
| Naive algorithm: Θ(n²) | [`Apples.naive_time`](../../Apples/Algorithm/Naive.lean#L414) | none |
| Thm 1 | [`Apples.theorem1`](../../Apples/Algorithm/Theorem1.lean#L48) | none |
| Thm 1 needs phylogenetic trees | [`Apples.apples_time_pathTree`](../../Apples/Algorithm/DegreeTwo.lean#L98) | none |
| Lemma 2, Eq. (3) | [`Apples.lemma2_eq3`](../../Apples/Algorithm/Lemma2.lean#L101) | none |
| Lemma 2, Eq. (3), leaves | [`Apples.lemma2_eq3_leaf`](../../Apples/Algorithm/Lemma2.lean#L111) | none |
| Lemma 2, Eq. (3) at the root | [`Apples.lemma2_eq3_root_counterexample`](../../Apples/Algorithm/Lemma2.lean#L125) | none |
| Lemma 2, Eq. (4) | [`Apples.lemma2_eq4`](../../Apples/Algorithm/Lemma2.lean#L153) | none |
| Lemma 2, Eq. (4), base | [`Apples.lemma2_eq4_base`](../../Apples/Algorithm/Lemma2.lean#L187) | none |
| Lemma 2, sibling terms | [`Apples.sum_card_siblings_star`](../../Apples/Algorithm/Lemma2.lean#L324) | none |
| Lemma 2, time | [`Apples.lemma2_time`](../../Apples/Algorithm/Cost.lean#L166) | none |
| Lemma 2, Θ(b²n) | [`Apples.le_sPass_time`](../../Apples/Algorithm/Cost.lean#L125) | none |
| Eq. (S1) | [`Apples.Q_eq_S1`](../../Apples/Algorithm/Lemma3.lean#L42) | none |
| Lemma 3, Eq. (S2) | [`Apples.lemma3`](../../Apples/Algorithm/Lemma3.lean#L105) | none |
| Lemma 3, Eq. (S2) as printed | [`Apples.lemma3_printed_counterexample`](../../Apples/Algorithm/Lemma3.lean#L198) | none |
| Error in constant time | [`Apples.evalQ_spec`](../../Apples/Algorithm/Lemma3.lean#L141) | none |
| Lemma 4 | [`Apples.lemma4`](../../Apples/Algorithm/Lemma4.lean#L201) | none |
| Lemma 4, its computation read backwards | [`Apples.hasDerivAt_Q_line_of_normal`](../../Apples/Algorithm/Lemma4.lean#L221) | none |
| det H > 0 | [`Apples.det_pos`](../../Apples/Algorithm/Lemma4.lean#L254) | none |
| Unique solution iff full rank | [`Apples.existsUnique_iff_det_ne_zero`](../../Apples/Algorithm/Lemma4.lean#L378) | none |
| No solution iff δ ≤ 0: k = 0 | [`Apples.det_pos_of_k_eq_zero`](../../Apples/Algorithm/Lemma4.lean#L407) | none |
| No solution iff δ ≤ 0: k = 1, δ < 0 | [`Apples.det_ne_zero_of_neg`](../../Apples/Algorithm/Lemma4.lean#L423) | none |
| Zero-distance rule, k = 0 | [`Apples.zero_rule_counterexample`](../../Apples/Algorithm/Lemma4.lean#L437) | none |
| Solution outside the constraints | [`Apples.solveEdge_counterexample`](../../Apples/Algorithm/Lemma5.lean#L308) | none |
| Lemma 5 | [`Apples.lemma5`](../../Apples/Algorithm/Lemma5.lean#L210) | none |
| Lemma 5, eigenvalues | [`Apples.det_hessian_sub`](../../Apples/Algorithm/Lemma5.lean#L150) | none |
| Optimal boundary points | [`Apples.mem_boundary_of_isMinOn_box`](../../Apples/Algorithm/Lemma5.lean#L369) | none |
| Optimal boundary points: procedure | [`Apples.isMinOn_solveEdgeBox`](../../Apples/Algorithm/Lemma5.lean#L491) | none |
| ME is argmin x₁ | [`Apples.isMinOn_length_iff`](../../Apples/Algorithm/MinimumEvolution.lean#L27) | none |
| Hybrid: O(n log log n) | [`Apples.hybrid_selection_time`](../../Apples/Algorithm/Hybrid.lean#L197) | none |
| Eq. (6): Δe ≥ 0 | [`Apples.deltaError_nonneg`](../../Apples/Benchmark/DeltaError.lean#L43) | none |
| De novo Δe > 0 | [`Apples.deltaError_denovo_pos`](../../Apples/Benchmark/DeltaError.lean#L110) | none |
| Fig. 3 | [`Apples.fig3_log`](../../Apples/Benchmark/Figures.lean#L21) | none |
| Fig. 4 | [`Apples.fig4_log`](../../Apples/Benchmark/Figures.lean#L25) | none |
| Fig. 4, error | [`Apples.fig4_log_error`](../../Apples/Benchmark/Figures.lean#L32) | none |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) finds that every proof uses the results that the paper's
proof cites, except the differences recorded, each with its reason, in
[`docs/Apples/route_differences.tsv`](route_differences.tsv): Theorem 1's use of Lemma 5 (E9), and steps that the paper leaves
implicit (Lemma 5's Hessian is that of Eq. (S1); the constraints use Lemmas 3 and 4; the delta error
uses that `P` induces `T`; the naive algorithm's count of edges goes through the count of nodes).
The departure of Section 7 changes no route: the sum over the siblings is taken from Eq. (3) at the
parent, inside Lemma 2.

## 9. Not formalized

- The experiments: the benchmarks, their data sets and every empirical comparison (pp. 569–576,
  Appendices 2 to 4).
- The claims that the paper takes from other works, which none of its proofs uses (Section 2): the
  NP-completeness of least-squares fitting (E1), the statistical consistency of corrected
  distances, the attribution of the weighting schemes, the costs of greedy algorithms that build a
  tree by placement (p. 566), FastTree-2's time and memory (p. 576), and the statements about Desper
  and Gascuel's algorithm in the Discussion (p. 576), which concern another method.
- The remark that a method's time "cannot theoretically be less than `O(k)` as all queries need to
  be read" (p. 574), about EPA-ng.
- The Discussion's remarks (p. 576) that APPLES "never uses pairwise distances among the backbone
  sequences", which the type of [`Apples.apples`](../../palomar/Apples/Challenge.lean#L302) shows (its inputs are the tree and the query's
  distances), and that "using tree distances is what allows us to develop a linear time
  algorithm", which is not a precise statement.

## 10. The paper in the literature

Searched on 2026-12-13, from 20:32 to 21:20 PST: OpenAlex (with its list of the works that cite the
paper), Semantic Scholar, Crossref, PubMed, Europe PMC, zbMATH Open, bioRxiv, arXiv, publishers'
pages, GitHub, the Lean Zulip archive, the Palomar registry and the Archive of Formal Proofs. The
paper was first posted on bioRxiv on 2018-11-23 (<https://doi.org/10.1101/475566>; versions 2 and 3
on 2019-03-27 and 2019-09-17) and published online on 2019-09-23. A work marked *abstract* was read
only in its abstract; every other work below was read in the parts that concern placement.

### Before the paper

- **Least-squares criteria.** Cavalli-Sforza and Edwards fit the branch lengths of a fixed tree by
  least squares and compare trees by the residual sum of squares
  ([Evolution 21:550–570, 1967](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x), the same
  article as the Am. J. Hum. Genet. printing that the paper cites). Fitch and Margoliash
  weight each squared difference by the inverse square of the distance, the paper's `k = 2`
  ([Science 155:279–284, 1967](https://doi.org/10.1126/science.155.3760.279)). Day proves that
  least-squares tree fitting is NP-complete
  ([Bull. Math. Biol. 49:461–467, 1987](https://doi.org/10.1007/BF02458863), *abstract*; E1).
- **Least squares on a fixed tree in low polynomial time.** Bryant and Waddell compute the OLS
  branch lengths of a tree with `N` leaves in `O(N²)`, the WLS lengths in `O(N³)` and the GLS
  lengths in `O(N⁴)`
  ([Mol. Biol. Evol. 15:1346–1359, 1998](https://doi.org/10.1093/oxfordjournals.molbev.a025863),
  *abstract*). They fit every branch to the full distance matrix and do not add a leaf. The paper
  does not cite them.
- **The paper's problem on one edge.** Makarenkov and Leclerc build a tree by adding leaves one at
  a time, with the lengths of the current tree held fixed
  ([J. Classif. 16:3–26, 1999](https://doi.org/10.1007/s003579900040); the algorithm is from
  Makarenkov's thesis of 1997). For an edge and a leaf to add, they minimize the weighted
  least-squares error of the leaf's distances, with any weights, over the pendant length `γ ≥ 0`
  and the distance `α` from a fixed leaf to the attachment point, between the ends of the edge
  (p. 8), and solve it from four sums over the leaves by examining the interior stationary point
  and the boundary cases (p. 9); they keep the best pair of a leaf and an edge (p. 10). With the
  fixed leaf the paper's leaf `1`, `γ = x₁` and `α = d(1, p(u)) + x₂`, this is
  the paper's problem on the edge `(p(u), u)` with its constraints, and the interior stationary
  point solves Eq. (5); neither paper states the correspondence, and it holds for the objective as
  expanded, not for the printed `μ₂`, whose sign is wrong on pp. 8 and 9. So the optimum on an edge
  of Lemma 4, with the boundary cases of Lemma 5's use, was known in 1999. The error of the optimum
  was not: the expansion on p. 8 deletes the term `Σ w_i k_i²`, which depends on the edge, and the
  four sums do not give it. The error in constant time (Lemma 3), the convexity (Lemma 5, which the
  1999 paper does not prove) and the computation of the sums for every edge of a given tree by two
  traversals (Lemma 2, and with it Theorem 1) are the paper's; the 1999 paper computes its sums
  for each edge from the leaves, `O(n)` each, or updates them while the tree grows, `O(n³)` for the
  whole construction (pp. 10–12). The paper does not cite this work.
- **Minimum evolution placement.** Desper and Gascuel insert a taxon by the OLS minimum evolution
  criterion in `O(k)` on a tree of `k` leaves, from averages of the distances among the backbone's
  taxa, refitting every branch and returning no pendant length
  ([J. Comput. Biol. 9:687–705, 2002](https://doi.org/10.1089/106652702761034136)). The paper's
  Discussion (p. 576) notes that on a given tree this needs a `Θ(n²)` precomputation from the
  distances among the backbone's sequences, unless it is shared by `Θ(n)` queries. PhyClass places
  metagenomic reads on a fixed reference tree by minimum evolution, from the distances among all
  the sequences ([BMC Genomics 16(Suppl 1):S13, 2015](https://doi.org/10.1186/1471-2164-16-S1-S13)):
  distance-based placement on a given backbone existed before the paper wrote that "no existing
  tool can perform distance-based placement of a query sequence on a given backbone" (p. 567). The
  paper does not cite it.
- **Robustness of insertion.** Shigezumi proves that the greedy balanced minimum evolution
  algorithm of Desper and Gascuel, which inserts the taxa one at a time, has the optimal robustness
  of neighbor joining (Atteson's radius of half the shortest edge) and that the greedy OLS version
  does not ([RIMS Kôkyûroku 1489:98–101, 2006](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1489-15.pdf)).
  Pardi, Guillemot and Gascuel study the robustness of minimum evolution methods, greedy insertion
  included, whose step inserts one taxon into the correct tree with errors on every distance
  ([Bull. Math. Biol. 72:1820–1839, 2010](https://doi.org/10.1007/s11538-010-9510-y)). The paper
  does not cite them.
- **Likelihood placement.** pplacer precomputes what each placement needs by two traversals of the
  tree, in time and memory "essentially linear" in the number of reference taxa
  ([BMC Bioinformatics 11:538, 2010](https://doi.org/10.1186/1471-2105-11-538)), the pattern of
  Lemma 2. EPA ([Syst. Biol. 60:291–302, 2011](https://doi.org/10.1093/sysbio/syr010), *abstract*)
  and EPA-ng ([Syst. Biol. 68:365–369, 2019](https://doi.org/10.1093/sysbio/syy054), *abstract*)
  also place by likelihood.

### Concurrent work

None found: no work of 2018 to 2020 states or solves the least-squares placement problem
independently of the paper. The placement methods of those years that do not build on it address
other criteria: RAPPAS places without alignment from phylo-k-mers
([Bioinformatics, 2019](https://doi.org/10.1093/bioinformatics/btz068), *abstract*),
and INSTRAL, from the same group, places on species trees by quartet scores
([Syst. Biol., 2020](https://doi.org/10.1093/sysbio/syz045), *abstract*).

### Since the paper

The works below were chosen from the lists of the works that cite the paper in OpenAlex and
Semantic Scholar, screened by their abstracts: those that restate, change, generalize or analyze
the least-squares placement problem were read. Those that only run or benchmark APPLES (App-SpaM,
PEWO, the review of Czech et al. 2022, the scalable likelihood methods) are left out, and so is
DIPPER, which builds trees by distance-based placement with the criterion of the least added
length ([Nat. Comput. Sci. 6:816–825, 2026](https://doi.org/10.1038/s43588-026-01015-8)).

- **APPLES-2** changes the objective: distances above a threshold get weight `0`, except those to
  the nearest taxa, the dynamic program runs on the backbone induced by the taxa whose distances
  are computed, and it adds the balanced minimum evolution weights `2^{−(1+τ_qi)}`, which depend on
  the placement ([Mol. Ecol. Resour. 22:1213–1227, 2022](https://doi.org/10.1111/1755-0998.13527);
  bioRxiv 2021-02-14). Its main text describes the dynamic program in words, without recurrences
  or proof. It also measures how the placement scales with the number of queries.
- **Double placement.** MISA places the two constituents of a mixed sample on two edges, an
  unweighted least-squares problem with nonlinear constraints solved numerically for each pair of
  edges ([Bioinformatics 36(Suppl 1):i335–i343, 2020](https://doi.org/10.1093/bioinformatics/btaa489)).
- **Uses of the placement.** Hasan et al. compute branch supports by solving the problem unchanged
  on bootstrap replicates ([Biology 11:1212, 2022](https://doi.org/10.3390/biology11081212)).
  DEPP ([Syst. Biol. 72:17–34, 2023](https://doi.org/10.1093/sysbio/syac031)), its ensemble version
  C-DEPP ([Bioinformatics 40:btae361, 2024](https://doi.org/10.1093/bioinformatics/btae361)), the
  hyperbolic embeddings of Jiang et al.
  ([Biology 11:1256, 2022](https://doi.org/10.3390/biology11091256)) and kf2vec
  ([Mol. Ecol. Resour. 25:e70055, 2025](https://doi.org/10.1111/1755-0998.70055)) learn distances
  and place them with APPLES-2.
- **Distances.** Balaban et al. estimate distances under a model with no strand bias from k-mers,
  genome skims included ([Bioinformatics Advances 2:vbac055, 2022](https://doi.org/10.1093/bioadv/vbac055)),
  a direction that the paper's Discussion proposes. krepp estimates read distances by maximum
  pseudo-likelihood and does not use least-squares placement, which "faces a subtle challenge …
  related to variable rates of evolution across the genome"
  ([Genome Biol. 27:108, 2026](https://doi.org/10.1186/s13059-026-03999-y)).
- **Mixtures on several edges.** DecoDiPhy places one mixture on several edges with abundances,
  and shows that the sources are identifiable only in part (preprint,
  [bioRxiv, 2026](https://doi.org/10.64898/2026.01.18.700179)). Tang, in the same model, claims an
  exact algorithm for the least number of sources that explain a distance profile within a
  tolerance, single-exponential in that number, W[1]-hardness when references are missing, and
  NP-completeness on restricted instances (preprint,
  [arXiv:2610.30776](https://arxiv.org/abs/2610.30776), 2026).
- **Corrections.** None found. Crossref records no erratum; the issues of the software's
  repository concern the software; no work read mentions a finding of Section 3, and none
  reprints Eqs. (3), (4) or (S2).

### Formalizations

None of the paper, of least-squares placement, or of the least-squares fitting of branch lengths
was found, in Lean or in another system. The nearest, none of which this formalization uses:
[atlas-lean](https://github.com/facebookresearch/atlas-lean) (neighbor joining, balanced minimum
evolution, Buneman's theorem, the weighted least-squares dating of LSD, and Propositions 1 and 2 and
Corollary 3 of MISA), [lean4phylo](https://github.com/chaoszhang/lean4phylo) (the relation between
balanced minimum evolution and weighted least squares, with its general case stated as a
hypothesis), [formal-papers](https://github.com/google-deepmind/formal-papers) (Buneman's theorem,
Pauplin's formula), [pnp](https://github.com/joshlf/pnp) (the fitting of tree metrics in the `ℓ∞`,
`ℓ₁` and `ℓp` norms), the ACL2 books
[TASPI](https://github.com/acl2/acl2/tree/main/books/projects/taspi) (tree formats, consensus,
parsimony scores) and Filali's mechanization of phylogenetic trees in Isabelle/HOL (VERIFY 2007).
The Palomar registry and the Archive of Formal Proofs have no entry on placement or on least
squares on trees.

## 11. What's next

### Open directions

- **The paper's own questions** (Discussion, p. 576) are experimental: combining APPLES with other
  alignment-free distances, computing log-det or GTR distances from genome skims, scaling to many
  queries, and estimating model parameters on the backbone, or distances simultaneously. None is a
  mathematical statement, and later work has taken up several (Section 10: APPLES-2 for the number
  of queries, DEPP and kf2vec for learned distances, Balaban et al. 2022 for distances from
  genome skims).
- **Accuracy under noisy distances.** With exact tree distances the least-squares placement has
  error `0` at the true placement, which is then optimal; how far the distances may be from tree
  distances before the optimal edge changes, as a function of the shortest edge and of the weights
  `δ^{−k}`, is not studied in the paper. The robustness of the insertion step of greedy minimum
  evolution is known, with errors on every distance (Shigezumi 2006; Pardi, Guillemot and Gascuel
  2010; Section 10); for the paper's criteria, with an exact backbone and errors on the query's
  distances only, nothing was found.
- **Consistency from sequences.** For distances corrected under a model (the paper's JC69, E2), the
  sequence length that makes the least-squares placement correct with high probability. Such
  lengths are known for distance methods that reconstruct a tree from short distances (Roch,
  [Science 327:1376–1379, 2010](https://doi.org/10.1126/science.1182300)) or build it by
  constrained insertion (Zhang, Rao and Warnow,
  [Algorithms Mol. Biol. 14:2, 2019](https://doi.org/10.1186/s13015-019-0136-9)), not for the
  criteria of the paper.
- **Many queries.** The paper places each query independently. Placing several queries jointly,
  with each one able to attach to the others' edges, is a least-squares fitting problem whose
  complexity the paper does not address; Day's NP-completeness of least-squares fitting (E1) is
  the starting point for its hardness.

### Simpler proofs

- **The optimum on an edge, without calculus.** The corrected Eq. (S2) (E8) gives, at the
  solution `x̂` of Eq. (5),
  `Q(y) − Q(x̂) = R'((y₁ − x̂₁) + (y₂ − x̂₂))² + S'((y₁ − x̂₁) − (y₂ − x̂₂))²`. When `R'` and `S'` are
  positive (`k = 0`, or every `δ_qi > 0`), this shows at once that a minimizer exists, that it is
  unique and that it is the solution of Eq. (5): it would replace the derivatives of Lemma 4 and
  the convexity of Lemma 5 for the unconstrained problem. Checked in Lean
  ([`Apples.Q_sub_Q_of_normal`](../../Apples/Algorithm/Lemma4.lean#L295), and the existence of a minimizer by compactness from it,
  [`Apples.exists_isMin_Q`](../../Apples/Algorithm/Lemma4.lean#L322)); the formal proofs follow the paper through Lemmas 4 and 5.
- **Convexity without the Hessian.** By Eq. (S1), `Q(P(u, x₁, x₂))` is a sum of nonnegative
  multiples of squares of affine functions of `(x₁, x₂)`, each convex: Lemma 5 needs no Hessian. On
  paper only; the formalization follows the paper's argument through the Hessian.
- **Eq. (4) from the parent's row.** The sum over the siblings in Eq. (4) is `S(a, b, p(u))` less
  the term of `u`, which gives Lemma 2's recursions in constant time per node on every tree.
  Checked in Lean ([`Apples.lemma2_eq4_parent`](../../Apples/Algorithm/Lemma2.lean#L203)), and used by the program (Section 7).
- **The hybrid selection in linear time.** The `⌈log₂ n⌉` smallest errors are found in `O(n)`
  comparisons by linear-time selection and a sort of the values selected (E5). On paper only.

### The formalization

- [`Apples/Basic/`](../../Apples/Basic) holds [`Finset.sum_symmDiff`](../../Apples/Basic/Algebra/BigOperators/SymmDiff.lean#L21) and [`Matrix.PosSemidef.convexOn_quadratic`](../../Apples/Basic/Analysis/Convex/Quadratic.lean#L21), which
  depend only on Mathlib and could be contributed to it ([`Apples/Basic/README.md`](../../Apples/Basic/README.md)).
- The rooted trees given by parents ([`Apples.RootedTree`](../../palomar/Apples/Challenge.lean#L70)) are a representation that the papers on
  placement share; with a bridge to the split families of lean4-phylogenetics
  (`Phylogenetics.IsUnrootedTree`), they could move to the library of the placement papers.
- The cost semantics is CSLib's time monad ([`Apples.Run.toTimeM`](../../Apples/Algorithm/CostModel.lean#L29)); the costs of folds
  ([`Apples/Algorithm/RunLemmas.lean`](../../Apples/Algorithm/RunLemmas.lean)) could be contributed to CSLib.
- The Jukes–Cantor proportion of differing sites is taken as Jukes and Cantor give it
  ([`Apples.jcP`](../../Apples/Description/JukesCantor.lean#L24)); deriving it from the model's rate matrix belongs to the collection's sequence
  models.
- The minimum evolution insertion of Desper and Gascuel (2002), which the paper compares with
  its own, the stepwise addition of Makarenkov and Leclerc (1999), whose problem on one edge is the
  paper's (Section 10), and the divide-and-conquer placement of APPLES-2 are natural next
  formalizations.
