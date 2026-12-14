module

public import Apples.Algorithm.Cost
public import Apples.Algorithm.CostModel
public import Apples.Algorithm.DegreeTwo
public import Apples.Algorithm.Hybrid
public import Apples.Algorithm.Lemma2
public import Apples.Algorithm.Lemma3
public import Apples.Algorithm.Lemma4
public import Apples.Algorithm.Lemma5
public import Apples.Algorithm.MinimumEvolution
public import Apples.Algorithm.Naive
public import Apples.Algorithm.Program
public import Apples.Algorithm.RunLemmas
public import Apples.Algorithm.Theorem1
public import Apples.Basic.Algebra.BigOperators.SymmDiff
public import Apples.Basic.Analysis.Convex.Quadratic
public import Apples.Benchmark.DeltaError
public import Apples.Benchmark.Figures
public import Apples.Defs
public import Apples.Description.Counts
public import Apples.Description.JukesCantor
public import Apples.Description.Notation
public import Apples.Description.Placement

/-! # APPLES (Balaban, Sarmashghi, Mirarab 2020): the proofs of the statements of record

Restates each theorem of `Apples.Challenge` word for word, in the namespace
`ApplesChallenge`,
and proves it from the library (formalize-math-paper, Phase 6). It is the entry point of the
library. -/

@[expose] public noncomputable section

open Finset
open scoped Classical symmDiff

namespace ApplesChallenge

open Apples Apples.RootedTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The length of the path from a node to its parent is the length of the edge between them. -/
theorem dist_parent (T : RootedTree V) (hT : T.IsTree) (u : V) (hu : u ≠ T.root) :
    T.dist u (T.parent u) = T.len u := by
  exact RootedTree.dist_parent hT hu

/-- Distances add along a path towards the root: if `v` is on the path from `u` to the root, and
`w` on the path from `v` to the root, then `d_uw = d_uv + d_vw`. -/
theorem dist_add_of_isAncestor (T : RootedTree V) (hT : T.IsTree) {u v w : V}
    (hvu : T.IsAncestor v u) (hwv : T.IsAncestor w v) :
    T.dist u w = T.dist u v + T.dist v w := by
  exact RootedTree.dist_add_of_isAncestor hvu hwv

/-- The placement tree `P(u, x₁, x₂)` is a tree rooted at the leaf `1`. -/
theorem place_isRootedAtLeaf (T : RootedTree V) (hT : T.IsRootedAtLeaf) (u : V) (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) : (T.place u x₁ x₂).IsRootedAtLeaf := by
  exact RootedTree.place_isRootedAtLeaf hT hu

/-- **Eq. (S1)**: the distance in `P(u, x₁, x₂)` from the query to a leaf `i` is
`x₁ + (l(u) - x₂) + d_ui` for `i ∈ g(u)`, and `x₁ + x₂ + d_{p(u)i}` otherwise. -/
theorem place_dist (T : RootedTree V) (hT : T.IsTree) (u : V) (hu : u ≠ T.root) (x₁ x₂ : ℝ)
    (i : V) (hi : i ∈ T.leaves) :
    (T.place u x₁ x₂).dist .q (.node i) =
      if i ∈ T.below u then x₁ + (T.len u - x₂) + T.dist u i
      else x₁ + x₂ + T.dist (T.parent u) i := by
  exact RootedTree.place_dist hT hu hi

/-- **Lemma 2, Eq. (3)**: `S(a, b, u) = Σ_{j=0}^{b} Σ_{v ∈ c(u)} l(v)^j C(b, j) S(a, b - j, v)`
at every node `u` that is not a leaf, and at the root for `b ≥ 1`. -/
theorem lemma2_eq3 (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V)
    (hu : ¬ T.IsLeaf u ∨ (u = T.root ∧ b ≠ 0)) :
    S T δ a b u = ∑ j ∈ range (b + 1), ∑ v ∈ T.children u,
      T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v := by
  exact Apples.lemma2_eq3 hT δ a b u hu

/-- **Lemma 2, Eq. (3), the boundary**: at a leaf `u` other than the root, `S(a, 0, u) = δ_qu^a`
and `S(a, b, u) = 0` for `b ≥ 1`. -/
theorem lemma2_eq3_leaf (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (u : V)
    (hu : T.IsLeaf u) (hur : u ≠ T.root) :
    S T δ a 0 u = δ u ^ a ∧ ∀ b : ℕ, S T δ a (b + 1) u = 0 := by
  exact Apples.lemma2_eq3_leaf hT δ a u hu hur

/-- **Lemma 2, Eq. (4)**: for `u ∉ {1, 1'}`,
`R(a, b, u) = Σ_{j=0}^{b} (l(p(u))^j C(b, j) R(a, b - j, p(u)) + Σ_{v ∈ sib(u)} l(v)^j C(b, j) S(a, b - j, v))`,
where the siblings of `u` are the children of `p(u)` other than `u`. -/
theorem lemma2_eq4 (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V)
    (hu : u ≠ T.root) (hpu : T.parent u ≠ T.root) :
    R T δ a b u = ∑ j ∈ range (b + 1),
      (T.len (T.parent u) ^ j * (b.choose j : ℝ) * R T δ a (b - j) (T.parent u) +
        ∑ v ∈ T.children (T.parent u) \ {u}, T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v) := by
  exact Apples.lemma2_eq4 hT δ a b u hu hpu

/-- **Lemma 2, Eq. (4), the boundary**: at the child `1'` of the root, `R(a, 0, 1') = δ_q1^a` and
`R(a, b, 1') = 0` for `b ≥ 1`. -/
theorem lemma2_eq4_base (T : RootedTree V) (hT : T.IsRootedAtLeaf) (δ : V → ℝ) (a : ℤ) (u : V)
    (hu : u ≠ T.root) (hpu : T.parent u = T.root) :
    R T δ a 0 u = δ T.root ^ a ∧ ∀ b : ℕ, R T δ a (b + 1) u = 0 := by
  exact Apples.lemma2_eq4_base hT δ a u hu hpu

/-- **Lemma 3, Eq. (S2)**: the error of `P(u, x₁, x₂)` from the values of `S(·, ·, u)`,
`R(·, ·, u)` and `l(u)`, with `-k ≤ a ≤ 2 - k` and `0 ≤ b ≤ 2`. -/
theorem lemma3 (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) (u : V) (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    Q T δ k u x₁ x₂ =
      R T δ (2 - k) 0 u + S T δ (2 - k) 0 u + R T δ (-k) 2 u + S T δ (-k) 2 u
        + 2 * (x₁ + x₂) * (R T δ (-k) 1 u - R T δ (1 - k) 0 u)
        + 2 * (x₁ + T.len u - x₂) * (S T δ (-k) 1 u - S T δ (1 - k) 0 u)
        + (x₁ + x₂) ^ 2 * R T δ (-k) 0 u + (x₁ + T.len u - x₂) ^ 2 * S T δ (-k) 0 u
        - 2 * R T δ (1 - k) 1 u - 2 * S T δ (1 - k) 1 u := by
  exact Apples.lemma3 hT δ k hδ hu x₁ x₂

/-- **Lemma 4, Eq. (5)**: if `(x̂₁, x̂₂)` minimizes `Q(P(u, x₁, x₂))` over all reals, then
`[R' + S', R' - S'; R' - S', R' + S'] (x̂₁, x̂₂) = (R'(1-k) + S'(1-k) - l(u) S' - R(-k,1) - S(-k,1),
R'(1-k) - S'(1-k) + l(u) S' - R(-k,1) + S(-k,1))`, where `R' = R'(-k, u)` and `S' = S'(-k, u)`. -/
theorem lemma4 (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) (u : V) (hu : u ≠ T.root) (x₁ x₂ : ℝ)
    (hmin : ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k u y₁ y₂) :
    (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u ∧
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u := by
  exact Apples.lemma4 hT δ k hδ hu hmin

/-- **Lemma 5**: `Q(P(u, x₁, x₂))` is a convex function of `(x₁, x₂)`. -/
theorem lemma5 (T : RootedTree V) (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 ≤ δ i)
    (k : ℕ) (u : V) (hu : u ≠ T.root) :
    ConvexOn ℝ Set.univ fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  exact Apples.lemma5 hT δ hδ k hu

/-- **Theorem 1**: the least-squares placement problem is solved in `Θ(n)` time and memory. On a
phylogenetic tree rooted at its leaf `1`, given in post-order, with `n` leaves, when `k = 0` or all
distances `δ_qi > 0`, the program `apples` returns a placement `(u, x₁, x₂)` of least error among all
placements, performs between `n` and `(900 + 6k) n` elementary operations and allocates between
`n` and `36 n` memory cells. -/
theorem theorem1 (T : RootedTree V) (hT : T.IsPhylogenetic) (ord : List V)
    (hord : IsPostorder T ord) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) :
    ∃ u x₁ x₂, (apples T ord δ k).val = some (u, x₁, x₂) ∧ u ≠ T.root ∧
      (∀ v, v ≠ T.root → ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k v y₁ y₂) ∧
      T.leaves.card ≤ (apples T ord δ k).time ∧
      (apples T ord δ k).time ≤ (900 + 6 * k) * T.leaves.card ∧
      T.leaves.card ≤ (apples T ord δ k).space ∧
      (apples T ord δ k).space ≤ 36 * T.leaves.card := by
  exact Apples.theorem1 hT hord δ k hδ

end ApplesChallenge
