module

public import Apples.Algorithm.Cost

/-! # Theorem 1: least-squares placement in linear time and memory

The paper's Theorem 1 (`thm:1`): "The LSPP problem can be solved with `Θ(n)` running time and
memory." Its proof (appendix, lines 807–815) computes all `S(a, b, u)` and `R(a, b, u)` by two
traversals (Lemma 2), optimizes `Q(P(u, x₁, x₂))` on each edge in constant time (Lemma 4),
computes the error of that optimum in constant time (Lemma 3), and keeps the best. The program
`apples` of `Apples.Defs` does that; `apples_val` shows that it solves LSPP, and `apples_time`,
`apples_space` give its costs.

The proof says "each node is processed in linear time" (line 812); it is processed in constant
time, which is what the conclusion, linear time in all, needs.

The distances are assumed positive, as in the proof: the weights `δ_qi^{-k}` are not defined at
`δ_qi = 0` for `k ≥ 1`, and the paper handles a zero distance by placing `q` at the leaf `i`
(`RootedTree.place_dist_self_leaf`). The tree is phylogenetic, with no node of degree two: on a
tree with nodes of degree two the number of nodes, and so the work, is not bounded by a function of
`n`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- **Theorem 1** (`thm:1`): on a phylogenetic tree with `n` leaves, rooted at its leaf `1` and
given in post-order, and for distances `δ_qi > 0`, `apples` returns an optimal placement with
between `n` and `(900 + 6k) n` operations and between `n` and `36 n` memory cells. -/
theorem theorem1 (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) :
    ∃ u x₁ x₂, (apples T ord δ k).val = some (u, x₁, x₂) ∧ u ≠ T.root ∧
      (∀ v, v ≠ T.root → ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k v y₁ y₂) ∧
      T.leaves.card ≤ (apples T ord δ k).time ∧
      (apples T ord δ k).time ≤ (900 + 6 * k) * T.leaves.card ∧
      T.leaves.card ≤ (apples T ord δ k).space ∧
      (apples T ord δ k).space ≤ 36 * T.leaves.card := by
  sorry

end Apples
