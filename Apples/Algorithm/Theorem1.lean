module

public import Apples.Algorithm.Cost

/-! # Theorem 1: least-squares placement in linear time and memory

The paper's Theorem 1 (`thm:1`): "The LSPP problem can be solved with `Θ(n)` running time and
memory." Its proof (appendix, lines 807–815) computes all `S(a, b, u)` and `R(a, b, u)` by two
traversals (Lemma 2), optimizes `Q(P(u, x₁, x₂))` on each edge in constant time (Lemma 4),
computes the error of that optimum in constant time (Lemma 3), and keeps the best. That the
solution of Eq. (5) is the optimum, and not only a candidate for it, follows from Lemmas 4 and 5
(`isMinOn_solveEdge`); the proof cites Lemma 4 alone. The program
`apples` of `Apples.Defs` does that; `apples_val` shows that it solves LSPP, and `apples_time`,
`apples_space` give its costs.

The proof says "each node is processed in linear time" (line 812); it is processed in constant
time, which is what the conclusion, linear time in all, needs.

The weights `δ_qi^{-k}` are those of the paper: either `k = 0`, and all weights are `1`, or every
distance is positive; for `k ≥ 1` a weight is not defined at `δ_qi = 0`. The proof handles a zero
distance by placing `q` at the leaf `i` ("we make `q` sister to `i`", lines 814–815;
`RootedTree.place_dist_self_leaf`). For `k = 0`, where a zero distance is allowed, that placement
need not be optimal (`zero_rule_counterexample`), and the program does not use it: Eq. (5) has
one solution whatever the distances (`det_pos_of_k_eq_zero`). The tree is phylogenetic, with no
node of degree two: on a tree with nodes of degree two the number of nodes, and so the work, is
not bounded by a function of `n`.

The problem is the paper's LSPP, over all placements with any `x₁` and `x₂`, as the proof's use of
Lemma 4 reads it. The constraints `0 ≤ x₁`, `0 ≤ x₂ ≤ l(u)` are imposed after Lemma 5
(`Apples.solveEdgeBox`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- **Theorem 1** (`thm:1`): on a phylogenetic tree with `n` leaves, rooted at its leaf `1` and
given in post-order, with `k = 0` or all distances `δ_qi > 0`, `apples` returns an optimal
placement with between `n` and `(900 + 6k) n` operations and between `n` and `36 n` memory cells.

Departure from the paper (`apples_val`): the sum over the siblings in Eq. (4) is computed from the
parent's row of `S`. -/
theorem theorem1 (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) :
    ∃ u x₁ x₂, (apples T ord δ k).val = some (u, x₁, x₂) ∧ u ≠ T.root ∧
      (∀ v, v ≠ T.root → ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k v y₁ y₂) ∧
      T.leaves.card ≤ (apples T ord δ k).time ∧
      (apples T ord δ k).time ≤ (900 + 6 * k) * T.leaves.card ∧
      T.leaves.card ≤ (apples T ord δ k).space ∧
      (apples T ord δ k).space ≤ 36 * T.leaves.card := by
  obtain ⟨u, x₁, x₂, hval, hu, hopt⟩ := apples_val hT.1 hord δ k hδ
  have ht := apples_time hT.1 hord δ k
  have hs := apples_space (T := T) δ k ord
  have hP := powCost_le k
  have hN := RootedTree.card_add_two_le hT
  have hn : T.leaves.card ≤ Fintype.card V := Finset.card_le_univ _
  have h1 := Nat.mul_le_mul_left (Fintype.card V) hP
  have h2 := Nat.mul_le_mul_left k hN
  refine ⟨u, x₁, x₂, hval, hu, hopt, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · omega
  · omega

end Apples
