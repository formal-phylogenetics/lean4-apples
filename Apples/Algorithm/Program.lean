module

public import Apples.Algorithm.Lemma2
public import Apples.Algorithm.Lemma4

/-! # The program of Theorem 1: what it computes

The program `apples` of `Apples.Defs` follows the proof of Theorem 1 (appendix, lines 807–815):
two traversals compute all `S(a, b, u)` and `R(a, b, u)` (Lemma 2); for each node `u` other than
the root, the optimum on the edge above it comes from Eq. (5) in constant time (Lemma 4) and its
error from Eq. (S2) (Lemma 3); the placement of least error is kept.

The post-order traversal adds the term of Eq. (3) of each node to its parent's row, once the node's
own row is complete. The pre-order traversal computes the row of `u` from that of `p(u)` by
Eq. (4), taking the sum over the siblings as the row of `p(u)` in `S` less the term of `u`
(`lemma2_eq4_parent`), in constant time per node on any tree.

## Main results

* `sPass_val`: the post-order traversal computes the rows `S(·, ·, u)` of every node other than the
  root.
* `rPass_val`: the pre-order traversal computes the rows `R(·, ·, u)`.
* `apples_val`: `apples` returns an optimal placement (`IsOptimal`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- The run of a fold over a list in the cost semantics returns the fold of the results. -/
theorem val_foldlM {α β : Type} (f : β → α → Run β) (l : List α) (b : β) :
    (l.foldlM f b).val = l.foldl (fun b a => (f b a).val) b := by
  sorry

/-- **The post-order traversal** computes the row `S(·, ·, u)` of every node `u` other than the
root. -/
theorem sPass_val (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) {u : V} (hu : u ≠ T.root) :
    (sPass T δ as B ord).val u = fun a b => S T δ a b u := by
  sorry

/-- **The pre-order traversal** computes the row `R(·, ·, u)` of every node `u` other than the
root, from a table that holds the rows of `S` at the nodes other than the root. -/
theorem rPass_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) {Stab : V → ℤ → ℕ → ℝ}
    (hS : ∀ v, v ≠ T.root → Stab v = fun a b => S T δ a b v) {u : V} (hu : u ≠ T.root) :
    (rPass T δ as B ord Stab).val u = fun a b => R T δ a b u := by
  sorry

/-- **`apples` solves LSPP**: it returns an optimal placement. -/
theorem apples_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) :
    ∃ u x₁ x₂, (apples T ord δ k).val = some (u, x₁, x₂) ∧ IsOptimal T δ k u x₁ x₂ := by
  sorry

end Apples
