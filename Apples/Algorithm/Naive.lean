module

public import Apples.Algorithm.Cost

/-! # The naive algorithm in `Θ(n²)`

The paper's remark before Theorem 1 (`txt:naive`): "A naive algorithm can accomplish this in
`Θ(n²)` running time by optimizing Eq. 2 for each of the `2n − 3` branches." The program `naive`
optimizes each edge from scratch: it computes the distances from `u` and from `p(u)` to every node
by a traversal, sums the terms of Eq. (2) over the leaves to get the values `S(a, b, u)` and
`R(a, b, u)` that the optimum on the edge needs, and solves Eq. (5) (`solveEdge`). Each edge costs
`Θ(N)` operations, and there are `N - 1` edges: `Θ(n²)` on a phylogenetic tree with `n` leaves
(`naive_time`). It returns an optimal placement, as `apples` does (`naive_val`).

The cost model is that of `apples` (`Apples.Defs`).

## Main results

* `distancesFrom`, `distancesFrom_val`: the distances from a node, and the nodes below it, by a
  traversal from the root.
* `naive_val`: `naive` solves LSPP.
* `naive_time`: it takes between `n (n - 1)` and `(2000 + 24k) n²` operations.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The distances from `u` to every node, and which nodes are below `u`. The distance from `u` to
the root is summed walking up from `u` (at most `N` steps); then, in pre-order, the distance to
`w` is that to `p(w)` less `l(w)` when `w` is on the path from `u` to the root, and plus `l(w)`
otherwise, and `w` is below `u` when it is `u` or its parent is below `u`. -/
def distancesFrom (T : RootedTree V) (ord : List V) (u : V) : Run ((V → ℝ) × (V → Prop)) := do
  alloc (2 * Fintype.card V)
  tick (2 * Fintype.card V)
  ord.reverse.foldlM (fun (D : (V → ℝ) × (V → Prop)) w => do
      tick 6
      if w = T.root then
        pure (Function.update D.1 w (T.dist u T.root), Function.update D.2 w (w = u))
      else if T.IsAncestor w u then
        pure (Function.update D.1 w (D.1 (T.parent w) - T.len w), Function.update D.2 w (w = u))
      else
        pure (Function.update D.1 w (D.1 (T.parent w) + T.len w),
          Function.update D.2 w (w = u ∨ D.2 (T.parent w))))
    (fun _ => 0, fun _ => False)

/-- The rows of `S` and `R` at `u`, summed over the leaves from the distances `Du` from `u` and
`Dp` from `p(u)` and the set `Bu` of the nodes below `u`. -/
def rowsFrom (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) (Du Dp : V → ℝ)
    (Bu : V → Prop) : Run ((ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)) := do
  alloc 18
  ord.foldlM (fun (r : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)) i => do
      tick 1
      if T.IsLeaf i then do
        tick (powCost [-(k : ℤ), 1 - k, 2 - k] + 9 * 4)
        if Bu i then pure (fun a b => r.1 a b + δ i ^ a * Du i ^ b, r.2)
        else pure (r.1, fun a b => r.2 a b + δ i ^ a * Dp i ^ b)
      else pure r)
    (fun _ _ => 0, fun _ _ => 0)

/-- **The naive algorithm**: each edge is optimized from scratch. -/
def naive (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) : Run (Option (V × ℝ × ℝ)) := do
  alloc 4
  let best ← ord.foldlM (fun (best : Option (V × ℝ × ℝ × ℝ)) u => do
      tick 1
      if u = T.root then pure best
      else do
        let Du ← distancesFrom T ord u
        let Dp ← distancesFrom T ord (T.parent u)
        let r ← rowsFrom T ord δ k Du.1 Dp.1 Du.2
        tick (solveCost + 2)
        let e := solveEdge k (T.len u) r.1 r.2
        pure (match best with
          | none => some (u, e)
          | some b => if e.2.2 < b.2.2.2 then some (u, e) else some b))
    none
  pure (best.map fun b => (b.1, b.2.1, b.2.2.1))

variable {T : RootedTree V}

/-- `distancesFrom` computes the distances from `u` and the nodes below `u`. -/
theorem distancesFrom_val (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (u : V) :
    (distancesFrom T ord u).val = (fun w => T.dist u w, fun w => T.IsAncestor u w) := by
  sorry

/-- **The naive algorithm solves LSPP.** -/
theorem naive_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) :
    ∃ u x₁ x₂, (naive T ord δ k).val = some (u, x₁, x₂) ∧ IsOptimal T δ k u x₁ x₂ := by
  sorry

/-- **The naive algorithm takes `Θ(n²)` time** (`txt:naive`): between `n (n - 1)` and
`(2000 + 24k) n²` operations on a phylogenetic tree with `n` leaves. -/
theorem naive_time (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    T.leaves.card * (T.leaves.card - 1) ≤ (naive T ord δ k).time ∧
      (naive T ord δ k).time ≤ (2000 + 24 * k) * T.leaves.card ^ 2 := by
  sorry

end Apples
