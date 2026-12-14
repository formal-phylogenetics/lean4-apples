module

public import Apples.Algorithm.Program
public import Apples.Description.Counts

/-! # The running time and the memory of the program

The costs of the program `apples` in the unit-cost semantics `Run` of `Apples.Defs`, exactly, as
functions of the number `N` of nodes. The traversals of Lemma 2 cost a constant per node, the
optimum on an edge and its error cost the constant `solveCost` (Lemmas 3 and 4), and the tables
hold `18 N` cells. With at most `2n - 2` nodes on a phylogenetic tree with `n` leaves
(`RootedTree.card_add_two_le`), both are `Θ(n)`.

**The proof of Lemma 2 says the dynamic program takes `Θ(bn)` time and memory**
(`prf:lem2-cost`), where `b` bounds the exponents. Its memory is `Θ(bn)`: a row has an entry for
each `b' ≤ b` (`sPass_space`). The time of this program, which evaluates the recursions as the paper
writes them, is `Θ(b²n)`: the entry `b'` of a row is a sum of `b' + 1` terms (`sPass_time`,
`le_sPass_time`). For `b ≤ 2` both are `Θ(n)`, which is what the lemma claims.

## Main results

* `sPass_time`, `sPass_space`, `rPass_time`, `rPass_space`: the costs of the two traversals.
* `le_sPass_time`: the post-order traversal takes at least `(N - 1) |as| (B + 1)²` operations.
* `lemma2_time`: the two traversals of Lemma 2 take `Θ(n)` time.
* `apples_time`, `apples_space`: the costs of the program.
* `powCost_le`: the powers cost at most `3k + 6`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

theorem sPass_time (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) :
    (sPass T δ as B ord).time =
      Fintype.card V * (2 + rowCost as B (fun _ => 1) + powCost as) + Fintype.card V +
        (Fintype.card V - 1) * (2 + rowCost as B (fun b => transferCost b + 3)) := by
  sorry

theorem sPass_space (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V) :
    (sPass T δ as B ord).space = Fintype.card V * (as.length * (B + 1)) := by
  sorry

/-- **The time of the dynamic program grows with the square of `B`** (`prf:lem2-cost`). -/
theorem le_sPass_time (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) :
    (Fintype.card V - 1) * as.length * (B + 1) ^ 2 ≤ (sPass T δ as B ord).time := by
  sorry

theorem rPass_time (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (as : List ℤ) (B : ℕ) (Stab : V → ℤ → ℕ → ℝ) :
    (rPass T δ as B ord Stab).time =
      3 * Fintype.card V + (1 + rowCost as B (fun _ => 1) + powCost as) +
        (Fintype.card V - 2) * (2 + rowCost as B (fun b => 2 * transferCost b + 4)) := by
  sorry

theorem rPass_space (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V)
    (Stab : V → ℤ → ℕ → ℝ) :
    (rPass T δ as B ord Stab).space = Fintype.card V * (as.length * (B + 1)) := by
  sorry

/-- The powers `δ^a`, `a ∈ {-k, 1 - k, 2 - k}`, cost at most `3k + 6` operations. -/
theorem powCost_le (k : ℕ) : powCost [-(k : ℤ), 1 - k, 2 - k] ≤ 3 * k + 6 := by
  sorry

/-- **Lemma 2, the time** (`lem:2`): the two traversals compute the rows of `S` and `R` for
`a ∈ {-k, 1 - k, 2 - k}` and `b ≤ 2` with between `n` and `(720 + 6k) n` operations on a
phylogenetic tree with `n` leaves. -/
theorem lemma2_time (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    let as : List ℤ := [-(k : ℤ), 1 - k, 2 - k]
    T.leaves.card ≤ (sPass T δ as 2 ord).time + (rPass T δ as 2 ord (sPass T δ as 2 ord).val).time ∧
      (sPass T δ as 2 ord).time + (rPass T δ as 2 ord (sPass T δ as 2 ord).val).time ≤
        (720 + 6 * k) * T.leaves.card := by
  sorry

/-- The time of `apples`: `N (436 + P) + P - 628` operations, where `P` is the cost of the powers. -/
theorem apples_time (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    (apples T ord δ k).time + 628 =
      Fintype.card V * (436 + powCost [-(k : ℤ), 1 - k, 2 - k]) + powCost [-(k : ℤ), 1 - k, 2 - k] := by
  sorry

/-- The memory of `apples`: the two tables of `9 N` cells each, and the best placement so far. -/
theorem apples_space (δ : V → ℝ) (k : ℕ) (ord : List V) :
    (apples T ord δ k).space = 18 * Fintype.card V + 4 := by
  sorry

end Apples
