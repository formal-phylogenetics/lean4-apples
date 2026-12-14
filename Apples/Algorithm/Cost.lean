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

/-! ### Sums over the nodes -/

omit [DecidableEq V] in
/-- A sum over a post-order is a sum over the nodes: it lists each node once. -/
private theorem prog_sum_ord {ord : List V} (hord : IsPostorder T ord) (c : V → ℕ) :
    (ord.map c).sum = ∑ u, c u := by
  rw [← List.sum_toFinset c hord.1]
  congr 1
  ext v
  simp [hord.2.1 v]

/-- The nodes other than the root, each with the cost `c`. -/
private theorem prog_sum_ite_root (c : ℕ) :
    ∑ u : V, (if u = T.root then 0 else c) = (Fintype.card V - 1) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- The child `1'` of the root, with the cost `c₃`, and the nodes other than the root and `1'`,
each with the cost `c₄`. -/
private theorem prog_sum_ite_rPass (hT : T.IsRootedAtLeaf) (c₃ c₄ : ℕ) :
    ∑ u : V, (if u = T.root then 0 else if T.parent u = T.root then c₃ else c₄) =
      c₃ + (Fintype.card V - 2) * c₄ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.filter_filter, Finset.filter_filter]
  have h1 : (univ.filter fun u => ¬u = T.root ∧ T.parent u = T.root).card = 1 := hT.2
  have h2 := Finset.card_filter_add_card_filter_not (s := univ.filter fun u => ¬u = T.root)
    (fun u => T.parent u = T.root)
  rw [Finset.filter_filter, Finset.filter_filter, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h1] at h2
  rw [h1, one_mul, show (univ.filter fun u => ¬u = T.root ∧ ¬T.parent u = T.root).card =
    Fintype.card V - 2 by omega]

/-- The entries of a row cost at least `(B + 1)²`: the entry `b` costs `5 (b + 1) + 3 ≥ 2b + 1`. -/
private theorem prog_sq_le_sum (B : ℕ) :
    (B + 1) ^ 2 ≤ ∑ b ∈ range (B + 1), (transferCost b + 3) := by
  induction B with
  | zero => simp [transferCost]
  | succ B ih =>
    rw [Finset.sum_range_succ, transferCost]
    nlinarith

/-! The costs of the rows for `a ∈ {-k, 1 - k, 2 - k}` and `b ≤ 2`: writing their `9` entries,
an entry of Eq. (3), and an entry of Eq. (4). -/

private theorem prog_rowCost_one (k : ℕ) :
    rowCost [-(k : ℤ), 1 - k, 2 - k] 2 (fun _ => 1) = 9 := by
  simp [rowCost]

private theorem prog_rowCost_S (k : ℕ) :
    rowCost [-(k : ℤ), 1 - k, 2 - k] 2 (fun b => transferCost b + 3) = 117 := by
  simp [rowCost, transferCost, Finset.sum_range_succ]

private theorem prog_rowCost_R (k : ℕ) :
    rowCost [-(k : ℤ), 1 - k, 2 - k] 2 (fun b => 2 * transferCost b + 4) = 216 := by
  simp [rowCost, transferCost, Finset.sum_range_succ]

/-! ### The costs -/

theorem sPass_time (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) :
    (sPass T δ as B ord).time =
      Fintype.card V * (2 + rowCost as B (fun _ => 1) + powCost as) + Fintype.card V +
        (Fintype.card V - 1) * (2 + rowCost as B (fun b => transferCost b + 3)) := by
  simp only [sPass, Run.time_bind, Run.time_alloc, zero_add]
  rw [Run.time_foldlM_of_const _ (fun _ => 2 + rowCost as B (fun _ => 1) + powCost as) ?_,
    Run.time_foldlM_of_const _
      (fun u => 1 + if u = T.root then 0 else 2 + rowCost as B fun b => transferCost b + 3) ?_,
    prog_sum_ord hord, prog_sum_ord hord]
  · simp only [Finset.sum_add_distrib, prog_sum_ite_root, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    ring
  · intro S u
    split_ifs <;> rfl
  · intro S u
    rfl

theorem sPass_space (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V) :
    (sPass T δ as B ord).space = Fintype.card V * (as.length * (B + 1)) := by
  simp only [sPass, Run.space_bind, Run.space_alloc]
  rw [Run.space_foldlM_of_const _ (fun _ => 0) ?_, Run.space_foldlM_of_const _ (fun _ => 0) ?_]
  · simp
  · intro S u
    split_ifs <;> rfl
  · intro S u
    rfl

/-- **The time of the dynamic program grows with the square of `B`** (`prf:lem2-cost`). -/
theorem le_sPass_time (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) :
    (Fintype.card V - 1) * as.length * (B + 1) ^ 2 ≤ (sPass T δ as B ord).time := by
  rw [sPass_time hT hord]
  have h : as.length * (B + 1) ^ 2 ≤ 2 + rowCost as B fun b => transferCost b + 3 :=
    (Nat.mul_le_mul_left _ (prog_sq_le_sum B)).trans (Nat.le_add_left _ _)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)

theorem rPass_time (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (as : List ℤ) (B : ℕ) (Stab : V → ℤ → ℕ → ℝ) :
    (rPass T δ as B ord Stab).time =
      3 * Fintype.card V + (1 + rowCost as B (fun _ => 1) + powCost as) +
        (Fintype.card V - 2) * (2 + rowCost as B (fun b => 2 * transferCost b + 4)) := by
  simp only [rPass, Run.time_bind, Run.time_alloc, zero_add]
  rw [Run.time_foldrM_of_const _ (fun u => 3 + if u = T.root then 0 else
      if T.parent u = T.root then 1 + rowCost as B (fun _ => 1) + powCost as else
        2 + rowCost as B fun b => 2 * transferCost b + 4) ?_, prog_sum_ord hord]
  · rw [Finset.sum_add_distrib, prog_sum_ite_rPass hT, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  · intro u R
    split_ifs <;> rfl

theorem rPass_space (δ : V → ℝ) (as : List ℤ) (B : ℕ) (ord : List V)
    (Stab : V → ℤ → ℕ → ℝ) :
    (rPass T δ as B ord Stab).space = Fintype.card V * (as.length * (B + 1)) := by
  simp only [rPass, Run.space_bind, Run.space_alloc]
  rw [Run.space_foldrM_of_const _ (fun _ => 0) ?_]
  · simp
  · intro u R
    split_ifs <;> rfl

/-- The powers `δ^a`, `a ∈ {-k, 1 - k, 2 - k}`, cost at most `3k + 6` operations. -/
theorem powCost_le (k : ℕ) : powCost [-(k : ℤ), 1 - k, 2 - k] ≤ 3 * k + 6 := by
  simp only [powCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Lemma 2, the time** (`lem:2`): the two traversals compute the rows of `S` and `R` for
`a ∈ {-k, 1 - k, 2 - k}` and `b ≤ 2` with between `n` and `(720 + 6k) n` operations on a
phylogenetic tree with `n` leaves. -/
theorem lemma2_time (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    let as : List ℤ := [-(k : ℤ), 1 - k, 2 - k]
    T.leaves.card ≤ (sPass T δ as 2 ord).time + (rPass T δ as 2 ord (sPass T δ as 2 ord).val).time ∧
      (sPass T δ as 2 ord).time + (rPass T δ as 2 ord (sPass T δ as 2 ord).val).time ≤
        (720 + 6 * k) * T.leaves.card := by
  dsimp only
  rw [sPass_time hT.1.1 hord, rPass_time hT.1 hord, prog_rowCost_one, prog_rowCost_S,
    prog_rowCost_R]
  have hN := RootedTree.card_add_two_le hT
  have hn : T.leaves.card ≤ Fintype.card V := Finset.card_le_univ _
  have hP := powCost_le k
  generalize powCost [-(k : ℤ), 1 - k, 2 - k] = P at hP ⊢
  generalize T.leaves.card = n at hN hn ⊢
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card V = M + 2 := ⟨Fintype.card V - 2, by omega⟩
  rw [hM] at hN ⊢
  rw [show M + 2 - 1 = M + 1 by omega, show M + 2 - 2 = M by omega]
  have h1 := Nat.mul_le_mul_left M hP
  have h2 := Nat.mul_le_mul_left k hN
  constructor <;> nlinarith

/-- The time of `apples`: `N (436 + P) + P - 628` operations, where `P` is the cost of the powers. -/
theorem apples_time (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    (apples T ord δ k).time + 628 =
      Fintype.card V * (436 + powCost [-(k : ℤ), 1 - k, 2 - k]) + powCost [-(k : ℤ), 1 - k, 2 - k] := by
  simp only [apples, Run.time_bind, Run.time_alloc, Run.time_pure, zero_add, add_zero]
  rw [Run.time_foldlM_of_const _ (fun u => 1 + if u = T.root then 0 else solveCost + 3) ?_,
    prog_sum_ord hord, sPass_time hT.1 hord, rPass_time hT hord, prog_rowCost_one,
    prog_rowCost_S, prog_rowCost_R]
  · simp only [Finset.sum_add_distrib, prog_sum_ite_root, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, solveCost]
    have h2 := RootedTree.two_le_card_leaves hT
    have hn : T.leaves.card ≤ Fintype.card V := Finset.card_le_univ _
    obtain ⟨M, hM⟩ : ∃ M, Fintype.card V = M + 2 := ⟨Fintype.card V - 2, by omega⟩
    rw [hM, show M + 2 - 1 = M + 1 by omega, show M + 2 - 2 = M by omega]
    ring
  · intro best u
    split_ifs <;> rfl

/-- The memory of `apples`: the two tables of `9 N` cells each, and the best placement so far. -/
theorem apples_space (δ : V → ℝ) (k : ℕ) (ord : List V) :
    (apples T ord δ k).space = 18 * Fintype.card V + 4 := by
  simp only [apples, Run.space_bind, Run.space_alloc, Run.space_pure, add_zero]
  rw [Run.space_foldlM_of_const _ (fun _ => 0) ?_, sPass_space, rPass_space]
  · simp
    ring
  · intro best u
    split_ifs <;> rfl

end Apples
