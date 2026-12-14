module

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Data.Nat.Log

/-! # The hybrid criterion: selecting the `log₂ n` best edges

The paper's paragraph *Hybrid* (`txt:hybrid`): after computing `x₁`, `x₂` and the error `Q` on
every edge, APPLES-HYBRID "first select[s] the top `log₂(n)` edges with minimum `Q(P(u, x₁, x₂))`
values (this requires `Θ(n log log n)` time)", and places the query on the one of these with the
least `x₁` (the minimum evolution criterion).

The paper does not say how the edges are selected; its "requires `Θ(n log log n)` time" is read as
the cost of its selection, a bound from above. As a bound from below on the task it would be false:
the `m` smallest of `N` values can be found in `O(N)` comparisons by linear-time selection
followed by sorting `m` values, which is `O(N)` for `m = ⌈log₂ N⌉`. The selection here
(`smallest`) reads the values in blocks of `m`: it sorts each block by merge sort and merges it
with the `m` smallest
values so far, keeping the first `m`. With CSLib's merge sort, whose comparisons are counted, it
takes at most `(N + m)(⌈log₂ m⌉ + 2)` comparisons on `N` values (`smallest_time`): for the at most
`2n` edges of a tree with `n` leaves and `m = ⌈log₂ n⌉`, `O(n log log n)` comparisons
(`hybrid_selection_time`). The cost counted is the number of comparisons, as in CSLib's merge sort,
whose time monad `TimeM` is the semantics of `Apples.Run` (`Apples/Algorithm/CostModel.lean`).
The values are compared as pairs (error, position of the edge), lexicographically, so that ties
are broken by position.

## Main results

* `smallest`, `smallest_ret`: the `m` smallest elements of a list, in order.
* `smallest_time`: at most `(N + m)(⌈log₂ m⌉ + 2)` comparisons.
* `hybrid_selection_time`: `O(n log log n)` comparisons for the `⌈log₂ n⌉` best of `2n` edges.
-/

@[expose] public section

namespace Apples

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

variable {α : Type} [LinearOrder α]

/-- The `m` smallest of `acc` and `xs`, given `acc` sorted: the next block of `m` elements of `xs`
is sorted and merged with `acc`, and the first `m` are kept. -/
def smallestAux (m : ℕ) (hm : 0 < m) (acc : List α) (xs : List α) : TimeM ℕ (List α) :=
  if _h_nil : xs = [] then pure acc
  else do
    let block ← mergeSort (xs.take m)
    let merged ← merge acc block
    smallestAux m hm (merged.take m) (xs.drop m)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have : 0 < xs.length := List.length_pos_of_ne_nil _h_nil
  omega

/-- The `m` smallest elements of `xs`, in increasing order, by blocks of `m`. -/
def smallest (m : ℕ) (hm : 0 < m) (xs : List α) : TimeM ℕ (List α) := smallestAux m hm [] xs

/-- Merge sort of `l`, for the order `≤`, is sorted. -/
private theorem hyb_sorted (l : List α) :
    (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) l

/-- Two sorted lists with the same elements, counted with multiplicity, are equal. -/
private theorem hyb_eq_of_perm {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· ≤ ·))
    (h₂ : l₂.Pairwise (· ≤ ·)) (h : l₁.Perm l₂) : l₁ = l₂ :=
  h.eq_of_pairwise' h₁ h₂

/-- CSLib's merge sort returns the sorted list. -/
private theorem hyb_ret_mergeSort (l : List α) :
    ⟪mergeSort l⟫ = l.mergeSort fun a b => decide (a ≤ b) :=
  hyb_eq_of_perm (mergeSort_sorted l) (hyb_sorted l)
    ((mergeSort_perm l).trans (List.mergeSort_perm _ _).symm)

/-- The first `m` elements of the merge of `X` and `Y` are among the first `m` elements of `X` and
those of `Y`: they depend on `X` only through its first `k ≥ m` elements. -/
private theorem hyb_take_merge_take {m k : ℕ} (hmk : m ≤ k) (X Y : List α) :
    (List.merge (X.take k) Y).take m = (List.merge X Y).take m := by
  induction m generalizing k X Y with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases X with
    | nil => simp
    | cons x xs =>
      cases Y with
      | nil =>
        simp only [List.merge_right, List.take_take]
        rw [Nat.min_eq_left hmk]
      | cons y ys =>
        rw [List.take_succ_cons, List.cons_merge_cons, List.cons_merge_cons]
        split_ifs with hxy
        · simp only [List.take_succ_cons]
          rw [ih (by omega)]
        · have h := ih (k := k + 1) (by omega) (x :: xs) ys
          rw [List.take_succ_cons] at h
          simp only [List.take_succ_cons]
          rw [h]

/-- The `m` smallest elements of `A ++ B` are the first `m` of the merge of the `m` smallest of `A`
with `B` sorted. -/
private theorem hyb_take_sort_append (m : ℕ) (A B : List α) :
    (List.merge ((A.mergeSort fun a b => decide (a ≤ b)).take m)
        (B.mergeSort fun a b => decide (a ≤ b))).take m =
      ((A ++ B).mergeSort fun a b => decide (a ≤ b)).take m := by
  rw [hyb_take_merge_take le_rfl]
  congr 1
  refine hyb_eq_of_perm ((hyb_sorted A).merge (hyb_sorted B)) (hyb_sorted _) ?_
  exact ((List.merge_perm_append _).trans
    ((List.mergeSort_perm _ _).append (List.mergeSort_perm _ _))).trans
      (List.mergeSort_perm _ _).symm

/-- Started from the `m` smallest of `A`, sorted, `smallestAux` returns the `m` smallest of
`A ++ xs`, sorted. -/
private theorem hyb_smallestAux_ret (m : ℕ) (hm : 0 < m) (xs A : List α) :
    ⟪smallestAux m hm ((A.mergeSort fun a b => decide (a ≤ b)).take m) xs⟫ =
      ((A ++ xs).mergeSort fun a b => decide (a ≤ b)).take m := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs A with
  | _ n ih =>
    rw [smallestAux]
    by_cases hxs : xs = []
    · subst hxs
      simp
    · simp only [hxs, ↓reduceDIte, ret_bind]
      have hlt : (xs.drop m).length < n := by
        have := List.length_pos_of_ne_nil hxs
        simp only [List.length_drop]
        omega
      rw [hyb_ret_mergeSort, ret_merge, hyb_take_sort_append, ih _ hlt _ _ rfl,
        List.append_assoc, List.take_append_drop]

/-- `smallest` returns the first `m` elements of `xs` sorted. -/
theorem smallest_ret (m : ℕ) (hm : 0 < m) (xs : List α) :
    ⟪smallest m hm xs⟫ = (xs.mergeSort fun a b => decide (a ≤ b)).take m := by
  have h := hyb_smallestAux_ret m hm xs []
  rwa [List.mergeSort_nil, List.take_nil, List.nil_append] at h

/-- With at most `m` values kept, `smallestAux` makes at most `N (⌈log₂ m⌉ + 2) + m` comparisons
on `N > 0` new values: each block of `s ≤ m` values costs at most `s ⌈log₂ m⌉` comparisons to sort
and `m + s` to merge, and every block but the last has `m` values. -/
private theorem hyb_smallestAux_time (m : ℕ) (hm : 0 < m) (xs acc : List α)
    (hacc : acc.length ≤ m) :
    (smallestAux m hm acc xs).time ≤
      xs.length * (Nat.clog 2 m + 2) + (if xs = [] then 0 else m) := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs acc with
  | _ n ih =>
    rw [smallestAux]
    by_cases hxs : xs = []
    · subst hxs
      simp
    · simp only [hxs, ↓reduceDIte, ↓reduceIte, time_bind]
      have hpos := List.length_pos_of_ne_nil hxs
      have hlt : (xs.drop m).length < n := by
        simp only [List.length_drop]
        omega
      have hsort := mergeSort_time (xs.take m)
      have hmerge := merge_time acc ⟪mergeSort (xs.take m)⟫
      rw [mergeSort_same_length] at hmerge
      have hrec := ih _ hlt (xs.drop m)
        ((⟪merge acc ⟪mergeSort (xs.take m)⟫⟫).take m) (List.length_take_le _ _) rfl
      simp only [List.length_take, List.length_drop, h] at hsort hmerge hrec
      have hclog : Nat.clog 2 (min m n) ≤ Nat.clog 2 m := Nat.clog_mono_right 2 (min_le_left _ _)
      have hsort' : (mergeSort (xs.take m)).time ≤ min m n * Nat.clog 2 m :=
        hsort.trans (Nat.mul_le_mul_left _ hclog)
      by_cases hnm : n ≤ m
      · have hd : xs.drop m = [] := List.drop_eq_nil_of_le (by omega)
        simp only [hd, ↓reduceIte, Nat.min_eq_right hnm] at hsort' hmerge hrec ⊢
        have hrec' : n - m = 0 := by omega
        rw [hrec', Nat.zero_mul] at hrec
        rw [Nat.mul_add]
        omega
      · have hd : xs.drop m ≠ [] := by
          intro hd
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil, h] at this
          omega
        simp only [hd, ↓reduceIte, Nat.min_eq_left (Nat.le_of_not_le hnm)] at hsort' hmerge hrec
        have e : (n - m) * (Nat.clog 2 m + 2) + m * (Nat.clog 2 m + 2) =
            n * (Nat.clog 2 m + 2) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add m] at e
        omega

/-- `smallest` makes at most `(N + m)(⌈log₂ m⌉ + 2)` comparisons on `N` elements. -/
theorem smallest_time (m : ℕ) (hm : 0 < m) (xs : List α) :
    (smallest m hm xs).time ≤ (xs.length + m) * (Nat.clog 2 m + 2) := by
  have h := hyb_smallestAux_time m hm xs [] (Nat.zero_le _)
  have hif : (if xs = [] then 0 else m) ≤ m := by split_ifs <;> omega
  calc (smallest m hm xs).time
      ≤ xs.length * (Nat.clog 2 m + 2) + m := h.trans (Nat.add_le_add_left hif _)
    _ ≤ (xs.length + m) * (Nat.clog 2 m + 2) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m (by omega)) _

/-- **The hybrid selection in `O(n log log n)`** (`txt:hybrid`): selecting the `⌈log₂ n⌉` smallest
of at most `2n` values takes at most `3 n (⌈log₂ ⌈log₂ n⌉⌉ + 2)` comparisons. -/
theorem hybrid_selection_time (n : ℕ) (hn : 2 ≤ n) (xs : List α) (hxs : xs.length ≤ 2 * n) :
    (smallest (Nat.clog 2 n) (Nat.clog_pos (by decide) (by omega)) xs).time ≤
      3 * n * (Nat.clog 2 (Nat.clog 2 n) + 2) := by
  have hlog : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact (smallest_time _ _ xs).trans (Nat.mul_le_mul_right _ (by omega))

end Apples
