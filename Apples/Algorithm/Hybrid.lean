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
whose time monad `TimeM` is the semantics of `Apples.Run` (`Apples/Algorithm/CostModel.lean`). The values are compared as pairs (error, position of the edge),
lexicographically, so that ties are broken by position.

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
  if h : xs = [] then pure acc
  else do
    let block ← mergeSort (xs.take m)
    let merged ← merge acc block
    smallestAux m hm (merged.take m) (xs.drop m)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have : 0 < xs.length := List.length_pos_of_ne_nil h
  omega

/-- The `m` smallest elements of `xs`, in increasing order, by blocks of `m`. -/
def smallest (m : ℕ) (hm : 0 < m) (xs : List α) : TimeM ℕ (List α) := smallestAux m hm [] xs

/-- `smallest` returns the first `m` elements of `xs` sorted. -/
theorem smallest_ret (m : ℕ) (hm : 0 < m) (xs : List α) :
    ⟪smallest m hm xs⟫ = (xs.mergeSort fun a b => decide (a ≤ b)).take m := by
  sorry

/-- `smallest` makes at most `(N + m)(⌈log₂ m⌉ + 2)` comparisons on `N` elements. -/
theorem smallest_time (m : ℕ) (hm : 0 < m) (xs : List α) :
    (smallest m hm xs).time ≤ (xs.length + m) * (Nat.clog 2 m + 2) := by
  sorry

/-- **The hybrid selection in `O(n log log n)`** (`txt:hybrid`): selecting the `⌈log₂ n⌉` smallest
of at most `2n` values takes at most `3 n (⌈log₂ ⌈log₂ n⌉⌉ + 2)` comparisons. -/
theorem hybrid_selection_time (n : ℕ) (hn : 2 ≤ n) (xs : List α) (hxs : xs.length ≤ 2 * n) :
    (smallest (Nat.clog 2 n) (Nat.clog_pos (by decide) (by omega)) xs).time ≤
      3 * n * (Nat.clog 2 (Nat.clog 2 n) + 2) := by
  sorry

end Apples
