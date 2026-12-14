module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.SymmDiff
public import Mathlib.Tactic.Abel

/-! # Sums over a symmetric difference

`Finset.sum_symmDiff`: the sum over `s ∆ t` is the sum over `s` plus the sum over `t` less twice
the sum over `s ∩ t`.
-/

@[expose] public section

open scoped symmDiff

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]

theorem sum_symmDiff (s t : Finset ι) (f : ι → M) :
    ∑ i ∈ s ∆ t, f i = ∑ i ∈ s, f i + ∑ i ∈ t, f i - 2 • ∑ i ∈ s ∩ t, f i := by
  have h₁ : ∑ i ∈ s \ t, f i = ∑ i ∈ s, f i - ∑ i ∈ s ∩ t, f i := by
    rw [← sum_sdiff_eq_sub inter_subset_left, sdiff_inter_self_left]
  have h₂ : ∑ i ∈ t \ s, f i = ∑ i ∈ t, f i - ∑ i ∈ s ∩ t, f i := by
    rw [inter_comm, ← sum_sdiff_eq_sub inter_subset_left, sdiff_inter_self_left]
  rw [symmDiff_def, sum_union disjoint_sdiff_sdiff, h₁, h₂, two_nsmul]
  abel

end Finset
