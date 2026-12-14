module

public import Apples.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Computing in the cost semantics

How the result, the time and the space of a computation of `Apples.Run` are computed: `pure` costs
nothing, `>>=` adds the costs, `tick c` costs `c` operations and `alloc c` allocates `c` cells; a
fold over a list returns the fold of the results, and when the cost of each step does not depend on
the state, the cost of the fold is the sum of the costs of the steps.
-/

@[expose] public section

namespace Apples

namespace Run

variable {α β γ : Type}

@[simp] theorem val_pure (a : α) : (pure a : Run α).val = a := rfl
@[simp] theorem time_pure (a : α) : (pure a : Run α).time = 0 := rfl
@[simp] theorem space_pure (a : α) : (pure a : Run α).space = 0 := rfl

@[simp] theorem val_bind (x : Run α) (f : α → Run β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem time_bind (x : Run α) (f : α → Run β) :
    (x >>= f).time = x.time + (f x.val).time := rfl
@[simp] theorem space_bind (x : Run α) (f : α → Run β) :
    (x >>= f).space = x.space + (f x.val).space := rfl

@[simp] theorem val_tick (c : ℕ) : (tick c).val = () := rfl
@[simp] theorem time_tick (c : ℕ) : (tick c).time = c := rfl
@[simp] theorem space_tick (c : ℕ) : (tick c).space = 0 := rfl

@[simp] theorem val_alloc (c : ℕ) : (alloc c).val = () := rfl
@[simp] theorem time_alloc (c : ℕ) : (alloc c).time = 0 := rfl
@[simp] theorem space_alloc (c : ℕ) : (alloc c).space = c := rfl

/-- A fold over a list returns the fold of the results. -/
theorem val_foldlM (f : β → α → Run β) (l : List α) (b : β) :
    (l.foldlM f b).val = l.foldl (fun b a => (f b a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

/-- When the time of a step does not depend on the state, the time of a fold is the sum of the
times of the steps. -/
theorem time_foldlM_of_const (f : β → α → Run β) (c : α → ℕ) (hc : ∀ b a, (f b a).time = c a)
    (l : List α) (b : β) : (l.foldlM f b).time = (l.map c).sum := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    show (f b a).time + (l.foldlM f (f b a).val).time = _
    rw [hc, ih, List.map_cons, List.sum_cons]

/-- When the space of a step does not depend on the state, the space of a fold is the sum of the
spaces of the steps. -/
theorem space_foldlM_of_const (f : β → α → Run β) (c : α → ℕ) (hc : ∀ b a, (f b a).space = c a)
    (l : List α) (b : β) : (l.foldlM f b).space = (l.map c).sum := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    show (f b a).space + (l.foldlM f (f b a).val).space = _
    rw [hc, ih, List.map_cons, List.sum_cons]

/-- A right fold over a list returns the right fold of the results. -/
theorem val_foldrM (f : α → β → Run β) (l : List α) (b : β) :
    (l.foldrM f b).val = l.foldr (fun a b => (f a b).val) b := by
  rw [List.foldrM, val_foldlM, List.foldl_reverse]

theorem time_foldrM_of_const (f : α → β → Run β) (c : α → ℕ) (hc : ∀ a b, (f a b).time = c a)
    (l : List α) (b : β) : (l.foldrM f b).time = (l.map c).sum := by
  rw [List.foldrM, time_foldlM_of_const _ c (fun b a => hc a b), List.map_reverse,
    List.sum_reverse]

theorem space_foldrM_of_const (f : α → β → Run β) (c : α → ℕ) (hc : ∀ a b, (f a b).space = c a)
    (l : List α) (b : β) : (l.foldrM f b).space = (l.map c).sum := by
  rw [List.foldrM, space_foldlM_of_const _ c (fun b a => hc a b), List.map_reverse,
    List.sum_reverse]

end Run

end Apples
