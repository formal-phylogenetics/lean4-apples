module

public import Apples.Defs
public import Cslib.Algorithms.Lean.TimeM

/-! # The cost semantics is CSLib's

The programs of this formalization run in the semantics `Run` of `Apples.Defs`, which the
Challenge restates in Mathlib's vocabulary. It is the time monad `TimeM` of CSLib with the cost
`ℕ × ℕ`, the number of operations and the number of memory cells: `Run.toTimeM` is a bijection
that maps `pure`, `>>=`, `tick` and `alloc` to CSLib's `pure`, `>>=` and `TimeM.tick`.

## Main results

* `Run.toTimeM`, `Run.toTimeM_injective`, `Run.toTimeM_surjective`.
* `Run.toTimeM_pure`, `Run.toTimeM_bind`, `Run.toTimeM_tick`, `Run.toTimeM_alloc`.
* `Run.instLawfulMonad`: `Run` is a lawful monad.
-/

@[expose] public section

namespace Apples

open Cslib.Algorithms.Lean

namespace Run

/-- A run as a computation of CSLib's `TimeM`, with the cost `(time, space)`. -/
def toTimeM {α : Type} (x : Run α) : TimeM (ℕ × ℕ) α := ⟨x.val, (x.time, x.space)⟩

theorem toTimeM_injective {α : Type} : Function.Injective (toTimeM (α := α)) := by
  sorry

theorem toTimeM_surjective {α : Type} : Function.Surjective (toTimeM (α := α)) := by
  sorry

theorem toTimeM_pure {α : Type} (a : α) : toTimeM (pure a : Run α) = pure a := by
  sorry

theorem toTimeM_bind {α β : Type} (x : Run α) (f : α → Run β) :
    toTimeM (x >>= f) = toTimeM x >>= fun a => toTimeM (f a) := by
  sorry

theorem toTimeM_tick (c : ℕ) : toTimeM (tick c) = TimeM.tick (c, 0) := by
  sorry

theorem toTimeM_alloc (c : ℕ) : toTimeM (alloc c) = TimeM.tick (0, c) := by
  sorry

instance instLawfulMonad : LawfulMonad Run := by
  sorry

end Run

end Apples
