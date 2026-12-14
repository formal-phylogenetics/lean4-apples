module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The fits of Figs. 3 and 4

The captions of Figs. 3 and 4 explain how the exponents of the running times are read off a
log–log plot. Fig. 3: "`t = n^a ⇒ log t = a log n`" (`fig3:log`). Fig. 4: "`t = n^a + b ⇏ log t =
a log n + ε` except in approximation if `b ≪ t`" (`fig4:log`): with a constant term `b > 0`,
`log t` exceeds `a log n` by `log(1 + b / n^a)`, which lies between `0` and `b / n^a`, so it is small
only when `b` is small against `n^a`.
-/

@[expose] public noncomputable section

namespace Apples

/-- **Fig. 3** (`fig3:log`): `t = n^a ⇒ log t = a log n`. -/
theorem fig3_log {n t a : ℝ} (hn : 0 < n) (ht : t = n ^ a) : Real.log t = a * Real.log n := by
  sorry

/-- **Fig. 4** (`fig4:log`): `log(n^a + b) = a log n + log(1 + b / n^a)`. -/
theorem fig4_log {n a b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    Real.log (n ^ a + b) = a * Real.log n + Real.log (1 + b / n ^ a) := by
  sorry

/-- **Fig. 4** (`fig4:log`): with `b > 0`, `log t - a log n` lies in `(0, b / n^a]`. -/
theorem fig4_log_error {n a b : ℝ} (hn : 0 < n) (hb : 0 < b) :
    0 < Real.log (n ^ a + b) - a * Real.log n ∧
      Real.log (n ^ a + b) - a * Real.log n ≤ b / n ^ a := by
  sorry

end Apples
