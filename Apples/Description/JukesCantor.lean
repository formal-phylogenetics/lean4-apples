module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The Jukes–Cantor correction

The paper's section *Background and Notations* gives, as an example of a "phylogenetically
corrected" distance, "`¾ ln(1 − 4/3 h)` is the corrected hamming distance under the Jukes and Cantor
(1969) model" (`txt:jc69`). This is a citation that gives context: no proof uses it.

Under the Jukes–Cantor model, two sequences at distance `d` (expected substitutions per site)
differ at a proportion `p(d) = ¾ (1 - e^{-4d/3})` of their sites (`jcP`). The corrected distance of
a proportion `h < ¾` of differing sites is its inverse, `-¾ ln(1 - 4h/3)` (`jcDist`,
`jcDist_jcP`, `jcP_jcDist`). The printed formula lacks the minus sign: it is negative for every
`0 < h < ¾` (`printed_jc_neg`), so it is not a distance.
-/

@[expose] public noncomputable section

namespace Apples

/-- The proportion of differing sites at Jukes–Cantor distance `d`: `¾ (1 - e^{-4d/3})`. -/
def jcP (d : ℝ) : ℝ := 3 / 4 * (1 - Real.exp (-(4 / 3) * d))

/-- The Jukes–Cantor corrected distance of a proportion `h` of differing sites:
`-¾ ln(1 - 4h/3)`. -/
def jcDist (h : ℝ) : ℝ := -(3 / 4) * Real.log (1 - 4 / 3 * h)

/-- The correction inverts the proportion of differing sites. -/
theorem jcDist_jcP (d : ℝ) : jcDist (jcP d) = d := by
  sorry

theorem jcP_jcDist {h : ℝ} (hh : h < 3 / 4) : jcP (jcDist h) = h := by
  sorry

/-- **The printed correction has the wrong sign** (`txt:jc69`): `¾ ln(1 - 4h/3) < 0` for
`0 < h < ¾`, and it is `-jcDist h`. -/
theorem printed_jc_neg {h : ℝ} (h0 : 0 < h) (hh : h < 3 / 4) :
    3 / 4 * Real.log (1 - 4 / 3 * h) < 0 ∧ 3 / 4 * Real.log (1 - 4 / 3 * h) = -jcDist h := by
  sorry

end Apples
