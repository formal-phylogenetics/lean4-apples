module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function

/-! # Quadratic functions with a positive semidefinite matrix are convex

`Matrix.PosSemidef.convexOn_quadratic`: `x ↦ c + b ⬝ᵥ x + x ⬝ᵥ A x` is convex on `ℝⁿ` when `A` is
positive semidefinite: for `a + b' = 1`,
`a q(x) + b' q(y) - q(a x + b' y) = a b' q(x - y) ≥ 0`, where `q(x) = x ⬝ᵥ A x`.
-/

@[expose] public section

open Matrix

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n]

theorem convexOn_quadratic {A : Matrix n n ℝ} (hA : A.PosSemidef) (b : n → ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ fun x : n → ℝ => c + b ⬝ᵥ x + x ⬝ᵥ A *ᵥ x := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb hab => ?_⟩
  have key : a * (x ⬝ᵥ A *ᵥ x) + b' * (y ⬝ᵥ A *ᵥ y) -
      (a • x + b' • y) ⬝ᵥ A *ᵥ (a • x + b' • y) = a * b' * ((x - y) ⬝ᵥ A *ᵥ (x - y)) := by
    obtain rfl : b' = 1 - a := by linarith
    simp only [mulVec_add, mulVec_smul, mulVec_sub, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul]
    ring
  have hnn : 0 ≤ (x - y) ⬝ᵥ A *ᵥ (x - y) := by
    simpa using hA.dotProduct_mulVec_nonneg (x - y)
  have hlin : b ⬝ᵥ (a • x + b' • y) = a * (b ⬝ᵥ x) + b' * (b ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul]
  simp only [smul_eq_mul, hlin]
  have hc : c = a * c + b' * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) hnn]

end Matrix.PosSemidef
