module

public import Apples.Algorithm.Lemma4
public import Apples.Basic.Analysis.Convex.Quadratic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Topology.Order.Basic

/-! # Lemma 5: convexity, and the constraints on the branch lengths

The paper's Lemma 5 (`lem:5`), proved in the online appendix (lines 816–819): `Q(P(u, x₁, x₂))`
is a convex function of `(x₁, x₂)`, because its Hessian matrix is positive semidefinite. The
paper uses it to impose the constraints `0 ≤ x₁` and `0 ≤ x₂ ≤ l(u)`, which the solution of
Eq. (5) need not satisfy (`txt:nonneg`), "by choosing optimal boundary points when unrestricted
solutions fall outside boundaries" (`txt:boundary`).

**Two slips in the proof.** The appendix gives the eigenvalues of the Hessian as `2R'(-k, u)` and
`2S'(-k, u)`. The Hessian is `2H`, where `H` is Lemma 4's matrix: its eigenvalues are `4R'(-k, u)`
and `4S'(-k, u)` (`det_hessian_sub`); `2R'` and `2S'` are those of `H`. Their sign, which is what
the proof uses, is the same. The proof ends "`P(u, x₁, x₂)` is a convex function of `x₁` and
`x₂`", for `Q(P(u, x₁, x₂))`.

## Main results

* `hessian_fst_fst`, `hessian_fst_snd`, `hessian_snd_snd`: the second partial derivatives,
  `2(R' + S')` on the diagonal and `2(R' - S')` off it.
* `hessian`, `det_hessian_sub`: the Hessian matrix, with eigenvalues `4R'` and `4S'`.
* `hessian_posSemidef`: it is positive semidefinite when every `δ_qi ≥ 0`.
* `lemma5`: convexity.
* `isMinOn_solveEdge`: with Lemma 4, the solution of Eq. (5) is the minimizer.
* `solveEdge_counterexample`: the solution of Eq. (5) can have `x₁ < 0`.
* `box`, `exists_isMinOn_box`, `mem_boundary_of_isMinOn_box`: the minimum over the feasible set
  exists, and lies on its boundary when the unconstrained minimizer is outside.
* `solveEdgeBox`, `isMinOn_solveEdgeBox`: the optimal boundary points, in constant time.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical Matrix

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

omit [Fintype V] [DecidableEq V] in
/-- A weighted sum of affine terms in `s`: `Σ w (c + σ s) = Σ w c + σ s Σ w`. -/
theorem sum_mul_affine (I : Finset V) (w c : V → ℝ) (σ s : ℝ) :
    ∑ i ∈ I, w i * (c i + σ * s) = ∑ i ∈ I, w i * c i + σ * s * ∑ i ∈ I, w i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- A weighted sum of squares of affine terms: `Σ w (c + y)² = Σ w c² + 2 y Σ w c + y² Σ w`. -/
theorem sum_mul_sq_affine (I : Finset V) (w c : V → ℝ) (y : ℝ) :
    ∑ i ∈ I, w i * (c i + y) ^ 2 =
      ∑ i ∈ I, w i * c i ^ 2 + 2 * y * ∑ i ∈ I, w i * c i + y ^ 2 * ∑ i ∈ I, w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem S_neg_zero_eq (δ : V → ℝ) (k : ℕ) (u : V) :
    S T δ (-k) 0 u = ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) := by
  simp [S]

theorem R_neg_zero_eq (δ : V → ℝ) (k : ℕ) (u : V) :
    R T δ (-k) 0 u = ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) := by
  simp [R]

/-- `∂²Q/∂x₁² = 2 (R'(-k, u) + S'(-k, u))`. -/
theorem hessian_fst_fst (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u t x₂) s) x₁ =
      2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) := by
  have hd : (fun s => deriv (fun t => Q T δ k u t x₂) s) = fun s =>
      (-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i + x₂ - T.len u)
        - 2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₂))
        + 2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) * s := by
    funext s
    rw [(hasDerivAt_Q_fst hT δ k hu s x₂).deriv, S_neg_zero_eq, R_neg_zero_eq]
    rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - s + x₂ - T.len u) =
        ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i + x₂ - T.len u) + (-1) * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      show ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - s - x₂) =
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i - x₂) + (-1) * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      sum_mul_affine, sum_mul_affine]
    ring
  rw [hd]
  exact ((hasDerivAt_id x₁).const_mul _ |>.const_add _).deriv.trans (by simp)

/-- `∂²Q/∂x₂∂x₁ = 2 (R'(-k, u) - S'(-k, u))`. -/
theorem hessian_fst_snd (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u t s) x₁) x₂ =
      2 * (R T δ (-k) 0 u - S T δ (-k) 0 u) := by
  have hd : (fun s => deriv (fun t => Q T δ k u t s) x₁) = fun s =>
      (-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ - T.len u)
        - 2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁))
        + 2 * (R T δ (-k) 0 u - S T δ (-k) 0 u) * s := by
    funext s
    rw [(hasDerivAt_Q_fst hT δ k hu x₁ s).deriv, S_neg_zero_eq, R_neg_zero_eq]
    rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + s - T.len u) =
        ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i - x₁ - T.len u) + 1 * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      show ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - s) =
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i - x₁) + (-1) * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      sum_mul_affine, sum_mul_affine]
    ring
  rw [hd]
  exact ((hasDerivAt_id x₂).const_mul _ |>.const_add _).deriv.trans (by simp)

/-- `∂²Q/∂x₂² = 2 (R'(-k, u) + S'(-k, u))`. -/
theorem hessian_snd_snd (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u x₁ t) s) x₂ =
      2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) := by
  have hd : (fun s => deriv (fun t => Q T δ k u x₁ t) s) = fun s =>
      (2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ - T.len u)
        - 2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁))
        + 2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) * s := by
    funext s
    rw [(hasDerivAt_Q_snd hT δ k hu x₁ s).deriv, S_neg_zero_eq, R_neg_zero_eq]
    rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + s - T.len u) =
        ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i - x₁ - T.len u) + 1 * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      show ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - s) =
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i - x₁) + (-1) * s) from
        Finset.sum_congr rfl fun i _ => by ring,
      sum_mul_affine, sum_mul_affine]
    ring
  rw [hd]
  exact ((hasDerivAt_id x₂).const_mul _ |>.const_add _).deriv.trans (by simp)

/-- The Hessian matrix of `Q(P(u, x₁, x₂))`: `2H`. -/
def hessian (T : RootedTree V) (δ : V → ℝ) (k : ℕ) (u : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (R T δ (-k) 0 u + S T δ (-k) 0 u), 2 * (R T δ (-k) 0 u - S T δ (-k) 0 u);
     2 * (R T δ (-k) 0 u - S T δ (-k) 0 u), 2 * (R T δ (-k) 0 u + S T δ (-k) 0 u)]

/-- **The eigenvalues of the Hessian are `4R'(-k, u)` and `4S'(-k, u)`**: its characteristic
polynomial at `μ` is `(4R' - μ)(4S' - μ)`. The appendix's `2R'` and `2S'` are the eigenvalues of
`H`. -/
theorem det_hessian_sub (δ : V → ℝ) (k : ℕ) (u : V) (μ : ℝ) :
    (hessian T δ k u - μ • 1).det = (4 * R T δ (-k) 0 u - μ) * (4 * S T δ (-k) 0 u - μ) := by
  rw [Matrix.det_fin_two]
  simp [hessian]
  ring

/-- The Hessian is positive semidefinite when every `δ_qi ≥ 0`: in the basis of its eigenvectors
`(1, 1)` and `(1, -1)`, of eigenvalues `4R'` and `4S'`, its quadratic form is
`2R'(x₁ + x₂)² + 2S'(x₁ - x₂)²`, with `R', S' ≥ 0`. -/
theorem hessian_posSemidef (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 ≤ δ i) (k : ℕ)
    (u : V) : (hessian T δ k u).PosSemidef := by
  have hS : 0 ≤ S T δ (-k) 0 u := by
    rw [S_neg_zero_eq]
    exact Finset.sum_nonneg fun i hi => zpow_nonneg (hδ i (Finset.filter_subset _ _ hi)) _
  have hR : 0 ≤ R T δ (-k) 0 u := by
    rw [R_neg_zero_eq]
    exact Finset.sum_nonneg fun i hi => zpow_nonneg (hδ i (Finset.mem_sdiff.1 hi).1) _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hessian, Matrix.conjTranspose_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hessian,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith [mul_nonneg hR (sq_nonneg (x 0 + x 1)), mul_nonneg hS (sq_nonneg (x 0 - x 1))]

/-- `Q(P(u, x₁, x₂))` is the quadratic function with the Hessian `2H`:
`Q(x) = Q(0) + ∇Q(0) · x + x ⬝ᵥ (H x)`. -/
theorem Q_eq_quadratic (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    Q T δ k u x₁ x₂ =
      (∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i) ^ 2) +
      ![-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i),
        2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i)]
        ⬝ᵥ ![x₁, x₂] +
      ![x₁, x₂] ⬝ᵥ ((1 / 2 : ℝ) • hessian T δ k u) *ᵥ ![x₁, x₂] := by
  rw [Q_eq_S1 hT δ k hu]
  rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) ^ 2 =
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i - T.len u) + (x₂ - x₁)) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring,
    show ∑ i ∈ T.leaves \ T.below u,
        δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) ^ 2 =
      ∑ i ∈ T.leaves \ T.below u,
        δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i) + (-(x₁ + x₂))) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring,
    sum_mul_sq_affine, sum_mul_sq_affine]
  simp only [hessian, S_neg_zero_eq, R_neg_zero_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- **Lemma 5** (`lem:5`): `Q(P(u, x₁, x₂))` is a convex function of `(x₁, x₂)`. The proof is the
paper's: the Hessian `2H` (`hessian_fst_fst`, `hessian_fst_snd`, `hessian_snd_snd`) has the
eigenvalues `4R'`, `4S'` (`det_hessian_sub`), which are nonnegative, so it is positive
semidefinite (`hessian_posSemidef`), and a function with a positive semidefinite Hessian is
convex. That last, standard, step is proved here for the case at hand: `Q` equals its
second-order expansion (`Q_eq_quadratic`), and a quadratic function with a positive semidefinite
matrix is convex (`Matrix.PosSemidef.convexOn_quadratic`). -/
theorem lemma5 (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 ≤ δ i) (k : ℕ) {u : V}
    (hu : u ≠ T.root) : ConvexOn ℝ Set.univ fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  have hconv :=
    ((hessian_posSemidef δ hδ k u).smul (a := (1 / 2 : ℝ)) (by norm_num)).convexOn_quadratic
    ![-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i),
        2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i)]
    (∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i) ^ 2)
  have h := hconv.comp_linearMap (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap
  rw [Set.preimage_univ] at h
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.finTwoArrow_symm_apply]
  rw [Q_eq_quadratic hT δ k hu]

/-- The Hessian `2H` is positive semidefinite when `R'(-k, u) ≥ 0` and `S'(-k, u) ≥ 0`: its
quadratic form is `x ⬝ᵥ 2H x = 2R' (x₁ + x₂)² + 2S' (x₁ - x₂)²`. -/
private theorem l5_hessian_posSemidef (δ : V → ℝ) (k : ℕ) (u : V) (hR : 0 ≤ R T δ (-k) 0 u)
    (hS : 0 ≤ S T δ (-k) 0 u) : (hessian T δ k u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hessian, Matrix.conjTranspose_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hessian,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith [mul_nonneg hR (sq_nonneg (x 0 + x 1)), mul_nonneg hS (sq_nonneg (x 0 - x 1))]

/-- `Q(P(u, x₁, x₂))` is convex when `R'(-k, u) ≥ 0` and `S'(-k, u) ≥ 0`: the proof of Lemma 5, with
the sign of the eigenvalues of the Hessian taken from that of `R'` and `S'`. -/
private theorem l5_convexOn_of_nonneg (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V}
    (hu : u ≠ T.root) (hR : 0 ≤ R T δ (-k) 0 u) (hS : 0 ≤ S T δ (-k) 0 u) :
    ConvexOn ℝ Set.univ fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  have hconv := ((l5_hessian_posSemidef δ k u hR hS).smul
    (a := (1 / 2 : ℝ)) (by norm_num)).convexOn_quadratic
    ![-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i),
        2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) -
          2 * ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i)]
    (∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - T.len u) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i) ^ 2)
  have h := hconv.comp_linearMap (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap
  rw [Set.preimage_univ] at h
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.finTwoArrow_symm_apply]
  rw [Q_eq_quadratic hT δ k hu]

/-- **Lemma 5 under the hypothesis on the weights** (`lem:5`): `Q(P(u, x₁, x₂))` is convex when
`k = 0` or every `δ_qi > 0`. With positive distances this is `lemma5`. With `k = 0` the distances
may be negative, and the weights are all `1`: `R'(0, u)` and `S'(0, u)` are numbers of leaves,
so the Hessian `2H` is positive semidefinite all the same. -/
private theorem l5_convexOn (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) :
    ConvexOn ℝ Set.univ fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  rcases hδ with rfl | hpos
  · exact l5_convexOn_of_nonneg hT δ 0 hu (R_neg_zero_pos hT δ 0 (Or.inl rfl) hu).le
      (S_neg_zero_pos hT δ 0 (Or.inl rfl) u).le
  · exact lemma5 hT δ (fun i hi => (hpos i hi).le) k hu

/-- **The point of `solveEdge` minimizes** `Q(P(u, x₁, x₂))`, and its third component is the
minimum, by Eq. (S2). The proof of Theorem 1 takes the optimum on an edge from Lemma 4, which says
that a minimizer solves Eq. (5); that the solution of Eq. (5) is a minimizer is the step it leaves
out, and it follows from the paper's Lemmas 4 and 5. The point of `solveEdge` solves Eq. (5)
(`normal_iff`), where the derivative of `Q` along every line vanishes (Lemma 4's computation,
`hasDerivAt_Q_line_of_normal`), and `Q` is convex (Lemma 5): on the line through the point and
any `y`, the slope from the point to `y` is at least the derivative there, `0`. -/
theorem isMinOn_solveEdge (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) :
    let e := solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
    e.2.2 = Q T δ k u e.1 e.2.1 ∧ ∀ y₁ y₂ : ℝ, Q T δ k u e.1 e.2.1 ≤ Q T δ k u y₁ y₂ := by
  intro e
  refine ⟨?_, fun y₁ y₂ => ?_⟩
  · rw [lemma3 hT δ k hδ hu]
    simp only [e, solveEdge]
    rw [show -(k : ℤ) + 1 = 1 - k by ring, show -(k : ℤ) + 2 = 2 - k by ring]
  · obtain ⟨h₁, h₂⟩ := (normal_iff hT δ k hδ hu e.1 e.2.1).2 ⟨rfl, rfl⟩
    have hd := hasDerivAt_Q_line_of_normal hT δ k hδ hu h₁ h₂ (y₁ - e.1) (y₂ - e.2.1)
    have hconv := (l5_convexOn hT δ k hδ hu).comp_affineMap
      (AffineMap.lineMap ((e.1, e.2.1) : ℝ × ℝ) (y₁, y₂))
    rw [Set.preimage_univ] at hconv
    have hg : ((fun x : ℝ × ℝ => Q T δ k u x.1 x.2) ∘
        AffineMap.lineMap ((e.1, e.2.1) : ℝ × ℝ) (y₁, y₂)) =
        fun t => Q T δ k u (e.1 + t * (y₁ - e.1)) (e.2.1 + t * (y₂ - e.2.1)) := by
      funext t
      simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul]
      congr 1 <;> ring
    rw [hg] at hconv
    have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
    rw [slope_def_field] at h
    have h1 : e.1 + 1 * (y₁ - e.1) = y₁ := by ring
    have h2 : e.2.1 + 1 * (y₂ - e.2.1) = y₂ := by ring
    simp only [h1, h2, zero_mul, add_zero, sub_zero, div_one] at h
    linarith

/-- **The solution of Eq. (5) need not satisfy the constraints** (`txt:nonneg`): on the tree with
two leaves, with `δ = 1/4` and `k = 0`, the optimal placement on the edge above the leaf `1` has
`x₁ = -1/4`. -/
theorem solveEdge_counterexample :
    (solveEdge 0 (twoLeaves.len 1) (fun a b => S twoLeaves (fun _ => 1 / 4) a b 1)
      (fun a b => R twoLeaves (fun _ => 1 / 4) a b 1)).1 = -1 / 4 := by
  simp only [solveEdge, twoLeaves_S, twoLeaves_R, show twoLeaves.len 1 = 1 from rfl]
  norm_num

/-- The feasible placements on the edge above `u`: `0 ≤ x₁` and `0 ≤ x₂ ≤ l(u)`. -/
def box (T : RootedTree V) (u : V) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ T.len u}

/-- The minimum of `Q(P(u, ·, ·))` over the feasible placements exists. The set `K` of the feasible
placements `y` with `Q(y) ≤ Q(0, 0)` is closed, and bounded: at the unconstrained minimizer `x̂`,
`Q(y) - Q(x̂) = R' ((y₁ - x̂₁) + (y₂ - x̂₂))² + S' ((y₁ - x̂₁) - (y₂ - x̂₂))²` with `R', S' > 0`, so
`(y₁ - x̂₁)² ≤ M = D / R' + D / S'`, where `D = Q(0, 0) - Q(x̂)`. A minimizer of `Q` on the compact
set `K`, which contains `(0, 0)`, is a minimizer on the feasible set. -/
theorem exists_isMinOn_box (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    {u : V} (hu : u ≠ T.root) (hl : 0 ≤ T.len u) :
    ∃ x ∈ box T u, IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x := by
  have hcont := continuous_Q hT δ k hδ hu
  set e := solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
  have hmin : ∀ y₁ y₂ : ℝ, Q T δ k u e.1 e.2.1 ≤ Q T δ k u y₁ y₂ :=
    (isMinOn_solveEdge hT δ k hδ hu).2
  obtain ⟨h₁, h₂⟩ := (normal_iff hT δ k hδ hu e.1 e.2.1).2 ⟨rfl, rfl⟩
  have hR := R_neg_zero_pos hT δ k hδ hu
  have hS := S_neg_zero_pos hT δ k hδ u
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ box T u := ⟨le_rfl, le_rfl, hl⟩
  obtain ⟨D, hD⟩ : ∃ D, Q T δ k u 0 0 - Q T δ k u e.1 e.2.1 = D := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ sub_nonneg.2 (hmin 0 0)
  obtain ⟨M, hM⟩ : ∃ M, D / R T δ (-k) 0 u + D / S T δ (-k) 0 u = M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ by positivity
  have hKsub : box T u ∩ {y | Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0} ⊆
      Set.Icc 0 (e.1 + M + 1) ×ˢ Set.Icc 0 (T.len u) := by
    rintro y ⟨⟨hy₁, hy₂, hy₃⟩, hy⟩
    refine ⟨⟨hy₁, ?_⟩, hy₂, hy₃⟩
    have hy' : Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0 := hy
    have hd := Q_sub_Q_of_normal hT δ k hδ hu h₁ h₂ y.1 y.2
    have ha : ((y.1 - e.1) + (y.2 - e.2.1)) ^ 2 ≤ D / R T δ (-k) 0 u := by
      rw [le_div_iff₀ hR]
      nlinarith [mul_nonneg hS.le (sq_nonneg ((y.1 - e.1) - (y.2 - e.2.1)))]
    have hb : ((y.1 - e.1) - (y.2 - e.2.1)) ^ 2 ≤ D / S T δ (-k) 0 u := by
      rw [le_div_iff₀ hS]
      nlinarith [mul_nonneg hR.le (sq_nonneg ((y.1 - e.1) + (y.2 - e.2.1)))]
    have hc : (y.1 - e.1) ^ 2 ≤ M := by nlinarith [sq_nonneg (y.2 - e.2.1)]
    nlinarith [sq_nonneg (y.1 - e.1 - M - 1), mul_nonneg hM0 hM0]
  have hK : IsCompact (box T u ∩ {y | Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0}) := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hKsub
    exact ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).inter
      (isClosed_le hcont continuous_const)
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ box T u ∩ {y | Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0} :=
    ⟨h0, show Q T δ k u 0 0 ≤ Q T δ k u 0 0 from le_rfl⟩
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn ⟨_, h0K⟩ hcont.continuousOn
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  by_cases hy' : Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0
  · exact hxmin ⟨hy, hy'⟩
  · exact (hxmin h0K).trans (not_le.1 hy').le

/-- **Optimal boundary points** (`txt:boundary`): when the unconstrained minimizer `x̂` lies
outside the feasible set, every minimizer over the feasible set lies on its boundary:
`x₁ = 0`, `x₂ = 0` or `x₂ = l(u)`. -/
theorem mem_boundary_of_isMinOn_box (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) {xh x : ℝ × ℝ}
    (hxh : ∀ y₁ y₂ : ℝ, Q T δ k u xh.1 xh.2 ≤ Q T δ k u y₁ y₂) (hxhC : xh ∉ box T u)
    (hxC : x ∈ box T u) (hx : IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x) :
    x.1 = 0 ∨ x.2 = 0 ∨ x.2 = T.len u := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨h₁, h₂, h₃⟩ := hne
  obtain ⟨hx₁, hx₂, hx₃⟩ := hxC
  -- `x` is in the interior of the feasible set: the feasible set is a neighbourhood of `x`.
  have hnhds : box T u ∈ nhds x := by
    refine Filter.mem_of_superset (prod_mem_nhds (Ioi_mem_nhds (lt_of_le_of_ne hx₁ (Ne.symm h₁)))
      (Ioo_mem_nhds (lt_of_le_of_ne hx₂ (Ne.symm h₂)) (lt_of_le_of_ne hx₃ h₃))) ?_
    rintro y ⟨hy₁, hy₂⟩
    exact ⟨le_of_lt hy₁, hy₂.1.le, hy₂.2.le⟩
  -- A local minimum of the convex function `Q` (Lemma 5) is a global minimum.
  have hglob := IsMinOn.of_isLocalMin_of_convex_univ (hx.isLocalMin hnhds)
    (l5_convexOn hT δ k hδ hu)
  -- Both `x` and `x̂` satisfy Eq. (5) (Lemma 4), whose solution is unique.
  obtain ⟨e₁, e₂⟩ := (normal_iff hT δ k hδ hu x.1 x.2).1
    (lemma4 hT δ k hδ hu fun y₁ y₂ => hglob (y₁, y₂))
  obtain ⟨f₁, f₂⟩ := (normal_iff hT δ k hδ hu xh.1 xh.2).1 (lemma4 hT δ k hδ hu hxh)
  apply hxhC
  rw [show xh = x from Prod.ext (f₁.trans e₁.symm) (f₂.trans e₂.symm)]
  exact ⟨hx₁, hx₂, hx₃⟩

/-- The optimal feasible placement on the edge above `u`, from the rows of `S` and `R` at `u` and
`l(u)`: the unconstrained optimum when it is feasible, and otherwise the best of the minimizers on
the three sides `x₁ = 0`, `x₂ = 0` and `x₂ = l(u)`, each the stationary point of a convex quadratic
in one variable, clamped to the side. Its value is computed by Eq. (S2). -/
def solveEdgeBox (k : ℕ) (l : ℝ) (Su Ru : ℤ → ℕ → ℝ) : ℝ × ℝ :=
  let a : ℤ := -(k : ℤ)
  let Sp := Su a 0
  let Rp := Ru a 0
  let r₁ := Ru (a + 1) 0 + Su (a + 1) 0 - l * Sp - Ru a 1 - Su a 1
  let r₂ := Ru (a + 1) 0 - Su (a + 1) 0 + l * Sp - Ru a 1 + Su a 1
  let value : ℝ × ℝ → ℝ := fun x =>
    Ru (a + 2) 0 + Su (a + 2) 0 + Ru a 2 + Su a 2 + 2 * (x.1 + x.2) * (Ru a 1 - Ru (a + 1) 0) +
      2 * (x.1 + l - x.2) * (Su a 1 - Su (a + 1) 0) + (x.1 + x.2) ^ 2 * Rp +
      (x.1 + l - x.2) ^ 2 * Sp - 2 * Ru (a + 1) 1 - 2 * Su (a + 1) 1
  let free := (solveEdge k l Su Ru).1
  let free₂ := (solveEdge k l Su Ru).2.1
  if 0 ≤ free ∧ 0 ≤ free₂ ∧ free₂ ≤ l then (free, free₂)
  else
    let c₁ : ℝ × ℝ := (0, max 0 (min l (r₂ / (Rp + Sp))))
    let c₂ : ℝ × ℝ := (max 0 (r₁ / (Rp + Sp)), 0)
    let c₃ : ℝ × ℝ := (max 0 ((r₁ - (Rp - Sp) * l) / (Rp + Sp)), l)
    let best₁₂ := if value c₁ ≤ value c₂ then c₁ else c₂
    if value best₁₂ ≤ value c₃ then best₁₂ else c₃

/-- On `[0, l]`, the quadratic `A t² - 2 r t` with `A > 0` is least at its stationary point `r / A`
clamped to `[0, l]`: with `s = r / A`, it is `A ((t - s)² - s²)`, and the clamped point is the
point of `[0, l]` nearest to `s`. -/
private theorem l5_clamp_le {A r l t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (htl : t ≤ l) :
    A * max 0 (min l (r / A)) ^ 2 - 2 * r * max 0 (min l (r / A)) ≤ A * t ^ 2 - 2 * r * t := by
  have hr : r = A * (r / A) := (mul_div_cancel₀ r hA.ne').symm
  generalize r / A = s at hr ⊢
  subst hr
  have key : (max 0 (min l s) - s) ^ 2 ≤ (t - s) ^ 2 := by
    rcases le_total s 0 with hs | hs
    · rw [min_eq_right (hs.trans (ht.trans htl)), max_eq_left hs]
      nlinarith
    · rcases le_total s l with hsl | hsl
      · rw [min_eq_right hsl, max_eq_right hs]
        nlinarith [sq_nonneg (t - s)]
      · rw [min_eq_left hsl, max_eq_right (ht.trans htl)]
        nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hA.le]

/-- On `[0, ∞)`, the quadratic `A t² - 2 r t` with `A > 0` is least at `max 0 (r / A)`. -/
private theorem l5_clamp_le' {A r t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    A * max 0 (r / A) ^ 2 - 2 * r * max 0 (r / A) ≤ A * t ^ 2 - 2 * r * t := by
  have hr : r = A * (r / A) := (mul_div_cancel₀ r hA.ne').symm
  generalize r / A = s at hr ⊢
  subst hr
  have key : (max 0 s - s) ^ 2 ≤ (t - s) ^ 2 := by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_left hs]
      nlinarith
    · rw [max_eq_right hs]
      nlinarith [sq_nonneg (t - s)]
  nlinarith [mul_le_mul_of_nonneg_left key hA.le]

/-- The best of three candidates for the value `v`, as `solveEdgeBox` chooses it: the better of
the first two, unless the third is strictly better. -/
private def l5_best (v : ℝ × ℝ → ℝ) (c₁ c₂ c₃ : ℝ × ℝ) : ℝ × ℝ :=
  if v (if v c₁ ≤ v c₂ then c₁ else c₂) ≤ v c₃ then (if v c₁ ≤ v c₂ then c₁ else c₂) else c₃

/-- The best of three candidates is one of them, and its value is at most that of each. -/
private theorem l5_best_spec (v : ℝ × ℝ → ℝ) {s : Set (ℝ × ℝ)} {c₁ c₂ c₃ : ℝ × ℝ} (h₁ : c₁ ∈ s)
    (h₂ : c₂ ∈ s) (h₃ : c₃ ∈ s) :
    l5_best v c₁ c₂ c₃ ∈ s ∧ v (l5_best v c₁ c₂ c₃) ≤ v c₁ ∧ v (l5_best v c₁ c₂ c₃) ≤ v c₂ ∧
      v (l5_best v c₁ c₂ c₃) ≤ v c₃ := by
  unfold l5_best
  split_ifs <;> refine ⟨by assumption, ?_, ?_, ?_⟩ <;> linarith

/-- `solveEdgeBox`, written with a function `v` equal to its value function, and with
`A = R' + S'`, `B = R' - S'` and the right-hand sides `r₁`, `r₂` of Eq. (5) named. -/
private theorem l5_solveEdgeBox_eq (k : ℕ) (l : ℝ) (Su Ru : ℤ → ℕ → ℝ) (v : ℝ × ℝ → ℝ)
    (hv : ∀ x : ℝ × ℝ, Ru (-(k : ℤ) + 2) 0 + Su (-(k : ℤ) + 2) 0 + Ru (-(k : ℤ)) 2 +
      Su (-(k : ℤ)) 2 + 2 * (x.1 + x.2) * (Ru (-(k : ℤ)) 1 - Ru (-(k : ℤ) + 1) 0) +
      2 * (x.1 + l - x.2) * (Su (-(k : ℤ)) 1 - Su (-(k : ℤ) + 1) 0) +
      (x.1 + x.2) ^ 2 * Ru (-(k : ℤ)) 0 + (x.1 + l - x.2) ^ 2 * Su (-(k : ℤ)) 0 -
      2 * Ru (-(k : ℤ) + 1) 1 - 2 * Su (-(k : ℤ) + 1) 1 = v x)
    {A B r₁ r₂ : ℝ} (hA : Ru (-(k : ℤ)) 0 + Su (-(k : ℤ)) 0 = A)
    (hB : Ru (-(k : ℤ)) 0 - Su (-(k : ℤ)) 0 = B)
    (hr₁ : Ru (-(k : ℤ) + 1) 0 + Su (-(k : ℤ) + 1) 0 - l * Su (-(k : ℤ)) 0 - Ru (-(k : ℤ)) 1 -
      Su (-(k : ℤ)) 1 = r₁)
    (hr₂ : Ru (-(k : ℤ) + 1) 0 - Su (-(k : ℤ) + 1) 0 + l * Su (-(k : ℤ)) 0 - Ru (-(k : ℤ)) 1 +
      Su (-(k : ℤ)) 1 = r₂) :
    solveEdgeBox k l Su Ru =
      if 0 ≤ (solveEdge k l Su Ru).1 ∧ 0 ≤ (solveEdge k l Su Ru).2.1 ∧
          (solveEdge k l Su Ru).2.1 ≤ l then ((solveEdge k l Su Ru).1, (solveEdge k l Su Ru).2.1)
      else l5_best v (0, max 0 (min l (r₂ / A))) (max 0 (r₁ / A), 0)
        (max 0 ((r₁ - B * l) / A), l) := by
  subst hA hB hr₁ hr₂
  obtain rfl := funext hv
  rfl

/-- **The optimal boundary points are optimal** (`txt:boundary`): `solveEdgeBox` returns a
minimizer of
`Q(P(u, ·, ·))` over the feasible placements. -/
theorem isMinOn_solveEdgeBox (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    {u : V} (hu : u ≠ T.root) (hl : 0 ≤ T.len u) :
    let x := solveEdgeBox k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
    x ∈ box T u ∧ IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x := by
  intro x
  obtain ⟨A, hA⟩ : ∃ A, R T δ (-(k : ℤ)) 0 u + S T δ (-(k : ℤ)) 0 u = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, R T δ (-(k : ℤ)) 0 u - S T δ (-(k : ℤ)) 0 u = B := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r, R T δ (-(k : ℤ) + 1) 0 u + S T δ (-(k : ℤ) + 1) 0 u -
      T.len u * S T δ (-(k : ℤ)) 0 u - R T δ (-(k : ℤ)) 1 u - S T δ (-(k : ℤ)) 1 u = r :=
    ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, R T δ (-(k : ℤ) + 1) 0 u - S T δ (-(k : ℤ) + 1) 0 u +
      T.len u * S T δ (-(k : ℤ)) 0 u - R T δ (-(k : ℤ)) 1 u + S T δ (-(k : ℤ)) 1 u = r :=
    ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [← hA]
    exact add_pos (R_neg_zero_pos hT δ k hδ hu) (S_neg_zero_pos hT δ k hδ u)
  -- By Eq. (S2), `Q(y) = Q(0, 0) + y ⬝ᵥ H y - 2 (r₁ y₁ + r₂ y₂)`.
  have hQ : ∀ y₁ y₂ : ℝ, Q T δ k u y₁ y₂ = Q T δ k u 0 0 + A * (y₁ ^ 2 + y₂ ^ 2) +
      2 * B * y₁ * y₂ - 2 * r₁ * y₁ - 2 * r₂ * y₂ := by
    intro y₁ y₂
    rw [← hA, ← hB, ← hr₁, ← hr₂, lemma3 hT δ k hδ hu y₁ y₂, lemma3 hT δ k hδ hu 0 0,
      show (1 : ℤ) - k = -k + 1 by ring]
    ring
  have hx : x = _ := l5_solveEdgeBox_eq k (T.len u) (fun a b => S T δ a b u)
    (fun a b => R T δ a b u) (fun y : ℝ × ℝ => Q T δ k u y.1 y.2) (fun y => by
      show _ = Q T δ k u y.1 y.2
      rw [lemma3 hT δ k hδ hu, ← show -(k : ℤ) + 1 = 1 - k by ring,
        ← show -(k : ℤ) + 2 = 2 - k by ring]) hA hB hr₁ hr₂
  rw [hx]
  have hmin : ∀ y₁ y₂ : ℝ, Q T δ k u
      (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).1
      (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).2.1 ≤
        Q T δ k u y₁ y₂ :=
    (isMinOn_solveEdge hT δ k hδ hu).2
  split_ifs with hfree
  · -- The unconstrained minimizer is feasible.
    exact ⟨hfree, fun y _ => hmin y.1 y.2⟩
  · -- A minimizer over the feasible set lies on one of the three sides, where the candidate of
    -- that side is optimal.
    obtain ⟨xs, hxs, hxsmin⟩ := exists_isMinOn_box hT δ k hδ hu hl
    have hbd := mem_boundary_of_isMinOn_box hT δ k hδ hu
      (xh := ((solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).1,
        (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).2.1))
      hmin hfree hxs hxsmin
    have hc₁ : ((0 : ℝ), max 0 (min (T.len u) (r₂ / A))) ∈ box T u :=
      ⟨le_rfl, le_max_left _ _, max_le hl (min_le_left _ _)⟩
    have hc₂ : (max 0 (r₁ / A), (0 : ℝ)) ∈ box T u := ⟨le_max_left _ _, le_rfl, hl⟩
    have hc₃ : (max 0 ((r₁ - B * T.len u) / A), T.len u) ∈ box T u :=
      ⟨le_max_left _ _, hl, le_rfl⟩
    obtain ⟨hmem, h₁, h₂, h₃⟩ := l5_best_spec (fun y : ℝ × ℝ => Q T δ k u y.1 y.2) hc₁ hc₂ hc₃
    refine ⟨hmem, fun y hy => le_trans ?_ (hxsmin hy)⟩
    have e₂ := hQ xs.1 xs.2
    rcases hbd with h | h | h
    · -- The side `x₁ = 0`.
      refine h₁.trans ?_
      show Q T δ k u 0 _ ≤ Q T δ k u xs.1 xs.2
      have e₁ := hQ 0 (max 0 (min (T.len u) (r₂ / A)))
      have key := l5_clamp_le (r := r₂) hApos hxs.2.1 hxs.2.2
      rw [h] at e₂ ⊢
      linarith
    · -- The side `x₂ = 0`.
      refine h₂.trans ?_
      show Q T δ k u _ 0 ≤ Q T δ k u xs.1 xs.2
      have e₁ := hQ (max 0 (r₁ / A)) 0
      have key := l5_clamp_le' (r := r₁) hApos hxs.1
      rw [h] at e₂ ⊢
      linarith
    · -- The side `x₂ = l(u)`.
      refine h₃.trans ?_
      show Q T δ k u _ (T.len u) ≤ Q T δ k u xs.1 xs.2
      have e₁ := hQ (max 0 ((r₁ - B * T.len u) / A)) (T.len u)
      have key := l5_clamp_le' (r := r₁ - B * T.len u) hApos hxs.1
      rw [h] at e₂ ⊢
      linarith

end Apples
