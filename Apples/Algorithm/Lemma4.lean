module

public import Apples.Algorithm.Lemma3
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Lemma 4: the optimal placement on an edge

The paper's Lemma 4 (`lem:4`), proved in the online appendix (lines 797–806): at a minimizer of
`Q(P(u, x₁, x₂))` the partial derivatives of Eq. (S1) vanish, which is the linear system of
Eq. (5) (`eq:5`) with the matrix `H = [R' + S', R' - S'; R' - S', R' + S']`, `R' = R'(-k, u)`,
`S' = S'(-k, u)`. Its determinant is `4 R' S'`, positive when every `δ_qi > 0`
(`prf:lem4-det`), so the system has one solution, given by Cramer's rule in constant time.

The proof of Theorem 1 adds that "the system of equations will not have a solution iff `δ_qi ≤ 0`
for some `i`" (`prf:thm1-iff`). The "only if" holds (`det_pos`). The "if" does not: for `k = 0`
the weights are all `1`, `R'(0, u)` and `S'(0, u)` count leaves, and the system has one solution
whatever the distances, zero included (`det_pos_of_k_eq_zero`).

That the solution of Eq. (5) is the minimizer, which Theorem 1 uses, is the convexity of Lemma 5,
in the form `Q(y) - Q(x̂) = R' ((y₁ - x̂₁) + (y₂ - x̂₂))² + S' ((y₁ - x̂₁) - (y₂ - x̂₂))²` at a
solution `x̂` (`Q_sub_Q_of_normal`), which Eq. (S2) gives.

## Main results

* `hasDerivAt_Q_fst`, `hasDerivAt_Q_snd`: the partial derivatives of Eq. (S1), as in the appendix.
* `lemma4`: a minimizer satisfies Eq. (5).
* `det_H`, `S_neg_zero_pos`, `R_neg_zero_pos`, `det_pos`: `det H = 4 R' S' > 0`.
* `normal_iff`: the solutions of Eq. (5) are the point of `solveEdge`.
* `Q_sub_Q_of_normal`, `isMinOn_solveEdge`: that point minimizes `Q(P(u, ·, ·))`.
* `det_pos_of_k_eq_zero`: for `k = 0`, one solution for all distances.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- The derivative of `w (c + s y)²`. -/
theorem hasDerivAt_weighted_sq (w c s y : ℝ) :
    HasDerivAt (fun y => w * (c + s * y) ^ 2) (w * (2 * (c + s * y) * s)) y := by
  have h : HasDerivAt (fun y => c + s * y) s y := by
    simpa using ((hasDerivAt_id y).const_mul s).const_add c
  have h2 : HasDerivAt (fun y => (c + s * y) ^ 2) (2 * (c + s * y) * s) y := by
    have := h.fun_pow 2
    simpa using this
  exact h2.const_mul w

/-- Eq. (S1) as a function of `x₁`. -/
theorem Q_fst_eq (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root) (x₂ : ℝ) :
    (fun y => Q T δ k u y x₂) = fun y =>
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i + x₂ - T.len u) + (-1) * y) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i - x₂) + (-1) * y) ^ 2 := by
  funext y
  rw [Q_eq_S1 hT δ k hu]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- Eq. (S1) as a function of `x₂`. -/
theorem Q_snd_eq (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root) (x₁ : ℝ) :
    (fun y => Q T δ k u x₁ y) = fun y =>
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * ((δ i - T.dist u i - x₁ - T.len u) + 1 * y) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * ((δ i - T.dist (T.parent u) i - x₁) + (-1) * y) ^ 2 := by
  funext y
  rw [Q_eq_S1 hT δ k hu]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- The partial derivative of Eq. (S1) in `x₁`, as in the appendix:
`∂Q/∂x₁ = -2 Σ_{i ∈ g(u)} δ^{-k} (δ - d_ui - x₁ + x₂ - l(u)) - 2 Σ_{i ∉ g(u)} δ^{-k} (δ - d_{p(u)i} - x₁ - x₂)`. -/
theorem hasDerivAt_Q_fst (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    HasDerivAt (fun y => Q T δ k u y x₂)
      (-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u)
        - 2 * ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂)) x₁ := by
  rw [Q_fst_eq hT δ k hu]
  have h := (HasDerivAt.fun_sum (u := T.below u) fun i _ =>
      hasDerivAt_weighted_sq (δ i ^ (-(k : ℤ))) (δ i - T.dist u i + x₂ - T.len u) (-1) x₁).add
    (HasDerivAt.fun_sum (u := T.leaves \ T.below u) fun i _ =>
      hasDerivAt_weighted_sq (δ i ^ (-(k : ℤ))) (δ i - T.dist (T.parent u) i - x₂) (-1) x₁)
  convert h using 1
  rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- The partial derivative of Eq. (S1) in `x₂`:
`∂Q/∂x₂ = 2 Σ_{i ∈ g(u)} δ^{-k} (δ - d_ui - x₁ + x₂ - l(u)) - 2 Σ_{i ∉ g(u)} δ^{-k} (δ - d_{p(u)i} - x₁ - x₂)`. -/
theorem hasDerivAt_Q_snd (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    HasDerivAt (fun y => Q T δ k u x₁ y)
      (2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u)
        - 2 * ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂)) x₂ := by
  rw [Q_snd_eq hT δ k hu]
  have h := (HasDerivAt.fun_sum (u := T.below u) fun i _ =>
      hasDerivAt_weighted_sq (δ i ^ (-(k : ℤ))) (δ i - T.dist u i - x₁ - T.len u) 1 x₂).add
    (HasDerivAt.fun_sum (u := T.leaves \ T.below u) fun i _ =>
      hasDerivAt_weighted_sq (δ i ^ (-(k : ℤ))) (δ i - T.dist (T.parent u) i - x₁) (-1) x₂)
  convert h using 1
  rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- The weighted sum `Σ δ^{-k} (δ - d - A)` in terms of the sums that make up `S` and `R`. -/
theorem sum_weighted_lin (I : Finset V) (δ d : V → ℝ) (hδ : ∀ i ∈ I, δ i ≠ 0) (k : ℕ) (A : ℝ) :
    ∑ i ∈ I, δ i ^ (-(k : ℤ)) * (δ i - d i - A) =
      ∑ i ∈ I, δ i ^ (1 - (k : ℤ)) * d i ^ 0 - ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 1
        - A * ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have ha0 : δ a ≠ 0 := hδ a (Finset.mem_insert_self a I)
    simp only [Finset.sum_insert ha]
    rw [ih fun i hi => hδ i (Finset.mem_insert_of_mem hi)]
    have h1 : δ a ^ (1 - (k : ℤ)) = δ a ^ (-(k : ℤ)) * δ a := by
      rw [show (1 : ℤ) - k = -k + 1 by ring, zpow_add₀ ha0, zpow_one]
    rw [h1]
    ring

/-- The sum over the leaves below `u` in the derivatives, in terms of `S`. -/
theorem sum_below_lin (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) (u : V) (x₁ x₂ : ℝ) :
    ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) =
      S T δ (1 - k) 0 u - S T δ (-k) 1 u - (x₁ + T.len u - x₂) * S T δ (-k) 0 u := by
  rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) =
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - (x₁ + T.len u - x₂)) from
      Finset.sum_congr rfl fun i _ => by ring,
    sum_weighted_lin (T.below u) δ (fun i => T.dist u i)
      (fun i hi => (hδ i (Finset.filter_subset _ _ hi)).ne') k]
  rfl

/-- The sum over the other leaves in the derivatives, in terms of `R`. -/
theorem sum_outside_lin (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) (u : V) (x₁ x₂ : ℝ) :
    ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) =
      R T δ (1 - k) 0 u - R T δ (-k) 1 u - (x₁ + x₂) * R T δ (-k) 0 u := by
  rw [show ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) =
      ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - (x₁ + x₂)) from
      Finset.sum_congr rfl fun i _ => by ring,
    sum_weighted_lin (T.leaves \ T.below u) δ (fun i => T.dist (T.parent u) i)
      (fun i hi => (hδ i (Finset.mem_sdiff.1 hi).1).ne') k]
  rfl

/-- **Lemma 4, Eq. (5)** (`lem:4`): a minimizer `(x̂₁, x̂₂)` of `Q(P(u, x₁, x₂))` over all reals
satisfies `H (x̂₁, x̂₂) = (R'(1-k) + S'(1-k) - l(u) S' - R(-k,1) - S(-k,1),
R'(1-k) - S'(1-k) + l(u) S' - R(-k,1) + S(-k,1))`. -/
theorem lemma4 (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) {u : V}
    (hu : u ≠ T.root) {x₁ x₂ : ℝ} (hmin : ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k u y₁ y₂) :
    (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u ∧
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u := by
  have h₁ : IsLocalMin (fun y => Q T δ k u y x₂) x₁ :=
    Filter.Eventually.of_forall fun y => hmin y x₂
  have h₂ : IsLocalMin (fun y => Q T δ k u x₁ y) x₂ :=
    Filter.Eventually.of_forall fun y => hmin x₁ y
  have e₁ := h₁.hasDerivAt_eq_zero (hasDerivAt_Q_fst hT δ k hu x₁ x₂)
  have e₂ := h₂.hasDerivAt_eq_zero (hasDerivAt_Q_snd hT δ k hu x₁ x₂)
  rw [sum_below_lin δ hδ, sum_outside_lin δ hδ] at e₁ e₂
  constructor <;> linarith

/-- **`det H = 4 R'(-k, u) S'(-k, u)`** (`prf:lem4-det`). -/
theorem det_H (r s : ℝ) : (r + s) * (r + s) - (r - s) * (r - s) = 4 * r * s := by
  ring

/-- With every `δ_qi > 0`, `S'(-k, u) > 0`. -/
theorem S_neg_zero_pos (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    (u : V) : 0 < S T δ (-k) 0 u := by
  refine Finset.sum_pos (fun i hi => ?_) (RootedTree.below_nonempty hT u)
  rw [pow_zero, mul_one]
  exact zpow_pos (hδ i (Finset.filter_subset _ _ hi)) _

/-- With every `δ_qi > 0`, `R'(-k, u) > 0` for `u` other than the root. -/
theorem R_neg_zero_pos (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    {u : V} (hu : u ≠ T.root) : 0 < R T δ (-k) 0 u := by
  refine Finset.sum_pos (fun i hi => ?_) ⟨T.root, Finset.mem_sdiff.2
    ⟨T.root_mem_leaves, RootedTree.root_not_mem_below hT hu⟩⟩
  rw [pow_zero, mul_one]
  exact zpow_pos (hδ i (Finset.mem_sdiff.1 hi).1) _

/-- **`H` has full rank** (`prf:lem4-det`): its determinant is positive when every `δ_qi > 0`. -/
theorem det_pos (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) {u : V}
    (hu : u ≠ T.root) :
    0 < (R T δ (-k) 0 u + S T δ (-k) 0 u) * (R T δ (-k) 0 u + S T δ (-k) 0 u) -
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * (R T δ (-k) 0 u - S T δ (-k) 0 u) := by
  rw [det_H]
  have := R_neg_zero_pos hT δ hδ k hu
  have := S_neg_zero_pos hT δ hδ k u
  positivity

/-- **The solutions of Eq. (5)** are the point that `solveEdge` computes by Cramer's rule, from the
rows of `S` and `R` at `u`. -/
theorem normal_iff (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ) {u : V}
    (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    ((R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u ∧
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u) ↔
      x₁ = (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).1 ∧
        x₂ = (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).2.1 := by
  have hR := R_neg_zero_pos hT δ hδ k hu
  have hS := S_neg_zero_pos hT δ hδ k u
  have hdet : 4 * R T δ (-k) 0 u * S T δ (-k) 0 u ≠ 0 := by positivity
  simp only [solveEdge]
  rw [show -(k : ℤ) + 1 = 1 - k by ring]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [eq_div_iff hdet]
      linear_combination (R T δ (-k) 0 u + S T δ (-k) 0 u) * h1 -
        (R T δ (-k) 0 u - S T δ (-k) 0 u) * h2
    · rw [eq_div_iff hdet]
      linear_combination (R T δ (-k) 0 u + S T δ (-k) 0 u) * h2 -
        (R T δ (-k) 0 u - S T δ (-k) 0 u) * h1
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- At a solution `x̂` of Eq. (5), `Q(y) - Q(x̂) = R' ((y₁ - x̂₁) + (y₂ - x̂₂))² +
S' ((y₁ - x̂₁) - (y₂ - x̂₂))²`. -/
theorem Q_sub_Q_of_normal (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    {u : V} (hu : u ≠ T.root) {x₁ x₂ : ℝ}
    (h₁ : (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u)
    (h₂ : (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u) (y₁ y₂ : ℝ) :
    Q T δ k u y₁ y₂ - Q T δ k u x₁ x₂ =
      R T δ (-k) 0 u * ((y₁ - x₁) + (y₂ - x₂)) ^ 2 +
        S T δ (-k) 0 u * ((y₁ - x₁) - (y₂ - x₂)) ^ 2 := by
  rw [lemma3 hT δ hδ k hu, lemma3 hT δ hδ k hu]
  linear_combination (2 * (y₁ - x₁)) * h₁ + (2 * (y₂ - x₂)) * h₂

/-- **The point of `solveEdge` minimizes** `Q(P(u, x₁, x₂))`, and its third component is the
minimum, by Eq. (S2). -/
theorem isMinOn_solveEdge (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    {u : V} (hu : u ≠ T.root) :
    let e := solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
    e.2.2 = Q T δ k u e.1 e.2.1 ∧ ∀ y₁ y₂ : ℝ, Q T δ k u e.1 e.2.1 ≤ Q T δ k u y₁ y₂ := by
  intro e
  obtain ⟨h1, h2⟩ := (normal_iff hT δ hδ k hu e.1 e.2.1).2 ⟨rfl, rfl⟩
  refine ⟨?_, fun y₁ y₂ => ?_⟩
  · rw [lemma3 hT δ hδ k hu]
    simp only [e, solveEdge]
    rw [show -(k : ℤ) + 1 = 1 - k by ring, show -(k : ℤ) + 2 = 2 - k by ring]
  · have := Q_sub_Q_of_normal hT δ hδ k hu h1 h2 y₁ y₂
    have hR := R_neg_zero_pos hT δ hδ k hu
    have hS := S_neg_zero_pos hT δ hδ k u
    nlinarith [mul_nonneg hR.le (sq_nonneg ((y₁ - e.1) + (y₂ - e.2.1))),
      mul_nonneg hS.le (sq_nonneg ((y₁ - e.1) - (y₂ - e.2.1)))]

/-- **The "if" of `prf:thm1-iff` fails**: for `k = 0` the determinant of `H` is positive for any
distances, zero distances included, so Eq. (5) has one solution. -/
theorem det_pos_of_k_eq_zero (hT : T.IsTree) (δ : V → ℝ) {u : V} (hu : u ≠ T.root) :
    0 < (R T δ (-(0 : ℕ)) 0 u + S T δ (-(0 : ℕ)) 0 u) * (R T δ (-(0 : ℕ)) 0 u + S T δ (-(0 : ℕ)) 0 u) -
      (R T δ (-(0 : ℕ)) 0 u - S T δ (-(0 : ℕ)) 0 u) * (R T δ (-(0 : ℕ)) 0 u - S T δ (-(0 : ℕ)) 0 u) := by
  rw [det_H]
  have hS : 0 < S T δ (-(0 : ℕ)) 0 u := by
    refine Finset.sum_pos (fun i _ => by simp) (RootedTree.below_nonempty hT u)
  have hR : 0 < R T δ (-(0 : ℕ)) 0 u := by
    refine Finset.sum_pos (fun i _ => by simp) ⟨T.root, Finset.mem_sdiff.2
      ⟨T.root_mem_leaves, RootedTree.root_not_mem_below hT hu⟩⟩
  positivity

end Apples
