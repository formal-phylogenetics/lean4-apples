module

public import Apples.Algorithm.Lemma3
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Lemma 4: the optimal placement on an edge

The paper's Lemma 4 (`lem:4`), proved in the online appendix (lines 797–806): at a minimizer of
`Q(P(u, x₁, x₂))` the partial derivatives of Eq. (S1) vanish, which is the linear system of
Eq. (5) (`eq:5`) with the matrix `H = [R' + S', R' - S'; R' - S', R' + S']`, `R' = R'(-k, u)`,
`S' = S'(-k, u)`. Its determinant is `4 R' S'`, positive when every `δ_qi > 0`
(`prf:lem4-det`), so the system has one solution, given by Cramer's rule in constant time.

The proof of Theorem 1 adds that "the system of equations will not have a solution iff `δ_qi ≤ 0`
for some `i`" (`prf:thm1-iff`). The "only if" holds (`det_pos`). The "if" does not: for `k = 0`
the weights are all `1`, `R'(0, u)` and `S'(0, u)` count leaves, and the system has one solution
whatever the distances, zero included (`det_pos_of_k_eq_zero`); for `k ≥ 1` a negative distance
gives a defined weight, and the system can have one solution with it (`det_ne_zero_of_neg`).

The proof of Theorem 1 takes the optimum on each edge from Lemma 4, which says that a minimizer
solves Eq. (5). The converse, that the solution of Eq. (5) is a minimizer, is the step it leaves
out: Lemma 4's computation shows that the derivatives of `Q` vanish there
(`hasDerivAt_Q_line_of_normal`), and Lemma 5's convexity makes it a minimizer
(`Apples.isMinOn_solveEdge`, in `Apples.Algorithm.Lemma5`).

## Main results

* `hasDerivAt_Q_fst`, `hasDerivAt_Q_snd`: the partial derivatives of Eq. (S1), as in the appendix.
* `hasDerivAt_Q_line`: the derivative along a line.
* `lemma4`: a minimizer satisfies Eq. (5).
* `hasDerivAt_Q_line_of_normal`: at a solution of Eq. (5), the derivatives vanish.
* `det_H`, `S_neg_zero_pos`, `R_neg_zero_pos`, `det_pos`: `det H = 4 R' S' > 0`.
* `normal_iff`: the solutions of Eq. (5) are the point of `solveEdge`.
* `Q_sub_Q_of_normal`: `Q(y) - Q(x̂)` at a solution `x̂` of Eq. (5).
* `continuous_Q`, `exists_isMin_Q`: a minimizer exists, by compactness.
* `existsUnique_iff_det_ne_zero`: one solution exactly when `H` has full rank.
* `det_pos_of_k_eq_zero`: for `k = 0`, one solution for all distances.
* `det_ne_zero_of_neg`: for `k = 1`, one solution with a negative distance.
* `zero_rule_counterexample`: for `k = 0`, placing `q` at a leaf at distance `0` need not be
  optimal.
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
`∂Q/∂x₁ = -2 Σ_{i ∈ g(u)} δ^{-k} (δ - d_ui - x₁ + x₂ - l(u))`
`- 2 Σ_{i ∉ g(u)} δ^{-k} (δ - d_{p(u)i} - x₁ - x₂)`. -/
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
`∂Q/∂x₂ = 2 Σ_{i ∈ g(u)} δ^{-k} (δ - d_ui - x₁ + x₂ - l(u))`
`- 2 Σ_{i ∉ g(u)} δ^{-k} (δ - d_{p(u)i} - x₁ - x₂)`. -/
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

omit [Fintype V] [DecidableEq V] in
/-- The derivative at `0` of `t ↦ Σ_{i ∈ I} w_i (c_i + s t)²` is `2 s Σ_{i ∈ I} w_i c_i`. -/
theorem hasDerivAt_sum_weighted_sq (I : Finset V) (w c : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ I, w i * (c i + s * t) ^ 2) (2 * s * ∑ i ∈ I, w i * c i) 0 := by
  have h := HasDerivAt.fun_sum (u := I) fun i _ => hasDerivAt_weighted_sq (w i) (c i) s 0
  convert h using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The derivative of Eq. (S1) along the line through `(x₁, x₂)` in the direction `(v₁, v₂)`: it
is `v₁ ∂Q/∂x₁ + v₂ ∂Q/∂x₂`, with the partial derivatives of `hasDerivAt_Q_fst` and
`hasDerivAt_Q_snd`. -/
theorem hasDerivAt_Q_line (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ v₁ v₂ : ℝ) :
    HasDerivAt (fun t => Q T δ k u (x₁ + t * v₁) (x₂ + t * v₂))
      (v₁ * (-2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u)
          - 2 * ∑ i ∈ T.leaves \ T.below u,
            δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂)) +
        v₂ * (2 * ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u)
          - 2 * ∑ i ∈ T.leaves \ T.below u,
            δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂))) 0 := by
  have hfun : (fun t => Q T δ k u (x₁ + t * v₁) (x₂ + t * v₂)) = fun t =>
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) *
          ((δ i - T.dist u i - x₁ + x₂ - T.len u) + (v₂ - v₁) * t) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) *
          ((δ i - T.dist (T.parent u) i - x₁ - x₂) + (-v₁ - v₂) * t) ^ 2 := by
    funext t
    rw [Q_eq_S1 hT δ k hu]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  convert (hasDerivAt_sum_weighted_sq (T.below u) (fun i => δ i ^ (-(k : ℤ)))
      (fun i => δ i - T.dist u i - x₁ + x₂ - T.len u) (v₂ - v₁)).add
    (hasDerivAt_sum_weighted_sq (T.leaves \ T.below u) (fun i => δ i ^ (-(k : ℤ)))
      (fun i => δ i - T.dist (T.parent u) i - x₁ - x₂) (-v₁ - v₂)) using 1
  ring

omit [Fintype V] in
/-- The weighted sum `Σ δ^{-k} (δ - d - A)` in terms of the sums that make up `S` and `R`. -/
theorem sum_weighted_lin (I : Finset V) (δ d : V → ℝ) (k : ℕ) (hδ : ∀ i ∈ I, k = 0 ∨ 0 < δ i)
    (A : ℝ) :
    ∑ i ∈ I, δ i ^ (-(k : ℤ)) * (δ i - d i - A) =
      ∑ i ∈ I, δ i ^ (1 - (k : ℤ)) * d i ^ 0 - ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 1
        - A * ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih fun i hi => hδ i (Finset.mem_insert_of_mem hi),
      zpow_one_sub_eq (hδ a (Finset.mem_insert_self a I))]
    ring

/-- The sum over the leaves below `u` in the derivatives, in terms of `S`. -/
theorem sum_below_lin (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) (u : V)
    (x₁ x₂ : ℝ) :
    ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) =
      S T δ (1 - k) 0 u - S T δ (-k) 1 u - (x₁ + T.len u - x₂) * S T δ (-k) 0 u := by
  rw [show ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) =
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - (x₁ + T.len u - x₂)) from
      Finset.sum_congr rfl fun i _ => by ring,
    sum_weighted_lin (T.below u) δ (fun i => T.dist u i) k
      (fun i hi => weight_of hδ (Finset.filter_subset _ _ hi))]
  rfl

/-- The sum over the other leaves in the derivatives, in terms of `R`. -/
theorem sum_outside_lin (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) (u : V)
    (x₁ x₂ : ℝ) :
    ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) =
      R T δ (1 - k) 0 u - R T δ (-k) 1 u - (x₁ + x₂) * R T δ (-k) 0 u := by
  rw [show ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) =
      ∑ i ∈ T.leaves \ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - (x₁ + x₂)) from
      Finset.sum_congr rfl fun i _ => by ring,
    sum_weighted_lin (T.leaves \ T.below u) δ (fun i => T.dist (T.parent u) i) k
      (fun i hi => weight_of hδ (Finset.mem_sdiff.1 hi).1)]
  rfl

/-- **Lemma 4, Eq. (5)** (`lem:4`): a minimizer `(x̂₁, x̂₂)` of `Q(P(u, x₁, x₂))` over all reals
satisfies `H (x̂₁, x̂₂) = (R'(1-k) + S'(1-k) - l(u) S' - R(-k,1) - S(-k,1),
R'(1-k) - S'(1-k) + l(u) S' - R(-k,1) + S(-k,1))`. -/
theorem lemma4 (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V}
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
  rw [sum_below_lin δ k hδ, sum_outside_lin δ k hδ] at e₁ e₂
  constructor <;> linarith

/-- **Lemma 4, its computation read backwards** (`lem:4`): Eq. (5) says that the partial
derivatives of Eq. (S1) vanish (`hasDerivAt_Q_fst`, `hasDerivAt_Q_snd`), so at a solution of
Eq. (5) the derivative of `Q(P(u, ·, ·))` along every line is `0`. -/
theorem hasDerivAt_Q_line_of_normal (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) {x₁ x₂ : ℝ}
    (h₁ : (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u)
    (h₂ : (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u) (v₁ v₂ : ℝ) :
    HasDerivAt (fun t => Q T δ k u (x₁ + t * v₁) (x₂ + t * v₂)) 0 0 := by
  convert hasDerivAt_Q_line hT δ k hu x₁ x₂ v₁ v₂ using 1
  rw [sum_below_lin δ k hδ, sum_outside_lin δ k hδ]
  linear_combination (-2 * v₁) * h₁ + (-2 * v₂) * h₂

/-- **`det H = 4 R'(-k, u) S'(-k, u)`** (`prf:lem4-det`). -/
theorem det_H (r s : ℝ) : (r + s) * (r + s) - (r - s) * (r - s) = 4 * r * s := by
  ring

/-- With every `δ_qi > 0`, `S'(-k, u) > 0`. -/
theorem S_neg_zero_pos (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    (u : V) : 0 < S T δ (-k) 0 u := by
  refine Finset.sum_pos (fun i hi => ?_) (RootedTree.below_nonempty hT u)
  rw [pow_zero, mul_one]
  exact zpow_neg_pos_of (weight_of hδ (Finset.filter_subset _ _ hi))

/-- With every `δ_qi > 0`, `R'(-k, u) > 0` for `u` other than the root. -/
theorem R_neg_zero_pos (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    {u : V} (hu : u ≠ T.root) : 0 < R T δ (-k) 0 u := by
  refine Finset.sum_pos (fun i hi => ?_) ⟨T.root, Finset.mem_sdiff.2
    ⟨T.root_mem_leaves, RootedTree.root_not_mem_below hT hu⟩⟩
  rw [pow_zero, mul_one]
  exact zpow_neg_pos_of (weight_of hδ (Finset.mem_sdiff.1 hi).1)

/-- **`H` has full rank** (`prf:lem4-det`): its determinant is positive when every `δ_qi > 0`. -/
theorem det_pos (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V}
    (hu : u ≠ T.root) :
    0 < (R T δ (-k) 0 u + S T δ (-k) 0 u) * (R T δ (-k) 0 u + S T δ (-k) 0 u) -
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * (R T δ (-k) 0 u - S T δ (-k) 0 u) := by
  rw [det_H]
  have := R_neg_zero_pos hT δ k hδ hu
  have := S_neg_zero_pos hT δ k hδ u
  positivity

/-- **The solutions of Eq. (5)** are the point that `solveEdge` computes by Cramer's rule, from the
rows of `S` and `R` at `u`. -/
theorem normal_iff (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    {u : V}
    (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    ((R T δ (-k) 0 u + S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u + S T δ (1 - k) 0 u - T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u - S T δ (-k) 1 u ∧
      (R T δ (-k) 0 u - S T δ (-k) 0 u) * x₁ + (R T δ (-k) 0 u + S T δ (-k) 0 u) * x₂ =
        R T δ (1 - k) 0 u - S T δ (1 - k) 0 u + T.len u * S T δ (-k) 0 u
          - R T δ (-k) 1 u + S T δ (-k) 1 u) ↔
      x₁ = (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).1 ∧
        x₂ = (solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)).2.1 := by
  have hR := R_neg_zero_pos hT δ k hδ hu
  have hS := S_neg_zero_pos hT δ k hδ u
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
theorem Q_sub_Q_of_normal (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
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
  rw [lemma3 hT δ k hδ hu, lemma3 hT δ k hδ hu]
  linear_combination (2 * (y₁ - x₁)) * h₁ + (2 * (y₂ - x₂)) * h₂

/-- `Q(P(u, x₁, x₂))` is continuous in `(x₁, x₂)`: by Eq. (S2) it is a polynomial. -/
theorem continuous_Q (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) :
    Continuous fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  simp only [lemma3 hT δ k hδ hu]
  fun_prop

/-- **A minimizer of `Q(P(u, ·, ·))` exists**, by compactness, an argument that is not the
paper's: the proof of Theorem 1 takes the minimizer from Lemmas 4 and 5 (`isMinOn_solveEdge`). The
set `K` of the placements `y` with `Q(y) ≤ Q(0, 0)` contains `(0, 0)`, is closed, and is bounded:
at the solution `x̂` of Eq. (5),
`Q(y) - Q(x̂) = R' ((y₁ - x̂₁) + (y₂ - x̂₂))² + S' ((y₁ - x̂₁) - (y₂ - x̂₂))²` (Eq. (S2)) with
`R', S' > 0`. A minimizer of `Q` on the compact set `K` is a minimizer. -/
theorem exists_isMin_Q (hT : T.IsTree) (δ : V → ℝ) (k : ℕ)
    (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V} (hu : u ≠ T.root) :
    ∃ x : ℝ × ℝ, ∀ y₁ y₂ : ℝ, Q T δ k u x.1 x.2 ≤ Q T δ k u y₁ y₂ := by
  have hcont := continuous_Q hT δ k hδ hu
  set e := solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
  obtain ⟨h₁, h₂⟩ := (normal_iff hT δ k hδ hu e.1 e.2.1).2 ⟨rfl, rfl⟩
  have hR := R_neg_zero_pos hT δ k hδ hu
  have hS := S_neg_zero_pos hT δ k hδ u
  obtain ⟨D, hD⟩ : ∃ D, Q T δ k u 0 0 - Q T δ k u e.1 e.2.1 = D := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [← hD, Q_sub_Q_of_normal hT δ k hδ hu h₁ h₂ 0 0]
    positivity
  obtain ⟨M, hM⟩ : ∃ M, D / R T δ (-k) 0 u + D / S T δ (-k) 0 u = M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ by positivity
  let K : Set (ℝ × ℝ) := {y | Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0}
  have hKsub :
      K ⊆ Set.Icc (e.1 - M - 1) (e.1 + M + 1) ×ˢ Set.Icc (e.2.1 - M - 1) (e.2.1 + M + 1) := by
    intro y hy
    have hy' : Q T δ k u y.1 y.2 ≤ Q T δ k u 0 0 := by
      simp only [K, Set.mem_ofPred_eq] at hy
      exact hy
    have hd := Q_sub_Q_of_normal hT δ k hδ hu h₁ h₂ y.1 y.2
    have ha : ((y.1 - e.1) + (y.2 - e.2.1)) ^ 2 ≤ D / R T δ (-k) 0 u := by
      rw [le_div_iff₀ hR]
      nlinarith [mul_nonneg hS.le (sq_nonneg ((y.1 - e.1) - (y.2 - e.2.1)))]
    have hb : ((y.1 - e.1) - (y.2 - e.2.1)) ^ 2 ≤ D / S T δ (-k) 0 u := by
      rw [le_div_iff₀ hS]
      nlinarith [mul_nonneg hR.le (sq_nonneg ((y.1 - e.1) + (y.2 - e.2.1)))]
    have hc₁ : (y.1 - e.1) ^ 2 ≤ M := by nlinarith [sq_nonneg (y.2 - e.2.1)]
    have hc₂ : (y.2 - e.2.1) ^ 2 ≤ M := by nlinarith [sq_nonneg (y.1 - e.1)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (y.1 - e.1 - M - 1), sq_nonneg (y.1 - e.1 + M + 1),
        sq_nonneg (y.2 - e.2.1 - M - 1), sq_nonneg (y.2 - e.2.1 + M + 1), mul_nonneg hM0 hM0]
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le hcont continuous_const) hKsub
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := by
    simp only [K, Set.mem_ofPred_eq]
    exact le_rfl
  obtain ⟨x, -, hxmin⟩ := hK.exists_isMinOn ⟨_, h0K⟩ hcont.continuousOn
  have hmin : ∀ y ∈ K, Q T δ k u x.1 x.2 ≤ Q T δ k u y.1 y.2 := isMinOn_iff.1 hxmin
  refine ⟨x, fun y₁ y₂ => ?_⟩
  have h0 := hmin _ h0K
  by_cases hy : Q T δ k u y₁ y₂ ≤ Q T δ k u 0 0
  · have hyK : ((y₁, y₂) : ℝ × ℝ) ∈ K := by
      simp only [K, Set.mem_ofPred_eq]
      exact hy
    have h := hmin (y₁, y₂) hyK
    dsimp only at h
    exact h
  · exact h0.trans (not_le.1 hy).le

/-- **Unique solution iff full rank** (`prf:lem4-det`): the system `A x₁ + B x₂ = r₁`,
`B x₁ + A x₂ = r₂` of Eq. (5), with `A = R' + S'` and `B = R' - S'`, has exactly one solution
exactly
when the determinant `A² - B²` of its matrix is not zero. -/
theorem existsUnique_iff_det_ne_zero (A B r₁ r₂ : ℝ) :
    (∃! x : ℝ × ℝ, A * x.1 + B * x.2 = r₁ ∧ B * x.1 + A * x.2 = r₂) ↔ A * A - B * B ≠ 0 := by
  constructor
  · -- If `A² = B²`, then `A = B` or `A = -B`, and `(1, -1)` or `(1, 1)` is in the kernel: adding it
    -- to a solution gives another.
    rintro ⟨x, ⟨hx₁, hx₂⟩, huniq⟩ hdet
    have hAB : (A - B) * (A + B) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 hAB with h | h
    · have := huniq (x.1 + 1, x.2 - 1)
        ⟨by linear_combination hx₁ + h, by linear_combination hx₂ - h⟩
      simpa using congrArg Prod.fst this
    · have := huniq (x.1 + 1, x.2 + 1)
        ⟨by linear_combination hx₁ + h, by linear_combination hx₂ + h⟩
      simpa using congrArg Prod.fst this
  · -- Cramer's rule.
    intro hdet
    refine ⟨((A * r₁ - B * r₂) / (A * A - B * B), (A * r₂ - B * r₁) / (A * A - B * B)),
      ⟨?_, ?_⟩, fun y ⟨hy₁, hy₂⟩ => Prod.ext ?_ ?_⟩
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
    · rw [eq_div_iff hdet]
      linear_combination A * hy₁ - B * hy₂
    · rw [eq_div_iff hdet]
      linear_combination A * hy₂ - B * hy₁

/-- **The "if" of `prf:thm1-iff` fails**: for `k = 0` the determinant of `H` is positive for any
distances, zero distances included, so Eq. (5) has one solution. -/
theorem det_pos_of_k_eq_zero (hT : T.IsTree) (δ : V → ℝ) {u : V} (hu : u ≠ T.root) :
    0 < (R T δ (-(0 : ℕ)) 0 u + S T δ (-(0 : ℕ)) 0 u) *
        (R T δ (-(0 : ℕ)) 0 u + S T δ (-(0 : ℕ)) 0 u) -
      (R T δ (-(0 : ℕ)) 0 u - S T δ (-(0 : ℕ)) 0 u) *
        (R T δ (-(0 : ℕ)) 0 u - S T δ (-(0 : ℕ)) 0 u) := by
  rw [det_H]
  have hS : 0 < S T δ (-(0 : ℕ)) 0 u := by
    refine Finset.sum_pos (fun i _ => by simp) (RootedTree.below_nonempty hT u)
  have hR : 0 < R T δ (-(0 : ℕ)) 0 u := by
    refine Finset.sum_pos (fun i _ => by simp) ⟨T.root, Finset.mem_sdiff.2
      ⟨T.root_mem_leaves, RootedTree.root_not_mem_below hT hu⟩⟩
  positivity

/-- **The "if" of `prf:thm1-iff` fails for `k = 1`** with a negative distance: on the tree with
two leaves, with `δ_q0 = -1` and `δ_q1 = 1`, the determinant of `H` is `4 R' S' = -4`, which is
not zero, so Eq. (5) has one solution. -/
theorem det_ne_zero_of_neg :
    (R twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1 + S twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1) *
        (R twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1 + S twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1) -
      (R twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1 - S twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1) *
        (R twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1 - S twoLeaves ![-1, 1] (-(1 : ℕ)) 0 1) = -4 := by
  rw [det_H, twoLeaves_R, twoLeaves_S]
  norm_num

/-- **For `k = 0`, the rule for a zero distance is not optimal** (`prf:zero`): the proof of
Theorem 1 places `q` at a leaf `i` with `δ_qi = 0` ("we make `q` sister to `i`", lines 814–815).
On the tree `twoLeaves`, whose root `0` is the paper's leaf `1` and whose leaf `1` is below an edge
of length `1`, with `k = 0`, `δ_q0 = 3` and `δ_q1 = 0`, that placement (`x₁ = 0`, `x₂ = l(1) = 1`
on the edge above the leaf `1`) has error `4`. The placement `x₁ = x₂ = 1`, which satisfies the
constraints, has error `2`, and the placement `x₁ = 1`, `x₂ = 2` has error `0`. -/
theorem zero_rule_counterexample :
    Q twoLeaves ![3, 0] 0 1 0 (twoLeaves.len 1) = 4 ∧ Q twoLeaves ![3, 0] 0 1 1 1 = 2 ∧
      Q twoLeaves ![3, 0] 0 1 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [lemma3 twoLeaves_isTree _ 0 (Or.inl rfl) (by decide)]
    simp only [twoLeaves_S, twoLeaves_R, show twoLeaves.len 1 = 1 from rfl]
    norm_num

end Apples
