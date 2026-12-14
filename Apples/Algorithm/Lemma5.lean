module

public import Apples.Algorithm.Lemma4
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Deriv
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

/-- `∂²Q/∂x₁² = 2 (R'(-k, u) + S'(-k, u))`. -/
theorem hessian_fst_fst (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u t x₂) s) x₁ =
      2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) := by
  sorry

/-- `∂²Q/∂x₂∂x₁ = 2 (R'(-k, u) - S'(-k, u))`. -/
theorem hessian_fst_snd (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u t s) x₁) x₂ =
      2 * (R T δ (-k) 0 u - S T δ (-k) 0 u) := by
  sorry

/-- `∂²Q/∂x₂² = 2 (R'(-k, u) + S'(-k, u))`. -/
theorem hessian_snd_snd (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    deriv (fun s => deriv (fun t => Q T δ k u x₁ t) s) x₂ =
      2 * (R T δ (-k) 0 u + S T δ (-k) 0 u) := by
  sorry

/-- The Hessian matrix of `Q(P(u, x₁, x₂))`: `2H`. -/
def hessian (T : RootedTree V) (δ : V → ℝ) (k : ℕ) (u : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (R T δ (-k) 0 u + S T δ (-k) 0 u), 2 * (R T δ (-k) 0 u - S T δ (-k) 0 u);
     2 * (R T δ (-k) 0 u - S T δ (-k) 0 u), 2 * (R T δ (-k) 0 u + S T δ (-k) 0 u)]

/-- **The eigenvalues of the Hessian are `4R'(-k, u)` and `4S'(-k, u)`**: its characteristic
polynomial at `μ` is `(4R' - μ)(4S' - μ)`. The appendix's `2R'` and `2S'` are the eigenvalues of
`H`. -/
theorem det_hessian_sub (δ : V → ℝ) (k : ℕ) (u : V) (μ : ℝ) :
    (hessian T δ k u - μ • 1).det = (4 * R T δ (-k) 0 u - μ) * (4 * S T δ (-k) 0 u - μ) := by
  sorry

theorem hessian_posSemidef (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 ≤ δ i) (k : ℕ)
    (u : V) : (hessian T δ k u).PosSemidef := by
  sorry

/-- **Lemma 5** (`lem:5`): `Q(P(u, x₁, x₂))` is a convex function of `(x₁, x₂)`. -/
theorem lemma5 (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 ≤ δ i) (k : ℕ) {u : V}
    (hu : u ≠ T.root) : ConvexOn ℝ Set.univ fun x : ℝ × ℝ => Q T δ k u x.1 x.2 := by
  sorry

/-- **The solution of Eq. (5) need not satisfy the constraints** (`txt:nonneg`): on the tree with
two leaves, with `δ = 1/4` and `k = 0`, the optimal placement on the edge above the leaf `1` has
`x₁ = -1/4`. -/
theorem solveEdge_counterexample :
    (solveEdge 0 (twoLeaves.len 1) (fun a b => S twoLeaves (fun _ => 1 / 4) a b 1)
      (fun a b => R twoLeaves (fun _ => 1 / 4) a b 1)).1 = -1 / 4 := by
  sorry

/-- The feasible placements on the edge above `u`: `0 ≤ x₁` and `0 ≤ x₂ ≤ l(u)`. -/
def box (T : RootedTree V) (u : V) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ T.len u}

/-- The minimum of `Q(P(u, ·, ·))` over the feasible placements exists. -/
theorem exists_isMinOn_box (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    {u : V} (hu : u ≠ T.root) (hl : 0 ≤ T.len u) :
    ∃ x ∈ box T u, IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x := by
  sorry

/-- **Optimal boundary points** (`txt:boundary`): when the unconstrained minimizer `x̂` lies
outside the feasible set, every minimizer over the feasible set lies on its boundary:
`x₁ = 0`, `x₂ = 0` or `x₂ = l(u)`. -/
theorem mem_boundary_of_isMinOn_box (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i)
    (k : ℕ) {u : V} (hu : u ≠ T.root) {xh x : ℝ × ℝ}
    (hxh : ∀ y₁ y₂ : ℝ, Q T δ k u xh.1 xh.2 ≤ Q T δ k u y₁ y₂) (hxhC : xh ∉ box T u)
    (hxC : x ∈ box T u) (hx : IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x) :
    x.1 = 0 ∨ x.2 = 0 ∨ x.2 = T.len u := by
  sorry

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

/-- **The optimal boundary points are optimal** (`txt:boundary`): `solveEdgeBox` returns a minimizer of
`Q(P(u, ·, ·))` over the feasible placements. -/
theorem isMinOn_solveEdgeBox (hT : T.IsTree) (δ : V → ℝ) (hδ : ∀ i ∈ T.leaves, 0 < δ i) (k : ℕ)
    {u : V} (hu : u ≠ T.root) (hl : 0 ≤ T.len u) :
    let x := solveEdgeBox k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u)
    x ∈ box T u ∧ IsMinOn (fun x : ℝ × ℝ => Q T δ k u x.1 x.2) (box T u) x := by
  sorry

end Apples
