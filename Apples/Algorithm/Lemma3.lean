module

public import Apples.Description.Placement

/-! # Lemma 3: the error of a placement from `S` and `R`

The paper's Lemma 3 (`lem:3`), proved in the online appendix (lines 790–796). Eq. (2) is
rewritten as Eq. (S1) (`eq:S1`), a sum over the leaves below `u` and a sum over the others, and
then, "by simple rearrangement of the terms", as Eq. (S2) (`eq:S2`), from the values
`S(a, b, u)`, `R(a, b, u)` with `-k ≤ a ≤ 2 - k`, `0 ≤ b ≤ 2`, and `l(u)`: after the linear
precomputation of Lemma 2, the error of any placement takes constant time (`txt:eval`).

**A misprint in Eq. (S2).** The printed quadratic terms are `(x₁ + x₂)² R(-k, 1, u)` and
`(x₁ + l(u) - x₂)² S(-k, 1, u)`. Expanding Eq. (S1) gives `(x₁ + x₂)² R'(-k, u)` and
`(x₁ + l(u) - x₂)² S'(-k, u)`: the coefficient of the square is the sum of the weights. Only this
reading is consistent with Lemma 4's matrix `H` and with Lemma 5's Hessian, which use `R'(-k, u)`
and `S'(-k, u)`. The formalization states the corrected equation (`lemma3`), and shows that the
printed one fails on the tree with two leaves (`lemma3_printed_counterexample`).

The weights `δ^{-k}` are the paper's when `k = 0` (all weights `1`) or every distance is positive;
the rearrangement uses `δ^{-k} δ = δ^{1-k}` and `δ^{-k} δ² = δ^{2-k}`, which hold then.

## Main results

* `Q_eq_S1`: Eq. (S1).
* `lemma3`: Eq. (S2), corrected.
* `lemma3_printed_counterexample`: Eq. (S2) as printed is false.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- **Eq. (S1)** (`eq:S1`):
`Q(P) = Σ_{i ∈ g(u)} δ_qi^{-k} (δ_qi - d_ui - x₁ + x₂ - l(u))²`
`+ Σ_{i ∉ g(u)} δ_qi^{-k} (δ_qi - d_{p(u)i} - x₁ - x₂)²`. -/
theorem Q_eq_S1 (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) {u : V} (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    Q T δ k u x₁ x₂ =
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) ^ 2 +
        ∑ i ∈ T.leaves \ T.below u,
          δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) ^ 2 := by
  have hsub : T.below u ⊆ T.leaves := Finset.filter_subset _ _
  rw [Q, ← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [RootedTree.place_dist hT hu (hsub hi), ite_eq_left hi]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_sdiff.1 hi
    rw [RootedTree.place_dist hT hu hi'.1, ite_eq_right hi'.2]
    ring

/-- With `k = 0` or `d > 0`, `d^{1-k} = d^{-k} d`. -/
theorem zpow_one_sub_eq {k : ℕ} {d : ℝ} (h : k = 0 ∨ 0 < d) :
    d ^ (1 - (k : ℤ)) = d ^ (-(k : ℤ)) * d := by
  rcases h with rfl | h
  · simp
  · rw [show (1 : ℤ) - k = -k + 1 by ring, zpow_add₀ h.ne', zpow_one]

/-- With `k = 0` or `d > 0`, `d^{2-k} = d^{-k} d²`. -/
theorem zpow_two_sub_eq {k : ℕ} {d : ℝ} (h : k = 0 ∨ 0 < d) :
    d ^ (2 - (k : ℤ)) = d ^ (-(k : ℤ)) * d ^ 2 := by
  rcases h with rfl | h
  · simp
  · rw [show (2 : ℤ) - k = -k + 2 by ring, zpow_add₀ h.ne']
    norm_cast

/-- With `k = 0` or `d > 0`, the weight `d^{-k}` is positive. -/
theorem zpow_neg_pos_of {k : ℕ} {d : ℝ} (h : k = 0 ∨ 0 < d) : 0 < d ^ (-(k : ℤ)) := by
  rcases h with rfl | h
  · simp
  · exact zpow_pos h _

/-- The weights `δ^{-k}` are the paper's at every leaf: `k = 0`, or the distance is positive. -/
theorem weight_of {δ : V → ℝ} {k : ℕ} (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {i : V}
    (hi : i ∈ T.leaves) : k = 0 ∨ 0 < δ i :=
  hδ.imp_right fun h => h i hi

omit [Fintype V] in
/-- The expansion of a weighted sum of squares `Σ δ^{-k} (δ - d - A)²` into the sums of the powers
of `δ` and `d` that `S` and `R` are made of. -/
theorem sum_weighted_sq (I : Finset V) (δ d : V → ℝ) (k : ℕ) (hδ : ∀ i ∈ I, k = 0 ∨ 0 < δ i)
    (A : ℝ) :
    ∑ i ∈ I, δ i ^ (-(k : ℤ)) * (δ i - d i - A) ^ 2 =
      ∑ i ∈ I, δ i ^ (2 - (k : ℤ)) * d i ^ 0 + ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 2
        + 2 * A * (∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 1 - ∑ i ∈ I, δ i ^ (1 - (k : ℤ)) * d i ^ 0)
        + A ^ 2 * ∑ i ∈ I, δ i ^ (-(k : ℤ)) * d i ^ 0
        - 2 * ∑ i ∈ I, δ i ^ (1 - (k : ℤ)) * d i ^ 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have ha0 := hδ a (Finset.mem_insert_self a I)
    simp only [Finset.sum_insert ha]
    rw [ih fun i hi => hδ i (Finset.mem_insert_of_mem hi), zpow_one_sub_eq ha0,
      zpow_two_sub_eq ha0]
    ring

/-- **Lemma 3, Eq. (S2)** (`lem:3`), with the coefficients `R'(-k, u)` and `S'(-k, u)` of the
squares. -/
theorem lemma3 (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) {u : V}
    (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    Q T δ k u x₁ x₂ =
      R T δ (2 - k) 0 u + S T δ (2 - k) 0 u + R T δ (-k) 2 u + S T δ (-k) 2 u
        + 2 * (x₁ + x₂) * (R T δ (-k) 1 u - R T δ (1 - k) 0 u)
        + 2 * (x₁ + T.len u - x₂) * (S T δ (-k) 1 u - S T δ (1 - k) 0 u)
        + (x₁ + x₂) ^ 2 * R T δ (-k) 0 u + (x₁ + T.len u - x₂) ^ 2 * S T δ (-k) 0 u
        - 2 * R T δ (1 - k) 1 u - 2 * S T δ (1 - k) 1 u := by
  have hsub : T.below u ⊆ T.leaves := Finset.filter_subset _ _
  have hS : ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - x₁ + x₂ - T.len u) ^ 2 =
      ∑ i ∈ T.below u, δ i ^ (-(k : ℤ)) * (δ i - T.dist u i - (x₁ + T.len u - x₂)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ i ∈ T.leaves \ T.below u,
      δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - x₁ - x₂) ^ 2 =
      ∑ i ∈ T.leaves \ T.below u,
        δ i ^ (-(k : ℤ)) * (δ i - T.dist (T.parent u) i - (x₁ + x₂)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [Q_eq_S1 hT δ k hu, hS, hR,
    sum_weighted_sq _ _ _ k (fun i hi => weight_of hδ (hsub hi)),
    sum_weighted_sq _ _ _ k (fun i hi => weight_of hδ (Finset.mem_sdiff.1 hi).1)]
  simp only [S, R]
  ring

/-- The error of the placement `(x₁, x₂)` on the edge above a node, from the node's rows `Su` of
`S` and `Ru` of `R` and the length `l` of the edge, by Eq. (S2): twelve reads, the length, and about
thirty arithmetic operations. -/
def evalQ (k : ℕ) (l : ℝ) (Su Ru : ℤ → ℕ → ℝ) (x₁ x₂ : ℝ) : Run ℝ := do
  tick 50
  let a : ℤ := -(k : ℤ)
  pure (Ru (a + 2) 0 + Su (a + 2) 0 + Ru a 2 + Su a 2 + 2 * (x₁ + x₂) * (Ru a 1 - Ru (a + 1) 0) +
    2 * (x₁ + l - x₂) * (Su a 1 - Su (a + 1) 0) + (x₁ + x₂) ^ 2 * Ru a 0 +
    (x₁ + l - x₂) ^ 2 * Su a 0 - 2 * Ru (a + 1) 1 - 2 * Su (a + 1) 1)

/-- **The error of a placement in constant time** (`txt:eval`): after the linear precomputation of
the rows of `S` and `R` (Lemma 2), `evalQ` computes `Q(P(u, x₁, x₂))` with `50` operations,
whatever the tree. -/
theorem evalQ_spec (hT : T.IsTree) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    {u : V} (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    (evalQ k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u) x₁ x₂).val =
        Q T δ k u x₁ x₂ ∧
      (evalQ k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u) x₁ x₂).time = 50 := by
  refine ⟨?_, rfl⟩
  rw [lemma3 hT δ k hδ hu, ← show -(k : ℤ) + 1 = 1 - k by ring,
    ← show -(k : ℤ) + 2 = 2 - k by ring]
  rfl

/-- The tree with two leaves, the root `0` and its child `1`, joined by an edge of length `1`. -/
def twoLeaves : RootedTree (Fin 2) where
  root := 0
  parent := fun _ => 0
  len := fun _ => 1

theorem twoLeaves_isTree : twoLeaves.IsTree := ⟨rfl, fun _ => ⟨1, rfl⟩⟩

theorem twoLeaves_children_zero : twoLeaves.children 0 = {1} := by
  ext v
  fin_cases v <;> simp [RootedTree.mem_children, twoLeaves]

theorem twoLeaves_children_one : twoLeaves.children 1 = ∅ := by
  ext v
  fin_cases v <;> simp [RootedTree.mem_children, twoLeaves]

theorem twoLeaves_isPhylogenetic : twoLeaves.IsPhylogenetic := by
  refine ⟨⟨twoLeaves_isTree,
    by show (twoLeaves.children 0).card = 1; rw [twoLeaves_children_zero]; rfl⟩,
    fun u hu hc => ?_⟩
  fin_cases u
  · exact absurd rfl hu
  · exact absurd twoLeaves_children_one hc

theorem twoLeaves_isLeaf_one : twoLeaves.IsLeaf 1 := Or.inr twoLeaves_children_one

theorem twoLeaves_leaves : twoLeaves.leaves = univ := by
  ext v
  fin_cases v
  · exact iff_of_true twoLeaves.root_mem_leaves (Finset.mem_univ _)
  · simpa [RootedTree.mem_leaves] using twoLeaves_isLeaf_one

theorem twoLeaves_below_one : twoLeaves.below 1 = {1} :=
  RootedTree.below_of_isLeaf twoLeaves_isTree twoLeaves_isLeaf_one (by decide)

theorem twoLeaves_S (δ : Fin 2 → ℝ) (a : ℤ) (b : ℕ) : S twoLeaves δ a b 1 = δ 1 ^ a * 0 ^ b := by
  rw [S, twoLeaves_below_one, Finset.sum_singleton, twoLeaves.dist_self]

theorem twoLeaves_R (δ : Fin 2 → ℝ) (a : ℤ) (b : ℕ) : R twoLeaves δ a b 1 = δ 0 ^ a * 0 ^ b := by
  have : twoLeaves.leaves \ twoLeaves.below 1 = {0} := by
    rw [twoLeaves_leaves, twoLeaves_below_one]
    decide
  rw [R, this, Finset.sum_singleton, show twoLeaves.parent 1 = 0 from rfl, twoLeaves.dist_self]

/-- **Eq. (S2) as printed is false**: on the tree with two leaves, with `δ = 1`, `k = 0` and the
placement `x₁ = x₂ = 0` on the edge above the leaf `1`, the error is `1` and the printed
right-hand side, with `R(-k, 1, u)` and `S(-k, 1, u)` as the coefficients of the squares, is `0`. -/
theorem lemma3_printed_counterexample :
    let T := twoLeaves
    let δ : Fin 2 → ℝ := fun _ => 1
    let k := 0
    let u : Fin 2 := 1
    let x₁ : ℝ := 0
    let x₂ : ℝ := 0
    Q T δ k u x₁ x₂ = 1 ∧
      R T δ (2 - k) 0 u + S T δ (2 - k) 0 u + R T δ (-k) 2 u + S T δ (-k) 2 u
        + 2 * (x₁ + x₂) * (R T δ (-k) 1 u - R T δ (1 - k) 0 u)
        + 2 * (x₁ + T.len u - x₂) * (S T δ (-k) 1 u - S T δ (1 - k) 0 u)
        + (x₁ + x₂) ^ 2 * R T δ (-k) 1 u + (x₁ + T.len u - x₂) ^ 2 * S T δ (-k) 1 u
        - 2 * R T δ (1 - k) 1 u - 2 * S T δ (1 - k) 1 u = 0 := by
  intro T δ k u x₁ x₂
  refine ⟨?_, ?_⟩
  · rw [lemma3 twoLeaves_isTree δ k (Or.inl rfl) (by decide)]
    simp only [u, twoLeaves_S, twoLeaves_R, δ, x₁, x₂, show twoLeaves.len 1 = 1 from rfl]
    norm_num
  · simp only [T, u, twoLeaves_S, twoLeaves_R, δ, x₁, x₂, show twoLeaves.len 1 = 1 from rfl]
    norm_num

end Apples
