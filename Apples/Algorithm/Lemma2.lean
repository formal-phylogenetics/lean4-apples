module

public import Apples.Description.Notation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum

/-! # Lemma 2: the recursions for `S` and `R`

The paper's Lemma 2 (`lem:2`), proved in the online appendix (lines 776–789): the values
`S(a, b, u)` and `R(a, b, u)` satisfy the recursions of Eqs. (3) and (4), so that a post-order and
a pre-order traversal compute them.

**Eq. (3) at the root.** The paper states Eq. (3) for every `u ∉ L ∖ {1}`, which includes the root
`1`. The appendix's proof begins "Since `u` is not a leaf", which the root is. At the root with
`b = 0` the recursion is false: `S(a, 0, 1)` counts the root itself, `δ_q1^a`, and the right-hand
side does not (`lemma2_eq3_root_zero`, `lemma2_eq3_root_counterexample`). For `b ≥ 1` the root's
term is `δ_q1^a · 0^b = 0` and the recursion holds. The value at the root is never used.

**The cost of Eq. (4).** The proof says that the pre-order traversal computes each `R(a, b, u)` in
constant time per node. Eq. (4) sums over the siblings of `u`, so its right-hand side has
`1 + |sib(u)|` terms for each `j`: constant on a binary tree, where a node has one sibling, but not
in general. Over all nodes, the sibling terms number `Σ_w |c(w)| (|c(w)| - 1)`
(`sum_card_siblings`), which is `m(m - 1)` on the star with `m` leaves below the child of the root
(`sum_card_siblings_star`). The sum over the siblings is the row of `p(u)` in `S` less the term of
`u` (`lemma2_eq4_parent`, from Eq. (3) at `p(u)`), which takes constant time on any tree: the
program of Theorem 1 computes it so.

## Main results

* `lemma2_eq3`, `lemma2_eq3_leaf`: Eq. (3) and its boundary condition.
* `lemma2_eq3_root_zero`, `lemma2_eq3_root_counterexample`: Eq. (3) at the root with `b = 0`.
* `lemma2_eq4`, `lemma2_eq4_base`: Eq. (4) and its boundary condition at `1'`.
* `lemma2_eq4_parent`: Eq. (4) with the sum over the siblings taken from the parent's row of `S`.
* `siblings_of_binary`: on a binary tree, `u` has one sibling.
* `sum_card_siblings`, `sum_card_siblings_star`: the number of sibling terms of Eq. (4).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

omit [Fintype V] [DecidableEq V] in
/-- The binomial expansion of `Σ_{i ∈ I} δ^a (l + d_i)^b`. -/
theorem sum_mul_add_pow (I : Finset V) (δ d : V → ℝ) (a : ℤ) (l : ℝ) (b : ℕ) :
    ∑ i ∈ I, δ i ^ a * (l + d i) ^ b =
      ∑ j ∈ range (b + 1), l ^ j * (b.choose j : ℝ) * ∑ i ∈ I, δ i ^ a * d i ^ (b - j) := by
  simp_rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The sum over the leaves below the children of `u`, by Eq. (3)'s right-hand side. -/
theorem sum_biUnion_children (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V) :
    ∑ i ∈ (T.children u).biUnion T.below, δ i ^ a * T.dist u i ^ b =
      ∑ j ∈ range (b + 1), ∑ v ∈ T.children u,
        T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v := by
  rw [Finset.sum_biUnion (RootedTree.pairwiseDisjoint_below_children hT u), Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [show ∑ i ∈ T.below v, δ i ^ a * T.dist u i ^ b =
      ∑ i ∈ T.below v, δ i ^ a * (T.len v + T.dist v i) ^ b from
      Finset.sum_congr rfl fun i hi => by
        rw [RootedTree.dist_child_add hT hv ((RootedTree.mem_below T).1 hi).2],
    sum_mul_add_pow]
  rfl

/-- The leaves are the root and the leaves below its children. -/
theorem leaves_eq_insert_root (hT : T.IsTree) :
    T.leaves = insert T.root ((T.children T.root).biUnion T.below) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_biUnion, RootedTree.mem_leaves]
  constructor
  · intro hi
    by_cases hir : i = T.root
    · exact Or.inl hir
    · obtain ⟨c, hc, hci⟩ := RootedTree.exists_child_of_isAncestor hT
        (RootedTree.isAncestor_root hT i) hir
      exact Or.inr ⟨c, hc, (RootedTree.mem_below T).2 ⟨hi, hci⟩⟩
  · rintro (rfl | ⟨c, -, hc⟩)
    · exact Or.inl rfl
    · exact ((RootedTree.mem_below T).1 hc).1

theorem root_not_mem_biUnion (hT : T.IsTree) :
    T.root ∉ (T.children T.root).biUnion T.below := by
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro c hc
  exact RootedTree.root_not_mem_below hT ((RootedTree.mem_children T).1 hc).1

/-- `S(a, b, 1)`: the term of the root, and the right-hand side of Eq. (3). -/
theorem S_root (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) :
    S T δ a b T.root = δ T.root ^ a * 0 ^ b + ∑ j ∈ range (b + 1), ∑ v ∈ T.children T.root,
      T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v := by
  rw [S, RootedTree.below_root hT, leaves_eq_insert_root hT,
    Finset.sum_insert (root_not_mem_biUnion hT), T.dist_self, sum_biUnion_children hT]

/-- **Lemma 2, Eq. (3)** (`lem:2`): at a node `u` that is not a leaf, and at the root for
`b ≥ 1`, `S(a, b, u) = Σ_{j=0}^{b} Σ_{v ∈ c(u)} l(v)^j C(b, j) S(a, b - j, v)`. -/
theorem lemma2_eq3 (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V)
    (hu : ¬ T.IsLeaf u ∨ (u = T.root ∧ b ≠ 0)) :
    S T δ a b u = ∑ j ∈ range (b + 1), ∑ v ∈ T.children u,
      T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v := by
  rcases hu with hu | ⟨rfl, hb⟩
  · rw [S, RootedTree.below_eq_biUnion_children hT hu, sum_biUnion_children hT]
  · rw [S_root hT, zero_pow hb, mul_zero, zero_add]

/-- **Lemma 2, the boundary of Eq. (3)** (`lem:2`): at a leaf `u` other than the root,
`S(a, 0, u) = δ_qu^a` and `S(a, b, u) = 0` for `b ≥ 1`. -/
theorem lemma2_eq3_leaf (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (u : V) (hu : T.IsLeaf u)
    (hur : u ≠ T.root) : S T δ a 0 u = δ u ^ a ∧ ∀ b : ℕ, S T δ a (b + 1) u = 0 := by
  refine ⟨?_, fun b => ?_⟩ <;>
    simp [S, RootedTree.below_of_isLeaf hT hu hur, T.dist_self]

/-- **Eq. (3) at the root with `b = 0`**: `S'(a, 1)` is the right-hand side of Eq. (3) plus the
term `δ_q1^a` of the root. -/
theorem lemma2_eq3_root_zero (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) :
    S T δ a 0 T.root = δ T.root ^ a + ∑ j ∈ range (0 + 1), ∑ v ∈ T.children T.root,
      T.len v ^ j * ((0 : ℕ).choose j : ℝ) * S T δ a (0 - j) v := by
  rw [S_root hT, pow_zero, mul_one]

/-- **Eq. (3) as printed is false at the root**: on the tree with two leaves, the root `0` and
its child `1`, with `δ = 1`, `S'(0, 1) = 2` while the right-hand side of Eq. (3) is `1`. -/
theorem lemma2_eq3_root_counterexample :
    ∃ (T : RootedTree (Fin 2)) (δ : Fin 2 → ℝ), T.IsRootedAtLeaf ∧
      S T δ 0 0 T.root ≠ ∑ j ∈ range (0 + 1), ∑ v ∈ T.children T.root,
        T.len v ^ j * ((0 : ℕ).choose j : ℝ) * S T δ 0 (0 - j) v := by
  let T : RootedTree (Fin 2) := ⟨0, fun _ => 0, fun _ => 1⟩
  have hT : T.IsTree := ⟨rfl, fun _ => ⟨1, rfl⟩⟩
  have hc : T.children T.root = {1} := by
    ext v
    fin_cases v <;> simp [RootedTree.mem_children, T]
  have hleaf : T.IsLeaf 1 := by
    right
    ext v
    fin_cases v <;> simp [RootedTree.mem_children, T]
  have hleaves : T.leaves = univ := by
    ext v
    fin_cases v
    · simp [RootedTree.mem_leaves, RootedTree.IsLeaf, T]
    · simpa [RootedTree.mem_leaves] using hleaf
  refine ⟨T, fun _ => 1, ⟨hT, by rw [hc]; rfl⟩, ?_⟩
  rw [hc, S_zero_zero, RootedTree.below_root hT, hleaves]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
  rw [S_zero_zero, RootedTree.below_of_isLeaf hT hleaf (by decide)]
  simp

/-- **Lemma 2, Eq. (4)** (`lem:2`): for `u ∉ {1, 1'}`,
`R(a, b, u) = Σ_{j=0}^{b} (l(p(u))^j C(b, j) R(a, b - j, p(u))`
`+ Σ_{v ∈ sib(u)} l(v)^j C(b, j) S(a, b - j, v))`. -/
theorem lemma2_eq4 (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V) (hu : u ≠ T.root)
    (hpu : T.parent u ≠ T.root) :
    R T δ a b u = ∑ j ∈ range (b + 1),
      (T.len (T.parent u) ^ j * (b.choose j : ℝ) * R T δ a (b - j) (T.parent u) +
        ∑ v ∈ T.children (T.parent u) \ {u},
          T.len v ^ j * (b.choose j : ℝ) * S T δ a (b - j) v) := by
  rw [R, RootedTree.leaves_sdiff_below_eq hT hu hpu,
    Finset.sum_union (RootedTree.disjoint_sdiff_below_siblings T u), Finset.sum_add_distrib,
    Finset.sdiff_singleton_eq_erase]
  congr 1
  · rw [show ∑ i ∈ T.leaves \ T.below (T.parent u), δ i ^ a * T.dist (T.parent u) i ^ b =
        ∑ i ∈ T.leaves \ T.below (T.parent u),
          δ i ^ a * (T.len (T.parent u) + T.dist (T.parent (T.parent u)) i) ^ b from
        Finset.sum_congr rfl fun i hi => by
          have hi' := Finset.mem_sdiff.1 hi
          rw [RootedTree.dist_parent_add hT hpu fun h =>
            hi'.2 ((RootedTree.mem_below T).2 ⟨(RootedTree.mem_leaves T).1 hi'.1, h⟩)],
      sum_mul_add_pow]
    rfl
  · have hsub : (T.children (T.parent u)).erase u ⊆ T.children (T.parent u) :=
      Finset.erase_subset _ _
    rw [Finset.sum_biUnion ((RootedTree.pairwiseDisjoint_below_children hT _).subset
      (by exact_mod_cast hsub)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := hsub hv
    rw [show ∑ i ∈ T.below v, δ i ^ a * T.dist (T.parent u) i ^ b =
        ∑ i ∈ T.below v, δ i ^ a * (T.len v + T.dist v i) ^ b from
        Finset.sum_congr rfl fun i hi => by
          rw [RootedTree.dist_child_add hT hv' ((RootedTree.mem_below T).1 hi).2],
      sum_mul_add_pow]
    rfl

/-- **Lemma 2, the boundary of Eq. (4)** (`lem:2`): at the child `1'` of the root,
`R(a, 0, 1') = δ_q1^a` and `R(a, b, 1') = 0` for `b ≥ 1`. -/
theorem lemma2_eq4_base (hT : T.IsRootedAtLeaf) (δ : V → ℝ) (a : ℤ) (u : V) (hu : u ≠ T.root)
    (hpu : T.parent u = T.root) : R T δ a 0 u = δ T.root ^ a ∧ ∀ b : ℕ, R T δ a (b + 1) u = 0 := by
  have hc : T.children T.root = {u} := by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hT.2
    have : u ∈ T.children T.root := (RootedTree.mem_children T).2 ⟨hu, hpu⟩
    rw [hc, Finset.mem_singleton] at this
    rw [hc, this]
  have hout : T.leaves \ T.below u = {T.root} := by
    rw [leaves_eq_insert_root hT.1, hc, Finset.singleton_biUnion, Finset.insert_sdiff_of_notMem _
      (RootedTree.root_not_mem_below hT.1 hu), Finset.sdiff_self, insert_empty_eq]
  refine ⟨?_, fun b => ?_⟩ <;> simp [R, hout, hpu, T.dist_self]

/-- **Eq. (4) with the siblings' sum from the parent's row**: for `u ∉ {1, 1'}`,
`R(a, b, u) = Σ_j l(p(u))^j C(b, j) R(a, b - j, p(u)) + S(a, b, p(u))`
`- Σ_j l(u)^j C(b, j) S(a, b - j, u)`,
the form in which the program of Theorem 1 computes it, in constant time per node. -/
theorem lemma2_eq4_parent (hT : T.IsTree) (δ : V → ℝ) (a : ℤ) (b : ℕ) (u : V) (hu : u ≠ T.root)
    (hpu : T.parent u ≠ T.root) :
    R T δ a b u = transfer (T.len (T.parent u)) (fun a b => R T δ a b (T.parent u)) a b +
      (S T δ a b (T.parent u) - transfer (T.len u) (fun a b => S T δ a b u) a b) := by
  have hum : u ∈ T.children (T.parent u) := (RootedTree.mem_children T).2 ⟨hu, rfl⟩
  have hpl : ¬ T.IsLeaf (T.parent u) := by
    rintro (h | h)
    · exact hpu h
    · simp [h] at hum
  rw [lemma2_eq4 hT δ a b u hu hpu, lemma2_eq3 hT δ a b (T.parent u) (Or.inl hpl), transfer,
    transfer, Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ hum, Finset.sdiff_singleton_eq_erase]
  ring

/-- On a binary tree, a node other than the root and its child has exactly one sibling. -/
theorem siblings_of_binary
    (hbin : ∀ w, w ≠ T.root → T.children w ≠ ∅ → (T.children w).card = 2) {u : V}
    (hu : u ≠ T.root) (hpu : T.parent u ≠ T.root) :
    (T.children (T.parent u) \ {u}).card = 1 := by
  have hum : u ∈ T.children (T.parent u) := (RootedTree.mem_children T).2 ⟨hu, rfl⟩
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hum,
    hbin _ hpu (Finset.ne_empty_of_mem hum)]

/-- The sibling terms of Eq. (4), over all nodes `u ∉ {1, 1'}`: `Σ_w |c(w)| (|c(w)| - 1)` over the
nodes `w` other than the root. -/
theorem sum_card_siblings :
    ∑ u ∈ univ.filter (fun u => u ≠ T.root ∧ T.parent u ≠ T.root),
        (T.children (T.parent u) \ {u}).card =
      ∑ w ∈ univ.erase T.root, (T.children w).card * ((T.children w).card - 1) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.parent) (t := univ.erase T.root)
    (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_erase.2 ⟨hu.2, Finset.mem_univ _⟩)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hfib : (univ.filter fun u => u ≠ T.root ∧ T.parent u ≠ T.root).filter
      (fun u => T.parent u = w) = T.children w := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RootedTree.mem_children]
    constructor
    · rintro ⟨⟨hv, -⟩, rfl⟩
      exact ⟨hv, rfl⟩
    · rintro ⟨hv, rfl⟩
      exact ⟨⟨hv, (Finset.mem_erase.1 hw).1⟩, rfl⟩
  rw [hfib, Finset.sum_congr rfl fun v hv => by
    rw [((RootedTree.mem_children T).1 hv).2, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hv], Finset.sum_const, smul_eq_mul]

/-- The star with `m` leaves below the child `1` of the root `0`: the nodes `2, …, m + 1` hang from
`1`. -/
def star (m : ℕ) : RootedTree (Fin (m + 2)) where
  root := 0
  parent := fun v => if v = 0 then 0 else if v = 1 then 0 else 1
  len := fun _ => 1

theorem one_ne_zero_fin (m : ℕ) : (1 : Fin (m + 2)) ≠ 0 := fun h => by
  simpa using congrArg Fin.val h

theorem star_isTree (m : ℕ) : (star m).IsTree := by
  refine ⟨rfl, fun v => ?_⟩
  by_cases h0 : v = 0
  · exact ⟨0, by simp [star, h0]⟩
  · by_cases h1 : v = 1
    · exact ⟨1, by simp [star, h1]⟩
    · exact ⟨2, by simp [star, h0, h1]⟩

theorem star_children_zero (m : ℕ) : (star m).children 0 = {1} := by
  ext v
  simp only [RootedTree.mem_children, star, Finset.mem_singleton]
  by_cases h0 : v = 0
  · subst h0; simp
  · by_cases h1 : v = 1 <;> simp [h0, h1]

theorem star_children_one (m : ℕ) : (star m).children 1 = (univ.erase 0).erase 1 := by
  ext v
  simp only [RootedTree.mem_children, star, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h0 : v = 0
  · subst h0; simp
  · by_cases h1 : v = 1 <;> simp [h0, h1]

theorem star_children_other (m : ℕ) {w : Fin (m + 2)} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    (star m).children w = ∅ := by
  ext v
  simp only [RootedTree.mem_children, star, Finset.notMem_empty, iff_false, not_and]
  intro hv
  by_cases h1' : v = 1 <;> simp [hv, h1', Ne.symm h0, Ne.symm h1]

theorem card_star_children_one (m : ℕ) : ((star m).children 1).card = m := by
  rw [star_children_one, Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem star_isPhylogenetic (m : ℕ) (hm : 2 ≤ m) : (star m).IsPhylogenetic := by
  refine ⟨⟨star_isTree m, by show ((star m).children 0).card = 1; rw [star_children_zero]; rfl⟩,
    fun u hu hc => ?_⟩
  by_cases h1 : u = 1
  · subst h1; rw [card_star_children_one]; exact hm
  · exact absurd (star_children_other m hu h1) hc

theorem star_leaves (m : ℕ) (hm : 1 ≤ m) : (star m).leaves = univ.erase 1 := by
  ext v
  simp only [RootedTree.mem_leaves, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro (h | h) rfl
    · exact one_ne_zero_fin m h
    · have : ((star m).children 1).card = m := card_star_children_one m
      rw [h, Finset.card_empty] at this
      omega
  · intro h1
    by_cases h0 : v = 0
    · exact Or.inl h0
    · exact Or.inr (star_children_other m h0 h1)

theorem card_leaves_star (m : ℕ) (hm : 1 ≤ m) : (star m).leaves.card = m + 1 := by
  rw [star_leaves m hm, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- **Eq. (4) does not take constant time per node**: on the star with `m` leaves below the child
of the root, the sums over the siblings in Eq. (4) have `m (m - 1)` terms in all. -/
theorem sum_card_siblings_star (m : ℕ) :
    ∑ u ∈ univ.filter (fun u => u ≠ (star m).root ∧ (star m).parent u ≠ (star m).root),
        ((star m).children ((star m).parent u) \ {u}).card = m * (m - 1) := by
  rw [sum_card_siblings, show (star m).root = 0 from rfl, ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨one_ne_zero_fin m, Finset.mem_univ (1 : Fin (m + 2))⟩)]
  rw [card_star_children_one]
  rw [Finset.sum_eq_zero fun w hw => by
    have hw' := Finset.mem_erase.1 hw
    rw [star_children_other m (Finset.mem_erase.1 hw'.2).1 hw'.1, Finset.card_empty, zero_mul]]
  rw [add_zero]

end Apples
