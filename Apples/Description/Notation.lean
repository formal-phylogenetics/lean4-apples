module

public import Apples.Defs
public import Apples.Basic.Algebra.BigOperators.SymmDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Background and notations: rooted trees, paths, distances

The paper's section *Background and Notations*: the backbone `T*` rooted at its leaf `1`, the
parent `p(u)`, the children `c(u)`, the leaves `g(u)` at or below `u`, the edge lengths `l(u)` and
the path lengths `d_uv`; Eq. (1), the weighted least-squares error `Q*(T)` of a tree; and the
remark `S'(0, u) = |g(u)|`.

The definitions are those of `Apples.Defs`. This module proves what the rest of the
formalization uses about them: the ancestors of a node form a chain up to the root, the path from
a node to the root is the node's edge followed by its parent's path, the distance between a node
and a leaf below it is the sum of the edges between them, and the leaves below a node that is not a
leaf are those below its children, each below exactly one child.

## Main results

* `RootedTree.isAncestor_total`, `RootedTree.IsAncestor.antisymm`: the ancestors form a chain.
* `RootedTree.pathToRoot_of_ne_root`: `pathToRoot u = {u} ∪ pathToRoot (p(u))`.
* `RootedTree.dist_of_isAncestor`, `RootedTree.dist_parent`, `RootedTree.dist_add_of_isAncestor`,
  `RootedTree.dist_child_add`, `RootedTree.dist_parent_add`: distances along paths.
* `RootedTree.below_eq_biUnion_children`, `RootedTree.pairwiseDisjoint_below_children`: `g(u)` is
  the disjoint union of the `g(v)`, `v ∈ c(u)`, at a node `u` that is not a leaf.
* `RootedTree.leaves_sdiff_below_eq`: the leaves not below `u` are those not below `p(u)` and those
  below the siblings of `u`.
* `Qstar`: Eq. (1). `S_zero_zero`: `S'(0, u) = |g(u)|`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical symmDiff

namespace Apples

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V)

/-! ### Ancestors -/

omit [Fintype V] [DecidableEq V] in
theorem isAncestor_refl (u : V) : T.IsAncestor u u := ⟨0, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem isAncestor_parent (u : V) : T.IsAncestor (T.parent u) u := ⟨1, rfl⟩

omit [Fintype V] [DecidableEq V] in
variable {T} in
theorem IsAncestor.trans {u v w : V} (hwv : T.IsAncestor w v) (hvu : T.IsAncestor v u) :
    T.IsAncestor w u := by
  obtain ⟨m, rfl⟩ := hwv
  obtain ⟨n, rfl⟩ := hvu
  exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩

omit [Fintype V] [DecidableEq V] in
variable {T} in
theorem isAncestor_root (hT : T.IsTree) (u : V) : T.IsAncestor T.root u := hT.2 u

omit [Fintype V] [DecidableEq V] in
variable {T} in
/-- The root is fixed by every iterate of the parent map. -/
theorem iterate_parent_root (hT : T.IsTree) (m : ℕ) : T.parent^[m] T.root = T.root :=
  Function.iterate_fixed hT.1 m

omit [Fintype V] [DecidableEq V] in
variable {T} in
/-- The only ancestor of the root is the root. -/
theorem isAncestor_root_iff (hT : T.IsTree) {w : V} : T.IsAncestor w T.root ↔ w = T.root := by
  constructor
  · rintro ⟨m, rfl⟩
    exact iterate_parent_root hT m
  · rintro rfl
    exact ⟨0, rfl⟩

omit [Fintype V] in
variable {T} in
/-- One step up: `w` is an ancestor of `u` exactly when it is `u`, or `u` is not the root and `w` is
an ancestor of `p(u)`. -/
theorem isAncestor_iff (hT : T.IsTree) {w u : V} :
    T.IsAncestor w u ↔ w = u ∨ (u ≠ T.root ∧ T.IsAncestor w (T.parent u)) := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases m with _ | m
    · exact Or.inl rfl
    · by_cases hu : u = T.root
      · subst hu
        exact Or.inl (iterate_parent_root hT _)
      · exact Or.inr ⟨hu, m, by rw [Function.iterate_succ_apply]⟩
  · rintro (rfl | ⟨-, m, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨m + 1, by rw [Function.iterate_succ_apply]⟩

omit [Fintype V] [DecidableEq V] in
variable {T} in
/-- A node that returns to itself under some positive iterate of the parent map is the root. -/
theorem eq_root_of_iterate_eq (hT : T.IsTree) {v : V} {m : ℕ} (hm : 0 < m)
    (h : T.parent^[m] v = v) : v = T.root := by
  obtain ⟨r, hr⟩ := hT.2 v
  have hper : ∀ t, T.parent^[m * t] v = v := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have hge : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have := hper r
  rw [show m * r = (m * r - r) + r by omega, Function.iterate_add_apply, hr,
    iterate_parent_root hT] at this
  exact this.symm

omit [Fintype V] [DecidableEq V] in
variable {T} in
theorem parent_ne_self (hT : T.IsTree) {u : V} (hu : u ≠ T.root) : T.parent u ≠ u :=
  fun h => hu (eq_root_of_iterate_eq hT (m := 1) Nat.one_pos h)

omit [Fintype V] [DecidableEq V] in
variable {T} in
/-- A node other than the root is not an ancestor of its parent. -/
theorem not_isAncestor_parent (hT : T.IsTree) {u : V} (hu : u ≠ T.root) :
    ¬ T.IsAncestor u (T.parent u) := by
  rintro ⟨m, hm⟩
  exact hu (eq_root_of_iterate_eq hT (m := m + 1) (Nat.succ_pos m)
    (by rw [Function.iterate_succ_apply, hm]))

omit [Fintype V] [DecidableEq V] in
variable {T} in
theorem IsAncestor.antisymm (hT : T.IsTree) {u v : V} (huv : T.IsAncestor u v)
    (hvu : T.IsAncestor v u) : u = v := by
  obtain ⟨a, ha⟩ := huv
  obtain ⟨b, hb⟩ := hvu
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · exact ha.symm
  · have hv : T.parent^[a + b] u = u := by
      rw [Function.iterate_add_apply, hb, ha]
    have hu := eq_root_of_iterate_eq hT (by omega) hv
    subst hu
    rw [← hb, iterate_parent_root hT]

omit [Fintype V] [DecidableEq V] in
variable {T} in
/-- The ancestors of a node form a chain. -/
theorem isAncestor_total {u v w : V} (hv : T.IsAncestor v u)
    (hw : T.IsAncestor w u) : T.IsAncestor v w ∨ T.IsAncestor w v := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  rcases le_total a b with hab | hab
  · right
    exact ⟨b - a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]⟩
  · left
    exact ⟨a - b, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]⟩

/-! ### Children and leaves -/

theorem mem_children {u v : V} : v ∈ T.children u ↔ v ≠ T.root ∧ T.parent v = u := by
  simp [children]

theorem mem_leaves {u : V} : u ∈ T.leaves ↔ T.IsLeaf u := by
  simp [leaves]

theorem mem_below {u i : V} : i ∈ T.below u ↔ T.IsLeaf i ∧ T.IsAncestor u i := by
  simp [below, mem_leaves]

theorem root_mem_leaves : T.root ∈ T.leaves := (T.mem_leaves).2 (Or.inl rfl)

variable {T} in
/-- Below a node `u` and above a node `i ≠ u` there is a child of `u`: the node just before `u` on
the path from `i` to the root. -/
theorem exists_child_of_isAncestor (hT : T.IsTree) {u i : V} (h : T.IsAncestor u i)
    (hne : i ≠ u) : ∃ c ∈ T.children u, T.IsAncestor c i := by
  have hex : ∃ m, T.parent^[m + 1] i = u := by
    obtain ⟨m, hm⟩ := h
    rcases m with _ | m
    · exact absurd hm hne
    · exact ⟨m, hm⟩
  classical
  let m := Nat.find hex
  have hm : T.parent^[m + 1] i = u := Nat.find_spec hex
  have hcu : T.parent^[m] i ≠ u := by
    intro hc
    rcases hm0 : m with _ | m'
    · rw [hm0] at hc
      exact hne hc
    · have := Nat.find_min hex (m := m') (by omega)
      rw [hm0] at hc
      exact this hc
  have hp : T.parent (T.parent^[m] i) = u := by
    rw [← Function.iterate_succ_apply' T.parent m i, hm]
  refine ⟨T.parent^[m] i, (mem_children T).2 ⟨fun hc => ?_, hp⟩, m, rfl⟩
  rw [hc, hT.1] at hp
  exact hcu (hc.trans hp)

variable {T} in
/-- A node that is not a leaf has a child. -/
theorem children_nonempty {u : V} (hu : ¬ T.IsLeaf u) : (T.children u).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  exact fun h => hu (Or.inr h)

variable {T} in
/-- A child is below its parent. -/
theorem isAncestor_of_mem_children {u c : V} (hc : c ∈ T.children u) : T.IsAncestor u c :=
  ⟨1, ((mem_children T).1 hc).2⟩

/-- The nodes strictly below `v`. -/
def strictBelow (v : V) : Finset V := univ.filter fun w => T.IsAncestor v w ∧ w ≠ v

variable {T} in
/-- A child has fewer nodes strictly below it than its parent: the measure of induction on the
tree from the leaves. -/
theorem card_strictBelow_lt (hT : T.IsTree) {u c : V} (hc : c ∈ T.children u) :
    (T.strictBelow c).card < (T.strictBelow u).card := by
  have huc := isAncestor_of_mem_children hc
  have hcr := ((mem_children T).1 hc).1
  have hpc := ((mem_children T).1 hc).2
  have hcu : c ≠ u := fun h => parent_ne_self hT hcr (hpc.trans h.symm)
  apply Finset.card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [strictBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨huc.trans hw.1, fun hwu => ?_⟩
    subst hwu
    exact hcu (IsAncestor.antisymm hT hw.1 huc)
  · have : c ∈ T.strictBelow u := by
      simp only [strictBelow, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huc, hcu⟩
    have := hsub this
    simp [strictBelow] at this

variable {T} in
/-- Every node has a leaf at or below it. -/
theorem below_nonempty (hT : T.IsTree) (u : V) : (T.below u).Nonempty := by
  induction h : (T.strictBelow u).card using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : T.IsLeaf u
    · exact ⟨u, (mem_below T).2 ⟨hu, isAncestor_refl T u⟩⟩
    · obtain ⟨c, hc⟩ := children_nonempty hu
      obtain ⟨i, hi⟩ := ih _ (h ▸ card_strictBelow_lt hT hc) c rfl
      have hi' := (mem_below T).1 hi
      exact ⟨i, (mem_below T).2 ⟨hi'.1, (isAncestor_of_mem_children hc).trans hi'.2⟩⟩

variable {T} in
/-- A leaf other than the root is the only leaf at or below it. -/
theorem below_of_isLeaf (hT : T.IsTree) {u : V} (hu : T.IsLeaf u) (hur : u ≠ T.root) :
    T.below u = {u} := by
  have hch : T.children u = ∅ := hu.resolve_left hur
  ext i
  simp only [mem_below, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hi⟩
    by_contra hne
    obtain ⟨c, hc, -⟩ := exists_child_of_isAncestor hT hi hne
    simp [hch] at hc
  · rintro rfl
    exact ⟨hu, isAncestor_refl T i⟩

variable {T} in
theorem below_root (hT : T.IsTree) : T.below T.root = T.leaves := by
  ext i
  simp only [mem_below, mem_leaves, and_iff_left_iff_imp]
  exact fun _ => isAncestor_root hT i

variable {T} in
/-- The root is below no other node. -/
theorem root_not_mem_below (hT : T.IsTree) {u : V} (hu : u ≠ T.root) : T.root ∉ T.below u := by
  rw [mem_below]
  rintro ⟨-, h⟩
  exact hu ((isAncestor_root_iff hT).1 h)

/-- The leaves at or below a child are at or below its parent. -/
theorem below_subset_below_parent (u : V) : T.below u ⊆ T.below (T.parent u) := by
  intro i hi
  rw [mem_below] at hi ⊢
  exact ⟨hi.1, (isAncestor_parent T u).trans hi.2⟩

variable {T} in
/-- At a node that is not a leaf, `g(u)` is the union of the `g(v)` over the children `v`. -/
theorem below_eq_biUnion_children (hT : T.IsTree) {u : V} (hu : ¬ T.IsLeaf u) :
    T.below u = (T.children u).biUnion T.below := by
  ext i
  simp only [Finset.mem_biUnion, mem_below]
  constructor
  · rintro ⟨hi, hui⟩
    have hne : i ≠ u := fun h => hu (h ▸ hi)
    obtain ⟨c, hc, hci⟩ := exists_child_of_isAncestor hT hui hne
    exact ⟨c, hc, hi, hci⟩
  · rintro ⟨c, hc, hi, hci⟩
    exact ⟨hi, (isAncestor_of_mem_children hc).trans hci⟩

variable {T} in
/-- Two distinct children are not ancestors of a common node. -/
theorem not_isAncestor_of_children (hT : T.IsTree) {u c₁ c₂ i : V} (h₁ : c₁ ∈ T.children u)
    (h₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂) (hi₁ : T.IsAncestor c₁ i) :
    ¬ T.IsAncestor c₂ i := by
  intro hi₂
  have key : ∀ {a b : V}, a ∈ T.children u → b ∈ T.children u → a ≠ b → ¬ T.IsAncestor a b := by
    intro a b ha hb hab ⟨m, hm⟩
    rcases m with _ | m
    · exact hab hm.symm
    · rw [Function.iterate_succ_apply, ((mem_children T).1 hb).2] at hm
      have hau : T.IsAncestor a u := ⟨m, hm⟩
      have := IsAncestor.antisymm hT hau (isAncestor_of_mem_children ha)
      exact parent_ne_self hT ((mem_children T).1 ha).1 (((mem_children T).1 ha).2.trans this.symm)
  rcases isAncestor_total hi₁ hi₂ with h | h
  · exact key h₁ h₂ hne h
  · exact key h₂ h₁ (Ne.symm hne) h

variable {T} in
/-- The sets `g(v)` of distinct children are disjoint. -/
theorem pairwiseDisjoint_below_children (hT : T.IsTree) (u : V) :
    (T.children u : Set V).PairwiseDisjoint T.below := by
  intro c₁ h₁ c₂ h₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  exact not_isAncestor_of_children hT h₁ h₂ hne ((mem_below T).1 hi₁).2 ((mem_below T).1 hi₂).2

variable {T} in
/-- For `u ∉ {1, 1'}`, the leaves not below `u` are those not below `p(u)` and those below the
siblings of `u`, the children of `p(u)` other than `u`. -/
theorem leaves_sdiff_below_eq (hT : T.IsTree) {u : V} (hu : u ≠ T.root)
    (hpu : T.parent u ≠ T.root) :
    T.leaves \ T.below u =
      (T.leaves \ T.below (T.parent u)) ∪ ((T.children (T.parent u)).erase u).biUnion T.below := by
  have hu' : u ∈ T.children (T.parent u) := (mem_children T).2 ⟨hu, rfl⟩
  have hpl : ¬ T.IsLeaf (T.parent u) := by
    rintro (h | h)
    · exact hpu h
    · simp [h] at hu'
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨hi, hiu⟩
    by_cases hip : i ∈ T.below (T.parent u)
    · right
      have hi' := (mem_below T).1 hip
      have hne : i ≠ T.parent u := fun h => hpl (h ▸ hi'.1)
      obtain ⟨c, hc, hci⟩ := exists_child_of_isAncestor hT hi'.2 hne
      refine ⟨c, ⟨fun hcu => hiu ?_, hc⟩, (mem_below T).2 ⟨hi'.1, hci⟩⟩
      subst hcu
      exact (mem_below T).2 ⟨hi'.1, hci⟩
    · exact Or.inl ⟨hi, hip⟩
  · rintro (⟨hi, hip⟩ | ⟨c, ⟨hcu, hc⟩, hic⟩)
    · exact ⟨hi, fun h => hip (below_subset_below_parent T u h)⟩
    · have hic' := (mem_below T).1 hic
      refine ⟨(mem_leaves T).2 hic'.1, fun hiu => ?_⟩
      exact not_isAncestor_of_children hT hc hu' hcu hic'.2 ((mem_below T).1 hiu).2

theorem disjoint_sdiff_below_siblings (u : V) :
    Disjoint (T.leaves \ T.below (T.parent u))
      (((T.children (T.parent u)).erase u).biUnion T.below) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase] at hi hi'
  obtain ⟨c, ⟨-, hc⟩, hic⟩ := hi'
  have hic' := (mem_below T).1 hic
  exact hi.2 ((mem_below T).2 ⟨hic'.1, (isAncestor_of_mem_children hc).trans hic'.2⟩)

/-! ### Paths to the root and distances -/

theorem mem_pathToRoot {u w : V} : w ∈ T.pathToRoot u ↔ w ≠ T.root ∧ T.IsAncestor w u := by
  simp [pathToRoot]

variable {T} in
theorem pathToRoot_root (hT : T.IsTree) : T.pathToRoot T.root = ∅ := by
  ext w
  simp [mem_pathToRoot, isAncestor_root_iff hT]

variable {T} in
/-- The path from `u ≠ root` to the root is its edge `(p(u), u)` and the path from `p(u)`. -/
theorem pathToRoot_of_ne_root (hT : T.IsTree) {u : V} (hu : u ≠ T.root) :
    T.pathToRoot u = insert u (T.pathToRoot (T.parent u)) := by
  ext w
  rw [mem_pathToRoot, Finset.mem_insert, mem_pathToRoot, isAncestor_iff hT]
  constructor
  · rintro ⟨hw, rfl | ⟨-, h⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hw, h⟩
  · rintro (rfl | ⟨hw, h⟩)
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨hw, Or.inr ⟨hu, h⟩⟩

variable {T} in
theorem not_mem_pathToRoot_parent (hT : T.IsTree) {u : V} (hu : u ≠ T.root) :
    u ∉ T.pathToRoot (T.parent u) := by
  rw [mem_pathToRoot]
  exact fun h => not_isAncestor_parent hT hu h.2

variable {T} in
theorem pathToRoot_subset_of_isAncestor {u v : V} (h : T.IsAncestor v u) :
    T.pathToRoot v ⊆ T.pathToRoot u := by
  intro w hw
  rw [mem_pathToRoot] at hw ⊢
  exact ⟨hw.1, hw.2.trans h⟩

theorem dist_self (u : V) : T.dist u u = 0 := by
  simp [dist]

theorem dist_comm (u v : V) : T.dist u v = T.dist v u := by
  simp [dist, symmDiff_comm]

/-- The distance through the depths: `d_uv = depth(u) + depth(v) - 2 depth(lca(u, v))`, with the
depth of a node the length of its path to the root. -/
theorem dist_eq (u v : V) :
    T.dist u v = ∑ w ∈ T.pathToRoot u, T.len w + ∑ w ∈ T.pathToRoot v, T.len w -
      2 * ∑ w ∈ T.pathToRoot u ∩ T.pathToRoot v, T.len w := by
  rw [dist, Finset.sum_symmDiff, two_nsmul, two_mul]

variable {T} in
/-- The distance from `v` to a node `u` below it: the edges on the path from `u` to the root that
are not on the path from `v`. -/
theorem dist_of_isAncestor {u v : V} (h : T.IsAncestor v u) :
    T.dist v u = ∑ w ∈ T.pathToRoot u \ T.pathToRoot v, T.len w := by
  rw [dist, symmDiff_of_le (pathToRoot_subset_of_isAncestor h)]

variable {T} in
theorem dist_parent (hT : T.IsTree) {u : V} (hu : u ≠ T.root) :
    T.dist u (T.parent u) = T.len u := by
  rw [dist_comm, dist_of_isAncestor (isAncestor_parent T u), pathToRoot_of_ne_root hT hu,
    Finset.insert_sdiff_cancel (not_mem_pathToRoot_parent hT hu), Finset.sum_singleton]

variable {T} in
theorem dist_add_of_isAncestor {u v w : V} (hvu : T.IsAncestor v u)
    (hwv : T.IsAncestor w v) : T.dist u w = T.dist u v + T.dist v w := by
  rw [dist_comm T u w, dist_comm T u v, dist_comm T v w, dist_of_isAncestor (hwv.trans hvu),
    dist_of_isAncestor hvu, dist_of_isAncestor hwv,
    Finset.sum_sdiff_eq_sub (pathToRoot_subset_of_isAncestor (hwv.trans hvu)),
    Finset.sum_sdiff_eq_sub (pathToRoot_subset_of_isAncestor hvu),
    Finset.sum_sdiff_eq_sub (pathToRoot_subset_of_isAncestor hwv)]
  ring

variable {T} in
/-- For a leaf `i` below a child `v` of `u`: `d_ui = l(v) + d_vi`. -/
theorem dist_child_add (hT : T.IsTree) {u v i : V} (hv : v ∈ T.children u)
    (hi : T.IsAncestor v i) : T.dist u i = T.len v + T.dist v i := by
  have hpv := (mem_children T).1 hv
  rw [dist_comm T u i, dist_add_of_isAncestor hi (isAncestor_of_mem_children hv), dist_comm T i v,
    ← hpv.2, dist_parent hT hpv.1, add_comm]

variable {T} in
/-- For a node `i` not below `u ≠ root`: `d_ui = l(u) + d_{p(u)i}`. -/
theorem dist_parent_add (hT : T.IsTree) {u i : V} (hu : u ≠ T.root)
    (hi : ¬ T.IsAncestor u i) : T.dist u i = T.len u + T.dist (T.parent u) i := by
  have hui : u ∉ T.pathToRoot i := fun h => hi ((mem_pathToRoot T).1 h).2
  rw [dist_eq, dist_eq, pathToRoot_of_ne_root hT hu, Finset.insert_inter_of_notMem hui,
    Finset.sum_insert (not_mem_pathToRoot_parent hT hu)]
  ring

end RootedTree

/-! ### Eq. (1) and the remark on `S'(0, u)` -/

section Eq1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Eq. (1)** (`eq:1`): the weighted least-squares error of a tree for a matrix of sequence
distances `Δ = (δ_ij)`, with the weights `w_ij = δ_ij^{-k}` (`k = 0`: OLS, `k = 1`: BE,
`k = 2`: FM). -/
def Qstar (T : RootedTree V) (Δ : V → V → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ T.leaves, ∑ j ∈ T.leaves, Δ i j ^ (-(k : ℤ)) * (Δ i j - T.dist i j) ^ 2

/-- **`S'(0, u) = |g(u)|`** (`txt:sprime0`), the remark that follows the definition of `S`. -/
theorem S_zero_zero (T : RootedTree V) (δ : V → ℝ) (u : V) :
    S T δ 0 0 u = (T.below u).card := by
  simp [S]

end Eq1

end Apples
