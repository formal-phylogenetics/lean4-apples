module

public import Apples.Description.Notation

/-! # Problem statement: the placement tree `P(u, x₁, x₂)`

The paper's section *Problem Statement*. Adding the query `q` on the edge `(p(u), u)` creates the
node `t` and the edges `(t, q)`, `(p(u), t)` and `(t, u)` of lengths `x₁`, `x₂` and `l(u) - x₂`
(Fig. 1). The paper notes that `P` induces `T` both in topology and in branch length
(`txt:induces`): the distances between the nodes of `T` are the same in `P` (`place_dist_node`),
and the bipartitions of `P`, restricted to the leaves of `T`, are those of `T`
(`place_clusters_restrict`). The distance from `q` to a leaf is that of Eq. (S1) (`place_dist`),
and the total length of `P` is that of `T` plus `x₁` (`place_length`), the fact behind the
minimum evolution criterion.

A bipartition of a tree rooted at its leaf `1` is given by its side away from the root: the edge
`(p(u), u)` splits the leaves into `g(u)` and the rest (`clusters`).

## Main results

* `RootedTree.place_isTree`, `RootedTree.place_isRootedAtLeaf`: `P(u, x₁, x₂)` is a tree rooted at
  the leaf `1`.
* `RootedTree.place_isLeaf_node`, `RootedTree.place_isLeaf_q`, `RootedTree.place_not_isLeaf_t`:
  its leaves are those of `T` and `q`.
* `RootedTree.place_dist_node`, `RootedTree.place_clusters_restrict`: `P` induces `T`.
* `RootedTree.place_dist`: Eq. (S1)'s distances from `q`.
* `RootedTree.place_length`: `length(P(u, x₁, x₂)) = length(T) + x₁`.
* `IsOptimal`: the output of the problem LSPP (`def:lspp`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V} {u : V} {x₁ x₂ : ℝ}

omit [Fintype V] in
@[simp] theorem place_root : (T.place u x₁ x₂).root = .node T.root := rfl

omit [Fintype V] in
@[simp] theorem place_parent_node (v : V) :
    (T.place u x₁ x₂).parent (.node v) = if v = u then .t else .node (T.parent v) := rfl

omit [Fintype V] in
@[simp] theorem place_parent_t : (T.place u x₁ x₂).parent .t = .node (T.parent u) := rfl

omit [Fintype V] in
@[simp] theorem place_parent_q : (T.place u x₁ x₂).parent .q = .t := rfl

omit [Fintype V] in
@[simp] theorem place_len_node (v : V) :
    (T.place u x₁ x₂).len (.node v) = if v = u then T.len u - x₂ else T.len v := rfl

omit [Fintype V] in
@[simp] theorem place_len_t : (T.place u x₁ x₂).len .t = x₂ := rfl

omit [Fintype V] in
@[simp] theorem place_len_q : (T.place u x₁ x₂).len .q = x₁ := rfl

omit [Fintype V] in
/-- The parent of a node of `T` is its ancestor in `P`: one step up, or two through `t`. -/
theorem place_isAncestor_node_parent (v : V) :
    (T.place u x₁ x₂).IsAncestor (.node (T.parent v)) (.node v) := by
  by_cases hv : v = u
  · subst hv
    exact ⟨2, by simp [Function.iterate_succ_apply]⟩
  · exact ⟨1, by simp [hv]⟩

omit [Fintype V] in
/-- The ancestors in `P` of a node of `T` that are nodes of `T` are its ancestors in `T`. -/
theorem place_isAncestor_node_node {v w : V} :
    (T.place u x₁ x₂).IsAncestor (.node w) (.node v) ↔ T.IsAncestor w v := by
  constructor
  · rintro ⟨m, hm⟩
    induction m using Nat.strong_induction_on generalizing v with
    | _ m ih =>
      rcases m with _ | m
      · simp only [Function.iterate_zero, id_eq, PNode.node.injEq] at hm
        exact hm ▸ isAncestor_refl T v
      · rw [Function.iterate_succ_apply, place_parent_node] at hm
        split_ifs at hm with hv
        · rcases m with _ | m
          · simp at hm
          · rw [Function.iterate_succ_apply, place_parent_t] at hm
            exact (ih m (by omega) hm).trans (hv ▸ isAncestor_parent T u)
        · exact (ih m (by omega) hm).trans (isAncestor_parent T v)
  · rintro ⟨m, rfl⟩
    induction m generalizing v with
    | zero => exact isAncestor_refl _ _
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (v := T.parent v)).trans (place_isAncestor_node_parent v)

omit [Fintype V] in
/-- `t` is an ancestor in `P` of the nodes of `T` below `u`, and of no other. -/
theorem place_isAncestor_t_node {v : V} :
    (T.place u x₁ x₂).IsAncestor .t (.node v) ↔ T.IsAncestor u v := by
  constructor
  · rintro ⟨m, hm⟩
    induction m generalizing v with
    | zero => simp at hm
    | succ m ih =>
      rw [Function.iterate_succ_apply, place_parent_node] at hm
      split_ifs at hm with hv
      · exact hv ▸ isAncestor_refl T v
      · exact (ih hm).trans (isAncestor_parent T v)
  · intro h
    exact IsAncestor.trans (T := T.place u x₁ x₂) (v := .node u) ⟨1, by simp⟩
      (place_isAncestor_node_node.2 h)

omit [Fintype V] in
/-- No node has `q` as its parent. -/
theorem place_parent_ne_q (x : PNode V) : (T.place u x₁ x₂).parent x ≠ .q := by
  cases x with
  | node v => simp only [place_parent_node]; split_ifs <;> simp
  | t => simp
  | q => simp

omit [Fintype V] in
/-- `q` is an ancestor only of itself. -/
theorem place_isAncestor_q {x : PNode V} : (T.place u x₁ x₂).IsAncestor .q x ↔ x = .q := by
  constructor
  · rintro ⟨m, hm⟩
    rcases m with _ | m
    · exact hm
    · rw [Function.iterate_succ_apply'] at hm
      exact absurd hm (place_parent_ne_q _)
  · rintro rfl
    exact ⟨0, rfl⟩

omit [Fintype V] in
theorem place_isTree (hT : T.IsTree) (hu : u ≠ T.root) : (T.place u x₁ x₂).IsTree := by
  have hr : (T.place u x₁ x₂).parent (.node T.root) = .node T.root := by
    simp [Ne.symm hu, hT.1]
  have hpu : (T.place u x₁ x₂).IsAncestor (.node T.root) (.node (T.parent u)) :=
    place_isAncestor_node_node.2 (isAncestor_root hT _)
  refine ⟨hr, fun x => ?_⟩
  cases x with
  | node v => exact place_isAncestor_node_node.2 (isAncestor_root hT v)
  | t => exact hpu.trans ⟨1, by simp⟩
  | q => exact hpu.trans ⟨2, by simp [Function.iterate_succ_apply]⟩

omit [Fintype V] in
/-- The ancestors in `P` of `t`: `t`, and the ancestors of `p(u)`. -/
theorem place_isAncestor_t (hT : T.IsTree) (hu : u ≠ T.root) {x : PNode V} :
    (T.place u x₁ x₂).IsAncestor x .t ↔
      x = .t ∨ ∃ w, x = .node w ∧ T.IsAncestor w (T.parent u) := by
  rw [isAncestor_iff (place_isTree hT hu)]
  simp only [place_root, place_parent_t, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · cases x with
      | node w => exact Or.inr ⟨w, rfl, place_isAncestor_node_node.1 h⟩
      | t =>
        exact absurd (place_isAncestor_t_node.1 h) (not_isAncestor_parent hT hu)
      | q => exact absurd (place_isAncestor_q.1 h) (by simp)
  · rintro (h | ⟨w, rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr (place_isAncestor_node_node.2 h)

theorem place_children_node (v : V) :
    (T.place u x₁ x₂).children (.node v) =
      ((T.children v).erase u).image PNode.node ∪
        (if v = T.parent u then {.t} else ∅) := by
  ext x
  cases x with
  | node w =>
    simp only [mem_children, place_root, ne_eq, PNode.node.injEq, place_parent_node,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    split_ifs with hw hv <;> simp_all [eq_comm]
  | t =>
    simp only [mem_children, place_root, ne_eq, reduceCtorEq, not_false_eq_true, place_parent_t,
      PNode.node.injEq, true_and, Finset.mem_union, Finset.mem_image, Finset.mem_image,
      and_false, exists_false, false_or]
    split_ifs with hv <;> simp [hv, eq_comm]
  | q =>
    simp only [mem_children, place_root, ne_eq, reduceCtorEq, not_false_eq_true, place_parent_q,
      Finset.mem_union, Finset.mem_image, and_false, exists_false, false_or]
    split_ifs <;> simp

theorem place_isLeaf_node (hu : u ≠ T.root) {v : V} :
    (T.place u x₁ x₂).IsLeaf (.node v) ↔ T.IsLeaf v := by
  have hpu : u ∈ T.children (T.parent u) := (mem_children T).2 ⟨hu, rfl⟩
  unfold IsLeaf
  rw [place_children_node]
  simp only [place_root, PNode.node.injEq]
  by_cases hv : v = T.parent u
  · subst hv
    simp only [ite_true, Finset.union_eq_empty, (Finset.singleton_nonempty _).ne_empty, and_false,
      or_false]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · simp [h] at hpu
  · have hu' : u ∉ T.children v := fun h => hv ((mem_children T).1 h).2.symm
    simp [hv, Finset.erase_eq_of_notMem hu']

theorem place_isLeaf_q : (T.place u x₁ x₂).IsLeaf .q := by
  right
  ext x
  simp only [mem_children, Finset.notMem_empty, iff_false, not_and]
  intro _
  exact place_parent_ne_q x

theorem place_not_isLeaf_t : ¬ (T.place u x₁ x₂).IsLeaf .t := by
  rintro (h | h)
  · simp at h
  · have : PNode.q ∈ (T.place u x₁ x₂).children .t := by simp [mem_children]
    simp [h] at this

theorem place_isRootedAtLeaf (hT : T.IsRootedAtLeaf) (hu : u ≠ T.root) :
    (T.place u x₁ x₂).IsRootedAtLeaf := by
  refine ⟨place_isTree hT.1 hu, ?_⟩
  rw [place_root, place_children_node]
  by_cases hp : T.root = T.parent u
  · have hum : u ∈ T.children T.root := (mem_children T).2 ⟨hu, hp.symm⟩
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hT.2
    have hcu : u = c := by simpa [hc] using hum
    rw [hc, ← hcu, Finset.erase_singleton, Finset.image_empty, Finset.empty_union, ite_eq_left hp,
      Finset.card_singleton]
  · have hum : u ∉ T.children T.root := fun h => hp ((mem_children T).1 h).2.symm
    simp only [Finset.erase_eq_of_notMem hum, ite_eq_right hp, Finset.union_empty]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), hT.2]

/-- The paths to the root in `P`, from a node of `T`. -/
theorem place_pathToRoot_node (v : V) :
    (T.place u x₁ x₂).pathToRoot (.node v) =
      (T.pathToRoot v).image PNode.node ∪
        (if T.IsAncestor u v then {.t} else ∅) := by
  ext x
  cases x with
  | node w =>
    simp only [mem_pathToRoot, place_root, ne_eq, PNode.node.injEq, place_isAncestor_node_node,
      Finset.mem_union, Finset.mem_image, Finset.mem_image]
    split_ifs <;> simp
  | t =>
    simp only [mem_pathToRoot, place_root, ne_eq, reduceCtorEq, not_false_eq_true,
      place_isAncestor_t_node, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_image, and_false, exists_false, false_or]
    split_ifs with h <;> simp [h]
  | q =>
    simp only [mem_pathToRoot, place_isAncestor_q, reduceCtorEq, and_false, false_iff,
      Finset.mem_union, Finset.mem_image, Finset.mem_image, not_or]
    refine ⟨by simp, ?_⟩
    split_ifs <;> simp

/-- The path to the root in `P` from `q`: `q`, `t`, and the path from `p(u)`. -/
theorem place_pathToRoot_q (hT : T.IsTree) (hu : u ≠ T.root) :
    (T.place u x₁ x₂).pathToRoot .q =
      insert .q (insert .t ((T.pathToRoot (T.parent u)).image PNode.node)) := by
  have hstep : ∀ x : PNode V, (T.place u x₁ x₂).IsAncestor x .q ↔
      x = .q ∨ (T.place u x₁ x₂).IsAncestor x .t := by
    intro x
    rw [isAncestor_iff (place_isTree hT hu)]
    simp
  ext x
  rw [mem_pathToRoot, hstep, place_isAncestor_t hT hu]
  cases x with
  | node w => simp [mem_pathToRoot]
  | t => simp
  | q => simp

omit [Fintype V] in
/-- The lengths in `P` of the edges of `T`: those of `T`, but `l(u) - x₂` for the edge above `u`. -/
theorem sum_place_len_node (S : Finset V) :
    ∑ w ∈ S, (T.place u x₁ x₂).len (.node w) = ∑ w ∈ S, T.len w - if u ∈ S then x₂ else 0 := by
  simp only [place_len_node]
  split_ifs with h
  · rw [← Finset.add_sum_erase _ _ h, ← Finset.add_sum_erase _ _ h]
    simp only [ite_true]
    have : ∑ w ∈ S.erase u, (if w = u then T.len u - x₂ else T.len w) = ∑ w ∈ S.erase u, T.len w :=
      Finset.sum_congr rfl fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw)
    rw [this]
    ring
  · rw [sub_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ite_eq_right]
    rintro rfl
    exact h hw

omit [Fintype V] in
/-- A sum over edges of `T`, and possibly `t`, in `P`: the edge `t` adds `x₂` and the edge above
`u` loses it, so when `t` is there exactly when `u` is, the sum is that over the edges of `T`. -/
theorem sum_place_len_image (S : Finset V) (c : Prop) [Decidable c] (hc : c ↔ u ∈ S) :
    ∑ x ∈ S.image PNode.node ∪ (if c then {.t} else ∅), (T.place u x₁ x₂).len x =
      ∑ w ∈ S, T.len w := by
  have hdisj : Disjoint (S.image PNode.node) (if c then ({.t} : Finset (PNode V)) else ∅) := by
    split_ifs <;> simp
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
    sum_place_len_node]
  by_cases h : c
  · simp [h, hc.1 h]
  · simp [h, (not_congr hc).1 h]

omit [Fintype V] in
theorem image_union_inter (S S' : Finset V) (c c' : Prop) [Decidable c] [Decidable c'] :
    (S.image PNode.node ∪ (if c then {PNode.t} else ∅)) ∩
        (S'.image PNode.node ∪ (if c' then {PNode.t} else ∅)) =
      (S ∩ S').image PNode.node ∪ (if c ∧ c' then {PNode.t} else ∅) := by
  ext x
  cases x <;> by_cases c <;> by_cases c' <;> simp_all

/-- **`P` induces `T` in branch length** (`txt:induces`): the distance between two nodes of `T` is
the same in `P(u, x₁, x₂)`. -/
theorem place_dist_node (hu : u ≠ T.root) (v w : V) :
    (T.place u x₁ x₂).dist (.node v) (.node w) = T.dist v w := by
  have hmem : ∀ v, T.IsAncestor u v ↔ u ∈ T.pathToRoot v := fun v => by
    rw [mem_pathToRoot]; exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  rw [dist_eq, dist_eq, place_pathToRoot_node, place_pathToRoot_node,
    image_union_inter, sum_place_len_image _ _ (hmem v), sum_place_len_image _ _ (hmem w),
    sum_place_len_image]
  rw [hmem, hmem, Finset.mem_inter]

/-- The distance in `P` from `q` to a node `i` of `T`: `x₁ + x₂ + d_{p(u)i}`, less `2x₂` when `i` is
below `u`. -/
theorem place_dist_q_node (hT : T.IsTree) (hu : u ≠ T.root) (i : V) :
    (T.place u x₁ x₂).dist .q (.node i) =
      x₁ + x₂ + T.dist (T.parent u) i - 2 * (if T.IsAncestor u i then x₂ else 0) := by
  have hnu : u ∉ T.pathToRoot (T.parent u) := not_mem_pathToRoot_parent hT hu
  have hq : PNode.q ∉ (T.pathToRoot (T.parent u)).image PNode.node := by simp
  have ht : PNode.t ∉ (T.pathToRoot (T.parent u)).image PNode.node := by simp
  have hinter : (T.place u x₁ x₂).pathToRoot .q ∩ (T.place u x₁ x₂).pathToRoot (.node i) =
      (T.pathToRoot (T.parent u) ∩ T.pathToRoot i).image PNode.node ∪
        (if T.IsAncestor u i then {PNode.t} else ∅) := by
    rw [place_pathToRoot_q hT hu, place_pathToRoot_node]
    ext x
    cases x <;> by_cases h : T.IsAncestor u i <;> simp [h]
  have hsq : ∑ x ∈ (T.place u x₁ x₂).pathToRoot .q, (T.place u x₁ x₂).len x =
      x₁ + x₂ + ∑ w ∈ T.pathToRoot (T.parent u), T.len w := by
    rw [place_pathToRoot_q hT hu, Finset.sum_insert (by simp [hq]), Finset.sum_insert ht,
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), sum_place_len_node, ite_eq_right hnu]
    simp only [place_len_q, place_len_t, sub_zero]
    ring
  have hsi : ∑ x ∈ (T.place u x₁ x₂).pathToRoot (.node i), (T.place u x₁ x₂).len x =
      ∑ w ∈ T.pathToRoot i, T.len w := by
    rw [place_pathToRoot_node]
    exact sum_place_len_image _ _ (by rw [mem_pathToRoot]; exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩)
  have hsint : ∑ x ∈ (T.place u x₁ x₂).pathToRoot .q ∩ (T.place u x₁ x₂).pathToRoot (.node i),
      (T.place u x₁ x₂).len x =
        ∑ w ∈ T.pathToRoot (T.parent u) ∩ T.pathToRoot i, T.len w +
          if T.IsAncestor u i then x₂ else 0 := by
    have hdisj : Disjoint ((T.pathToRoot (T.parent u) ∩ T.pathToRoot i).image PNode.node)
        (if T.IsAncestor u i then ({PNode.t} : Finset (PNode V)) else ∅) := by
      split_ifs <;> simp
    rw [hinter, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      sum_place_len_node, ite_eq_right (fun h => hnu (Finset.mem_inter.1 h).1)]
    split_ifs <;> simp
  rw [dist_eq, hsq, hsi, hsint, dist_eq]
  split_ifs <;> ring

theorem place_dist_of_isAncestor (hT : T.IsTree) (hu : u ≠ T.root) {i : V}
    (hi : T.IsAncestor u i) :
    (T.place u x₁ x₂).dist .q (.node i) = x₁ + (T.len u - x₂) + T.dist u i := by
  rw [place_dist_q_node hT hu, ite_eq_left hi,
    dist_child_add hT ((mem_children T).2 ⟨hu, rfl⟩) hi]
  ring

theorem place_dist_of_not_isAncestor (hT : T.IsTree) (hu : u ≠ T.root) {i : V}
    (hi : ¬ T.IsAncestor u i) :
    (T.place u x₁ x₂).dist .q (.node i) = x₁ + x₂ + T.dist (T.parent u) i := by
  rw [place_dist_q_node hT hu, ite_eq_right hi]
  ring

/-- **Eq. (S1)'s distances**: in `P(u, x₁, x₂)`, the distance from `q` to a leaf `i` of `T` is
`x₁ + (l(u) - x₂) + d_ui` when `i` is below `u`, and `x₁ + x₂ + d_{p(u)i}` otherwise. -/
theorem place_dist (hT : T.IsTree) (hu : u ≠ T.root) {i : V} (hi : i ∈ T.leaves) :
    (T.place u x₁ x₂).dist .q (.node i) =
      if i ∈ T.below u then x₁ + (T.len u - x₂) + T.dist u i
      else x₁ + x₂ + T.dist (T.parent u) i := by
  split_ifs with h
  · exact place_dist_of_isAncestor hT hu ((mem_below T).1 h).2
  · exact place_dist_of_not_isAncestor hT hu
      fun h' => h ((mem_below T).2 ⟨(mem_leaves T).1 hi, h'⟩)

/-- The nodes of a placement tree: `q`, `t` and the nodes of `T`. -/
theorem univ_pnode : (univ : Finset (PNode V)) = insert .q (insert .t (univ.image PNode.node)) := by
  ext x
  cases x <;> simp

/-- **The total length of `P(u, x₁, x₂)`** is that of `T` plus `x₁`: `x₂` does not contribute
(`txt:me`). -/
theorem place_length (hu : u ≠ T.root) :
    (T.place u x₁ x₂).length = T.length + x₁ := by
  have herase : (univ : Finset (PNode V)).erase (.node T.root) =
      insert .q (insert .t ((univ.erase T.root).image PNode.node)) := by
    rw [univ_pnode]
    ext x
    cases x <;> simp
  rw [length, length, place_root, herase, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), sum_place_len_node,
    ite_eq_left (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)]
  simp only [place_len_q, place_len_t]
  ring

/-- **The query at a node** (`prf:zero`): placed on the edge above a node `i` with `x₁ = 0` and
`x₂ = l(i)`, the query is at distance `0` from `i`. -/
theorem place_dist_self_leaf (hT : T.IsTree) {i : V} (hi : i ≠ T.root) :
    (T.place i 0 (T.len i)).dist .q (.node i) = 0 := by
  rw [place_dist_of_isAncestor hT hi (isAncestor_refl T i), dist_self]
  ring

end RootedTree

/-! ### Bipartitions -/

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The bipartitions of the leaves induced by the edges of a tree rooted at its leaf `1`, each
given by its side `g(u)` away from the root. -/
def clusters (T : RootedTree V) : Finset (Finset V) := (univ.erase T.root).image T.below

/-- The leaves of `T` in a set of nodes of a placement tree. -/
def restrict (A : Finset (PNode V)) : Finset V := univ.filter fun v => PNode.node v ∈ A

theorem restrict_place_below_node {T : RootedTree V} {u : V} (hu : u ≠ T.root) (x₁ x₂ : ℝ) (v : V) :
    restrict ((T.place u x₁ x₂).below (.node v)) = T.below v := by
  ext i
  simp [restrict, mem_below, place_isLeaf_node hu, place_isAncestor_node_node]

theorem restrict_place_below_t {T : RootedTree V} {u : V} (hu : u ≠ T.root) (x₁ x₂ : ℝ) :
    restrict ((T.place u x₁ x₂).below .t) = T.below u := by
  ext i
  simp [restrict, mem_below, place_isLeaf_node hu, place_isAncestor_t_node]

theorem restrict_place_below_q {T : RootedTree V} {u : V} (x₁ x₂ : ℝ) :
    restrict ((T.place u x₁ x₂).below .q) = ∅ := by
  ext i
  simp [restrict, mem_below, place_isAncestor_q]

/-- **`P` induces `T` in topology** (`txt:induces`): the bipartitions of `P(u, x₁, x₂)`,
restricted to the leaves of `T`, are those of `T` (the pendant edge of `q` gives the trivial
one, which is removed). -/
theorem place_clusters_restrict {T : RootedTree V} (hT : T.IsTree) {u : V} (hu : u ≠ T.root)
    (x₁ x₂ : ℝ) :
    ((T.place u x₁ x₂).clusters.image restrict).erase ∅ = T.clusters := by
  have herase : (univ : Finset (PNode V)).erase (.node T.root) =
      insert .q (insert .t ((univ.erase T.root).image PNode.node)) := by
    rw [univ_pnode]
    ext x
    cases x <;> simp
  have hmem : T.below u ∈ T.clusters :=
    Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩, rfl⟩
  have hempty : ∅ ∉ T.clusters := by
    intro h
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
    exact (below_nonempty hT v).ne_empty hv
  rw [clusters, place_root, herase, Finset.image_image, Finset.image_insert, Finset.image_insert,
    Finset.image_image]
  simp only [Function.comp_apply, restrict_place_below_q, restrict_place_below_t hu]
  have : (univ.erase T.root).image ((restrict ∘ (T.place u x₁ x₂).below) ∘ PNode.node) =
      T.clusters := by
    rw [clusters]
    exact Finset.image_congr fun v _ => restrict_place_below_node hu x₁ x₂ v
  rw [this, Finset.insert_eq_of_mem hmem, Finset.erase_insert hempty]

end RootedTree

section LSPP

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The problem LSPP** (`def:lspp`): the placement `(u, x₁, x₂)` is an output, of least error
`Q(P)` (Eq. 2) among all placements on the edges `(p(v), v)` of `T`, with any `x₁`, `x₂`. -/
def IsOptimal (T : RootedTree V) (δ : V → ℝ) (k : ℕ) (u : V) (x₁ x₂ : ℝ) : Prop :=
  u ≠ T.root ∧ ∀ v, v ≠ T.root → ∀ y₁ y₂ : ℝ, Q T δ k u x₁ x₂ ≤ Q T δ k v y₁ y₂

end LSPP

end Apples
