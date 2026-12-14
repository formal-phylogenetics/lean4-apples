module

public import Apples.Description.Notation

/-! # Counts: nodes, leaves and placements

The paper says that "the number of possible placements of `q` is `2n - 3`" (`txt:count`), one
for each edge of the backbone. That is the number of edges of a binary tree with `n` leaves. The
paper's definitions allow any degrees (`c(u)`, `sib(u)`), and a tree with a node of degree four or
more has fewer edges: on a phylogenetic tree, with no node of degree two, there are at most
`2n - 3` edges and at most `2n - 2` nodes. The second bound is what makes the work of Theorem 1,
linear in the number of nodes, linear in `n`.

## Main results

* `RootedTree.card_add_two_le`: `|V| + 2 ≤ 2n` on a phylogenetic tree rooted at a leaf.
* `RootedTree.card_edges_le`: at most `2n - 3` placements (edges).
* `RootedTree.card_edges_of_binary`: exactly `2n - 3` when every node other than the leaves has
  two children.
* `RootedTree.two_le_card_leaves`: a tree rooted at a leaf has at least two leaves.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

namespace RootedTree

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-- A tree rooted at a leaf has at least two leaves: the root, and a leaf below its child. -/
theorem two_le_card_leaves (hT : T.IsRootedAtLeaf) : 2 ≤ T.leaves.card := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hT.2
  have hcm : c ∈ T.children T.root := by simp [hc]
  obtain ⟨i, hi⟩ := below_nonempty hT.1 c
  have hir : i ≠ T.root := fun h => root_not_mem_below hT.1 ((mem_children T).1 hcm).1 (h ▸ hi)
  have hsub : ({T.root, i} : Finset V) ⊆ T.leaves := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact root_mem_leaves T
    · exact (mem_leaves T).2 ((mem_below T).1 hi).1
  calc 2 = ({T.root, i} : Finset V).card := (Finset.card_pair (Ne.symm hir)).symm
    _ ≤ T.leaves.card := Finset.card_le_card hsub

/-- The number of edges is one less than the number of nodes. -/
theorem card_edges (T : RootedTree V) : (univ.erase T.root).card + 1 = Fintype.card V := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨T.root⟩
  omega

/-- Each node other than the root is the child of exactly one node: the numbers of children add
up to the number of edges. -/
theorem sum_card_children (T : RootedTree V) :
    ∑ w, (T.children w).card = (univ.erase T.root).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := T.parent) (t := univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext v
  simp [children, Finset.mem_filter, Finset.mem_erase, and_comm]

/-- The nodes other than the root that have children. -/
def internal (T : RootedTree V) : Finset V := univ.filter fun w => w ≠ T.root ∧ ¬ T.IsLeaf w

theorem card_univ_eq (T : RootedTree V) : Fintype.card V = T.leaves.card + (internal T).card := by
  rw [← Finset.card_univ, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_univ, Finset.mem_union, mem_leaves, internal, Finset.mem_filter,
      true_and, true_iff]
    by_cases hw : T.IsLeaf w
    · exact Or.inl hw
    · exact Or.inr ⟨fun h => hw (Or.inl h), hw⟩
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_leaves, internal, Finset.mem_filter] at hw hw'
    exact hw'.2.2 hw

/-- The sum of the numbers of children: the root's, and those of the nodes of `internal`. -/
theorem sum_card_children_eq (T : RootedTree V) :
    ∑ w, (T.children w).card =
      (T.children T.root).card + ∑ w ∈ internal T, (T.children w).card := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.root)]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ.erase T.root) (fun w => T.IsLeaf w)]
  have h0 : ∑ w ∈ (univ.erase T.root).filter (fun w => T.IsLeaf w), (T.children w).card = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hw
    rw [hw.2.resolve_left hw.1.1, Finset.card_empty]
  rw [h0, zero_add]
  congr 1
  ext w
  simp [internal, Finset.mem_filter, Finset.mem_erase, and_comm]

/-- On a phylogenetic tree with `n` leaves there are at most `2n - 2` nodes. -/
theorem card_add_two_le (hT : T.IsPhylogenetic) : Fintype.card V + 2 ≤ 2 * T.leaves.card := by
  have h1 := sum_card_children T
  have h2 := sum_card_children_eq T
  have h3 := card_univ_eq T
  have h4 := card_edges T
  have h5 : 2 * (internal T).card ≤ ∑ w ∈ internal T, (T.children w).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [internal, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hT.2 w hw.1 fun h => hw.2 (Or.inr h)
  rw [hT.1.2] at h2
  omega

/-- **The number of placements** (`txt:count`): at most `2n - 3` on a phylogenetic tree. -/
theorem card_edges_le (hT : T.IsPhylogenetic) :
    (univ.erase T.root).card + 3 ≤ 2 * T.leaves.card := by
  have := card_add_two_le hT
  have := card_edges T
  omega

/-- **The number of placements is `2n - 3`** (`txt:count`) on a binary tree: every node that is
neither the root nor a leaf has exactly two children. -/
theorem card_edges_of_binary (hT : T.IsRootedAtLeaf)
    (hbin : ∀ u, u ≠ T.root → T.children u ≠ ∅ → (T.children u).card = 2) :
    (univ.erase T.root).card + 3 = 2 * T.leaves.card := by
  have h1 := sum_card_children T
  have h2 := sum_card_children_eq T
  have h3 := card_univ_eq T
  have h4 := card_edges T
  have h5 : ∑ w ∈ internal T, (T.children w).card = 2 * (internal T).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [internal, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hbin w hw.1 fun h => hw.2 (Or.inr h)
  rw [hT.2] at h2
  omega

end RootedTree

end Apples
