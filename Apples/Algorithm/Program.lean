module

public import Apples.Algorithm.Lemma2
public import Apples.Algorithm.Lemma4
public import Apples.Algorithm.RunLemmas

/-! # The program of Theorem 1: what it computes

The program `apples` of `Apples.Defs` follows the proof of Theorem 1 (appendix, lines 807–815):
two traversals compute all `S(a, b, u)` and `R(a, b, u)` (Lemma 2); for each node `u` other than
the root, the optimum on the edge above it comes from Eq. (5) in constant time (Lemma 4) and its
error from Eq. (S2) (Lemma 3); the placement of least error is kept.

The post-order traversal adds the term of Eq. (3) of each node to its parent's row, once the node's
own row is complete. The pre-order traversal computes the row of `u` from that of `p(u)` by
Eq. (4), taking the sum over the siblings as the row of `p(u)` in `S` less the term of `u`
(`lemma2_eq4_parent`), in constant time per node on any tree.

## Main results

* `sPass_val`: the post-order traversal computes the rows `S(·, ·, u)` of every node other than the
  root.
* `rPass_val`: the pre-order traversal computes the rows `R(·, ·, u)`.
* `apples_val`: `apples` returns an optimal placement (`IsOptimal`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}

/-! ### The order of the traversals -/

/-- A list of nodes in which each node comes once, and each node other than the root comes before
its parent: what remains of a post-order after any of its prefixes. -/
private def prog_Good (T : RootedTree V) (l : List V) : Prop :=
  l.Nodup ∧ ∀ v, v ≠ T.root → v ∈ l → [v, T.parent v].Sublist l

omit [Fintype V] [DecidableEq V] in
private theorem prog_good_of_isPostorder {ord : List V} (hord : IsPostorder T ord) :
    prog_Good T ord :=
  ⟨hord.1, fun v hv _ => hord.2.2 v hv⟩

omit [Fintype V] [DecidableEq V] in
private theorem prog_good_tail {u : V} {l : List V} (h : prog_Good T (u :: l)) : prog_Good T l := by
  obtain ⟨hnd, hsub⟩ := h
  rw [List.nodup_cons] at hnd
  refine ⟨hnd.2, fun v hv hvl => ?_⟩
  rcases List.sublist_cons_iff.1 (hsub v hv (List.mem_cons_of_mem u hvl)) with h | ⟨r, hr, -⟩
  · exact h
  · rw [List.cons.injEq] at hr
    exact absurd (hr.1 ▸ hvl) hnd.1

/-- The children of the first node of the list are not in the list. -/
private theorem prog_good_child {u c : V} {l : List V} (hT : T.IsTree) (h : prog_Good T (u :: l))
    (hc : c ∈ T.children u) : c ∉ u :: l := by
  obtain ⟨hcr, hcu⟩ := (RootedTree.mem_children T).1 hc
  have hne : c ≠ u := fun h' => RootedTree.parent_ne_self hT hcr (hcu.trans h'.symm)
  intro hcl
  rcases List.sublist_cons_iff.1 (h.2 c hcr hcl) with h' | ⟨r, hr, -⟩
  · have hul : u ∈ l := h'.subset (by simp [hcu])
    exact (List.nodup_cons.1 h.1).1 hul
  · exact hne (List.cons.inj hr).1

omit [Fintype V] [DecidableEq V] in
/-- The parent of the first node of the list, if it is not the root, is in the rest of the list. -/
private theorem prog_good_parent {u : V} {l : List V} (hT : T.IsTree) (h : prog_Good T (u :: l))
    (hu : u ≠ T.root) : T.parent u ∈ l := by
  have hp : T.parent u ∈ u :: l := (h.2 u hu List.mem_cons_self).subset (by simp)
  rcases List.mem_cons.1 hp with hp | hp
  · exact absurd hp (RootedTree.parent_ne_self hT hu)
  · exact hp

/-! ### The post-order traversal -/

omit [Fintype V] in
/-- A fold that sets the row of each node of a list sets the rows of the nodes of the list. -/
private theorem prog_foldl_update {X : Type} (g : V → X) {step : (V → X) → V → V → X}
    (hstep : ∀ Y v, step Y v = Function.update Y v (g v)) (l : List V) (Y : V → X) (w : V) :
    l.foldl step Y w = if w ∈ l then g w else Y w := by
  induction l generalizing Y with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih, hstep]
    by_cases hwl : w ∈ l
    · simp [hwl]
    · by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwl, hwv]

omit [Fintype V] in
private theorem prog_foldl_update_of_mem {X : Type} (g : V → X) {step : (V → X) → V → V → X}
    (hstep : ∀ Y v, step Y v = Function.update Y v (g v)) (l : List V) (Y : V → X) {w : V}
    (hw : w ∈ l) : l.foldl step Y w = g w := by
  rw [prog_foldl_update g hstep, ite_eq_left hw]

/-- The invariant of the post-order traversal: once the nodes of `D` are processed, the row of `w`
is its initial row plus the terms of Eq. (3) of its children in `D`. Each node is processed after
its children, when its row is `S(·, ·, u)`. -/
private theorem prog_sPass_inv (hT : T.IsTree) (δ : V → ℝ) (g : V → ℤ → ℕ → ℝ)
    (hg : ∀ u, u ≠ T.root →
      g u + ∑ c ∈ T.children u, transfer (T.len c) (fun a b => S T δ a b c) =
        fun a b => S T δ a b u)
    {step : (V → ℤ → ℕ → ℝ) → V → V → ℤ → ℕ → ℝ}
    (hstep : ∀ X u, step X u = if u = T.root then X else
      Function.update X (T.parent u) fun a b => X (T.parent u) a b + transfer (T.len u) (X u) a b)
    (l : List V) (D : Finset V) (X : V → ℤ → ℕ → ℝ) (hl : prog_Good T l)
    (hcov : ∀ v, v ∈ D ∨ v ∈ l) (hdis : ∀ v ∈ l, v ∉ D)
    (hX : ∀ w, X w = g w + ∑ c ∈ T.children w ∩ D, transfer (T.len c) (fun a b => S T δ a b c))
    (w : V) (hw : w ≠ T.root) : l.foldl step X w = fun a b => S T δ a b w := by
  induction l generalizing D X with
  | nil =>
    have hD : T.children w ∩ D = T.children w :=
      Finset.inter_eq_left.2 fun c _ => (hcov c).resolve_right List.not_mem_nil
    rw [List.foldl_nil, hX, hD, hg w hw]
  | cons u l ih =>
    rw [List.foldl_cons]
    have hud : u ∉ D := hdis u List.mem_cons_self
    refine ih (insert u D) _ (prog_good_tail hl) (fun v => ?_) (fun v hv => ?_) (fun w' => ?_)
    · rcases hcov v with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
        · exact Or.inr h
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.1 hl.1).1 (h ▸ hv), hdis v (List.mem_cons_of_mem u hv)⟩
    · rw [hstep]
      by_cases hur : u = T.root
      · rw [ite_eq_left hur, hX]
        have : u ∉ T.children w' := fun h => ((RootedTree.mem_children T).1 h).1 hur
        rw [Finset.inter_insert_of_notMem this]
      · rw [ite_eq_right hur]
        have hXu : X u = fun a b => S T δ a b u := by
          rw [hX, ← hg u hur]
          congr 2
          refine Finset.inter_eq_left.2 fun c hc => ?_
          exact (hcov c).resolve_right (prog_good_child hT hl hc)
        by_cases hw' : w' = T.parent u
        · subst hw'
          have hum : u ∈ T.children (T.parent u) := (RootedTree.mem_children T).2 ⟨hur, rfl⟩
          rw [Function.update_self, Finset.inter_insert_of_mem hum,
            Finset.sum_insert (fun h => hud (Finset.mem_inter.1 h).2), hX, hXu]
          funext a b
          simp only [Pi.add_apply, Finset.sum_apply]
          ring
        · rw [Function.update_of_ne hw', hX]
          have : u ∉ T.children w' := fun h => hw' ((RootedTree.mem_children T).1 h).2.symm
          rw [Finset.inter_insert_of_notMem this]

/-- The initial rows and Eq. (3): at a node `u` other than the root, its initial row (`δ_qu^a` for
`b = 0` at a leaf, `0` otherwise) plus the terms of its children is `S(·, ·, u)`. -/
private theorem prog_sPass_init (hT : T.IsTree) (δ : V → ℝ) {u : V} (hu : u ≠ T.root) :
    (fun (a : ℤ) (b : ℕ) => if u ≠ T.root ∧ T.IsLeaf u ∧ b = 0 then δ u ^ a else 0) +
        ∑ c ∈ T.children u, transfer (T.len c) (fun a b => S T δ a b c) =
      fun a b => S T δ a b u := by
  funext a b
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hl : T.IsLeaf u
  · have hc : T.children u = ∅ := hl.resolve_left hu
    rw [hc, Finset.sum_empty, add_zero]
    obtain ⟨h0, hs⟩ := lemma2_eq3_leaf hT δ a u hl hu
    cases b with
    | zero => simp [hu, hl, h0]
    | succ b => simp [hs b]
  · simp only [hl, false_and, and_false, ite_false, zero_add, transfer]
    rw [lemma2_eq3 hT δ a b u (Or.inl hl), Finset.sum_comm]

/-! ### The pre-order traversal -/

/-- The invariant of the pre-order traversal: a right fold over a list in which each node comes
before its parent computes `R(·, ·, w)` at each node `w` of the list other than the root, the row
of the parent being computed before that of the child. -/
private theorem prog_rPass_inv (hT : T.IsRootedAtLeaf) (δ : V → ℝ) {Stab : V → ℤ → ℕ → ℝ}
    (hS : ∀ v, v ≠ T.root → Stab v = fun a b => S T δ a b v)
    {step : V → (V → ℤ → ℕ → ℝ) → V → ℤ → ℕ → ℝ}
    (hstep : ∀ u X, step u X = if u = T.root then X else if T.parent u = T.root then
      Function.update X u (fun a b => if b = 0 then δ T.root ^ a else 0) else
      Function.update X u fun a b => transfer (T.len (T.parent u)) (X (T.parent u)) a b +
        (Stab (T.parent u) a b - transfer (T.len u) (Stab u) a b))
    (X₀ : V → ℤ → ℕ → ℝ) (l : List V) (hl : prog_Good T l) (w : V) (hwl : w ∈ l)
    (hw : w ≠ T.root) : l.foldr step X₀ w = fun a b => R T δ a b w := by
  induction l generalizing w with
  | nil => exact absurd hwl List.not_mem_nil
  | cons u l ih =>
    have ih' := ih (prog_good_tail hl)
    have hwu : w = u ∨ w ∈ l := List.mem_cons.1 hwl
    rw [List.foldr_cons, hstep]
    by_cases hur : u = T.root
    · rw [ite_eq_left hur]
      exact ih' w (hwu.resolve_left fun h => hw (h.trans hur)) hw
    · rw [ite_eq_right hur]
      by_cases hwu' : w = u
      · rw [hwu']
        by_cases hpr : T.parent u = T.root
        · rw [ite_eq_left hpr, Function.update_self]
          funext a b
          obtain ⟨h0, hs⟩ := lemma2_eq4_base hT δ a u hur hpr
          cases b with
          | zero => simp [h0]
          | succ b => simp [hs b]
        · rw [ite_eq_right hpr, Function.update_self,
            ih' _ (prog_good_parent hT.1 hl hur) hpr, hS _ hpr, hS _ hur]
          funext a b
          exact (lemma2_eq4_parent hT.1 δ a b u hur hpr).symm
      · have hwl' : w ∈ l := hwu.resolve_left hwu'
        split_ifs <;> rw [Function.update_of_ne hwu', ih' w hwl' hw]

/-! ### The choice of the edge -/

/-- The invariant of the last loop of `apples`, after the nodes that satisfy `P`: no placement yet
if they are all the root, and otherwise a node `u` other than the root with the optimum `E u` on
its edge, of least error among those nodes. -/
private def prog_Inv (T : RootedTree V) (E : V → ℝ × ℝ × ℝ) (P : V → Prop) :
    Option (V × ℝ × ℝ × ℝ) → Prop
  | none => ∀ w, P w → w = T.root
  | some b => b.1 ≠ T.root ∧ b.2 = E b.1 ∧ ∀ w, P w → w ≠ T.root → b.2.2.2 ≤ (E w).2.2

omit [Fintype V] in
private theorem prog_best_inv (E : V → ℝ × ℝ × ℝ)
    {step : Option (V × ℝ × ℝ × ℝ) → V → Option (V × ℝ × ℝ × ℝ)}
    (hroot : ∀ best, step best T.root = best)
    (hnone : ∀ u, u ≠ T.root → step none u = some (u, E u))
    (hsome : ∀ u b, u ≠ T.root →
      step (some b) u = if (E u).2.2 < b.2.2.2 then some (u, E u) else some b)
    (l : List V) (P : V → Prop) (best : Option (V × ℝ × ℝ × ℝ)) (h : prog_Inv T E P best) :
    prog_Inv T E (fun w => P w ∨ w ∈ l) (l.foldl step best) := by
  induction l generalizing P best with
  | nil => simpa using h
  | cons u l ih =>
    rw [List.foldl_cons]
    have key : prog_Inv T E (fun w => P w ∨ w = u) (step best u) := by
      by_cases hu : u = T.root
      · subst hu
        rw [hroot]
        cases best with
        | none => exact fun w hw => hw.elim (h w) id
        | some b =>
          exact ⟨h.1, h.2.1, fun w hw hwr =>
            hw.elim (fun hw => h.2.2 w hw hwr) (fun hw => absurd hw hwr)⟩
      · cases best with
        | none =>
          rw [hnone u hu]
          refine ⟨hu, rfl, fun w hw hwr => ?_⟩
          rcases hw with hw | rfl
          · exact absurd (h w hw) hwr
          · exact le_rfl
        | some b =>
          rw [hsome u b hu]
          obtain ⟨hb1, hb2, hb3⟩ := h
          split_ifs with hlt
          · refine ⟨hu, rfl, fun w hw hwr => ?_⟩
            rcases hw with hw | rfl
            · exact hlt.le.trans (hb3 w hw hwr)
            · exact le_rfl
          · refine ⟨hb1, hb2, fun w hw hwr => ?_⟩
            rcases hw with hw | rfl
            · exact hb3 w hw hwr
            · exact not_lt.1 hlt
    have hP : (fun w => P w ∨ w ∈ u :: l) = fun w => (P w ∨ w = u) ∨ w ∈ l := by
      funext w
      simp only [List.mem_cons, or_assoc]
    rw [hP]
    exact ih _ _ key

/-- The last loop of `apples`, from the rows of `S` and `R`, returns an optimal placement. -/
private theorem prog_apples_of (hT : T.IsRootedAtLeaf) {ord : List V}
    (hord : IsPostorder T ord) (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i)
    (Sv Rv : V → ℤ → ℕ → ℝ) (hSu : ∀ v, v ≠ T.root → Sv v = fun a b => S T δ a b v)
    (hRu : ∀ v, v ≠ T.root → Rv v = fun a b => R T δ a b v)
    {step : Option (V × ℝ × ℝ × ℝ) → V → Option (V × ℝ × ℝ × ℝ)}
    (hroot : ∀ best, step best T.root = best)
    (hnone : ∀ u, u ≠ T.root → step none u = some (u, solveEdge k (T.len u) (Sv u) (Rv u)))
    (hsome : ∀ u b, u ≠ T.root → step (some b) u =
      if (solveEdge k (T.len u) (Sv u) (Rv u)).2.2 < b.2.2.2 then
        some (u, solveEdge k (T.len u) (Sv u) (Rv u)) else some b) :
    ∃ u x₁ x₂, (ord.foldl step none).map (fun b => (b.1, b.2.1, b.2.2.1)) = some (u, x₁, x₂) ∧
      IsOptimal T δ k u x₁ x₂ := by
  set E : V → ℝ × ℝ × ℝ := fun v => solveEdge k (T.len v) (Sv v) (Rv v) with hE
  have h := prog_best_inv E hroot hnone hsome ord (fun _ => False) none (fun _ h => h.elim)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hT.2
  have hcr : c ≠ T.root :=
    ((RootedTree.mem_children T (u := T.root)).1 (by rw [hc]; exact Finset.mem_singleton_self c)).1
  have hEv : ∀ v, v ≠ T.root →
      E v = solveEdge k (T.len v) (fun a b => S T δ a b v) (fun a b => R T δ a b v) :=
    fun v hv => by rw [hE]; dsimp only; rw [hSu v hv, hRu v hv]
  cases hb : ord.foldl step none with
  | none =>
    rw [hb] at h
    exact absurd (h c (Or.inr (hord.2.1 c))) hcr
  | some b =>
    rw [hb] at h
    obtain ⟨hb1, hb2, hb3⟩ := h
    refine ⟨b.1, b.2.1, b.2.2.1, rfl, hb1, fun v hv y₁ y₂ => ?_⟩
    obtain ⟨hu1, -⟩ := isMinOn_solveEdge hT.1 δ k hδ hb1
    obtain ⟨hv1, hv2⟩ := isMinOn_solveEdge hT.1 δ k hδ hv
    have h1 : Q T δ k b.1 b.2.1 b.2.2.1 = b.2.2.2 := by
      rw [hb2, hEv _ hb1]
      exact hu1.symm
    have h2 := hb3 v (Or.inr (hord.2.1 v)) hv
    rw [hEv v hv, hv1] at h2
    rw [h1]
    exact h2.trans (hv2 y₁ y₂)

/-! ### The program -/

/-- **The post-order traversal** computes the row `S(·, ·, u)` of every node `u` other than the
root. -/
theorem sPass_val (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) {u : V} (hu : u ≠ T.root) :
    (sPass T δ as B ord).val u = fun a b => S T δ a b u := by
  simp only [sPass, Run.val_bind, Run.val_foldlM]
  refine prog_sPass_inv hT δ (fun v a b => if v ≠ T.root ∧ T.IsLeaf v ∧ b = 0 then δ v ^ a else 0)
    (fun v hv => prog_sPass_init hT δ hv) (fun X v => ?_) ord ∅ _
    (prog_good_of_isPostorder hord) (fun v => Or.inr (hord.2.1 v))
    (fun v _ => Finset.notMem_empty v) (fun w => ?_) u hu
  · split_ifs <;> rfl
  · rw [Finset.inter_empty, Finset.sum_empty, add_zero]
    refine prog_foldl_update_of_mem
      (fun v (a : ℤ) (b : ℕ) => if v ≠ T.root ∧ T.IsLeaf v ∧ b = 0 then δ v ^ a else 0) ?_ ord _
      (hord.2.1 w)
    exact fun Y v => rfl

/-- **The pre-order traversal** computes the row `R(·, ·, u)` of every node `u` other than the
root, from a table that holds the rows of `S` at the nodes other than the root. -/
theorem rPass_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (as : List ℤ) (B : ℕ) {Stab : V → ℤ → ℕ → ℝ}
    (hS : ∀ v, v ≠ T.root → Stab v = fun a b => S T δ a b v) {u : V} (hu : u ≠ T.root) :
    (rPass T δ as B ord Stab).val u = fun a b => R T δ a b u := by
  simp only [rPass, Run.val_bind, Run.val_foldrM]
  refine prog_rPass_inv hT δ hS (fun v X => ?_) _ ord (prog_good_of_isPostorder hord) u
    (hord.2.1 u) hu
  split_ifs <;> rfl

/-- **`apples` solves LSPP**: it returns an optimal placement.

Departures from the paper, both in the proof of Theorem 1: the sum over the siblings in Eq. (4) is
the parent's row of `S` less the node's term (`rPass`), and the optimum on an edge is the solution
of Eq. (5) by `isMinOn_solveEdge` rather than by Lemma 4 alone. -/
theorem apples_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) :
    ∃ u x₁ x₂, (apples T ord δ k).val = some (u, x₁, x₂) ∧ IsOptimal T δ k u x₁ x₂ := by
  have hSu : ∀ v, v ≠ T.root →
      (sPass T δ [-(k : ℤ), 1 - k, 2 - k] 2 ord).val v = fun a b => S T δ a b v :=
    fun v hv => sPass_val hT.1 hord δ _ 2 hv
  have hRu : ∀ v, v ≠ T.root → (rPass T δ [-(k : ℤ), 1 - k, 2 - k] 2 ord
      (sPass T δ [-(k : ℤ), 1 - k, 2 - k] 2 ord).val).val v = fun a b => R T δ a b v :=
    fun v hv => rPass_val hT hord δ _ 2 hSu hv
  simp only [apples, Run.val_bind, Run.val_pure, Run.val_foldlM]
  refine prog_apples_of hT hord δ k hδ _ _ hSu hRu (fun best => ?_) (fun v hv => ?_)
    (fun v b hv => ?_)
  · simp
  · simp [hv]
  · simp [hv]

end Apples
