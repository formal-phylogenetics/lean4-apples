module

public import Apples.Algorithm.Cost

/-! # The naive algorithm in `Θ(n²)`

The paper's remark before Theorem 1 (`txt:naive`): "A naive algorithm can accomplish this in
`Θ(n²)` running time by optimizing Eq. 2 for each of the `2n − 3` branches." The program `naive`
optimizes each edge from scratch: it computes the distances from `u` and from `p(u)` to every node
by a traversal, sums the terms of Eq. (2) over the leaves to get the values `S(a, b, u)` and
`R(a, b, u)` that the optimum on the edge needs, and solves Eq. (5) (`solveEdge`). Each edge costs
`Θ(N)` operations, and there are `N - 1` edges: `Θ(n²)` on a phylogenetic tree with `n` leaves
(`naive_time`). It returns an optimal placement, as `apples` does (`naive_val`).

The cost model is that of `apples` (`Apples.Defs`).

## Main results

* `distancesFrom`, `distancesFrom_val`: the distances from a node, and the nodes below it, by a
  traversal from the root.
* `naive_val`: `naive` solves LSPP.
* `naive_time`: it takes between `n (n - 1)` and `(2000 + 24k) n²` operations.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Apples

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The distances from `u` to every node, and which nodes are below `u`. The distance from `u` to
the root is summed walking up from `u` (at most `N` steps); then, in pre-order, the distance to
`w` is that to `p(w)` less `l(w)` when `w` is on the path from `u` to the root, and plus `l(w)`
otherwise, and `w` is below `u` when it is `u` or its parent is below `u`. -/
def distancesFrom (T : RootedTree V) (ord : List V) (u : V) : Run ((V → ℝ) × (V → Prop)) := do
  alloc (2 * Fintype.card V)
  tick (2 * Fintype.card V)
  ord.foldrM (fun w (D : (V → ℝ) × (V → Prop)) => do
      tick 6
      if w = T.root then
        pure (Function.update D.1 w (T.dist u T.root), Function.update D.2 w (w = u))
      else if T.IsAncestor w u then
        pure (Function.update D.1 w (D.1 (T.parent w) - T.len w), Function.update D.2 w (w = u))
      else
        pure (Function.update D.1 w (D.1 (T.parent w) + T.len w),
          Function.update D.2 w (w = u ∨ D.2 (T.parent w))))
    (fun _ => 0, fun _ => False)

/-- The rows of `S` and `R` at `u`, summed over the leaves from the distances `Du` from `u` and
`Dp` from `p(u)` and the set `Bu` of the nodes below `u`. -/
def rowsFrom (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) (Du Dp : V → ℝ)
    (Bu : V → Prop) : Run ((ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)) := do
  alloc 18
  ord.foldlM (fun (r : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)) i => do
      tick 1
      if T.IsLeaf i then do
        tick (powCost [-(k : ℤ), 1 - k, 2 - k] + 9 * 4)
        if Bu i then pure (fun a b => r.1 a b + δ i ^ a * Du i ^ b, r.2)
        else pure (r.1, fun a b => r.2 a b + δ i ^ a * Dp i ^ b)
      else pure r)
    (fun _ _ => 0, fun _ _ => 0)

/-- **The naive algorithm**: each edge is optimized from scratch. -/
def naive (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) : Run (Option (V × ℝ × ℝ)) := do
  alloc 4
  let best ← ord.foldlM (fun (best : Option (V × ℝ × ℝ × ℝ)) u => do
      tick 1
      if u = T.root then pure best
      else do
        let Du ← distancesFrom T ord u
        let Dp ← distancesFrom T ord (T.parent u)
        let r ← rowsFrom T ord δ k Du.1 Dp.1 Du.2
        tick (solveCost + 2)
        let e := solveEdge k (T.len u) r.1 r.2
        pure (match best with
          | none => some (u, e)
          | some b => if e.2.2 < b.2.2.2 then some (u, e) else some b))
    none
  pure (best.map fun b => (b.1, b.2.1, b.2.2.1))

/-- One step of the traversal of `distancesFrom`, at the node `w`: the distance from `u` to `w`
and whether `w` is below `u`, from those of `p(w)`. -/
private def naive_distStep (T : RootedTree V) (u w : V) (D : (V → ℝ) × (V → Prop)) :
    (V → ℝ) × (V → Prop) :=
  if w = T.root then (Function.update D.1 w (T.dist u T.root), Function.update D.2 w (w = u))
  else if T.IsAncestor w u then
    (Function.update D.1 w (D.1 (T.parent w) - T.len w), Function.update D.2 w (w = u))
  else
    (Function.update D.1 w (D.1 (T.parent w) + T.len w),
      Function.update D.2 w (w = u ∨ D.2 (T.parent w)))

/-- One step of the traversal of `rowsFrom`, at the node `i`: a leaf adds its term to the row of
`S` when it is in `Bu`, and to the row of `R` otherwise. -/
private def naive_rowStep (T : RootedTree V) (δ : V → ℝ) (Du Dp : V → ℝ) (Bu : V → Prop)
    (r : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)) (i : V) : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ) :=
  if T.IsLeaf i then
    if Bu i then (fun a b => r.1 a b + δ i ^ a * Du i ^ b, r.2)
    else (r.1, fun a b => r.2 a b + δ i ^ a * Dp i ^ b)
  else r

/-- The optimum on the edge above `u` that `naive` computes, with its error. -/
private def naive_edge (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) (u : V) :
    ℝ × ℝ × ℝ :=
  solveEdge k (T.len u)
    (rowsFrom T ord δ k (distancesFrom T ord u).val.1 (distancesFrom T ord (T.parent u)).val.1
      (distancesFrom T ord u).val.2).val.1
    (rowsFrom T ord δ k (distancesFrom T ord u).val.1 (distancesFrom T ord (T.parent u)).val.1
      (distancesFrom T ord u).val.2).val.2

/-- One step of the loop over the edges: the edge above `u ≠ root`, with the optimum `E u`, is kept
when its error is less than that of the best edge so far. -/
private def naive_keep (T : RootedTree V) (E : V → ℝ × ℝ × ℝ) (best : Option (V × ℝ × ℝ × ℝ))
    (u : V) : Option (V × ℝ × ℝ × ℝ) :=
  if u = T.root then best
  else match best with
    | none => some (u, E u)
    | some b => if (E u).2.2 < b.2.2.2 then some (u, E u) else some b

variable {T : RootedTree V}

/-- A sum over a list that holds every node once is the sum over all nodes. -/
private theorem naive_sum_ord {M : Type} [AddCommMonoid M] {ord : List V} (hnd : ord.Nodup)
    (hall : ∀ v, v ∈ ord) (f : V → M) : (ord.map f).sum = ∑ v, f v := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext v
  simp [hall v]

/-- The result of `distancesFrom`: the steps `naive_distStep` over `ord`, from its last node to
its first. -/
private theorem naive_distancesFrom_val_eq (T : RootedTree V) (ord : List V) (u : V) :
    (distancesFrom T ord u).val =
      ord.foldr (naive_distStep T u) (fun _ => 0, fun _ => False) := by
  simp only [distancesFrom, Run.val_bind, Run.val_foldrM]
  congr 1
  funext w D
  unfold naive_distStep
  split_ifs <;> rfl

/-- The invariant of the traversal of `distancesFrom`: on a list `l` that holds each node once
and the parent of each of its nodes other than the root after it, the traversal from the end of
`l` gives, at every node `w` of `l`, the distance `d_uw` and whether `w` is below `u`. At `w`,
when `w` is on the path from `u` to the root, the path from `u` to `p(w)` passes through `w`,
and `d_uw = d_{u p(w)} - l(w)`; otherwise the path from `u` to `w` passes through `p(w)`, and
`d_uw = d_{u p(w)} + l(w)`. -/
private theorem naive_foldr_distStep (hT : T.IsTree) (u : V) :
    ∀ l : List V, l.Nodup → (∀ v ∈ l, v ≠ T.root → [v, T.parent v].Sublist l) → ∀ w ∈ l,
      (l.foldr (naive_distStep T u) (fun _ => 0, fun _ => False)).1 w = T.dist u w ∧
        ((l.foldr (naive_distStep T u) (fun _ => 0, fun _ => False)).2 w ↔ T.IsAncestor u w)
  | [], _, _, w, hw => absurd hw List.not_mem_nil
  | a :: l, hnd, hcl, w, hw => by
    rw [List.nodup_cons] at hnd
    have hcl' : ∀ v ∈ l, v ≠ T.root → [v, T.parent v].Sublist l := by
      intro v hv hvr
      rcases List.sublist_cons_iff.1 (hcl v (List.mem_cons_of_mem a hv) hvr) with h | ⟨r, hr, -⟩
      · exact h
      · exact absurd ((List.cons.inj hr).1 ▸ hv) hnd.1
    have ih := naive_foldr_distStep hT u l hnd.2 hcl'
    rw [List.foldr_cons]
    generalize l.foldr (naive_distStep T u) (fun _ => 0, fun _ => False) = D at ih
    by_cases hwa : w = a
    · subst hwa
      have hpl : w ≠ T.root → T.parent w ∈ l := by
        intro hwr
        rcases List.sublist_cons_iff.1 (hcl w List.mem_cons_self hwr) with h | ⟨r, hr, h⟩
        · exact absurd (h.subset List.mem_cons_self) hnd.1
        · obtain ⟨-, rfl⟩ := List.cons.inj hr
          exact List.singleton_sublist.1 h
      unfold naive_distStep
      split_ifs with hr hwu
      · simp only [Function.update_self]
        subst hr
        exact ⟨rfl, by rw [RootedTree.isAncestor_root_iff hT, eq_comm]⟩
      · obtain ⟨h1, -⟩ := ih _ (hpl hr)
        simp only [Function.update_self]
        refine ⟨?_, fun h => h ▸ T.isAncestor_refl w,
          fun h => (RootedTree.IsAncestor.antisymm hT h hwu).symm⟩
        rw [h1, RootedTree.dist_add_of_isAncestor hwu (T.isAncestor_parent w),
          RootedTree.dist_parent hT hr]
        ring
      · obtain ⟨h1, h2⟩ := ih _ (hpl hr)
        simp only [Function.update_self]
        refine ⟨?_, ?_⟩
        · rw [h1, T.dist_comm u w, RootedTree.dist_parent_add hT hr hwu, T.dist_comm]
          ring
        · rw [h2, RootedTree.isAncestor_iff hT (w := u) (u := w)]
          simp [hr, eq_comm]
    · have hwl : w ∈ l := (List.mem_cons.1 hw).resolve_left hwa
      unfold naive_distStep
      split_ifs <;> simpa only [Function.update_of_ne hwa] using ih w hwl

/-- `distancesFrom` computes the distances from `u` and the nodes below `u`. -/
theorem distancesFrom_val (hT : T.IsTree) {ord : List V} (hord : IsPostorder T ord) (u : V) :
    (distancesFrom T ord u).val = (fun w => T.dist u w, fun w => T.IsAncestor u w) := by
  rw [naive_distancesFrom_val_eq]
  have h := naive_foldr_distStep hT u ord hord.1 (fun v _ hv => hord.2.2 v hv)
  exact Prod.ext (funext fun w => (h w (hord.2.1 w)).1)
    (funext fun w => propext (h w (hord.2.1 w)).2)

/-- The result of `rowsFrom`: the steps `naive_rowStep` over `ord`, from zero rows. -/
private theorem naive_rowsFrom_val_eq (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ)
    (Du Dp : V → ℝ) (Bu : V → Prop) :
    (rowsFrom T ord δ k Du Dp Bu).val =
      ord.foldl (naive_rowStep T δ Du Dp Bu) (fun _ _ => 0, fun _ _ => 0) := by
  simp only [rowsFrom, Run.val_bind, Run.val_foldlM]
  congr 1
  funext r i
  unfold naive_rowStep
  split_ifs <;> rfl

/-- The traversal of `rowsFrom` adds to the rows `r` the terms of the leaves of `l`: those in
`Bu` to the row of `S`, the others to the row of `R`. -/
private theorem naive_foldl_rowStep (T : RootedTree V) (δ : V → ℝ) (Du Dp : V → ℝ)
    (Bu : V → Prop) (a : ℤ) (b : ℕ) :
    ∀ (l : List V) (r : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℝ)),
      (l.foldl (naive_rowStep T δ Du Dp Bu) r).1 a b =
          r.1 a b + (l.map fun i => if T.IsLeaf i ∧ Bu i then δ i ^ a * Du i ^ b else 0).sum ∧
        (l.foldl (naive_rowStep T δ Du Dp Bu) r).2 a b =
          r.2 a b + (l.map fun i => if T.IsLeaf i ∧ ¬ Bu i then δ i ^ a * Dp i ^ b else 0).sum
  | [], r => by simp
  | i :: l, r => by
    obtain ⟨h1, h2⟩ := naive_foldl_rowStep T δ Du Dp Bu a b l (naive_rowStep T δ Du Dp Bu r i)
    rw [List.foldl_cons, h1, h2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    unfold naive_rowStep
    by_cases hi : T.IsLeaf i <;> by_cases hb : Bu i <;> simp [hi, hb, add_assoc]

/-- From the distances from `u` and from `p(u)` and the nodes below `u`, `rowsFrom` computes the
rows `S(·, ·, u)` and `R(·, ·, u)`: the leaves below `u` are those of `g(u)`. -/
private theorem naive_rowsFrom_val {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ) (k : ℕ)
    (u : V) :
    (rowsFrom T ord δ k (T.dist u) (T.dist (T.parent u)) (T.IsAncestor u)).val =
      (fun a b => S T δ a b u, fun a b => R T δ a b u) := by
  rw [naive_rowsFrom_val_eq]
  refine Prod.ext (funext fun a => funext fun b => ?_) (funext fun a => funext fun b => ?_)
  · rw [(naive_foldl_rowStep T δ _ _ _ a b ord _).1, naive_sum_ord hord.1 hord.2.1, zero_add]
    show _ = S T δ a b u
    rw [S, RootedTree.below, RootedTree.leaves, Finset.filter_filter, Finset.sum_filter]
  · rw [(naive_foldl_rowStep T δ _ _ _ a b ord _).2, naive_sum_ord hord.1 hord.2.1, zero_add]
    show _ = R T δ a b u
    rw [R, RootedTree.below, ← Finset.filter_not, RootedTree.leaves, Finset.filter_filter,
      Finset.sum_filter]

/-- The result of `naive`: the loop of `naive_keep` over `ord`, with the optimum `naive_edge` on
each edge. -/
private theorem naive_val_eq (T : RootedTree V) (ord : List V) (δ : V → ℝ) (k : ℕ) :
    (naive T ord δ k).val =
      (ord.foldl (naive_keep T (naive_edge T ord δ k)) none).map
        fun b => (b.1, b.2.1, b.2.2.1) := by
  simp only [naive, Run.val_bind, Run.val_pure, Run.val_foldlM]
  congr 2
  funext best u
  unfold naive_keep naive_edge
  split_ifs
  · rfl
  · cases best <;> rfl

omit [Fintype V] in
/-- The loop over the edges keeps the best edge: from a state that is empty or holds an edge
`(p(v), v)` with its optimum `E v`, the loop over `l` ends with such an edge, of error at most that
of the initial state and of every edge of `l`. -/
private theorem naive_foldl_keep (T : RootedTree V) (E : V → ℝ × ℝ × ℝ) :
    ∀ (l : List V) (best : Option (V × ℝ × ℝ × ℝ)),
      (∀ b, best = some b → b.1 ≠ T.root ∧ b.2 = E b.1) →
      (∀ b, l.foldl (naive_keep T E) best = some b → b.1 ≠ T.root ∧ b.2 = E b.1) ∧
      (∀ b₀, best = some b₀ →
        ∃ b, l.foldl (naive_keep T E) best = some b ∧ b.2.2.2 ≤ b₀.2.2.2) ∧
      (∀ u ∈ l, u ≠ T.root →
        ∃ b, l.foldl (naive_keep T E) best = some b ∧ b.2.2.2 ≤ (E u).2.2)
  | [], best, hinv => ⟨hinv, fun b₀ h => ⟨b₀, h, le_rfl⟩, fun _ hu => absurd hu List.not_mem_nil⟩
  | u :: l, best, hinv => by
    -- the state after the edge above `u`
    have hinv₁ : ∀ b, naive_keep T E best u = some b → b.1 ≠ T.root ∧ b.2 = E b.1 := by
      intro b hb
      unfold naive_keep at hb
      split_ifs at hb with hu
      · exact hinv b hb
      · rcases best with _ | b₀
        · cases hb
          exact ⟨hu, rfl⟩
        · dsimp only at hb
          split_ifs at hb
          · cases hb
            exact ⟨hu, rfl⟩
          · exact hinv b hb
    have hle₁ : ∀ b₀, best = some b₀ →
        ∃ b, naive_keep T E best u = some b ∧ b.2.2.2 ≤ b₀.2.2.2 := by
      rintro b₀ rfl
      unfold naive_keep
      split_ifs with hu
      · exact ⟨b₀, rfl, le_rfl⟩
      · dsimp only
        split_ifs with h
        · exact ⟨_, rfl, h.le⟩
        · exact ⟨b₀, rfl, le_rfl⟩
    have hu₁ : u ≠ T.root → ∃ b, naive_keep T E best u = some b ∧ b.2.2.2 ≤ (E u).2.2 := by
      intro hu
      unfold naive_keep
      split_ifs with h0
      · exact absurd h0 hu
      rcases best with _ | b₀
      · exact ⟨_, rfl, le_rfl⟩
      · dsimp only
        split_ifs with h
        · exact ⟨_, rfl, le_rfl⟩
        · exact ⟨b₀, rfl, not_lt.1 h⟩
    obtain ⟨ih₁, ih₂, ih₃⟩ := naive_foldl_keep T E l (naive_keep T E best u) hinv₁
    rw [List.foldl_cons]
    refine ⟨ih₁, fun b₀ hb₀ => ?_, fun v hv hvr => ?_⟩
    · obtain ⟨b₁, hb₁, hle⟩ := hle₁ b₀ hb₀
      obtain ⟨b, hb, hle'⟩ := ih₂ b₁ hb₁
      exact ⟨b, hb, hle'.trans hle⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · obtain ⟨b₁, hb₁, hle⟩ := hu₁ hvr
        obtain ⟨b, hb, hle'⟩ := ih₂ b₁ hb₁
        exact ⟨b, hb, hle'.trans hle⟩
      · exact ih₃ v hv hvr

/-- **The naive algorithm solves LSPP.** -/
theorem naive_val (hT : T.IsRootedAtLeaf) {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (k : ℕ) (hδ : k = 0 ∨ ∀ i ∈ T.leaves, 0 < δ i) :
    ∃ u x₁ x₂, (naive T ord δ k).val = some (u, x₁, x₂) ∧ IsOptimal T δ k u x₁ x₂ := by
  -- on each edge, `naive` computes the rows of `S` and `R` and the optimum of Lemma 4
  have hE : ∀ u, naive_edge T ord δ k u =
      solveEdge k (T.len u) (fun a b => S T δ a b u) (fun a b => R T δ a b u) := by
    intro u
    simp only [naive_edge, distancesFrom_val hT.1 hord]
    rw [naive_rowsFrom_val hord]
  -- the child `1'` of the root gives an edge
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hT.2
  have hcm : c ∈ T.children T.root := by
    rw [hc]
    exact Finset.mem_singleton_self c
  have hcr : c ≠ T.root := ((T.mem_children).1 hcm).1
  obtain ⟨h₁, -, h₃⟩ :=
    naive_foldl_keep T (naive_edge T ord δ k) ord none (fun _ h => absurd h nofun)
  obtain ⟨b, hb, -⟩ := h₃ c (hord.2.1 c) hcr
  obtain ⟨hbr, hbE⟩ := h₁ b hb
  refine ⟨b.1, b.2.1, b.2.2.1, by rw [naive_val_eq, hb]; rfl, hbr, fun v hv y₁ y₂ => ?_⟩
  obtain ⟨b', hb', hle⟩ := h₃ v (hord.2.1 v) hv
  rw [hb] at hb'
  cases hb'
  obtain ⟨hQb, -⟩ := isMinOn_solveEdge hT.1 δ k hδ hbr
  obtain ⟨hQv, hminv⟩ := isMinOn_solveEdge hT.1 δ k hδ hv
  rw [hE] at hbE hle
  calc Q T δ k b.1 b.2.1 b.2.2.1 = b.2.2.2 := by rw [hbE]; exact hQb.symm
    _ ≤ _ := hle
    _ = _ := hQv
    _ ≤ Q T δ k v y₁ y₂ := hminv y₁ y₂

/-- The traversal lists each node once: its length is the number `N` of nodes. -/
private theorem naive_length_ord {ord : List V} (hord : IsPostorder T ord) :
    ord.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hord.1, ← Finset.card_univ]
  congr 1
  ext v
  simp [hord.2.1 v]

/-- `distancesFrom` takes `8N` operations: `2N` for the distance to the root, and `6` per node of
the traversal. -/
private theorem naive_distancesFrom_time {ord : List V} (hord : IsPostorder T ord) (u : V) :
    (distancesFrom T ord u).time = 8 * Fintype.card V := by
  simp only [distancesFrom, Run.time_bind, Run.time_alloc, Run.time_tick]
  rw [Run.time_foldrM_of_const _ (fun _ => 6) ?_]
  · rw [List.map_const', List.sum_replicate, naive_length_ord hord, smul_eq_mul]
    ring
  · intro w D
    simp only [Run.time_bind, Run.time_tick]
    split_ifs <;> rfl

/-- `rowsFrom` takes `N + n (P + 36)` operations, where `P` is the cost of the powers: one per
node, and the powers and the terms at each leaf. -/
private theorem naive_rowsFrom_time {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ)
    (k : ℕ) (Du Dp : V → ℝ) (Bu : V → Prop) :
    (rowsFrom T ord δ k Du Dp Bu).time =
      Fintype.card V + T.leaves.card * (powCost [-(k : ℤ), 1 - k, 2 - k] + 36) := by
  simp only [rowsFrom, Run.time_bind, Run.time_alloc, zero_add]
  rw [Run.time_foldlM_of_const _
    (fun i => 1 + if T.IsLeaf i then powCost [-(k : ℤ), 1 - k, 2 - k] + 9 * 4 else 0) ?_]
  · rw [naive_sum_ord hord.1 hord.2.1, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, RootedTree.leaves, smul_eq_mul,
      smul_eq_mul]
    ring
  · intro r i
    simp only [Run.time_bind, Run.time_tick]
    split_ifs <;> rfl

/-- The time of `naive`: one operation per node of the loop, and for each of the `N - 1` edges two
traversals of `distancesFrom`, one of `rowsFrom` and the optimum on the edge. -/
private theorem naive_time_eq {ord : List V} (hord : IsPostorder T ord) (δ : V → ℝ) (k : ℕ) :
    (naive T ord δ k).time = Fintype.card V + (univ.erase T.root).card *
      (17 * Fintype.card V + T.leaves.card * (powCost [-(k : ℤ), 1 - k, 2 - k] + 36) +
        (solveCost + 2)) := by
  simp only [naive, Run.time_bind, Run.time_alloc, Run.time_pure, zero_add, add_zero]
  rw [Run.time_foldlM_of_const _ (fun u => 1 + if u = T.root then 0 else
    (17 * Fintype.card V + T.leaves.card * (powCost [-(k : ℤ), 1 - k, 2 - k] + 36) +
      (solveCost + 2))) ?_]
  · rw [naive_sum_ord hord.1 hord.2.1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, Finset.sum_const, Finset.filter_ne', Finset.card_univ, smul_eq_mul,
      smul_eq_mul]
    ring
  · intro best u
    simp only [Run.time_bind, Run.time_tick]
    split_ifs
    · rfl
    · simp only [Run.time_bind, Run.time_tick, Run.time_pure, naive_distancesFrom_time hord,
        naive_rowsFrom_time hord]
      ring

/-- **The naive algorithm takes `Θ(n²)` time** (`txt:naive`): between `n (n - 1)` and
`(2000 + 24k) n²` operations on a phylogenetic tree with `n` leaves. -/
theorem naive_time (hT : T.IsPhylogenetic) {ord : List V} (hord : IsPostorder T ord)
    (δ : V → ℝ) (k : ℕ) :
    T.leaves.card * (T.leaves.card - 1) ≤ (naive T ord δ k).time ∧
      (naive T ord δ k).time ≤ (2000 + 24 * k) * T.leaves.card ^ 2 := by
  rw [naive_time_eq hord]
  have hN := RootedTree.card_add_two_le hT
  have hE := T.card_edges
  have hP := powCost_le k
  have hn := RootedTree.two_le_card_leaves hT.1
  have hnN : T.leaves.card ≤ Fintype.card V := Finset.card_le_univ _
  set N := Fintype.card V
  set n := T.leaves.card
  set E := (univ.erase T.root).card
  set P := powCost [-(k : ℤ), 1 - k, 2 - k]
  simp only [solveCost]
  constructor
  · -- each of the `N - 1 ≥ n - 1` edges costs at least `N ≥ n`
    calc n * (n - 1) = (n - 1) * n := mul_comm _ _
      _ ≤ E * (17 * N + n * (P + 36) + (80 + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  · -- `N ≤ 2n` and `P ≤ 3k + 6`: each edge costs at most `(117 + 3k) n`
    have h₁ : n * (P + 36) ≤ n * (3 * k + 42) := Nat.mul_le_mul_left _ (by omega)
    have hX : 17 * N + n * (P + 36) + (80 + 2) ≤ (117 + 3 * k) * n := by nlinarith
    have h₂ : E * (17 * N + n * (P + 36) + (80 + 2)) ≤ (2 * n) * ((117 + 3 * k) * n) :=
      Nat.mul_le_mul (by omega) hX
    nlinarith

end Apples
