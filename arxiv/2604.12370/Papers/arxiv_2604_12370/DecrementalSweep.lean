module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.DecrementalPreScan
public import Papers.arxiv_2604_12370.IncrementalEmit

/-!
# Decremental BFS Stage 2 (Layered Sweep) Invariants and Parent-Sweep Preservation

This file defines the Stage 2 layered-sweep invariant `DecSweepInv` for Algorithm 2
(`alg:dec-bfs-remove-edge`, `main.tex` lines 584–630) and proves that `decProcessParent` and
`decSweepParents` preserve it.

A central structural insight is the **order-preservation invariant** (`DecSweepInv.order_pres`):
because edge deletion never decreases distances, no vertex outside the detached subtree `S_y` can
be overtaken at its BFS level by any vertex with a strictly larger original `S₀.bfsInt`. This
guarantees that every vertex outside `S_y` retains its exact original parent as its unique
minimum-`bfsInt` predecessor in `delEdge G x y` without ever needing to scan its adjacency list.

## Main definitions

* `Papers.arxiv_2604_12370.DecSweepInv`: full Stage 2 invariant at level `lvl`, parent cursor
  `curIdx`, and active parent bound `maxP ∈ {curIdx, curIdx + 1}`.

## Main results

* `Papers.arxiv_2604_12370.decProcessParent_fold1`: Fold 1 (`decEmitSucc`) preservation for
  surviving tree children of the current parent.
-/

namespace Papers.arxiv_2604_12370

public section

section DecSweep

universe u
variable {V : Type u}

/-- Stage 2 layered-sweep invariant at level `lvl` (`lx + 1 ≤ lvl`), parent window
`[start₀ .. end₀]`, completed parent cursor `curIdx`, and active parent bound `maxP`
(`maxP = curIdx` between parents and `maxP = curIdx + 1` while processing `curIdx`). -/
structure DecSweepInv (G : Digraph V) (r x y : V) (S₀ : BFSState V) (pre : DecPreScanState V)
    (lx lvl start₀ end₀ curIdx maxP : ℕ) (st : DecLoopState V) : Prop where
  /-- Current level is at least `lx + 1`. -/
  lvl_ge : lx + 1 ≤ lvl
  /-- Window lower bound. -/
  start_le_cur : start₀ ≤ curIdx
  /-- `curIdx ≤ maxP`. -/
  cur_le_maxP : curIdx ≤ maxP
  /-- `maxP ≤ end₀ + 1`. -/
  maxP_le_end : maxP ≤ end₀ + 1
  /-- Write pointer is at least `end₀ + 1`. -/
  p_ge : end₀ + 1 ≤ st.p
  /-- Write pointer never exceeds `bfsRevInt.length`. -/
  p_le_revLen : st.p ≤ st.bfs.bfsRevInt.length
  /-- `bfsRevInt` length stays equal to `S₀.bfsRevInt.length` throughout Stage 2. -/
  revLen_eq : st.bfs.bfsRevInt.length = S₀.bfsRevInt.length
  /-- `addLevel` equals Stage 1's `pre.addLevel`. -/
  addLevel_eq : st.addLevel = pre.addLevel
  /-- `monitor` equals Stage 1's `pre.monitor`. -/
  monitor_eq : st.monitor = pre.monitor
  /-- Prefix `[0 .. st.p - 1]` has no duplicate vertices. -/
  prefix_nodup : ∀ i j, i < st.p → j < st.p →
    st.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[j]? → i = j
  /-- Every vertex in `[0 .. st.p - 1]` was reachable in `S₀`. -/
  prefix_sub_S0 : ∀ i v, i < st.p → st.bfs.bfsRevInt[i]? = some v → (S₀.level v).isSome
  /-- Slot 0 always holds the root `r`. -/
  revInt_zero : st.bfs.bfsRevInt[0]? = some r
  /-- `bfsInt` agrees with `bfsRevInt` on the finalized prefix `[0 .. st.p - 1]`. -/
  bfsInt_prefix : ∀ i v, i < st.p → st.bfs.bfsRevInt[i]? = some v → st.bfs.bfsInt v = some i
  /-- `[0 .. end₀]` contains precisely all vertices at `delEdge G x y`-distance `< lvl`. -/
  prefix_dist_lt : ∀ v, InPrefix st.bfs (end₀ + 1) v ↔
    ∃ d < lvl, dist (delEdge G x y) r v = d
  /-- Every vertex in `[end₀ + 1 .. st.p - 1]` has distance `lvl`, `level = some lvl`, and its
  parent lies in `[start₀ .. maxP - 1]`. -/
  prefix_cur_lvl : ∀ i v, end₀ + 1 ≤ i → i < st.p → st.bfs.bfsRevInt[i]? = some v →
    dist (delEdge G x y) r v = lvl ∧ st.bfs.level v = some lvl ∧
    ∃ u iu, start₀ ≤ iu ∧ iu < maxP ∧ st.bfs.bfsRevInt[iu]? = some u ∧ st.bfs.pred v = some u
  /-- On the finalized prefix, `st.bfs.level` matches exact `delEdge G x y` distance. -/
  level_prefix : ∀ v d, InPrefix st.bfs st.p v →
    (st.bfs.level v = some d ↔ dist (delEdge G x y) r v = d)
  /-- Root level is `0`. -/
  level_root : st.bfs.level r = some 0
  /-- Root has no parent. -/
  pred_root : st.bfs.pred r = none
  /-- Every non-root vertex in the prefix has a parent. -/
  pred_prefix_isSome : ∀ v, InPrefix st.bfs st.p v → v ≠ r → (st.bfs.pred v).isSome
  /-- Every parent edge on the prefix is a valid `delEdge G x y` edge from `[0 .. end₀]` increasing
  level by 1. -/
  pred_prefix_spec : ∀ v p, InPrefix st.bfs st.p v → st.bfs.pred v = some p →
    (delEdge G x y).Adj p v ∧ InPrefix st.bfs (end₀ + 1) p ∧
    ∃ d, st.bfs.level p = some d ∧ st.bfs.level v = some (d + 1)
  /-- Key order-preservation invariant: no vertex outside `S_y` is ever overtaken at its BFS level
  by any vertex that had a strictly larger original `S₀.bfsInt`. -/
  order_pres : ∀ i j u v iu0 iv0, i < st.p → j < st.p →
    st.bfs.bfsRevInt[i]? = some u → st.bfs.bfsRevInt[j]? = some v →
    ¬ InSubtree S₀ y u →
    S₀.level u = S₀.level v →
    st.bfs.level u = st.bfs.level v →
    S₀.bfsInt u = some iu0 → S₀.bfsInt v = some iv0 →
    iu0 < iv0 → i < j
  /-- Every finalized vertex has a minimum-`bfsInt` parent in `[0 .. end₀]`. -/
  opt_parent_prefix : ∀ v p, InPrefix st.bfs st.p v → st.bfs.pred v = some p →
    IsOptParent (delEdge G x y) st.bfs (end₀ + 1) p v
  /-- Parent indices are monotonically non-decreasing across the finalized prefix. -/
  parent_mono_prefix : ∀ i j u v pu pv iu iv, i < j → j < st.p →
    st.bfs.bfsRevInt[i]? = some u → st.bfs.bfsRevInt[j]? = some v →
    st.bfs.pred u = some pu → st.bfs.pred v = some pv →
    st.bfs.bfsInt pu = some iu → st.bfs.bfsInt pv = some iv → iu ≤ iv
  /-- Completeness for already-processed parents `< curIdx`: any vertex at distance `lvl` whose
  optimal parent is at `< curIdx` has already been placed in `[0 .. st.p - 1]`. -/
  done_parents_complete : ∀ u iu v, iu < curIdx → st.bfs.bfsRevInt[iu]? = some u →
    dist (delEdge G x y) r v = lvl →
    IsOptParent (delEdge G x y) st.bfs (end₀ + 1) u v → InPrefix st.bfs st.p v
  /-- `bfsLevel` covers at least `0 .. lvl - 2`. -/
  bfsLevel_len_ge : lvl - 1 ≤ st.bfs.bfsLevel.length
  /-- `bfsLevel` is nonempty. -/
  bfsLevel_nonempty : 0 < st.bfs.bfsLevel.length
  /-- Level 0 ends at index 0. -/
  bfsLevel_zero : st.bfs.bfsLevel[0]? = some 0
  /-- `bfsLevel` is strictly increasing on `0 .. lvl - 2`. -/
  bfsLevel_strictMono : ∀ l₁ l₂ (h₁ : l₁ < st.bfs.bfsLevel.length)
    (h₂ : l₂ < st.bfs.bfsLevel.length), l₁ < l₂ → l₂ < lvl - 1 →
    st.bfs.bfsLevel[l₁] < st.bfs.bfsLevel[l₂]
  /-- `start₀` equals `levelStart (lvl - 1)`. -/
  start_eq_levelStart : start₀ = st.bfs.levelStart (lvl - 1)
  /-- Level blocks for `l < lvl - 1` match `bfsLevel[l]`. -/
  level_block_prev : ∀ l (hl : l < st.bfs.bfsLevel.length), l < lvl - 1 →
    ∀ i (hi : i < st.bfs.bfsRevInt.length), i < end₀ + 1 →
    (st.bfs.level st.bfs.bfsRevInt[i] = some l ↔
      st.bfs.levelStart l ≤ i ∧ i ≤ st.bfs.bfsLevel[l])
  /-- Level `lvl - 1` occupies `[start₀ .. end₀]`. -/
  level_block_cur_parent : ∀ i v, i < end₀ + 1 → st.bfs.bfsRevInt[i]? = some v →
    (st.bfs.level v = some (lvl - 1) ↔ start₀ ≤ i ∧ i ≤ end₀)
  /-- `exclude` marks exactly the detached-subtree vertices already placed in `[0 .. st.p - 1]`. -/
  exclude_iff : ∀ v, st.exclude v = true ↔ InSubtree S₀ y v ∧ InPrefix st.bfs st.p v
  /-- `unreachable` marks exactly `pre.unreachable` vertices not yet recovered into the prefix. -/
  unreachable_iff : ∀ v, st.unreachable v = true ↔
    pre.unreachable v = true ∧ ¬ InPrefix st.bfs st.p v
  /-- Unfinalized vertices retain `S_cut.pred`. -/
  unfin_pred : ∀ v, ¬ InPrefix st.bfs st.p v →
    (v = y → st.bfs.pred v = none) ∧ (v ≠ y → st.bfs.pred v = S₀.pred v)
  /-- Unfinalized vertices retain `S₀.level`. -/
  unfin_level : ∀ v, ¬ InPrefix st.bfs st.p v → st.bfs.level v = S₀.level v
  /-- Unfinalized vertices retain `S₀.bfsInt`. -/
  unfin_bfsInt : ∀ v, ¬ InPrefix st.bfs st.p v → st.bfs.bfsInt v = S₀.bfsInt v
  /-- Already-processed parents (`< curIdx`) have exact, duplicate-free, `bfsInt`-sorted `succ`. -/
  succ_done : ∀ u iu, iu < curIdx → st.bfs.bfsRevInt[iu]? = some u →
    (st.bfs.succ u).Nodup ∧
    (∀ w, w ∈ st.bfs.succ u ↔ InPrefix st.bfs st.p w ∧ st.bfs.pred w = some u) ∧
    (st.bfs.succ u).IsChain (fun a b ↦ ∃ ia ib,
      st.bfs.bfsInt a = some ia ∧ st.bfs.bfsInt b = some ib ∧ ia < ib)
  /-- Unprocessed parents (`¬ ∃ iu < maxP`) have duplicate-free `succ` containing exactly their
  unfinalized children, sorted in original `S₀.bfsInt` order. -/
  succ_untouched : ∀ u, (¬ ∃ iu < maxP, st.bfs.bfsRevInt[iu]? = some u) →
    (st.bfs.succ u).Nodup ∧
    (∀ w, w ∈ st.bfs.succ u ↔ ¬ InPrefix st.bfs st.p w ∧ st.bfs.pred w = some u) ∧
    (st.bfs.succ u).IsChain (fun a b ↦ ∃ ia ib,
      S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib)
  /-- Stage 1 counters are preserved verbatim. -/
  work_pre_eq :
    st.work.preScanVisited = pre.work.preScanVisited ∧
    st.work.preScanEdges = pre.work.preScanEdges ∧
    st.work.preScanVertices = pre.work.preScanVertices ∧
    st.work.cleanupRemoved = 0
  /-- Total emitted vertices never exceed `st.p`. -/
  emitted_le : st.work.sweepEmitted ≤ st.p

/-- Erasing an element preserves `IsChain` for any transitive relation. -/
theorem isChain_erase {α : Type*} [BEq α] [LawfulBEq α] {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {l : List α} (a : α) (hc : l.IsChain R) :
    (l.erase a).IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp only [List.erase_cons_head]; exact List.IsChain.tail hc
    · simp only [List.erase_cons, beq_iff_eq, hxa, ↓reduceIte]
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.isChain_cons_cons] at hc
        by_cases hya : y = a
        · subst hya; simp only [List.erase_cons_head]
          cases ys with
          | nil => simp
          | cons w ws =>
            simp only [List.isChain_cons_cons] at hc ⊢
            exact ⟨htrans x y w hc.1 hc.2.1, hc.2.2⟩
        · simp only [List.erase_cons, beq_iff_eq, hya, ↓reduceIte, List.isChain_cons_cons]
          exact ⟨hc.1, by
            have := ih hc.2
            simpa only [List.erase_cons, beq_iff_eq, hya, ↓reduceIte] using this⟩

/-- Strengthening a chain predicate using membership hypotheses. -/
theorem isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (hc : l.IsChain R) (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .singleton x
    | cons y ys =>
      simp only [List.isChain_cons_cons] at hc ⊢
      exact ⟨h x List.mem_cons_self y (List.mem_cons_of_mem x List.mem_cons_self) hc.1,
        ih hc.2 (fun a ha b hb ↦
          h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩

/-- In a transitive chain `l₁ ++ a :: l₂`, every element of `l₁` relates to `a`. -/
private theorem rel_of_isChain_append_cons {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ : List α} {a b : α}, (l₁ ++ a :: l₂).IsChain R → b ∈ l₁ → R b a := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _ _ hb; cases hb
  | cons x xs ih =>
    intro l₂ a b hc hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hc
        exact hc.1
      | cons y ys =>
        simp only [List.cons_append, List.isChain_cons_cons] at hc
        exact htrans b y a hc.1 (ih hc.2 List.mem_cons_self)
    · simp only [List.cons_append] at hc
      exact ih (List.IsChain.tail hc) hb'

/-- Appending an element strictly greater than all existing elements preserves `IsChain`. -/
theorem isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {z : α}
    (hc : l.IsChain R) (hrel : ∀ a ∈ l, R a z) : (l ++ [z]).IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact hrel x List.mem_cons_self
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons] at hc ⊢
      exact ⟨hc.1, ih hc.2 (fun a ha ↦ hrel a (List.mem_cons_of_mem x ha))⟩

/-- If `S₀.level z` is defined and `z ∉ InPrefix st.bfs st.p`, then
`st.p < st.bfs.bfsRevInt.length`. -/
theorem DecSweepInv.p_lt_revLen_of_unfin {G : Digraph V} {r x y : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx maxP : ℕ}
    {st : DecLoopState V} (hS₀ : ValidBFSState G r S₀)
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx maxP st)
    {z : V} (hz_S0 : (S₀.level z).isSome) (hz_not : ¬ InPrefix st.bfs st.p z) :
    st.p < st.bfs.bfsRevInt.length := by
  classical
  let f : Fin st.p → V := fun j ↦ st.bfs.bfsRevInt[j.1]'(by have := hI.p_le_revLen; omega)
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
    hI.prefix_nodup a.1 b.1 a.2 b.2 (by
      rw [List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega),
        List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)]
      exact congrArg some hab)
  let A : Finset V := Finset.univ.image f
  let B : Finset V := S₀.bfsRevInt.toFinset
  have hA_card : A.card = st.p := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = S₀.bfsRevInt.length := List.toFinset_card_of_nodup hS₀.bfsRevInt_nodup
  have hA_sub_B : A ⊆ B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, hi⟩, _, rfl⟩
    simp only [B, List.mem_toFinset]
    have hlv := hI.prefix_sub_S0 i _ hi
      (List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega))
    exact (hS₀.mem_bfsRevInt_iff _).mpr ((hS₀.reach_iff _).mp hlv)
  have hz_in_B : z ∈ B := by
    simp only [B, List.mem_toFinset]
    exact (hS₀.mem_bfsRevInt_iff z).mpr ((hS₀.reach_iff z).mp hz_S0)
  have hz_not_A : z ∉ A := by
    intro hzA
    rcases Finset.mem_image.mp hzA with ⟨⟨i, hi⟩, _, rfl⟩
    exact hz_not ⟨i, hi, List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)⟩
  have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_B, fun h ↦ hz_not_A (h ▸ hz_in_B)⟩
  have hlt := Finset.card_lt_card hss
  rw [hA_card, hB_card, ← hI.revLen_eq] at hlt
  exact hlt

/-- Any vertex `v` in `InPrefix st.bfs st.p` with `dist (delEdge G x y) r v = lvl` has index
`≥ end₀ + 1`. -/
theorem DecSweepInv.idx_ge_of_dist_lvl {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx maxP : ℕ} {st : DecLoopState V}
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx maxP st)
    {i : ℕ} {v : V} (hget : st.bfs.bfsRevInt[i]? = some v)
    (hd : dist (delEdge G x y) r v = lvl) : end₀ + 1 ≤ i := by
  by_contra hlt
  rcases (hI.prefix_dist_lt v).mp ⟨i, by omega, hget⟩ with ⟨d, hdlt, hdd⟩
  rw [hd] at hdd
  have : lvl = d := Nat.cast_injective hdd
  omega

/-- For any vertex `u` at index `i < end₀ + 1` with `u ≠ r`, its parent index in `st.bfs` is
strictly `< start₀`. -/
theorem parent_idx_lt_start_of_lt_end {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx maxP : ℕ} {st : DecLoopState V}
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx maxP st)
    {i iu : ℕ} {u pu : V} (hi : i < end₀ + 1) (hu : st.bfs.bfsRevInt[i]? = some u)
    (hpu : st.bfs.pred u = some pu) (hiu : st.bfs.bfsInt pu = some iu) : iu < start₀ := by
  have hu_pre : InPrefix st.bfs st.p u := ⟨i, by have := hI.p_ge; omega, hu⟩
  rcases hI.pred_prefix_spec u pu hu_pre hpu with ⟨_, ⟨j, hj, hj_get⟩, d, hdp, hdu⟩
  have hbi := hI.bfsInt_prefix j pu (by have := hI.p_ge; omega) hj_get
  rw [hbi] at hiu
  have hje : j = iu := Option.some.inj hiu
  subst hje
  rcases (hI.prefix_dist_lt u).mp ⟨i, hi, hu⟩ with ⟨du, hdu_lt, hdu_dist⟩
  have hdu_eq : d + 1 = du :=
    Nat.cast_injective (((hI.level_prefix u (d + 1) hu_pre).mp hdu).symm.trans hdu_dist)
  have hd_lt : d < lvl - 1 := by omega
  by_contra hge
  have hge' : start₀ ≤ j := by omega
  have hpu_lvl := (hI.level_block_cur_parent j pu hj hj_get).mpr ⟨hge', by omega⟩
  rw [hdp] at hpu_lvl
  have := Option.some.inj hpu_lvl
  omega

/-- A vertex `z` outside `InPrefix st.bfs st.p` with `(delEdge G x y).Adj node z` where `node` is
at `curIdx` (`start₀ ≤ curIdx ≤ end₀`) has exact distance `lvl` in `delEdge G x y`. -/
theorem dist_eq_lvl_of_curParent {G : Digraph V} {r x y node z : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx maxP : ℕ} {st : DecLoopState V}
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx maxP st)
    (hcur_lt : curIdx < end₀ + 1) (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hadj : (delEdge G x y).Adj node z) (hz_not : ¬ InPrefix st.bfs st.p z) :
    dist (delEdge G x y) r z = lvl := by
  have hnode_pre : InPrefix st.bfs st.p node := ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
  have hnode_lvl : st.bfs.level node = some (lvl - 1) :=
    (hI.level_block_cur_parent curIdx node hcur_lt hnode).mpr ⟨hI.start_le_cur, by omega⟩
  have hnode_dist : dist (delEdge G x y) r node = ((lvl - 1 : ℕ) : ℕ∞) :=
    (hI.level_prefix node (lvl - 1) hnode_pre).mp hnode_lvl
  have hle : dist (delEdge G x y) r z ≤ lvl := by
    have h1 := dist_le_dist_add_one hadj (r := r)
    rw [hnode_dist, ← Nat.cast_add_one] at h1
    have := hI.lvl_ge
    simpa [show lvl - 1 + 1 = lvl by omega] using h1
  have hne_top : dist (delEdge G x y) r z ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle; exact ENat.natCast_ne_top lvl (top_le_iff.mp hle)
  cases hd : dist (delEdge G x y) r z with
  | top => exact (hne_top hd).elim
  | coe d =>
    rw [hd] at hle
    have hd_le : d ≤ lvl := Nat.cast_le.mp hle
    have hd_ge : lvl ≤ d := by
      by_contra hlt
      exact hz_not (((hI.prefix_dist_lt z).mpr ⟨d, by omega, hd⟩).mono hI.p_ge)
    have : d = lvl := by omega
    subst this; rfl

/-- If `z` is outside `InPrefix st.bfs st.p` and `(delEdge G x y).Adj node z` where `node` is at
`curIdx`, then `node` is an optimal parent of `z` in `[0 .. end₀]`. -/
theorem isOptParent_of_curParent {G : Digraph V} {r x y node z : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx maxP : ℕ} {st : DecLoopState V}
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx maxP st)
    (hcur_lt : curIdx < end₀ + 1) (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hadj : (delEdge G x y).Adj node z) (hz_not : ¬ InPrefix st.bfs st.p z) :
    IsOptParent (delEdge G x y) st.bfs (end₀ + 1) node z := by
  have hdz := dist_eq_lvl_of_curParent hI hcur_lt hnode hadj hz_not
  refine ⟨hadj, ⟨curIdx, hcur_lt, hnode⟩, fun a ⟨ia, hia, ha_get⟩ ha_adj ↦ ?_⟩
  refine ⟨curIdx, ia, hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode,
    hI.bfsInt_prefix ia a (by have := hI.p_ge; omega) ha_get, ?_⟩
  by_contra hlt_ia
  have hia_lt : ia < curIdx := by omega
  have hex : ∃ j < curIdx, ∃ u, st.bfs.bfsRevInt[j]? = some u ∧ (delEdge G x y).Adj u z :=
    ⟨ia, hia_lt, a, ha_get, ha_adj⟩
  classical
  let jmin := Nat.find hex
  rcases Nat.find_spec hex with ⟨hj_lt, u, hu_get, hu_adj⟩
  have hu_opt : IsOptParent (delEdge G x y) st.bfs (end₀ + 1) u z := by
    refine ⟨hu_adj, ⟨jmin, by omega, hu_get⟩, fun b ⟨jb, hjb, hb_get⟩ hb_adj ↦ ?_⟩
    refine ⟨jmin, jb, hI.bfsInt_prefix jmin u (by have := hI.p_ge; omega) hu_get,
      hI.bfsInt_prefix jb b (by have := hI.p_ge; omega) hb_get, ?_⟩
    by_cases hjb_lt : jb < curIdx
    · exact Nat.find_min' hex ⟨hjb_lt, b, hb_get, hb_adj⟩
    · omega
  exact hz_not (hI.done_parents_complete u jmin z hj_lt hu_get hdz hu_opt)

/-- Helper: upgrading `DecSweepInv` from `maxP = curIdx` to `maxP = curIdx + 1` (and incrementing
`sweepParentsVisited` by 1) before running `decProcessParent`'s two folds. -/
theorem decSweepInv_enter_parent {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : DecLoopState V}
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx curIdx st)
    (hcur_lt : curIdx < end₀ + 1) :
    DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1)
      { st with work := { st.work with sweepParentsVisited := st.work.sweepParentsVisited + 1 } } :=
  { lvl_ge := hI.lvl_ge
    start_le_cur := hI.start_le_cur
    cur_le_maxP := by omega
    maxP_le_end := by omega
    p_ge := hI.p_ge
    p_le_revLen := hI.p_le_revLen
    revLen_eq := hI.revLen_eq
    addLevel_eq := hI.addLevel_eq
    monitor_eq := hI.monitor_eq
    prefix_nodup := hI.prefix_nodup
    prefix_sub_S0 := hI.prefix_sub_S0
    revInt_zero := hI.revInt_zero
    bfsInt_prefix := hI.bfsInt_prefix
    prefix_dist_lt := hI.prefix_dist_lt
    prefix_cur_lvl := fun i v hlo hi hget ↦ by
      rcases hI.prefix_cur_lvl i v hlo hi hget with ⟨h1, h2, u, iu, h3, h4, h5, h6⟩
      exact ⟨h1, h2, u, iu, h3, by omega, h5, h6⟩
    level_prefix := hI.level_prefix
    level_root := hI.level_root
    pred_root := hI.pred_root
    pred_prefix_isSome := hI.pred_prefix_isSome
    pred_prefix_spec := hI.pred_prefix_spec
    order_pres := hI.order_pres
    opt_parent_prefix := hI.opt_parent_prefix
    parent_mono_prefix := hI.parent_mono_prefix
    done_parents_complete := hI.done_parents_complete
    bfsLevel_len_ge := hI.bfsLevel_len_ge
    bfsLevel_nonempty := hI.bfsLevel_nonempty
    bfsLevel_zero := hI.bfsLevel_zero
    bfsLevel_strictMono := hI.bfsLevel_strictMono
    start_eq_levelStart := hI.start_eq_levelStart
    level_block_prev := hI.level_block_prev
    level_block_cur_parent := hI.level_block_cur_parent
    exclude_iff := hI.exclude_iff
    unreachable_iff := hI.unreachable_iff
    unfin_pred := hI.unfin_pred
    unfin_level := hI.unfin_level
    unfin_bfsInt := hI.unfin_bfsInt
    succ_done := hI.succ_done
    succ_untouched := fun u hnot ↦
      hI.succ_untouched u (fun ⟨iu, hlt, hget⟩ ↦ hnot ⟨iu, by omega, hget⟩)
    work_pre_eq := hI.work_pre_eq
    emitted_le := hI.emitted_le }

/-- Fold 1 (`E.foldl (decEmitSucc lvl node) st0`) inside `decProcessParent`: emits every surviving
tree child `z ∈ E` in order while maintaining `DecSweepInv ... curIdx (curIdx + 1)`. -/
theorem decProcessParent_fold1 [DecidableEq V] {G : Digraph V} {r x y node : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)}
    {lx lvl start₀ end₀ curIdx : ℕ} (hS₀ : ValidBFSState G r S₀)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q)
    (hcur_lt : curIdx < end₀ + 1) :
    ∀ (rem done : List V) (st : DecLoopState V),
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st →
      st.bfs.bfsRevInt[curIdx]? = some node →
      st.bfs.succ node = done ++ rem →
      (done ++ rem).Nodup →
      (done ++ rem).IsChain (fun a b ↦ ∃ ia ib,
        S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib) →
      (∀ w, InPrefix st.bfs st.p w → st.bfs.pred w = some node → w ∈ done) →
      (∀ w ∈ done, InPrefix st.bfs st.p w ∧ st.bfs.pred w = some node) →
      done.IsChain (fun a b ↦ ∃ ia ib,
        st.bfs.bfsInt a = some ia ∧ st.bfs.bfsInt b = some ib ∧ ia < ib) →
      (∀ w ∈ rem, ¬ InPrefix st.bfs st.p w ∧ st.bfs.pred w = some node) →
      let st1 := rem.foldl (fun acc z ↦ decEmitSucc lvl node z acc) st
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st1 ∧
      st1.bfs.bfsRevInt[curIdx]? = some node ∧
      st1.bfs.bfsLevel = st.bfs.bfsLevel ∧
      st1.bfs.pred = st.bfs.pred ∧
      st1.bfs.succ = st.bfs.succ ∧
      st1.work.sweepParentsVisited = st.work.sweepParentsVisited ∧
      st.p ≤ st1.p ∧
      (∀ w, w ∈ st1.bfs.succ node ↔ InPrefix st1.bfs st1.p w ∧ st1.bfs.pred w = some node) ∧
      (st1.bfs.succ node).IsChain (fun a b ↦ ∃ ia ib,
        st1.bfs.bfsInt a = some ia ∧ st1.bfs.bfsInt b = some ib ∧ ia < ib) ∧
      (∀ i < st.p, st1.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) := by
  intro rem
  induction rem with
  | nil =>
    intro done st hI hnode hsucc _ _ hpre_to_done hdone_pre hdone_ch _
    rw [List.append_nil] at hsucc
    dsimp only [List.foldl]
    refine ⟨hI, hnode, rfl, rfl, rfl, rfl, le_rfl, fun w ↦ ?_, hsucc ▸ hdone_ch, fun _ _ ↦ rfl⟩
    rw [hsucc]
    exact ⟨hdone_pre w, fun ⟨h1, h2⟩ ↦ hpre_to_done w h1 h2⟩
  | cons z rem ih =>
    intro done st hI hnode hsucc hnd hch_S0 hpre_to_done hdone_pre hdone_ch hrem_unfin
    rcases hrem_unfin z List.mem_cons_self with ⟨hz_not, hz_pred⟩
    have hz_ne_y : z ≠ y := fun h ↦ by
      have := (hI.unfin_pred z hz_not).1 h; rw [hz_pred] at this; cases this
    have hz_S0_pred : S₀.pred z = some node :=
      ((hI.unfin_pred z hz_not).2 hz_ne_y).symm.trans hz_pred
    have hz_G_adj : G.Adj node z := (hS₀.invI1.pred_spec hz_S0_pred).1
    have hz_G'_adj : (delEdge G x y).Adj node z :=
      delEdge_adj.mpr ⟨hz_G_adj, fun ⟨_, h⟩ ↦ hz_ne_y h⟩
    have hz_S0_lvl : (S₀.level z).isSome = true := by
      rcases (hS₀.invI1.pred_spec hz_S0_pred).2 with ⟨d, _, hlz⟩; rw [hlz]; rfl
    have hz_ne_r : z ≠ r := fun h ↦ hz_not ⟨0, by have := hI.p_ge; omega, h ▸ hI.revInt_zero⟩
    have hp_lt : st.p < st.bfs.bfsRevInt.length := hI.p_lt_revLen_of_unfin hS₀ hz_S0_lvl hz_not
    have hdz : dist (delEdge G x y) r z = lvl :=
      dist_eq_lvl_of_curParent hI hcur_lt hnode hz_G'_adj hz_not
    have hopt_z : IsOptParent (delEdge G x y) st.bfs (end₀ + 1) node z :=
      isOptParent_of_curParent hI hcur_lt hnode hz_G'_adj hz_not
    have hnode_lvl : st.bfs.level node = some (lvl - 1) :=
      (hI.level_block_cur_parent curIdx node hcur_lt hnode).mpr ⟨hI.start_le_cur, by omega⟩
    have hz_not_sub_lvl : ¬ InSubtree S₀ y z → S₀.level z = some lvl := by
      intro hnot
      rcases Option.isSome_iff_exists.mp hz_S0_lvl with ⟨dz, hdz0⟩
      have h1 := dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ dz z hnot hdz0
      rw [hdz] at h1
      exact (Nat.cast_injective h1).symm ▸ hdz0
    have hsub_iff_flag : (st.unreachable z || st.monitor z) = true ↔ InSubtree S₀ y z := by
      rw [Bool.or_eq_true, hI.unreachable_iff, hI.monitor_eq]
      constructor
      · rintro (⟨hu, _⟩ | hm)
        · exact (hPre_all z).mp ((hPre.mon_or_unreach_iff z).mp (Or.inr hu))
        · exact (hPre_all z).mp ((hPre.mon_or_unreach_iff z).mp (Or.inl hm))
      · intro hsub
        rcases (hPre.mon_or_unreach_iff z).mpr ((hPre_all z).mpr hsub) with hm | hu
        · exact Or.inr hm
        · exact Or.inl ⟨hu, hz_not⟩
    set st' := decEmitSucc lvl node z st
    have hst'_eq :
        st'.p = st.p + 1 ∧
        st'.bfs.pred = st.bfs.pred ∧
        st'.bfs.succ = st.bfs.succ ∧
        st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
        st'.bfs.bfsRevInt = writeAt st.bfs.bfsRevInt st.p z ∧
        st'.bfs.bfsInt = (fun v ↦ if v == z then some st.p else st.bfs.bfsInt v) ∧
        (∀ v, v ≠ z → st'.bfs.level v = st.bfs.level v) ∧
        st'.bfs.level z = some lvl ∧
        st'.addLevel = st.addLevel ∧
        st'.monitor = st.monitor ∧
        (∀ v, st'.exclude v = true ↔ (v = z ∧ InSubtree S₀ y z) ∨ st.exclude v = true) ∧
        (∀ v, st'.unreachable v = true ↔ st.unreachable v = true ∧ v ≠ z) ∧
        st'.work = { st.work with sweepEmitted := st.work.sweepEmitted + 1 } := by
      by_cases hfl : (st.unreachable z || st.monitor z) = true
      · have hsub_z : InSubtree S₀ y z := hsub_iff_flag.mp hfl
        rw [show st' = _ from decEmitSucc_of_flagged lvl node z st hfl hz_pred]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun v hv ↦ by simp [hv], by simp, rfl, rfl,
          fun v ↦ by by_cases hvz : v = z <;> simp [hvz, hsub_z],
          fun v ↦ by by_cases hvz : v = z <;> simp [hvz], rfl⟩
      · have hfl_f : (st.unreachable z || st.monitor z) = false := Bool.eq_false_iff.mpr hfl
        have hnot_sub : ¬ InSubtree S₀ y z := fun h ↦ hfl (hsub_iff_flag.mpr h)
        have hlz_old : st.bfs.level z = some lvl :=
          (hI.unfin_level z hz_not).trans (hz_not_sub_lvl hnot_sub)
        have hunr_z : st.unreachable z = false := by cases h : st.unreachable z <;> simp_all
        rw [show st' = _ from decEmitSucc_of_unflagged lvl node z st hfl_f]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, hlz_old, rfl, rfl,
          fun v ↦ ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, hs⟩ ↦ (hnot_sub hs).elim) id⟩,
          fun v ↦ ⟨fun hu ↦ ⟨hu, fun h ↦ by subst h; rw [hunr_z] at hu; cases hu⟩, And.left⟩,
          rfl⟩
    rcases hst'_eq with ⟨hp', hpred', hsucc', hbl', hrev', hbi', hlv_ne', hlv_z', hal', hmon',
      hexcl', hunr', hwk'⟩
    have hrevLen' : st'.bfs.bfsRevInt.length = st.bfs.bfsRevInt.length := by
      rw [hrev', writeAt_length _ z (by omega)]; omega
    have hrev_lt : ∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]? := fun i hi ↦ by
      rw [hrev', writeAt_getElem?_of_lt _ z (by omega) hi]
    have hrev_self : st'.bfs.bfsRevInt[st.p]? = some z := by
      rw [hrev', writeAt_getElem?_self _ z (by omega)]
    have hpre_iff : ∀ v, InPrefix st'.bfs st'.p v ↔ InPrefix st.bfs st.p v ∨ v = z := by
      intro v; rw [hp']; constructor
      · rintro ⟨i, hi, hget⟩
        by_cases hilt : i < st.p
        · exact Or.inl ⟨i, hilt, by rwa [← hrev_lt i hilt]⟩
        · have hie : i = st.p := by omega
          subst hie; rw [hrev_self] at hget; exact Or.inr (Option.some.inj hget).symm
      · rintro (⟨i, hi, hget⟩ | rfl)
        · exact ⟨i, by omega, by rw [hrev_lt i hi]; exact hget⟩
        · exact ⟨st.p, by omega, hrev_self⟩
    have hpre_end_iff : ∀ v, InPrefix st'.bfs (end₀ + 1) v ↔ InPrefix st.bfs (end₀ + 1) v := by
      intro v; constructor <;> rintro ⟨i, hi, hget⟩
      · exact ⟨i, hi, by rwa [← hrev_lt i (by have := hI.p_ge; omega)]⟩
      · exact ⟨i, hi, by rw [hrev_lt i (by have := hI.p_ge; omega)]; exact hget⟩
    have hbi_of_ne : ∀ v, v ≠ z → st'.bfs.bfsInt v = st.bfs.bfsInt v := fun v hv ↦ by
      rw [hbi']; simp [hv]
    have hbi_z : st'.bfs.bfsInt z = some st.p := by rw [hbi']; simp
    have hbi_prefix' : ∀ i v, i < st'.p → st'.bfs.bfsRevInt[i]? = some v →
        st'.bfs.bfsInt v = some i := by
      intro i v hi hget; rw [hp'] at hi
      by_cases hilt : i < st.p
      · rw [hrev_lt i hilt] at hget
        have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hilt, hget⟩)
        rw [hbi_of_ne v hvz]; exact hI.bfsInt_prefix i v hilt hget
      · have hie : i = st.p := by omega
        subst hie; rw [hrev_self] at hget
        have hvz : v = z := (Option.some.inj hget).symm; subst hvz; exact hbi_z
    have hopt_congr : ∀ a b, IsOptParent (delEdge G x y) st'.bfs (end₀ + 1) a b ↔
        IsOptParent (delEdge G x y) st.bfs (end₀ + 1) a b := fun a b ↦
      isOptParent_congr (fun i hi ↦ hrev_lt i (by have := hI.p_ge; omega)) (fun v hv ↦ by
        rcases hv with ⟨i, hi, hget⟩
        have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, by have := hI.p_ge; omega, hget⟩)
        exact hbi_of_ne v hvz)
    have hI' : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st' :=
      { lvl_ge := hI.lvl_ge
        start_le_cur := hI.start_le_cur
        cur_le_maxP := hI.cur_le_maxP
        maxP_le_end := hI.maxP_le_end
        p_ge := by have := hI.p_ge; omega
        p_le_revLen := by omega
        revLen_eq := hrevLen'.trans hI.revLen_eq
        addLevel_eq := hal'.trans hI.addLevel_eq
        monitor_eq := hmon'.trans hI.monitor_eq
        prefix_nodup := fun i j hi hj heq ↦ by
          rw [hp'] at hi hj
          by_cases hi' : i < st.p <;> by_cases hj' : j < st.p
          · rw [hrev_lt i hi', hrev_lt j hj'] at heq; exact hI.prefix_nodup i j hi' hj' heq
          · have hje : j = st.p := by omega
            subst hje; rw [hrev_lt i hi', hrev_self] at heq; exact (hz_not ⟨i, hi', heq⟩).elim
          · have hie : i = st.p := by omega
            subst hie; rw [hrev_self, hrev_lt j hj'] at heq; exact (hz_not ⟨j, hj', heq.symm⟩).elim
          · omega
        prefix_sub_S0 := fun i v hi hget ↦ by
          rw [hp'] at hi
          by_cases hi' : i < st.p
          · rw [hrev_lt i hi'] at hget; exact hI.prefix_sub_S0 i v hi' hget
          · have hie : i = st.p := by omega
            subst hie; rw [hrev_self] at hget; exact Option.some.inj hget ▸ hz_S0_lvl
        revInt_zero := by rw [hrev_lt 0 (by have := hI.p_ge; omega)]; exact hI.revInt_zero
        bfsInt_prefix := hbi_prefix'
        prefix_dist_lt := fun v ↦ (hpre_end_iff v).trans (hI.prefix_dist_lt v)
        prefix_cur_lvl := fun i v hlo hi hget ↦ by
          rw [hp'] at hi
          by_cases hi' : i < st.p
          · rw [hrev_lt i hi'] at hget
            have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hi', hget⟩)
            rcases hI.prefix_cur_lvl i v hlo hi' hget with ⟨hd, hl, u, iu, h1, h2, h3, h4⟩
            exact ⟨hd, (hlv_ne' v hvz).trans hl, u, iu, h1, h2,
              by rw [hrev_lt iu (by have := hI.p_ge; omega)]; exact h3, by rw [hpred']; exact h4⟩
          · have hie : i = st.p := by omega
            subst hie; rw [hrev_self] at hget
            have hvz : v = z := (Option.some.inj hget).symm; subst hvz
            exact ⟨hdz, hlv_z', node, curIdx, hI.start_le_cur, by omega,
              by rw [hrev_lt curIdx (by have := hI.p_ge; omega)]; exact hnode,
              by rw [hpred']; exact hz_pred⟩
        level_prefix := fun v d hv ↦ by
          rcases (hpre_iff v).mp hv with hpre | rfl
          · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
            rw [hlv_ne' v hvz]; exact hI.level_prefix v d hpre
          · rw [hlv_z', hdz]
            exact ⟨fun h ↦ by rw [Option.some.inj h], fun h ↦ by rw [Nat.cast_injective h]⟩
        level_root := (hlv_ne' r hz_ne_r.symm).trans hI.level_root
        pred_root := hpred' ▸ hI.pred_root
        pred_prefix_isSome := fun v hv hvne ↦ by
          rw [hpred']
          rcases (hpre_iff v).mp hv with hpre | rfl
          · exact hI.pred_prefix_isSome v hpre hvne
          · rw [hz_pred]; rfl
        pred_prefix_spec := fun v p hv hpv ↦ by
          rw [hpred'] at hpv
          rcases (hpre_iff v).mp hv with hpre | hvz
          · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
            rcases hI.pred_prefix_spec v p hpre hpv with ⟨hadj, hppre, d, hdp, hdv⟩
            have hpz : p ≠ z := fun h ↦ hz_not (h ▸ hppre.mono hI.p_ge)
            exact ⟨hadj, (hpre_end_iff p).mpr hppre, d, (hlv_ne' p hpz).trans hdp,
              (hlv_ne' v hvz).trans hdv⟩
          · subst v
            rw [hz_pred] at hpv
            have hpn : p = node := (Option.some.inj hpv).symm; subst p
            have hnz : node ≠ z := fun h ↦
              hz_not ⟨curIdx, by have := hI.p_ge; omega, h ▸ hnode⟩
            refine ⟨hz_G'_adj, (hpre_end_iff node).mpr ⟨curIdx, hcur_lt, hnode⟩, lvl - 1,
              (hlv_ne' node hnz).trans hnode_lvl, ?_⟩
            have := hI.lvl_ge
            simpa [show lvl - 1 + 1 = lvl by omega] using hlv_z'
        order_pres := fun i j u v iu0 iv0 hi hj hu hv hu_not hS0_lvl hst_lvl hiu0 hiv0 hlt ↦ by
          rw [hp'] at hi hj
          by_cases hi' : i < st.p <;> by_cases hj' : j < st.p
          · rw [hrev_lt i hi'] at hu; rw [hrev_lt j hj'] at hv
            have huz : u ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hi', hu⟩)
            have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨j, hj', hv⟩)
            rw [hlv_ne' u huz, hlv_ne' v hvz] at hst_lvl
            exact hI.order_pres i j u v iu0 iv0 hi' hj' hu hv hu_not hS0_lvl hst_lvl hiu0 hiv0 hlt
          · omega
          · exfalso
            have hie : i = st.p := by omega
            subst hie; rw [hrev_self] at hu; rw [hrev_lt j hj'] at hv
            have huz : u = z := (Option.some.inj hu).symm; subst u
            have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨j, hj', hv⟩)
            rw [hlv_z', hlv_ne' v hvz] at hst_lvl
            have hvlvl : st.bfs.level v = some lvl := hst_lvl.symm
            have hvdist : dist (delEdge G x y) r v = lvl :=
              (hI.level_prefix v lvl ⟨j, hj', hv⟩).mp hvlvl
            have hj_ge : end₀ + 1 ≤ j := hI.idx_ge_of_dist_lvl hv hvdist
            rcases hI.prefix_cur_lvl j v hj_ge hj' hv with
              ⟨_, _, pv, ipv, hipv_lo, hipv_lt, hpv_get, hpv_pred⟩
            -- `v` has `S₀.level v = some lvl`, `pv` has `G.Adj pv v` and `S₀.level pv = some
            -- (lvl-1)`
            have hz_S0_l : S₀.level z = some lvl := hz_not_sub_lvl hu_not
            have hv_S0_l : S₀.level v = some lvl := hS0_lvl.symm.trans hz_S0_l
            have hnode_not : ¬ InSubtree S₀ y node := fun h ↦
              hu_not (h.tail ((BFSState.treeDigraph_adj S₀ node z).mpr hz_S0_pred))
            have hnode_S0_l : S₀.level node = some (lvl - 1) := by
              rcases (hS₀.invI1.pred_spec hz_S0_pred).2 with ⟨d, h1, h2⟩
              rw [hz_S0_l] at h2; have : d = lvl - 1 := by have := Option.some.inj h2; omega
              exact this ▸ h1
            have hpv_adj' : (delEdge G x y).Adj pv v :=
              (hI.pred_prefix_spec v pv ⟨j, hj', hv⟩ hpv_pred).1
            have hpv_G_adj : G.Adj pv v := (delEdge_adj.mp hpv_adj').1
            have hpv_lvl : st.bfs.level pv = some (lvl - 1) :=
              (hI.level_block_cur_parent ipv pv (by omega) hpv_get).mpr ⟨hipv_lo, by omega⟩
            have hpv_dist' : dist (delEdge G x y) r pv = ((lvl - 1 : ℕ) : ℕ∞) :=
              (hI.level_prefix pv (lvl - 1) ⟨ipv, by have := hI.p_ge; omega, hpv_get⟩).mp hpv_lvl
            have hpv_S0_l : S₀.level pv = some (lvl - 1) := by
              have hS0_some : (S₀.level pv).isSome :=
                hI.prefix_sub_S0 ipv pv (by have := hI.p_ge; omega) hpv_get
              rcases Option.isSome_iff_exists.mp hS0_some with ⟨dpv, hdpv⟩
              have hle1 : dist G r pv ≤ ((lvl - 1 : ℕ) : ℕ∞) :=
                (dist_le_delEdge G r x y pv).trans (le_of_eq hpv_dist')
              have hle2 : dist G r v ≤ dist G r pv + 1 := dist_le_dist_add_one hpv_G_adj
              rw [(hS₀.level_eq_some_iff_dist pv dpv).mp hdpv] at hle1 hle2
              rw [(hS₀.level_eq_some_iff_dist v lvl).mp hv_S0_l] at hle2
              have h1 : dpv ≤ lvl - 1 := Nat.cast_le.mp hle1
              have h2 : lvl ≤ dpv + 1 := by exact_mod_cast hle2
              have := hI.lvl_ge
              have : dpv = lvl - 1 := by omega
              exact this ▸ hdpv
            -- Compare `S₀.bfsInt node` and `S₀.bfsInt pv` using `hS₀.invI3`!
            have hv_ne_r : v ≠ r := fun h ↦ by
              subst h; rw [hS₀.invI1.level_root] at hv_S0_l
              have := Option.some.inj hv_S0_l; have := hI.lvl_ge; omega
            rcases Option.isSome_iff_exists.mp
              (hS₀.invI1.pred_isSome_of_ne_root (by rw [hv_S0_l]; rfl) hv_ne_r) with ⟨pv0, hpv0⟩
            rcases Option.isSome_iff_exists.mp
              ((hS₀.bfsInt_isSome_iff node).mpr (by rw [hnode_S0_l]; rfl)) with ⟨in0, hin0⟩
            rcases Option.isSome_iff_exists.mp
              ((hS₀.bfsInt_isSome_iff pv0).mpr (by
                rcases (hS₀.invI1.pred_spec hpv0).2 with ⟨d, hd, _⟩; rw [hd]; rfl)) with ⟨ip0, hip0⟩
            have hle_in_ip0 : in0 ≤ ip0 :=
              hS₀.invI3.parent_bfsInt_mono hlt ((hS₀.bfsInt_iff_revInt z iu0).mp hiu0)
                ((hS₀.bfsInt_iff_revInt v iv0).mp hiv0) hz_S0_pred hpv0 hin0 hip0
            rcases hS₀.invI3.parent_min_bfsInt hpv0 (by rw [hpv_S0_l]; rfl) hpv_G_adj with
              ⟨ip0', ipv0, h1, h2, hle_ip0_pv⟩
            rw [hip0] at h1; have hpeq : ip0' = ip0 := (Option.some.inj h1).symm; subst hpeq
            by_cases hnpv : node = pv
            · subst hnpv
              have hv_done : v ∈ done := hpre_to_done v ⟨j, hj', hv⟩ hpv_pred
              have hrel := rel_of_isChain_append_cons
                (R := fun a b ↦ ∃ ia ib, S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib)
                (fun _ _ _ ⟨i1, i2, h1, h2, hlt1⟩ ⟨i2', i3, h2', h3, hlt2⟩ ↦ by
                  rw [h2] at h2'; exact ⟨i1, i3, h1, h3, by have := Option.some.inj h2'; omega⟩)
                hch_S0 hv_done
              rcases hrel with ⟨iv', iu', hv', hu', hlt'⟩
              rw [hiv0] at hv'; rw [hiu0] at hu'
              have := Option.some.inj hv'; have := Option.some.inj hu'; omega
            · have hin_ne : in0 ≠ ipv0 := fun heq ↦ hnpv <| Option.some.inj <|
                ((hS₀.bfsInt_iff_revInt node in0).mp hin0).symm.trans
                  (heq ▸ (hS₀.bfsInt_iff_revInt pv ipv0).mp h2)
              have hlt_npv : in0 < ipv0 := by omega
              have hcur_lt_ipv := hI.order_pres curIdx ipv node pv in0 ipv0
                (by have := hI.p_ge; omega) (by have := hI.p_ge; omega) hnode hpv_get hnode_not
                (hnode_S0_l.trans hpv_S0_l.symm) (hnode_lvl.trans hpv_lvl.symm) hin0 h2 hlt_npv
              omega
          · have hie : i = st.p := by omega
            have hje : j = st.p := by omega
            subst hie; subst hje
            rw [hu] at hv; have huv : u = v := Option.some.inj hv; subst huv
            rw [hiu0] at hiv0; have := Option.some.inj hiv0; omega
        opt_parent_prefix := fun v p hv hpv ↦ by
          rw [hpred'] at hpv
          rw [hopt_congr p v]
          rcases (hpre_iff v).mp hv with hpre | rfl
          · exact hI.opt_parent_prefix v p hpre hpv
          · rw [hz_pred] at hpv; exact (Option.some.inj hpv).symm ▸ hopt_z
        parent_mono_prefix := fun i j u v pu pv iu iv hij hj hu hv hpu hpv hiu hiv ↦ by
          rw [hp'] at hj; rw [hpred'] at hpu hpv
          by_cases hj' : j < st.p
          · rw [hrev_lt i (by omega)] at hu; rw [hrev_lt j hj'] at hv
            have hupre : InPrefix st.bfs st.p u := ⟨i, by omega, hu⟩
            have hvpre : InPrefix st.bfs st.p v := ⟨j, hj', hv⟩
            have hpuz : pu ≠ z := fun h ↦
              hz_not (h ▸ (hI.pred_prefix_spec u pu hupre hpu).2.1.mono hI.p_ge)
            have hpvz : pv ≠ z := fun h ↦
              hz_not (h ▸ (hI.pred_prefix_spec v pv hvpre hpv).2.1.mono hI.p_ge)
            rw [hbi_of_ne pu hpuz] at hiu; rw [hbi_of_ne pv hpvz] at hiv
            exact hI.parent_mono_prefix i j u v pu pv iu iv hij hj' hu hv hpu hpv hiu hiv
          · have hje : j = st.p := by omega
            subst hje; rw [hrev_lt i (by omega)] at hu; rw [hrev_self] at hv
            have hvz : v = z := (Option.some.inj hv).symm; subst v
            rw [hz_pred] at hpv
            have hpvn : pv = node := (Option.some.inj hpv).symm; subst pv
            have hnz : node ≠ z := fun h ↦ hz_not ⟨curIdx, by have := hI.p_ge; omega, h ▸ hnode⟩
            rw [hbi_of_ne node hnz, hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode]
              at hiv
            have hiv_eq : iv = curIdx := (Option.some.inj hiv).symm; subst hiv_eq
            have hupre : InPrefix st.bfs st.p u := ⟨i, by omega, hu⟩
            have hpuz : pu ≠ z := fun h ↦
              hz_not (h ▸ (hI.pred_prefix_spec u pu hupre hpu).2.1.mono hI.p_ge)
            rw [hbi_of_ne pu hpuz] at hiu
            by_cases hi_end : i < end₀ + 1
            · have := parent_idx_lt_start_of_lt_end hI hi_end hu hpu hiu
              have := hI.start_le_cur; omega
            · rcases hI.prefix_cur_lvl i u (by omega) (by omega) hu with
                ⟨_, _, pu', ipu', _, hipu'_lt, hpu'_get, hpu'_eq⟩
              rw [hpu] at hpu'_eq
              have hpeq : pu = pu' := Option.some.inj hpu'_eq; subst hpeq
              rw [hI.bfsInt_prefix ipu' pu (by have := hI.p_ge; omega) hpu'_get] at hiu
              have : iu = ipu' := (Option.some.inj hiu).symm
              omega
        done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
          rw [hrev_lt iu (by have := hI.p_ge; omega)] at hu
          rw [hopt_congr u v] at hopt
          exact (hpre_iff v).mpr (Or.inl (hI.done_parents_complete u iu v hiu hu hd hopt))
        bfsLevel_len_ge := hbl' ▸ hI.bfsLevel_len_ge
        bfsLevel_nonempty := hbl' ▸ hI.bfsLevel_nonempty
        bfsLevel_zero := hbl' ▸ hI.bfsLevel_zero
        bfsLevel_strictMono := hbl' ▸ hI.bfsLevel_strictMono
        start_eq_levelStart := by
          rw [hI.start_eq_levelStart]; exact levelStart_congr hbl'.symm (lvl - 1)
        level_block_prev := fun l hl hlt i hi hi_end ↦ by
          have hi' : i < st.bfs.bfsRevInt.length := hrevLen' ▸ hi
          have hget' : st'.bfs.bfsRevInt[i] = st.bfs.bfsRevInt[i]'hi' := Option.some.inj <| by
            rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi']
            exact hrev_lt i (by have := hI.p_ge; omega)
          have hne_z : st.bfs.bfsRevInt[i]'hi' ≠ z := fun h ↦
            hz_not ⟨i, by have := hI.p_ge; omega, by rw [List.getElem?_eq_getElem hi', h]⟩
          rw [hget', hlv_ne' _ hne_z, levelStart_congr hbl' l]
          simpa [hbl'] using hI.level_block_prev l (hbl' ▸ hl) hlt i hi' hi_end
        level_block_cur_parent := fun i v hi hget ↦ by
          rw [hrev_lt i (by have := hI.p_ge; omega)] at hget
          have hvz : v ≠ z := fun h ↦ hz_not ⟨i, by have := hI.p_ge; omega, h ▸ hget⟩
          rw [hlv_ne' v hvz]; exact hI.level_block_cur_parent i v hi hget
        exclude_iff := fun v ↦ by
          rw [hexcl', hI.exclude_iff, hpre_iff]
          constructor
          · rintro (⟨rfl, hs⟩ | ⟨hs, hp⟩)
            · exact ⟨hs, Or.inr rfl⟩
            · exact ⟨hs, Or.inl hp⟩
          · rintro ⟨hs, hp | rfl⟩
            · exact Or.inr ⟨hs, hp⟩
            · exact Or.inl ⟨rfl, hs⟩
        unreachable_iff := fun v ↦ by
          rw [hunr', hI.unreachable_iff, hpre_iff]
          tauto
        unfin_pred := fun v hnot ↦ by
          rw [hpred']; exact hI.unfin_pred v (fun h ↦ hnot ((hpre_iff v).mpr (Or.inl h)))
        unfin_level := fun v hnot ↦ by
          have hvz : v ≠ z := fun h ↦ hnot ((hpre_iff v).mpr (Or.inr h))
          rw [hlv_ne' v hvz]; exact hI.unfin_level v (fun h ↦ hnot ((hpre_iff v).mpr (Or.inl h)))
        unfin_bfsInt := fun v hnot ↦ by
          have hvz : v ≠ z := fun h ↦ hnot ((hpre_iff v).mpr (Or.inr h))
          rw [hbi_of_ne v hvz]; exact hI.unfin_bfsInt v (fun h ↦ hnot ((hpre_iff v).mpr (Or.inl h)))
        succ_done := fun u iu hiu hu ↦ by
          rw [hrev_lt iu (by have := hI.p_ge; omega)] at hu
          rcases hI.succ_done u iu hiu hu with ⟨hndu, hmemu, hchu⟩
          refine ⟨hsucc' ▸ hndu, fun w ↦ ?_, ?_⟩
          · rw [hsucc', hmemu w, hpre_iff, hpred']
            constructor
            · exact fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩
            · rintro ⟨h1 | rfl, h2⟩
              · exact ⟨h1, h2⟩
              · exfalso
                rw [hz_pred] at h2
                have hun : u = node := (Option.some.inj h2).symm
                have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
                  (by have := hI.p_ge; omega) (hu.trans (hun ▸ hnode).symm)
                omega
          · rw [hsucc']
            exact isChain_imp_of_mem hchu fun a ha b hb ⟨ia, ib, hia, hib, hlt⟩ ↦ by
              have haz : a ≠ z := fun h ↦ hz_not (h ▸ (hmemu a).mp ha |>.1)
              have hbz : b ≠ z := fun h ↦ hz_not (h ▸ (hmemu b).mp hb |>.1)
              exact ⟨ia, ib, (hbi_of_ne a haz).trans hia, (hbi_of_ne b hbz).trans hib, hlt⟩
        succ_untouched := fun u hnot ↦ by
          have hnot' : ¬ ∃ iu < curIdx + 1, st.bfs.bfsRevInt[iu]? = some u := fun ⟨iu, h1, h2⟩ ↦
            hnot ⟨iu, h1, by rw [hrev_lt iu (by have := hI.p_ge; omega)]; exact h2⟩
          rcases hI.succ_untouched u hnot' with ⟨hndu, hmemu, hchu⟩
          refine ⟨hsucc' ▸ hndu, fun w ↦ ?_, hsucc' ▸ hchu⟩
          rw [hsucc', hmemu w, hpre_iff, hpred']
          constructor
          · intro ⟨hn, hp⟩
            refine ⟨fun h ↦ h.elim hn fun hwz ↦ ?_, hp⟩
            subst w; rw [hz_pred] at hp
            exact hnot' ⟨curIdx, by omega, (Option.some.inj hp).symm ▸ hnode⟩
          · exact fun ⟨hn, hp⟩ ↦ ⟨fun h ↦ hn (Or.inl h), hp⟩
        work_pre_eq := by rw [hwk']; exact hI.work_pre_eq
        emitted_le := by rw [hwk', hp']; dsimp only; have := hI.emitted_le; omega }
    have hdone'_ch : (done ++ [z]).IsChain (fun a b ↦ ∃ ia ib,
        st'.bfs.bfsInt a = some ia ∧ st'.bfs.bfsInt b = some ib ∧ ia < ib) := by
      refine isChain_append_singleton ?_ fun a ha ↦ ?_
      · exact isChain_imp_of_mem hdone_ch fun a ha b hb ⟨ia, ib, hia, hib, hlt⟩ ↦ by
          have haz : a ≠ z := fun h ↦ hz_not (h ▸ (hdone_pre a ha).1)
          have hbz : b ≠ z := fun h ↦ hz_not (h ▸ (hdone_pre b hb).1)
          exact ⟨ia, ib, (hbi_of_ne a haz).trans hia, (hbi_of_ne b hbz).trans hib, hlt⟩
      · rcases (hdone_pre a ha).1 with ⟨ia, hia, hget_a⟩
        have haz : a ≠ z := fun h ↦ hz_not (h ▸ ⟨ia, hia, hget_a⟩)
        exact ⟨ia, st.p, (hbi_of_ne a haz).trans (hI.bfsInt_prefix ia a hia hget_a), hbi_z, hia⟩
    have hrem'_unfin : ∀ w ∈ rem, ¬ InPrefix st'.bfs st'.p w ∧ st'.bfs.pred w = some node := by
      intro w hw
      rcases hrem_unfin w (List.mem_cons_of_mem z hw) with ⟨hwn, hwp⟩
      have hwz : w ≠ z := by
        intro h; subst w
        rw [List.nodup_append] at hnd
        exact (List.nodup_cons.mp hnd.2.1).1 hw
      exact ⟨fun h ↦ ((hpre_iff w).mp h).elim hwn hwz, hpred' ▸ hwp⟩
    have hpre_to_done' : ∀ w, InPrefix st'.bfs st'.p w → st'.bfs.pred w = some node →
        w ∈ done ++ [z] := by
      intro w hw hpw
      rw [hpred'] at hpw
      rw [List.mem_append, List.mem_singleton]
      rcases (hpre_iff w).mp hw with hpre | hwz
      · exact Or.inl (hpre_to_done w hpre hpw)
      · exact Or.inr hwz
    have hdone'_pre : ∀ w ∈ done ++ [z], InPrefix st'.bfs st'.p w ∧ st'.bfs.pred w = some node := by
      intro w hw
      rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with h | hwz
      · rcases hdone_pre w h with ⟨h1, h2⟩
        exact ⟨(hpre_iff w).mpr (Or.inl h1), hpred' ▸ h2⟩
      · subst w; exact ⟨(hpre_iff z).mpr (Or.inr rfl), hpred' ▸ hz_pred⟩
    have hsucc_eq' : st'.bfs.succ node = (done ++ [z]) ++ rem := by
      rw [hsucc', hsucc, List.append_assoc]; rfl
    have hnd' : ((done ++ [z]) ++ rem).Nodup := by rwa [List.append_assoc]
    have hch_S0' : ((done ++ [z]) ++ rem).IsChain (fun a b ↦ ∃ ia ib,
        S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib) := by rwa [List.append_assoc]
    have hnode' : st'.bfs.bfsRevInt[curIdx]? = some node := by
      rw [hrev_lt curIdx (by have := hI.p_ge; omega)]; exact hnode
    rcases ih (done ++ [z]) st' hI' hnode' hsucc_eq' hnd' hch_S0' hpre_to_done' hdone'_pre
      hdone'_ch hrem'_unfin with
      ⟨hI2, hnode2, hbl2, hpred2, hsucc2, hpv2, hp2_ge, hmem2, hch2, hrev2⟩
    simp only [List.foldl_cons]
    refine ⟨hI2, hnode2, hbl2.trans hbl', hpred2.trans hpred', hsucc2.trans hsucc',
      hpv2.trans (by rw [hwk']), le_trans (by omega) hp2_ge, hmem2, hch2,
      fun i hi ↦ (hrev2 i (by omega)).trans (hrev_lt i hi)⟩


end DecSweep

end

end Papers.arxiv_2604_12370
