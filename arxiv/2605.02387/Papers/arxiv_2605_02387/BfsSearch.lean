module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_02387.OrderPatterns

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Queue-Based Breadth-First Search and Four-Point Characterization

Executable queue-based BFS (`bfsList`, `bfsEquiv`, `bfsFromList`, `bfsFromEquiv`), linear-time
step bounds (`bfsSteps_le`, `bfsFromSteps_le`), distance-layer monotonicity
(`bfsFromEquiv_dist_mono`), and the BFS half of **Proposition 1** (`\label{fourpoint}`,
`main.tex:161-163`, Corneil–Krueger 2008) together with **Remark 1** (`\label{complement}`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section BfsSearch

variable {V : Type*} [DecidableEq V]

/-- Iterative queue-based BFS loop using static adjacency lists `adj` and component-start
priority list `roots`. Returns the visiting order of all vertices discovered within `fuel`
steps. -/
@[expose] def bfsLoop (adj : V → List V) (roots : List V) :
    ℕ → List V → Finset V → List V → List V
  | 0, _, _, revOrder => revOrder.reverse
  | fuel + 1, [], visited, revOrder =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => revOrder.reverse
    | some r => bfsLoop adj roots fuel [r] (insert r visited) revOrder
  | fuel + 1, u :: q, visited, revOrder =>
    let fresh := (adj u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    bfsLoop adj roots fuel (q ++ fresh) visited' (u :: revOrder)

/-- Work (step) counter for `bfsLoop`: counts `1` per vertex dequeue or component-root scan plus
`1` per scanned adjacency-list entry. -/
@[expose] def bfsLoopSteps (adj : V → List V) (roots : List V) :
    ℕ → List V → Finset V → ℕ
  | 0, _, _ => 0
  | fuel + 1, [], visited =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => 1
    | some r => 1 + bfsLoopSteps adj roots fuel [r] (insert r visited)
  | fuel + 1, u :: q, visited =>
    let fresh := (adj u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    1 + (adj u).length + bfsLoopSteps adj roots fuel (q ++ fresh) visited'

/-- Full BFS visiting order list of `G` under static priority ordering `π`. -/
@[expose] def bfsList [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : List V :=
  bfsLoop (adjList G π) (priorityList π) (2 * Fintype.card V + 1) [] ∅ []

/-- BFS visiting order list of `G` starting from vertex `r` under static priority ordering `π`. -/
@[expose] def bfsFromList [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : List V :=
  bfsLoop (adjList G π) (priorityList π) (2 * Fintype.card V + 1) [r] {r} []

/-- Total work (step count) of `bfsList G π`. -/
@[expose] def bfsSteps [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : ℕ :=
  bfsLoopSteps (adjList G π) (priorityList π) (2 * Fintype.card V + 1) [] ∅

/-- Total work (step count) of `bfsFromList G π r`. -/
@[expose] def bfsFromSteps [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : ℕ :=
  bfsLoopSteps (adjList G π) (priorityList π) (2 * Fintype.card V + 1) [r] {r}

/-- Invariant tracked through every iteration of `bfsLoop`. When `exempt = none` (standard
`bfsList`), every root satisfies the priority minimum property; when `exempt = some r₀`
(`bfsFromList`), `r₀` is allowed as the forced start vertex. -/
private structure BfsInv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (exempt : Option V)
    (q : List V) (visited : Finset V) (revOrder : List V) : Prop where
  nodup : (revOrder.reverse ++ q).Nodup
  mem_visited : ∀ v, v ∈ visited ↔ v ∈ revOrder.reverse ++ q
  closed : ∀ u ∈ revOrder, ∀ w, G.Adj u w → w ∈ visited
  tailHasParent : ∀ y ∈ q.tail, ∃ d ∈ revOrder, G.Adj d y
  fourPoint : ∀ x y z, x ∈ revOrder → y ∈ revOrder.reverse ++ q → z ∈ revOrder.reverse ++ q →
    (revOrder.reverse ++ q).idxOf x < (revOrder.reverse ++ q).idxOf y →
    (revOrder.reverse ++ q).idxOf y < (revOrder.reverse ++ q).idxOf z →
    G.Adj x z → ¬ G.Adj x y →
    ∃ d ∈ revOrder, (revOrder.reverse ++ q).idxOf d < (revOrder.reverse ++ q).idxOf x ∧ G.Adj d y
  rootPriority : ∀ r ∈ revOrder.reverse ++ q, exempt ≠ some r →
    (∀ d ∈ revOrder.reverse ++ q,
      (revOrder.reverse ++ q).idxOf d < (revOrder.reverse ++ q).idxOf r → ¬ G.Adj d r) →
    (∀ w, w ∉ visited → π.symm r ≤ π.symm w) ∧
    (∀ w ∈ revOrder.reverse ++ q,
      (revOrder.reverse ++ q).idxOf r ≤ (revOrder.reverse ++ q).idxOf w → π.symm r ≤ π.symm w)
  tieBreak : ∀ u x y, u ∈ revOrder → x ∈ revOrder.reverse ++ q → y ∈ revOrder.reverse ++ q →
    (revOrder.reverse ++ q).idxOf u < (revOrder.reverse ++ q).idxOf x →
    (revOrder.reverse ++ q).idxOf x < (revOrder.reverse ++ q).idxOf y →
    G.Adj u x → G.Adj u y →
    (∀ d ∈ revOrder.reverse ++ q,
      (revOrder.reverse ++ q).idxOf d < (revOrder.reverse ++ q).idxOf u → ¬ G.Adj d x) →
    (∀ d ∈ revOrder.reverse ++ q,
      (revOrder.reverse ++ q).idxOf d < (revOrder.reverse ++ q).idxOf u → ¬ G.Adj d y) →
    π.symm x < π.symm y

private lemma bfsInv_init {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    BfsInv G π none [] ∅ [] where
  nodup := by simp
  mem_visited := by simp
  closed := by simp
  tailHasParent := by simp
  fourPoint := by simp
  rootPriority := by simp
  tieBreak := by simp

private lemma bfsInv_init_from {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) :
    BfsInv G π (some r) [r] {r} [] where
  nodup := by simp
  mem_visited := by simp
  closed := by simp
  tailHasParent := by simp
  fourPoint := by simp
  rootPriority := by
    intro a ha hne _
    simp only [List.reverse_nil, List.nil_append, List.mem_singleton] at ha
    exact (hne (congrArg some ha.symm)).elim
  tieBreak := by simp

private lemma bfsInv_step_root {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {visited : Finset V} {revOrder : List V}
    (h : BfsInv G π exempt [] visited revOrder) {r : V}
    (hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) = some r) :
    BfsInv G π exempt [r] (insert r visited) revOrder := by
  have hr : r ∉ visited := by
    have := List.find?_some hfind
    simpa using this
  have hnd_rev : revOrder.reverse.Nodup := by simpa using h.nodup
  have hr_notMem : r ∉ revOrder.reverse := fun hm ↦ hr ((h.mem_visited r).mpr (by simpa using hm))
  have hpref : revOrder.reverse <+: revOrder.reverse ++ [r] := List.prefix_append _ _
  refine ⟨?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd_rev, List.nodup_singleton r, fun a ha b hb hEq ↦ by
      rw [List.mem_singleton.mp hb] at hEq; exact hr_notMem (hEq ▸ ha)⟩
  · intro v
    simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, h.mem_visited]
    simp [or_comm]
  · intro u hu w hw
    exact Finset.mem_insert_of_mem (h.closed u hu w hw)
  · intro x y z hx hy hz hxy hyz hxz hnxy
    have hxz_vis : z ∈ visited := h.closed x hx z hxz
    have hz_rev : z ∈ revOrder.reverse := by simpa using (h.mem_visited z).mp hxz_vis
    have hx_rev : x ∈ revOrder.reverse := List.mem_reverse.mpr hx
    have hy_rev : y ∈ revOrder.reverse := by
      rcases List.mem_append.mp hy with hy' | hy'
      · exact hy'
      · rw [List.mem_singleton.mp hy'] at hyz
        have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_rev (List.mem_append_right _ (by simp))
          hr_notMem
        omega
    have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
      rwa [idxOf_eq_of_isPrefix hpref hx_rev, idxOf_eq_of_isPrefix hpref hy_rev] at hxy
    have hyz' : revOrder.reverse.idxOf y < revOrder.reverse.idxOf z := by
      rwa [idxOf_eq_of_isPrefix hpref hy_rev, idxOf_eq_of_isPrefix hpref hz_rev] at hyz
    obtain ⟨d, hd, hdx, hdy⟩ := h.fourPoint x y z hx (by simpa using hy_rev)
      (by simpa using hz_rev) (by simpa using hxy') (by simpa using hyz') hxz hnxy
    have hd_rev : d ∈ revOrder.reverse := List.mem_reverse.mpr hd
    refine ⟨d, hd, ?_, hdy⟩
    rw [idxOf_eq_of_isPrefix hpref hd_rev, idxOf_eq_of_isPrefix hpref hx_rev]
    simpa using hdx
  · intro a ha hex hno
    rcases List.mem_append.mp ha with ha_rev | ha_r
    · have hno' : ∀ d ∈ revOrder.reverse ++ [],
          (revOrder.reverse ++ []).idxOf d < (revOrder.reverse ++ []).idxOf a → ¬ G.Adj d a := by
        intro d hd hda
        have hd_rev : d ∈ revOrder.reverse := by simpa using hd
        apply hno d (List.mem_append_left _ hd_rev)
        rw [idxOf_eq_of_isPrefix hpref hd_rev, idxOf_eq_of_isPrefix hpref ha_rev]
        simpa using hda
      have ⟨h1, h2⟩ := h.rootPriority a (by simpa using ha_rev) hex hno'
      refine ⟨fun w hw ↦ h1 w (fun hmw ↦ hw (Finset.mem_insert_of_mem hmw)), fun w hw haw ↦ ?_⟩
      rcases List.mem_append.mp hw with hw_rev | hw_r
      · apply h2 w (by simpa using hw_rev)
        rw [idxOf_eq_of_isPrefix hpref ha_rev, idxOf_eq_of_isPrefix hpref hw_rev] at haw
        simpa using haw
      · rw [List.mem_singleton.mp hw_r]
        exact h1 r hr
    · rw [List.mem_singleton.mp ha_r]
      refine ⟨fun w hw ↦ ?_, fun w hw hrw ↦ ?_⟩
      · have hw' : w ∉ visited := fun hmw ↦ hw (Finset.mem_insert_of_mem hmw)
        exact priority_le_of_find?_eq_some (List.Sublist.refl _) hfind (mem_priorityList π w)
          (by simp [hw'])
      · rcases List.mem_append.mp hw with hw_rev | hw_r
        · exfalso
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hw_rev
            (List.mem_append_right _ (by simp)) hr_notMem
          omega
        · rw [List.mem_singleton.mp hw_r]
  · intro u x y hu hx hy hux hxy huxa huya hnox hnoy
    have hxv : x ∈ visited := h.closed u hu x huxa
    have hyv : y ∈ visited := h.closed u hu y huya
    have hx_rev : x ∈ revOrder.reverse := by simpa using (h.mem_visited x).mp hxv
    have hy_rev : y ∈ revOrder.reverse := by simpa using (h.mem_visited y).mp hyv
    have hu_rev : u ∈ revOrder.reverse := List.mem_reverse.mpr hu
    have hux' : revOrder.reverse.idxOf u < revOrder.reverse.idxOf x := by
      rwa [idxOf_eq_of_isPrefix hpref hu_rev, idxOf_eq_of_isPrefix hpref hx_rev] at hux
    have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
      rwa [idxOf_eq_of_isPrefix hpref hx_rev, idxOf_eq_of_isPrefix hpref hy_rev] at hxy
    apply h.tieBreak u x y hu (by simpa using hx_rev) (by simpa using hy_rev)
      (by simpa using hux') (by simpa using hxy') huxa huya
    · intro d hd hdu
      have hd_rev : d ∈ revOrder.reverse := by simpa using hd
      exact hnox d (List.mem_append_left _ hd_rev) (by
        rw [idxOf_eq_of_isPrefix hpref hd_rev, idxOf_eq_of_isPrefix hpref hu_rev]; simpa using hdu)
    · intro d hd hdu
      have hd_rev : d ∈ revOrder.reverse := by simpa using hd
      exact hnoy d (List.mem_append_left _ hd_rev) (by
        rw [idxOf_eq_of_isPrefix hpref hd_rev, idxOf_eq_of_isPrefix hpref hu_rev]; simpa using hdu)

private lemma bfsInv_step_pop {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {u : V} {q : List V}
    {visited : Finset V} {revOrder : List V}
    (h : BfsInv G π exempt (u :: q) visited revOrder) :
    let fresh := (adjList G π u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    BfsInv G π exempt (q ++ fresh) visited' (u :: revOrder) := by
  intro fresh visited'
  have hnd_fresh : fresh.Nodup := (nodup_adjList G π u).filter _
  have hsub_fresh : fresh.Sublist (priorityList π) :=
    (List.filter_sublist).trans (List.filter_sublist)
  have hrev_eq : (u :: revOrder).reverse ++ (q ++ fresh) =
      (revOrder.reverse ++ (u :: q)) ++ fresh := by
    simp [List.append_assoc]
  have hpref : revOrder.reverse ++ (u :: q) <+: (revOrder.reverse ++ (u :: q)) ++ fresh :=
    List.prefix_append _ _
  have hfresh_notMem : ∀ v ∈ fresh, v ∉ revOrder.reverse ++ (u :: q) := fun v hv hm ↦ by
    have hnv : v ∉ visited := by simpa using (List.mem_filter.mp hv).2
    exact hnv ((h.mem_visited v).mpr hm)
  have hnd' : ((revOrder.reverse ++ (u :: q)) ++ fresh).Nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, hnd_fresh, fun a ha b hb hEq ↦ hfresh_notMem b hb (hEq ▸ ha)⟩
  have hu_mem : u ∈ revOrder.reverse ++ (u :: q) := by simp
  have hu_notRev : u ∉ revOrder.reverse := by
    have hnd := h.nodup
    rw [List.nodup_append] at hnd
    exact fun hm ↦ hnd.2.2 u hm u (List.mem_cons_self ..) rfl
  have hidx_rev_lt_u : ∀ d ∈ revOrder,
      (revOrder.reverse ++ (u :: q)).idxOf d < (revOrder.reverse ++ (u :: q)).idxOf u := fun d hd ↦
    idxOf_lt_of_isPrefix_mem_notMem (List.prefix_append _ _) (List.mem_reverse.mpr hd)
      hu_mem hu_notRev
  have hmem_q_of_gt_u : ∀ y ∈ revOrder.reverse ++ (u :: q),
      (revOrder.reverse ++ (u :: q)).idxOf u < (revOrder.reverse ++ (u :: q)).idxOf y → y ∈ q := by
    intro y hy hlt
    rcases List.mem_append.mp hy with hy_rev | hy_uq
    · exfalso
      have := hidx_rev_lt_u y (List.mem_reverse.mp hy_rev)
      omega
    · rcases List.mem_cons.mp hy_uq with rfl | hy_q
      · exact (lt_irrefl _ hlt).elim
      · exact hy_q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hrev_eq]
  · intro v
    rw [hrev_eq, List.mem_append, mem_foldl_insert_iff, h.mem_visited]
  · intro x hx w hxw
    rw [mem_foldl_insert_iff]
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_cases hw : w ∈ visited
      · exact Or.inl hw
      · exact Or.inr (List.mem_filter.mpr ⟨(mem_adjList_iff G π).mpr hxw, by simp [hw]⟩)
    · exact Or.inl (h.closed x hx' w hxw)
  · intro y hy
    have hy' : y ∈ q ++ fresh := List.mem_of_mem_tail hy
    rcases List.mem_append.mp hy' with hyq | hyf
    · obtain ⟨d, hd, hdy⟩ := h.tailHasParent y hyq
      exact ⟨d, List.mem_cons_of_mem u hd, hdy⟩
    · exact ⟨u, List.mem_cons_self .., (mem_adjList_iff G π).mp (List.mem_filter.mp hyf).1⟩
  · intro x y z hx hy hz hxy hyz hxz hnxy
    rw [hrev_eq] at hy hz hxy hyz ⊢
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy_old : y ∈ revOrder.reverse ++ (x :: q) := by
        rcases List.mem_append.mp hy with hy' | hy'
        · exact hy'
        · exact (hnxy ((mem_adjList_iff G π).mp (List.mem_filter.mp hy').1)).elim
      have hxy_old : (revOrder.reverse ++ (x :: q)).idxOf x <
          (revOrder.reverse ++ (x :: q)).idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hu_mem, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      have hy_q : y ∈ q := hmem_q_of_gt_u y hy_old hxy_old
      obtain ⟨d, hd, hdy⟩ := h.tailHasParent y hy_q
      have hd_old : d ∈ revOrder.reverse ++ (x :: q) :=
        List.mem_append_left _ (List.mem_reverse.mpr hd)
      refine ⟨d, List.mem_cons_of_mem x hd, ?_, hdy⟩
      rw [idxOf_eq_of_isPrefix hpref hd_old, idxOf_eq_of_isPrefix hpref hu_mem]
      exact hidx_rev_lt_u d hd
    · have hz_old : z ∈ revOrder.reverse ++ (u :: q) :=
        (h.mem_visited z).mp (h.closed x hx' z hxz)
      have hx_old : x ∈ revOrder.reverse ++ (u :: q) :=
        List.mem_append_left _ (List.mem_reverse.mpr hx')
      have hy_old : y ∈ revOrder.reverse ++ (u :: q) := by
        rcases List.mem_append.mp hy with hy' | hyf
        · exact hy'
        · exfalso
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_old hy (hfresh_notMem y hyf)
          omega
      have hxy_old : (revOrder.reverse ++ (u :: q)).idxOf x <
          (revOrder.reverse ++ (u :: q)).idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      have hyz_old : (revOrder.reverse ++ (u :: q)).idxOf y <
          (revOrder.reverse ++ (u :: q)).idxOf z := by
        rwa [idxOf_eq_of_isPrefix hpref hy_old, idxOf_eq_of_isPrefix hpref hz_old] at hyz
      obtain ⟨d, hd, hdx, hdy⟩ := h.fourPoint x y z hx' hy_old hz_old hxy_old hyz_old hxz hnxy
      have hd_old : d ∈ revOrder.reverse ++ (u :: q) :=
        List.mem_append_left _ (List.mem_reverse.mpr hd)
      refine ⟨d, List.mem_cons_of_mem u hd, ?_, hdy⟩
      rwa [idxOf_eq_of_isPrefix hpref hd_old, idxOf_eq_of_isPrefix hpref hx_old]
  · intro a ha hex hno
    rw [hrev_eq] at ha hno ⊢
    rcases List.mem_append.mp ha with ha_old | haf
    · have hno_old : ∀ d ∈ revOrder.reverse ++ (u :: q),
          (revOrder.reverse ++ (u :: q)).idxOf d < (revOrder.reverse ++ (u :: q)).idxOf a →
          ¬ G.Adj d a := by
        intro d hd hda
        apply hno d (List.mem_append_left _ hd)
        rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref ha_old]
      have ⟨h1, h2⟩ := h.rootPriority a ha_old hex hno_old
      refine ⟨fun w hw ↦ h1 w (fun hmw ↦ hw ((mem_foldl_insert_iff ..).mpr (Or.inl hmw))),
        fun w hw haw ↦ ?_⟩
      rcases List.mem_append.mp hw with hw_old | hwf
      · apply h2 w hw_old
        rwa [idxOf_eq_of_isPrefix hpref ha_old, idxOf_eq_of_isPrefix hpref hw_old] at haw
      · exact h1 w (by simpa using (List.mem_filter.mp hwf).2)
    · exfalso
      have hua : G.Adj u a := (mem_adjList_iff G π).mp (List.mem_filter.mp haf).1
      have hlt : ((revOrder.reverse ++ (u :: q)) ++ fresh).idxOf u <
          ((revOrder.reverse ++ (u :: q)) ++ fresh).idxOf a :=
        idxOf_lt_of_isPrefix_mem_notMem hpref hu_mem (List.mem_append_right _ haf)
          (hfresh_notMem a haf)
      exact hno u (List.mem_append_left _ hu_mem) hlt hua
  · intro a x y ha hx hy hax hxy haxa haya hnox hnoy
    rw [hrev_eq] at hx hy hax hxy hnox hnoy
    rcases List.mem_cons.mp ha with rfl | ha'
    · -- a = u: both x and y must lie in fresh!
      have hx_fresh : x ∈ fresh := by
        rcases List.mem_append.mp hx with hx_old | hxf
        · exfalso
          have hux_old : (revOrder.reverse ++ (a :: q)).idxOf a <
              (revOrder.reverse ++ (a :: q)).idxOf x := by
            rwa [idxOf_eq_of_isPrefix hpref hu_mem, idxOf_eq_of_isPrefix hpref hx_old] at hax
          obtain ⟨d, hd, hdx⟩ := h.tailHasParent x (hmem_q_of_gt_u x hx_old hux_old)
          have hd_old : d ∈ revOrder.reverse ++ (a :: q) :=
            List.mem_append_left _ (List.mem_reverse.mpr hd)
          exact hnox d (List.mem_append_left _ hd_old)
            (by rw [idxOf_eq_of_isPrefix hpref hd_old, idxOf_eq_of_isPrefix hpref hu_mem]
                exact hidx_rev_lt_u d hd) hdx
        · exact hxf
      have hy_fresh : y ∈ fresh := by
        rcases List.mem_append.mp hy with hy_old | hyf
        · exfalso
          have huy_old : (revOrder.reverse ++ (a :: q)).idxOf a <
              (revOrder.reverse ++ (a :: q)).idxOf y := by
            rw [idxOf_eq_of_isPrefix hpref hu_mem, idxOf_eq_of_isPrefix hpref hy_old] at *
            have := idxOf_lt_of_isPrefix_mem_notMem hpref hy_old hx (hfresh_notMem x hx_fresh)
            omega
          obtain ⟨d, hd, hdy⟩ := h.tailHasParent y (hmem_q_of_gt_u y hy_old huy_old)
          have hd_old : d ∈ revOrder.reverse ++ (a :: q) :=
            List.mem_append_left _ (List.mem_reverse.mpr hd)
          exact hnoy d (List.mem_append_left _ hd_old)
            (by rw [idxOf_eq_of_isPrefix hpref hd_old, idxOf_eq_of_isPrefix hpref hu_mem]
                exact hidx_rev_lt_u d hd) hdy
        · exact hyf
      have hxy_f : fresh.idxOf x < fresh.idxOf y := by
        rw [List.idxOf_append_of_notMem (hfresh_notMem x hx_fresh),
          List.idxOf_append_of_notMem (hfresh_notMem y hy_fresh)] at hxy
        omega
      exact priority_lt_of_sublist_idxOf_lt hsub_fresh hx_fresh hy_fresh hxy_f
    · have ha_old : a ∈ revOrder.reverse ++ (u :: q) :=
        List.mem_append_left _ (List.mem_reverse.mpr ha')
      have hx_old : x ∈ revOrder.reverse ++ (u :: q) :=
        (h.mem_visited x).mp (h.closed a ha' x haxa)
      have hy_old : y ∈ revOrder.reverse ++ (u :: q) :=
        (h.mem_visited y).mp (h.closed a ha' y haya)
      have hax_old : (revOrder.reverse ++ (u :: q)).idxOf a <
          (revOrder.reverse ++ (u :: q)).idxOf x := by
        rwa [idxOf_eq_of_isPrefix hpref ha_old, idxOf_eq_of_isPrefix hpref hx_old] at hax
      have hxy_old : (revOrder.reverse ++ (u :: q)).idxOf x <
          (revOrder.reverse ++ (u :: q)).idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      apply h.tieBreak a x y ha' hx_old hy_old hax_old hxy_old haxa haya
      · intro d hd hda
        exact hnox d (List.mem_append_left _ hd) (by
          rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref ha_old])
      · intro d hd hda
        exact hnoy d (List.mem_append_left _ hd) (by
          rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref ha_old])

variable [Fintype V]

private lemma bfsStep_visited_card {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (visited : Finset V) (u : V) :
    let fresh := (adjList G π u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    (∀ x ∈ fresh, x ∉ visited) ∧ visited'.card = visited.card + fresh.length ∧
    visited'.card ≤ Fintype.card V := by
  intro fresh visited'
  have hnd : fresh.Nodup := (nodup_adjList G π u).filter _
  have hdisj : ∀ x ∈ fresh, x ∉ visited := fun x hx ↦ by
    simpa using (List.mem_filter.mp hx).2
  exact ⟨hdisj, card_foldl_insert_of_nodup_disjoint hnd hdisj, Finset.card_le_univ _⟩

private theorem bfsLoop_complete {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} :
    ∀ fuel q visited revOrder,
      BfsInv G π exempt q visited revOrder →
      2 * (Fintype.card V - visited.card) + q.length + 1 ≤ fuel →
      let res := bfsLoop (adjList G π) (priorityList π) fuel q visited revOrder
      (revOrder.reverse ++ q) <+: res ∧
      BfsInv G π exempt [] Finset.univ res.reverse ∧
      res.Nodup ∧ (∀ v : V, v ∈ res) ∧ res.length = Fintype.card V
  | 0, _, _, _, _, hfuel => by omega
  | fuel + 1, [], visited, revOrder, hinv, hfuel => by
    simp only [bfsLoop]
    cases hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) with
    | none =>
      have huniv : visited = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        by_contra hnv
        have := List.find?_eq_none.mp hfind v (mem_priorityList π v)
        simp [hnv] at this
      have hnd : revOrder.reverse.Nodup := by simpa using hinv.nodup
      have hmem : ∀ v : V, v ∈ revOrder.reverse := fun v ↦ by
        have := (hinv.mem_visited v).mp (huniv ▸ Finset.mem_univ v)
        simpa using this
      have hlen : revOrder.reverse.length = Fintype.card V := by
        have hfin : revOrder.reverse.toFinset = Finset.univ := by
          ext v; simp [List.mem_reverse.mp (hmem v)]
        rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_univ]
      refine ⟨by simp, ?_, hnd, hmem, hlen⟩
      simpa [huniv] using hinv
    | some r =>
      have hr : r ∉ visited := by
        have := List.find?_some hfind
        simpa using this
      have hcard_lt : visited.card < Fintype.card V := by
        have hss : visited ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
          hr (heq ▸ Finset.mem_univ r)
        simpa using Finset.card_lt_card hss
      have hinv' := bfsInv_step_root hinv hfind
      have hfuel' : 2 * (Fintype.card V - (insert r visited).card) + [r].length + 1 ≤ fuel := by
        rw [Finset.card_insert_of_notMem hr]
        simp only [List.length_singleton, List.length_nil] at hfuel ⊢
        omega
      have ⟨hpref, hres_inv, hnd, hmem, hlen⟩ := bfsLoop_complete fuel [r] (insert r visited)
        revOrder hinv' hfuel'
      exact ⟨(by simpa using (List.prefix_append revOrder.reverse [r]).trans hpref),
        hres_inv, hnd, hmem, hlen⟩
  | fuel + 1, u :: q, visited, revOrder, hinv, hfuel => by
    simp only [bfsLoop]
    let fresh := (adjList G π u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    have hinv' := bfsInv_step_pop hinv
    have hcard' : visited'.card = visited.card + fresh.length :=
      (bfsStep_visited_card G π visited u).2.1
    have hle_card : visited'.card ≤ Fintype.card V := Finset.card_le_univ _
    have hfuel' : 2 * (Fintype.card V - visited'.card) + (q ++ fresh).length + 1 ≤ fuel := by
      simp only [List.length_append, List.length_cons] at hfuel ⊢
      omega
    have ⟨hpref, hres_inv, hnd, hmem, hlen⟩ :=
      bfsLoop_complete fuel (q ++ fresh) visited' (u :: revOrder) hinv' hfuel'
    have hrev_eq : (u :: revOrder).reverse ++ (q ++ fresh) =
        (revOrder.reverse ++ (u :: q)) ++ fresh := by simp [List.append_assoc]
    rw [hrev_eq] at hpref
    exact ⟨(List.prefix_append _ _).trans hpref, hres_inv, hnd, hmem, hlen⟩

/-- Linear-time work bound for `bfsLoopSteps`. -/
private theorem bfsLoopSteps_le {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} :
    ∀ fuel q visited revOrder,
      BfsInv G π exempt q visited revOrder →
      bfsLoopSteps (adjList G π) (priorityList π) fuel q visited ≤
        2 * (Fintype.card V - visited.card) + q.length + 1 +
          ∑ v ∈ Finset.univ \ revOrder.toFinset, G.degree v
  | 0, _, _, _, _ => by simp [bfsLoopSteps]
  | fuel + 1, [], visited, revOrder, hinv => by
    simp only [bfsLoopSteps]
    cases hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) with
    | none => dsimp; omega
    | some r =>
      have hr : r ∉ visited := by
        have := List.find?_some hfind
        simpa using this
      have hcard_lt : visited.card < Fintype.card V := by
        have hss : visited ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
          hr (heq ▸ Finset.mem_univ r)
        simpa using Finset.card_lt_card hss
      have ih := bfsLoopSteps_le fuel [r] (insert r visited) revOrder (bfsInv_step_root hinv hfind)
      rw [Finset.card_insert_of_notMem hr] at ih
      simp only [List.length_singleton, List.length_nil] at ih ⊢
      omega
  | fuel + 1, u :: q, visited, revOrder, hinv => by
    simp only [bfsLoopSteps]
    let fresh := (adjList G π u).filter (fun v ↦ decide (v ∉ visited))
    let visited' := fresh.foldl (fun s v ↦ insert v s) visited
    have hinv' := bfsInv_step_pop hinv
    have ih := bfsLoopSteps_le fuel (q ++ fresh) visited' (u :: revOrder) hinv'
    have hcard' : visited'.card = visited.card + fresh.length :=
      (bfsStep_visited_card G π visited u).2.1
    have hle_card : visited'.card ≤ Fintype.card V := Finset.card_le_univ _
    have hu_notMem : u ∉ revOrder.toFinset := by
      rw [List.mem_toFinset]
      have hnd := hinv.nodup
      rw [List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 u (List.mem_reverse.mpr hm) u (List.mem_cons_self ..) rfl
    have hset : Finset.univ \ (u :: revOrder).toFinset =
        (Finset.univ \ revOrder.toFinset).erase u := by
      ext v
      simp [List.mem_toFinset]
    have hu_in_diff : u ∈ Finset.univ \ revOrder.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notMem⟩
    have hsum : ∑ v ∈ Finset.univ \ revOrder.toFinset, G.degree v =
        G.degree u + ∑ v ∈ Finset.univ \ (u :: revOrder).toFinset, G.degree v := by
      rw [hset, ← Finset.add_sum_erase _ _ hu_in_diff]
    change 1 + (adjList G π u).length +
      bfsLoopSteps (adjList G π) (priorityList π) fuel (q ++ fresh) visited' ≤ _
    rw [length_adjList G π u, hsum]
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

/-- Linear-time work bound for `bfsList`: `O(|V| + |E|)` steps. -/
theorem bfsSteps_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    bfsSteps G π ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card + 1 := by
  have h := bfsLoopSteps_le (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π)
  have hdeg : ∑ v ∈ (Finset.univ : Finset V), G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  simp only [bfsSteps, Finset.card_empty, Nat.sub_zero, List.length_nil, List.toFinset_nil,
    Finset.sdiff_empty, hdeg] at h ⊢
  omega

/-- Linear-time work bound for `bfsFromList`: `O(|V| + |E|)` steps. -/
theorem bfsFromSteps_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) :
    bfsFromSteps G π r ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card + 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have h := bfsLoopSteps_le (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
  have hdeg : ∑ v ∈ (Finset.univ : Finset V), G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  simp only [bfsFromSteps, Finset.card_singleton, List.length_singleton, List.toFinset_nil,
    Finset.sdiff_empty, hdeg] at h ⊢
  omega

/-- `bfsList G π` has no duplicate vertices. -/
theorem bfsList_nodup {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    (bfsList G π).Nodup :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)).2.2.1

/-- Every vertex belongs to `bfsList G π`. -/
theorem mem_bfsList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) (v : V) :
    v ∈ bfsList G π :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)).2.2.2.1 v

/-- `bfsList G π` has length `Fintype.card V`. -/
theorem length_bfsList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    (bfsList G π).length = Fintype.card V :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)).2.2.2.2

/-- `bfsFromList G π r` has no duplicate vertices. -/
theorem bfsFromList_nodup {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : (bfsFromList G π r).Nodup :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
    (by have := Fintype.card_pos_iff.mpr ⟨r⟩; simp; omega)).2.2.1

/-- Every vertex belongs to `bfsFromList G π r`. -/
theorem mem_bfsFromList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r v : V) : v ∈ bfsFromList G π r :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
    (by have := Fintype.card_pos_iff.mpr ⟨r⟩; simp; omega)).2.2.2.1 v

/-- `bfsFromList G π r` has length `Fintype.card V`. -/
theorem length_bfsFromList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : (bfsFromList G π r).length = Fintype.card V :=
  (bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
    (by have := Fintype.card_pos_iff.mpr ⟨r⟩; simp; omega)).2.2.2.2

/-- The visiting ordering `Fin (Fintype.card V) ≃ V` produced by `bfsList G π`. -/
@[expose] def bfsEquiv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : Fin (Fintype.card V) ≃ V :=
  listToEquiv (bfsList G π) (length_bfsList G π) (bfsList_nodup G π) (mem_bfsList G π)

/-- The visiting ordering `Fin (Fintype.card V) ≃ V` produced by `bfsFromList G π r`. -/
@[expose] def bfsFromEquiv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : Fin (Fintype.card V) ≃ V :=
  listToEquiv (bfsFromList G π r) (length_bfsFromList G π r) (bfsFromList_nodup G π r)
    (mem_bfsFromList G π r)

/-- `bfsFromEquiv G π r` visits `r` first (at index `0`). -/
theorem bfsFromEquiv_zero {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) (h0 : 0 < Fintype.card V) :
    bfsFromEquiv G π r ⟨0, h0⟩ = r := by
  have h := bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r) (by
    simp; omega)
  have hpref : [r] <+: bfsFromList G π r := by simpa [bfsFromList] using h.1
  rcases hpref with ⟨t, ht⟩
  change (bfsFromList G π r)[0]'(by rw [length_bfsFromList]; exact h0) = r
  simp [← ht]

private lemma idxOf_bfsEquiv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (t : Fin (Fintype.card V)) :
    (bfsList G π).idxOf (bfsEquiv G π t) = t.val := by
  have := listToEquiv_symm_val (l := bfsList G π) (hlen := length_bfsList G π)
    (hnd := bfsList_nodup G π) (hmem := mem_bfsList G π) (bfsEquiv G π t)
  simpa [bfsEquiv] using this.symm

private lemma idxOf_bfsFromEquiv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) (t : Fin (Fintype.card V)) :
    (bfsFromList G π r).idxOf (bfsFromEquiv G π r t) = t.val := by
  have := listToEquiv_symm_val (l := bfsFromList G π r) (hlen := length_bfsFromList G π r)
    (hnd := bfsFromList_nodup G π r) (hmem := mem_bfsFromList G π r) (bfsFromEquiv G π r t)
  simpa [bfsFromEquiv] using this.symm

/-- `bfsEquiv G π` satisfies the BFS 4-point condition (**Proposition 1**, forward). -/
theorem bfsEquiv_fourPoint {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) :
    ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
      G.Adj (bfsEquiv G π i) (bfsEquiv G π k) → ¬ G.Adj (bfsEquiv G π i) (bfsEquiv G π j) →
      ∃ d : Fin (Fintype.card V), d < i ∧ G.Adj (bfsEquiv G π d) (bfsEquiv G π j) := by
  have hc := bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)
  intro i j k hij hjk hik hnij
  have hinv : BfsInv G π none [] Finset.univ (bfsList G π).reverse := hc.2.1
  have hidx := idxOf_bfsEquiv G π
  obtain ⟨d, _, hdi, hdy⟩ := hinv.fourPoint (bfsEquiv G π i) (bfsEquiv G π j) (bfsEquiv G π k)
    (List.mem_reverse.mpr (mem_bfsList G π _)) (by simpa using mem_bfsList G π _)
    (by simpa using mem_bfsList G π _) (by simpa [hidx i, hidx j] using hij)
    (by simpa [hidx j, hidx k] using hjk) hik hnij
  refine ⟨(bfsEquiv G π).symm d, ?_, by simpa using hdy⟩
  have hdv : ((bfsEquiv G π).symm d).val = (bfsList G π).idxOf d := rfl
  change ((bfsEquiv G π).symm d).val < i.val
  simpa [hdv, hidx i] using hdi

/-- `bfsFromEquiv G π r` satisfies the BFS 4-point condition. -/
theorem bfsFromEquiv_fourPoint {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) :
    ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
      G.Adj (bfsFromEquiv G π r i) (bfsFromEquiv G π r k) →
      ¬ G.Adj (bfsFromEquiv G π r i) (bfsFromEquiv G π r j) →
      ∃ d : Fin (Fintype.card V), d < i ∧
        G.Adj (bfsFromEquiv G π r d) (bfsFromEquiv G π r j) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc := bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
    (by simp; omega)
  intro i j k hij hjk hik hnij
  have hinv : BfsInv G π (some r) [] Finset.univ (bfsFromList G π r).reverse := hc.2.1
  have hidx := idxOf_bfsFromEquiv G π r
  obtain ⟨d, _, hdi, hdy⟩ := hinv.fourPoint (bfsFromEquiv G π r i) (bfsFromEquiv G π r j)
    (bfsFromEquiv G π r k) (List.mem_reverse.mpr (mem_bfsFromList G π r _))
    (by simpa using mem_bfsFromList G π r _) (by simpa using mem_bfsFromList G π r _)
    (by simpa [hidx i, hidx j] using hij) (by simpa [hidx j, hidx k] using hjk) hik hnij
  refine ⟨(bfsFromEquiv G π r).symm d, ?_, by simpa using hdy⟩
  have hdv : ((bfsFromEquiv G π r).symm d).val = (bfsFromList G π r).idxOf d := rfl
  change ((bfsFromEquiv G π r).symm d).val < i.val
  simpa [hdv, hidx i] using hdi

/-- Component-root priority property of `bfsEquiv`: if `σ i` has no earlier neighbor, then
`π.symm (σ i) ≤ π.symm (σ j)` for all `j ≥ i`. -/
theorem bfsEquiv_root_priority {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) {i j : Fin (Fintype.card V)} (hij : i ≤ j)
    (hno : ∀ d : Fin (Fintype.card V), d < i → ¬ G.Adj (bfsEquiv G π d) (bfsEquiv G π i)) :
    π.symm (bfsEquiv G π i) ≤ π.symm (bfsEquiv G π j) := by
  have hc := bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)
  have hinv : BfsInv G π none [] Finset.univ (bfsList G π).reverse := hc.2.1
  have hidx := idxOf_bfsEquiv G π
  have hno' : ∀ d ∈ (bfsList G π).reverse.reverse ++ [],
      ((bfsList G π).reverse.reverse ++ []).idxOf d <
        ((bfsList G π).reverse.reverse ++ []).idxOf (bfsEquiv G π i) →
      ¬ G.Adj d (bfsEquiv G π i) := by
    intro d _ hdi
    have hlt : (bfsEquiv G π).symm d < i := by
      have hdv : ((bfsEquiv G π).symm d).val = (bfsList G π).idxOf d := rfl
      change ((bfsEquiv G π).symm d).val < i.val
      simpa [hdv, hidx i] using hdi
    simpa using hno ((bfsEquiv G π).symm d) hlt
  have hpr := (hinv.rootPriority (bfsEquiv G π i) (by simpa using mem_bfsList G π _) (by simp)
    hno').2
  exact hpr (bfsEquiv G π j) (by simpa using mem_bfsList G π _)
    (by simpa [hidx i, hidx j] using hij)

/-- Sibling tie-breaking property of `bfsEquiv`: if `σ a` is the earliest neighbor of both `σ i`
and `σ j` with `a < i < j`, then `π.symm (σ i) < π.symm (σ j)`. -/
theorem bfsEquiv_tiebreak {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) {a i j : Fin (Fintype.card V)} (hai : a < i) (hij : i < j)
    (haix : G.Adj (bfsEquiv G π a) (bfsEquiv G π i))
    (hajx : G.Adj (bfsEquiv G π a) (bfsEquiv G π j))
    (hnoi : ∀ d < a, ¬ G.Adj (bfsEquiv G π d) (bfsEquiv G π i))
    (hnoj : ∀ d < a, ¬ G.Adj (bfsEquiv G π d) (bfsEquiv G π j)) :
    π.symm (bfsEquiv G π i) < π.symm (bfsEquiv G π j) := by
  have hc := bfsLoop_complete (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G π) (by simp)
  have hinv : BfsInv G π none [] Finset.univ (bfsList G π).reverse := hc.2.1
  have hidx := idxOf_bfsEquiv G π
  apply hinv.tieBreak (bfsEquiv G π a) (bfsEquiv G π i) (bfsEquiv G π j)
    (List.mem_reverse.mpr (mem_bfsList G π _))
    (by simpa using mem_bfsList G π _) (by simpa using mem_bfsList G π _)
    (by simpa [hidx a, hidx i] using hai) (by simpa [hidx i, hidx j] using hij) haix hajx
  · intro d _ hda
    have hlt : (bfsEquiv G π).symm d < a := by
      have hdv : ((bfsEquiv G π).symm d).val = (bfsList G π).idxOf d := rfl
      change ((bfsEquiv G π).symm d).val < a.val
      simpa [hdv, hidx a] using hda
    simpa using hnoi ((bfsEquiv G π).symm d) hlt
  · intro d _ hda
    have hlt : (bfsEquiv G π).symm d < a := by
      have hdv : ((bfsEquiv G π).symm d).val = (bfsList G π).idxOf d := rfl
      change ((bfsEquiv G π).symm d).val < a.val
      simpa [hdv, hidx a] using hda
    simpa using hnoj ((bfsEquiv G π).symm d) hlt

/-- Sibling tie-breaking property of `bfsFromEquiv`. -/
theorem bfsFromEquiv_tiebreak {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) {a i j : Fin (Fintype.card V)} (hai : a < i) (hij : i < j)
    (haix : G.Adj (bfsFromEquiv G π r a) (bfsFromEquiv G π r i))
    (hajx : G.Adj (bfsFromEquiv G π r a) (bfsFromEquiv G π r j))
    (hnoi : ∀ d < a, ¬ G.Adj (bfsFromEquiv G π r d) (bfsFromEquiv G π r i))
    (hnoj : ∀ d < a, ¬ G.Adj (bfsFromEquiv G π r d) (bfsFromEquiv G π r j)) :
    π.symm (bfsFromEquiv G π r i) < π.symm (bfsFromEquiv G π r j) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc := bfsLoop_complete (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
    (by simp; omega)
  have hinv : BfsInv G π (some r) [] Finset.univ (bfsFromList G π r).reverse := hc.2.1
  have hidx := idxOf_bfsFromEquiv G π r
  apply hinv.tieBreak (bfsFromEquiv G π r a) (bfsFromEquiv G π r i) (bfsFromEquiv G π r j)
    (List.mem_reverse.mpr (mem_bfsFromList G π r _))
    (by simpa using mem_bfsFromList G π r _) (by simpa using mem_bfsFromList G π r _)
    (by simpa [hidx a, hidx i] using hai) (by simpa [hidx i, hidx j] using hij) haix hajx
  · intro d _ hda
    have hlt : (bfsFromEquiv G π r).symm d < a := by
      have hdv : ((bfsFromEquiv G π r).symm d).val = (bfsFromList G π r).idxOf d := rfl
      change ((bfsFromEquiv G π r).symm d).val < a.val
      simpa [hdv, hidx a] using hda
    simpa using hnoi ((bfsFromEquiv G π r).symm d) hlt
  · intro d _ hda
    have hlt : (bfsFromEquiv G π r).symm d < a := by
      have hdv : ((bfsFromEquiv G π r).symm d).val = (bfsFromList G π r).idxOf d := rfl
      change ((bfsFromEquiv G π r).symm d).val < a.val
      simpa [hdv, hidx a] using hda
    simpa using hnoj ((bfsFromEquiv G π r).symm d) hlt

/-- Any ordering `τ` satisfying the BFS 4-point condition is reproduced identically by
`bfsEquiv G τ` (**Proposition 1**, converse direction). -/
theorem bfsEquiv_of_fourPoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V)
    (h4 : ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
      G.Adj (τ i) (τ k) → ¬ G.Adj (τ i) (τ j) →
      ∃ d : Fin (Fintype.card V), d < i ∧ G.Adj (τ d) (τ j)) :
    bfsEquiv G τ = τ := by
  have hprefix_inv : ∀ fuel q visited revOrder,
      BfsInv G τ none q visited revOrder →
      2 * (Fintype.card V - visited.card) + q.length + 1 ≤ fuel →
      (revOrder.reverse ++ q) <+: priorityList τ →
      bfsLoop (adjList G τ) (priorityList τ) fuel q visited revOrder = priorityList τ := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hfuel _; omega
    | succ fuel ih =>
      intro q visited revOrder hinv hfuel hpref
      cases q with
      | nil =>
        simp only [bfsLoop]
        cases hfind : (priorityList τ).find? (fun v ↦ decide (v ∉ visited)) with
        | none =>
          have huniv : visited = Finset.univ := by
            ext v
            simp only [Finset.mem_univ, iff_true]
            by_contra hnv
            have := List.find?_eq_none.mp hfind v (mem_priorityList τ v)
            simp [hnv] at this
          have hmem : ∀ v : V, v ∈ revOrder.reverse := fun v ↦ by
            have := (hinv.mem_visited v).mp (huniv ▸ Finset.mem_univ v)
            simpa using this
          have hnd : revOrder.reverse.Nodup := by simpa using hinv.nodup
          have hlen : revOrder.reverse.length = (priorityList τ).length := by
            rw [length_priorityList, ← List.toFinset_card_of_nodup hnd]
            have : revOrder.reverse.toFinset = Finset.univ := by
              ext v; simp [List.mem_reverse.mp (hmem v)]
            rw [this, Finset.card_univ]
          rcases (by simpa using hpref : revOrder.reverse <+: priorityList τ) with ⟨t, ht⟩
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length ht; rw [List.length_append, hlen] at this; omega)
          simpa [ht0] using ht
        | some r =>
          have hr : r ∉ visited := by simpa using List.find?_some hfind
          have hcard_lt : visited.card < Fintype.card V := by
            have hss : visited ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
              hr (heq ▸ Finset.mem_univ r)
            simpa using Finset.card_lt_card hss
          have hpref' : revOrder.reverse ++ [r] <+: priorityList τ := by
            rcases (by simpa using hpref : revOrder.reverse <+: priorityList τ) with ⟨t, ht⟩
            cases t with
            | nil =>
              exfalso
              have hr_mem : r ∈ revOrder.reverse := by
                have := mem_priorityList τ r; rw [← ht, List.append_nil] at this; exact this
              exact hr ((hinv.mem_visited r).mpr (by simpa using hr_mem))
            | cons a rest =>
              have ha_nv : a ∉ visited := fun hm ↦ by
                have ha_rev : a ∈ revOrder.reverse := by simpa using (hinv.mem_visited a).mp hm
                have hnd := nodup_priorityList τ
                rw [← ht, List.nodup_append] at hnd
                exact hnd.2.2 a ha_rev a (List.mem_cons_self ..) rfl
              have hfind_a : (priorityList τ).find? (fun v ↦ decide (v ∉ visited)) = some a := by
                rw [← ht, List.find?_append]
                have hnone : revOrder.reverse.find? (fun v ↦ decide (v ∉ visited)) = none := by
                  rw [List.find?_eq_none]
                  intro x hx
                  simp [(hinv.mem_visited x).mpr (by simpa using hx)]
                rw [hnone]
                simp [ha_nv]
              have hra : r = a := Option.some.inj (hfind.symm.trans hfind_a)
              exact ⟨rest, by simp [hra, ← ht]⟩
          apply ih [r] (insert r visited) revOrder (bfsInv_step_root hinv hfind)
          · rw [Finset.card_insert_of_notMem hr]
            simp only [List.length_singleton, List.length_nil] at hfuel ⊢
            omega
          · exact hpref'
      | cons u q' =>
        simp only [bfsLoop]
        let fresh := (adjList G τ u).filter (fun v ↦ decide (v ∉ visited))
        let visited' := fresh.foldl (fun s v ↦ insert v s) visited
        have hinv' := bfsInv_step_pop hinv
        have hcard' : visited'.card = visited.card + fresh.length :=
          (bfsStep_visited_card G τ visited u).2.1
        have hle_card : visited'.card ≤ Fintype.card V := Finset.card_le_univ _
        have hpref' : (u :: revOrder).reverse ++ (q' ++ fresh) <+: priorityList τ := by
          have hrev_eq : (u :: revOrder).reverse ++ (q' ++ fresh) =
              (revOrder.reverse ++ (u :: q')) ++ fresh := by simp [List.append_assoc]
          rw [hrev_eq]
          rcases hpref with ⟨t, ht⟩
          -- Every element of fresh is in t, and NO element of t before any element of fresh
          -- can be non-adjacent to u!
          have hfresh_sub_t : fresh = t.filter (fun v ↦ decide (G.Adj u v)) := by
            have h1 : fresh = (priorityList τ).filter
                (fun v ↦ decide (G.Adj u v) && decide (v ∉ visited)) := by
              rw [show fresh = (adjList G τ u).filter (fun v ↦ decide (v ∉ visited)) from rfl,
                adjList_eq_filter, List.filter_filter]
              simp only [Bool.and_comm]
            rw [h1, ← ht, List.filter_append]
            have hleft : (revOrder.reverse ++ (u :: q')).filter
                (fun v ↦ decide (G.Adj u v) && decide (v ∉ visited)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp [(hinv.mem_visited x).mpr hx]
            rw [hleft, List.nil_append]
            apply List.filter_congr
            intro x hx
            have hnx : x ∉ visited := fun hm ↦ by
              have hx_l := (hinv.mem_visited x).mp hm
              have hnd := nodup_priorityList τ
              rw [← ht, List.nodup_append] at hnd
              exact hnd.2.2 x hx_l x hx rfl
            simp [hnx]
          -- Show t.filter (G.Adj u ·) is a prefix of t!
          have hspan : ∃ t₂, fresh ++ t₂ = t := by
            rw [hfresh_sub_t]
            have hmono : ∀ a b, [a, b].Sublist t → ¬ G.Adj u a → ¬ G.Adj u b := by
              intro a b hab hnua hub
              have hsub_all : [u, a, b].Sublist (priorityList τ) := by
                rw [← ht]
                have hu_sub : [u].Sublist (revOrder.reverse ++ (u :: q')) :=
                  List.singleton_sublist.mpr (by simp)
                exact List.Sublist.append hu_sub hab
              have hnd_uab : [u, a, b].Nodup := hsub_all.nodup (nodup_priorityList τ)
              have hua_ne : u ≠ a := by
                rw [List.nodup_cons] at hnd_uab
                exact fun hEq ↦ hnd_uab.1 (by simp [hEq])
              have hub_ne : u ≠ b := by
                rw [List.nodup_cons] at hnd_uab
                exact fun hEq ↦ hnd_uab.1 (by simp [hEq])
              have hab_ne : a ≠ b := by
                rw [List.nodup_cons, List.nodup_cons] at hnd_uab
                exact fun hEq ↦ hnd_uab.2.1 (by simp [hEq])
              have hua_lt : τ.symm u < τ.symm a :=
                priority_lt_of_sublist_idxOf_lt hsub_all (by simp) (by simp)
                  (by simp [List.idxOf_cons_ne _ hua_ne])
              have hab_lt : τ.symm a < τ.symm b :=
                priority_lt_of_sublist_idxOf_lt hsub_all (by simp) (by simp)
                  (by simp [List.idxOf_cons_ne _ hua_ne, List.idxOf_cons_ne _ hub_ne,
                    List.idxOf_cons_ne _ hab_ne])
              obtain ⟨d, hdu, hda⟩ := h4 hua_lt hab_lt (by simpa using hub) (by simpa using hnua)
              have hd_rev : τ d ∈ revOrder := by
                have hpre_rev : revOrder.reverse ++ (u :: q') <+: priorityList τ := ⟨t, ht⟩
                have hu_notRev : u ∉ revOrder.reverse := by
                  have hnd := hinv.nodup
                  rw [List.nodup_append] at hnd
                  exact fun hm ↦ hnd.2.2 u hm u (List.mem_cons_self ..) rfl
                have hidx_u : (priorityList τ).idxOf u = revOrder.reverse.length := by
                  rw [idxOf_eq_of_isPrefix hpre_rev (by simp),
                    List.idxOf_append_of_notMem hu_notRev, List.idxOf_cons_self]
                  omega
                have hidx_u' : (priorityList τ).idxOf u = (τ.symm u).val :=
                  idxOf_priorityList τ u
                have hd_lt_len : d.val < revOrder.reverse.length := by
                  have : d.val < (τ.symm u).val := hdu
                  omega
                have hget_eq : revOrder.reverse[d.val]'hd_lt_len = τ d := by
                  have h1 : (priorityList τ)[d.val]'(by rw [length_priorityList]; exact d.isLt) =
                      τ d := priorityList_getElem τ d.val _
                  have hpre1 : revOrder.reverse <+: priorityList τ :=
                    (List.prefix_append _ _).trans hpre_rev
                  rw [← h1]
                  exact List.IsPrefix.getElem hpre1 hd_lt_len
                exact List.mem_reverse.mp (hget_eq ▸ List.getElem_mem hd_lt_len)
              have ha_vis : a ∈ visited := hinv.closed (τ d) hd_rev a (by simpa using hda)
              have ha_left : a ∈ revOrder.reverse ++ (u :: q') := (hinv.mem_visited a).mp ha_vis
              have ha_t : a ∈ t := hab.subset (by simp)
              have hnd := nodup_priorityList τ
              rw [← ht, List.nodup_append] at hnd
              exact hnd.2.2 a ha_left a ha_t rfl
            clear hfresh_sub_t ht
            induction t with
            | nil => exact ⟨[], rfl⟩
            | cons a rest ihr =>
              by_cases hua : G.Adj u a
              · obtain ⟨t₂, ht₂⟩ := ihr (fun x y hxy ↦ hmono x y
                  (hxy.trans (List.sublist_cons_self a rest)))
                exact ⟨t₂, by simp [hua, ht₂]⟩
              · have hall : rest.filter (fun v ↦ decide (G.Adj u v)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro b hb
                  have hsub2 : [a, b].Sublist (a :: rest) :=
                    List.Sublist.cons_cons a (List.singleton_sublist.mpr hb)
                  simp [hmono a b hsub2 hua]
                exact ⟨a :: rest, by simp [hua, hall]⟩
          rcases hspan with ⟨t₂, ht₂⟩
          exact ⟨t₂, by rw [List.append_assoc, ht₂, ht]⟩
        apply ih (q' ++ fresh) visited' (u :: revOrder) hinv'
        · simp only [List.length_append, List.length_cons] at hfuel ⊢
          omega
        · exact hpref'
  have hlist : bfsList G τ = priorityList τ :=
    hprefix_inv (2 * Fintype.card V + 1) [] ∅ [] (bfsInv_init G τ) (by simp) (by simp)
  ext i
  change (bfsList G τ)[i.val]'_ = τ i
  simp only [hlist]
  exact priorityList_getElem τ i.val _

/-- BFS visits vertices in non-decreasing distance from the starting vertex `r` on any connected
graph `G`. -/
theorem bfsFromEquiv_dist_mono {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (π : Fin n ≃ V) (r : V)
    {i j : Fin (Fintype.card V)} (hij : i ≤ j) :
    G.dist r (bfsFromEquiv G π r i) ≤ G.dist r (bfsFromEquiv G π r j) := by
  have hdist_inv : ∀ fuel q visited revOrder,
      BfsInv G π (some r) q visited revOrder →
      2 * (Fintype.card V - visited.card) + q.length + 1 ≤ fuel →
      r ∈ visited →
      (∀ w ∈ revOrder, ∀ v ∈ q, G.dist r w ≤ G.dist r v) →
      (q.Pairwise (fun a b ↦ G.dist r a ≤ G.dist r b)) →
      (revOrder.reverse.Pairwise (fun a b ↦ G.dist r a ≤ G.dist r b)) →
      (∀ a ∈ q, ∀ b ∈ q, G.dist r b ≤ G.dist r a + 1) →
      (bfsLoop (adjList G π) (priorityList π) fuel q visited revOrder).Pairwise
        (fun a b ↦ G.dist r a ≤ G.dist r b) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hfuel; omega
    | succ fuel ih =>
      intro q visited revOrder hinv hfuel hr_vis hrev_q hq_pw hrev_pw hq_diff
      cases q with
      | nil =>
        simp only [bfsLoop]
        have hwalk_vis : ∀ {a b : V}, G.Walk a b → a ∈ visited → b ∈ visited := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons a c b hac w' ihw =>
            intro ha
            have ha_rev : a ∈ revOrder := by
              have := (hinv.mem_visited a).mp ha
              simpa using this
            exact ihw (hinv.closed a ha_rev c hac)
        have huniv : visited = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨p⟩ := hconn r v
          exact hwalk_vis p hr_vis
        have hnone : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) = none := by
          rw [List.find?_eq_none]
          intro v _
          simp [huniv]
        rw [hnone]
        exact hrev_pw
      | cons u q' =>
        simp only [bfsLoop]
        let fresh := (adjList G π u).filter (fun v ↦ decide (v ∉ visited))
        let visited' := fresh.foldl (fun s v ↦ insert v s) visited
        have hinv' := bfsInv_step_pop hinv
        have hdisj : ∀ x ∈ fresh, x ∉ visited := (bfsStep_visited_card G π visited u).1
        have hcard' : visited'.card = visited.card + fresh.length :=
          (bfsStep_visited_card G π visited u).2.1
        have hle_card : visited'.card ≤ Fintype.card V := Finset.card_le_univ _
        have hdist_step : ∀ {a b : V}, G.Adj a b → G.dist r b ≤ G.dist r a + 1 := by
          intro a b hab
          obtain ⟨p, hp⟩ := (hconn r a).exists_walk_length_eq_dist
          have hle := G.dist_le (p.append (Walk.cons hab Walk.nil))
          simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp] at hle
          exact hle
        -- Key distance fact: every vertex z ∈ fresh has G.dist r z = G.dist r u + 1!
        have hfresh_dist : ∀ z ∈ fresh, G.dist r z = G.dist r u + 1 := by
          intro z hz
          have huz : G.Adj u z := (mem_adjList_iff G π).mp (List.mem_filter.mp hz).1
          have hnz : z ∉ visited := hdisj z hz
          have hle : G.dist r z ≤ G.dist r u + 1 := hdist_step huz
          have hge : G.dist r u + 1 ≤ G.dist r z := by
            obtain ⟨p, hp⟩ := (hconn r z).exists_walk_length_eq_dist
            have hexit : ∀ {a b : V} (w : G.Walk a b), a ∈ visited → b ∉ visited →
                ∃ x ∈ u :: q', G.dist r x + 1 ≤ w.length + G.dist r a := by
              intro a b w
              induction w with
              | nil => intro ha hb; exact (hb ha).elim
              | @cons a c b hac w' ihw =>
                intro ha hb
                by_cases hc : c ∈ visited
                · obtain ⟨x, hx, hlen⟩ := ihw hc hb
                  refine ⟨x, hx, ?_⟩
                  have htri := hdist_step hac
                  simp only [Walk.length_cons]
                  omega
                · have ha_q : a ∈ u :: q' := by
                    rcases List.mem_append.mp ((hinv.mem_visited a).mp ha) with ha_rev | ha_q
                    · exact (hc (hinv.closed a (List.mem_reverse.mp ha_rev) c hac)).elim
                    · exact ha_q
                  exact ⟨a, ha_q, by simp only [Walk.length_cons]; omega⟩
            obtain ⟨x, hx, hlen⟩ := hexit p hr_vis hnz
            have hux : G.dist r u ≤ G.dist r x := by
              rcases List.mem_cons.mp hx with rfl | hxq
              · exact le_rfl
              · exact (List.pairwise_cons.mp hq_pw).1 x hxq
            rw [hp, dist_self] at hlen
            omega
          omega
        apply ih (q' ++ fresh) visited' (u :: revOrder) hinv'
        · simp only [List.length_append, List.length_cons] at hfuel ⊢; omega
        · exact (mem_foldl_insert_iff ..).mpr (Or.inl hr_vis)
        · intro w hw v hv
          rcases List.mem_cons.mp hw with rfl | hw'
          · rcases List.mem_append.mp hv with hvq | hvf
            · exact (List.pairwise_cons.mp hq_pw).1 v hvq
            · rw [hfresh_dist v hvf]; omega
          · rcases List.mem_append.mp hv with hvq | hvf
            · exact hrev_q w hw' v (List.mem_cons_of_mem u hvq)
            · have := hrev_q w hw' u (List.mem_cons_self ..)
              rw [hfresh_dist v hvf]; omega
        · rw [List.pairwise_append]
          refine ⟨(List.pairwise_cons.mp hq_pw).2, ?_, ?_⟩
          · rw [List.pairwise_iff_getElem]
            intro a b ha hb _
            rw [hfresh_dist _ (List.getElem_mem ha), hfresh_dist _ (List.getElem_mem hb)]
          · intro a ha b hb
            rw [hfresh_dist b hb]
            exact hq_diff u (List.mem_cons_self ..) a (List.mem_cons_of_mem u ha)
        · rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hrev_pw, by simp, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton.mp hb]
          exact hrev_q a (List.mem_reverse.mp ha) u (List.mem_cons_self ..)
        · intro a ha b hb
          rcases List.mem_append.mp ha with haq | haf <;>
            rcases List.mem_append.mp hb with hbq | hbf
          · exact hq_diff a (List.mem_cons_of_mem u haq) b (List.mem_cons_of_mem u hbq)
          · have := (List.pairwise_cons.mp hq_pw).1 a haq
            rw [hfresh_dist b hbf]; omega
          · have := hq_diff u (List.mem_cons_self ..) b (List.mem_cons_of_mem u hbq)
            rw [hfresh_dist a haf]; omega
          · rw [hfresh_dist a haf, hfresh_dist b hbf]; omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hpw : (bfsFromList G π r).Pairwise (fun a b ↦ G.dist r a ≤ G.dist r b) :=
    hdist_inv (2 * Fintype.card V + 1) [r] {r} [] (bfsInv_init_from G π r)
      (by simp; omega) (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i.val j.val
      (by rw [length_bfsFromList]; exact i.isLt) (by rw [length_bfsFromList]; exact j.isLt) hlt

/-- A vertex ordering `τ` is a BFS ordering of `G` if it is realized by `bfsEquiv G π` for some
static vertex priority ordering `π`. -/
def IsBFSOrdering (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, τ = bfsEquiv G π

/-- A vertex ordering `τ` is a `maxBFS` ordering of `G` (`main.tex:115`) if it is realized by
`bfsEquiv G π` for some non-increasing degree ordering `π`. -/
def IsMaxBFSOrdering (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = bfsEquiv G π

/-- A vertex ordering `τ` is a `minBFS` ordering of `G` (`main.tex:115`) if it is realized by
`bfsEquiv G π` for some non-decreasing degree ordering `π`. -/
def IsMinBFSOrdering (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = bfsEquiv G π

/-- A vertex ordering `τ` is a `maxBFS` ordering of `G` starting at `r`. -/
def IsMaxBFSOrderingFrom (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = bfsFromEquiv G π r

/-- A vertex ordering `τ` is a `minBFS` ordering of `G` starting at `r` (`main.tex:750`). -/
def IsMinBFSOrderingFrom (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = bfsFromEquiv G π r

theorem isBFSOrdering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsBFSOrdering G τ ↔ ∃ π : Fin (Fintype.card V) ≃ V, τ = bfsEquiv G π := Iff.rfl

theorem isMaxBFSOrdering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMaxBFSOrdering G τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = bfsEquiv G π := Iff.rfl

theorem isMinBFSOrdering_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMinBFSOrdering G τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = bfsEquiv G π := Iff.rfl

theorem isMaxBFSOrderingFrom_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMaxBFSOrderingFrom G r τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = bfsFromEquiv G π r := Iff.rfl

theorem isMinBFSOrderingFrom_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMinBFSOrderingFrom G r τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = bfsFromEquiv G π r := Iff.rfl

/-- **Proposition 1 (BFS half)** (`\label{fourpoint}`, `main.tex:161-163`, Corneil–Krueger 2008):
an ordering `τ` is a BFS ordering of `G` if and only if for all `a < b < c`, whenever `ac ∈ E`
and `ab ∉ E`, there exists `d < a` with `db ∈ E`. -/
theorem isBFSOrdering_iff_fourPoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) :
    IsBFSOrdering G τ ↔
      ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
        G.Adj (τ i) (τ k) → ¬ G.Adj (τ i) (τ j) →
        ∃ d : Fin (Fintype.card V), d < i ∧ G.Adj (τ d) (τ j) := by
  constructor
  · rintro ⟨π, rfl⟩
    exact bfsEquiv_fourPoint G π
  · intro h4
    exact ⟨τ, (bfsEquiv_of_fourPoint G τ h4).symm⟩

/-- Corollary of **Proposition 6** (`main.tex:666`): every ordering avoiding the two interval
patterns of Figure 6 is a BFS ordering. -/
theorem isBFSOrdering_of_avoidsIntervalPatterns (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) (h : AvoidsIntervalPatterns G τ) :
    IsBFSOrdering G τ :=
  (isBFSOrdering_iff_fourPoint G τ).mpr fun _ _ _ hij hjk hik hnij ↦
    (satisfiesPhiP_iff.mp (satisfiesPhiP_of_avoidsIntervalPatterns h
      (fun G σ i j _ ↦ ∃ d, d < i ∧ G.Adj (σ d) (σ j)))) hij hjk hik hnij

/-- Complement duality for `minBFS` (**Remark 1**, `\label{complement}`, `main.tex:165-168`):
a `minBFS` ordering of `Gᶜ` is a BFS ordering of `Gᶜ` guided by a non-increasing degree ordering
of `G`. -/
theorem isMinBFSOrdering_compl_iff_exists_nonIncreasingDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (τ : Fin (Fintype.card V) ≃ V) :
    IsMinBFSOrdering Gᶜ τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = bfsEquiv Gᶜ π := by
  simp only [IsMinBFSOrdering, isNonDecreasingDegree_compl_iff]

end BfsSearch

end Papers.arxiv_2605_02387
