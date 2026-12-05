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


public import Papers.arxiv_2605_02387.BfsSearch

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Stack-Based Depth-First Search and Four-Point Characterization

Linear-time stack-based DFS (`dfsList`, `dfsEquiv`, `dfsFromList`, `dfsFromEquiv`), step bounds
(`dfsSteps_le`, `dfsFromSteps_le`), and the DFS half of **Proposition 1** (`\label{fourpoint}`,
`main.tex:161-163`, Corneil–Krueger 2008).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section DfsSearch

variable {V : Type*} [DecidableEq V]

/-- Iterative linear-time stack-based DFS loop using static adjacency lists `adj` and
component-start priority list `roots`. Each stack frame `(u, vs)` tracks vertex `u` and its
remaining unscanned neighbors `vs`. -/
@[expose] def dfsLoop (adj : V → List V) (roots : List V) :
    ℕ → List (V × List V) → Finset V → List V → List V
  | 0, _, _, revOrder => revOrder.reverse
  | fuel + 1, [], visited, revOrder =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => revOrder.reverse
    | some r => dfsLoop adj roots fuel [(r, adj r)] (insert r visited) (r :: revOrder)
  | fuel + 1, (_, []) :: stack, visited, revOrder =>
    dfsLoop adj roots fuel stack visited revOrder
  | fuel + 1, (u, v :: vs) :: stack, visited, revOrder =>
    if v ∈ visited then
      dfsLoop adj roots fuel ((u, vs) :: stack) visited revOrder
    else
      dfsLoop adj roots fuel ((v, adj v) :: (u, vs) :: stack) (insert v visited) (v :: revOrder)

theorem dfsLoop_nil (adj : V → List V) (roots : List V) (fuel : ℕ) (visited : Finset V)
    (revOrder : List V) :
    dfsLoop adj roots (fuel + 1) [] visited revOrder =
      match roots.find? (fun v ↦ decide (v ∉ visited)) with
      | none => revOrder.reverse
      | some r => dfsLoop adj roots fuel [(r, adj r)] (insert r visited) (r :: revOrder) := rfl

theorem dfsLoop_cons_nil (adj : V → List V) (roots : List V) (fuel : ℕ) (u : V)
    (stack : List (V × List V)) (visited : Finset V) (revOrder : List V) :
    dfsLoop adj roots (fuel + 1) ((u, []) :: stack) visited revOrder =
      dfsLoop adj roots fuel stack visited revOrder := rfl

theorem dfsLoop_cons_cons (adj : V → List V) (roots : List V) (fuel : ℕ) (u v : V) (vs : List V)
    (stack : List (V × List V)) (visited : Finset V) (revOrder : List V) :
    dfsLoop adj roots (fuel + 1) ((u, v :: vs) :: stack) visited revOrder =
      if v ∈ visited then
        dfsLoop adj roots fuel ((u, vs) :: stack) visited revOrder
      else
        dfsLoop adj roots fuel ((v, adj v) :: (u, vs) :: stack) (insert v visited)
          (v :: revOrder) := rfl

/-- Work (step) counter for `dfsLoop`: counts `1` per stack operation or adjacency-list entry
inspection. -/
@[expose] def dfsLoopSteps (adj : V → List V) (roots : List V) :
    ℕ → List (V × List V) → Finset V → ℕ
  | 0, _, _ => 0
  | fuel + 1, [], visited =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => 1
    | some r => 1 + dfsLoopSteps adj roots fuel [(r, adj r)] (insert r visited)
  | fuel + 1, (_, []) :: stack, visited =>
    1 + dfsLoopSteps adj roots fuel stack visited
  | fuel + 1, (u, v :: vs) :: stack, visited =>
    if v ∈ visited then
      1 + dfsLoopSteps adj roots fuel ((u, vs) :: stack) visited
    else
      1 + dfsLoopSteps adj roots fuel ((v, adj v) :: (u, vs) :: stack) (insert v visited)

/-- Full DFS visiting order list of `G` under static priority ordering `π`. -/
@[expose] def dfsList [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : List V :=
  dfsLoop (adjList G π) (priorityList π)
    (2 * Fintype.card V + 2 * G.edgeFinset.card + 2) [] ∅ []

/-- DFS visiting order list of `G` starting from vertex `r` under static priority ordering `π`. -/
@[expose] def dfsFromList [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : List V :=
  dfsLoop (adjList G π) (priorityList π)
    (2 * Fintype.card V + 2 * G.edgeFinset.card + 2) [(r, adjList G π r)] {r} [r]

/-- Total work (step count) of `dfsList G π`. -/
@[expose] def dfsSteps [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : ℕ :=
  dfsLoopSteps (adjList G π) (priorityList π)
    (2 * Fintype.card V + 2 * G.edgeFinset.card + 2) [] ∅

/-- Total work (step count) of `dfsFromList G π r`. -/
@[expose] def dfsFromSteps [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) : ℕ :=
  dfsLoopSteps (adjList G π) (priorityList π)
    (2 * Fintype.card V + 2 * G.edgeFinset.card + 2) [(r, adjList G π r)] {r}

/-- Sum of remaining adjacency-list lengths on a DFS stack. -/
private def stackRemLen (stack : List (V × List V)) : ℕ :=
  (stack.map (fun p ↦ p.2.length)).sum

/-- Invariant tracked through every iteration of `dfsLoop`. -/
private structure DfsInv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (exempt : Option V)
    (stack : List (V × List V)) (visited : Finset V) (revOrder : List V) : Prop where
  nodup : revOrder.reverse.Nodup
  mem_visited : ∀ v, v ∈ visited ↔ v ∈ revOrder.reverse
  stack_mem : ∀ p ∈ stack, p.1 ∈ visited
  stack_sub : ∀ p ∈ stack, p.2.Sublist (adjList G π p.1)
  stack_rem : ∀ p ∈ stack, ∀ w, G.Adj p.1 w → w ∈ visited ∨ w ∈ p.2
  stack_order : (stack.map Prod.fst).Pairwise
    (fun a b ↦ revOrder.reverse.idxOf b < revOrder.reverse.idxOf a)
  stack_desc : ∀ x ∈ stack.map Prod.fst, ∀ y ∈ revOrder.reverse,
    revOrder.reverse.idxOf x < revOrder.reverse.idxOf y → ¬ G.Adj x y →
    ∃ d ∈ revOrder.reverse,
      revOrder.reverse.idxOf x < revOrder.reverse.idxOf d ∧
      revOrder.reverse.idxOf d < revOrder.reverse.idxOf y ∧ G.Adj d y
  popped_closed : ∀ u ∈ visited, u ∉ stack.map Prod.fst → ∀ w, G.Adj u w → w ∈ visited
  fourPoint : ∀ x y z, x ∈ revOrder.reverse → y ∈ revOrder.reverse → z ∈ revOrder.reverse →
    revOrder.reverse.idxOf x < revOrder.reverse.idxOf y →
    revOrder.reverse.idxOf y < revOrder.reverse.idxOf z →
    G.Adj x z → ¬ G.Adj x y →
    ∃ d ∈ revOrder.reverse,
      revOrder.reverse.idxOf x < revOrder.reverse.idxOf d ∧
      revOrder.reverse.idxOf d < revOrder.reverse.idxOf y ∧ G.Adj d y
  rootPriority : ∀ r ∈ revOrder.reverse, exempt ≠ some r →
    (∀ d ∈ revOrder.reverse, revOrder.reverse.idxOf d < revOrder.reverse.idxOf r → ¬ G.Adj d r) →
    (∀ w, w ∉ visited → π.symm r ≤ π.symm w) ∧
    (∀ w ∈ revOrder.reverse,
      revOrder.reverse.idxOf r ≤ revOrder.reverse.idxOf w → π.symm r ≤ π.symm w)
  parentPriority : ∀ b x, b ∈ revOrder.reverse → x ∈ revOrder.reverse →
    revOrder.reverse.idxOf b < revOrder.reverse.idxOf x → G.Adj b x →
    (∀ d ∈ revOrder.reverse,
      revOrder.reverse.idxOf b < revOrder.reverse.idxOf d →
      revOrder.reverse.idxOf d < revOrder.reverse.idxOf x → ¬ G.Adj d x) →
    (∀ w, w ∉ visited → G.Adj b w → π.symm x ≤ π.symm w) ∧
    (∀ y ∈ revOrder.reverse,
      revOrder.reverse.idxOf x < revOrder.reverse.idxOf y → G.Adj b y → π.symm x ≤ π.symm y)

private lemma dfsInv_init {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    DfsInv G π none [] ∅ [] where
  nodup := by simp
  mem_visited := by simp
  stack_mem := by simp
  stack_sub := by simp
  stack_rem := by simp
  stack_order := by simp
  stack_desc := by simp
  popped_closed := by simp
  fourPoint := by simp
  rootPriority := by simp
  parentPriority := by simp

private lemma dfsInv_init_from {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (r : V) :
    DfsInv G π (some r) [(r, adjList G π r)] {r} [r] where
  nodup := by simp
  mem_visited := by simp
  stack_mem := by simp
  stack_sub := by simp
  stack_rem := by
    intro p hp w hw
    simp only [List.mem_singleton] at hp
    subst hp
    exact Or.inr ((mem_adjList_iff G π).mpr hw)
  stack_order := by simp
  stack_desc := by
    intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton] at hy
    subst hx; subst hy; omega
  popped_closed := by simp
  fourPoint := by
    intro x y z hx hy hz hxy
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton] at hx hy hz
    subst hx; subst hy; omega
  rootPriority := by
    intro a ha hex _
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton] at ha
    exact (hex (congrArg some ha.symm)).elim
  parentPriority := by
    intro b x hb hx hbx
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton] at hb hx
    subst hb; subst hx; omega

private lemma dfsInv_step_root {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {visited : Finset V} {revOrder : List V}
    (h : DfsInv G π exempt [] visited revOrder) {r : V}
    (hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) = some r) :
    DfsInv G π exempt [(r, adjList G π r)] (insert r visited) (r :: revOrder) := by
  have hr : r ∉ visited := by simpa using List.find?_some hfind
  have hr_notMem : r ∉ revOrder.reverse := fun hm ↦ hr ((h.mem_visited r).mpr hm)
  have hrev_eq : (r :: revOrder).reverse = revOrder.reverse ++ [r] := List.reverse_cons
  have hpref : revOrder.reverse <+: revOrder.reverse ++ [r] := List.prefix_append _ _
  have hno_adj_old : ∀ u ∈ revOrder.reverse, ¬ G.Adj u r := fun u hu hur ↦
    hr (h.popped_closed u ((h.mem_visited u).mpr hu) (by simp) r hur)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrev_eq, List.nodup_append]
    exact ⟨h.nodup, List.nodup_singleton r, fun a ha b hb hEq ↦ by
      rw [List.mem_singleton.mp hb] at hEq; exact hr_notMem (hEq ▸ ha)⟩
  · intro v
    rw [hrev_eq, Finset.mem_insert, List.mem_append, List.mem_singleton, h.mem_visited, or_comm]
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact Finset.mem_insert_self ..
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact List.Sublist.refl _
  · intro p hp w hw
    simp only [List.mem_singleton] at hp; subst hp
    exact Or.inr ((mem_adjList_iff G π).mpr hw)
  · simp
  · intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
    subst hx
    rw [hrev_eq] at hy hxy
    rcases List.mem_append.mp hy with hy_old | hy_r
    · exfalso
      have := idxOf_lt_of_isPrefix_mem_notMem hpref hy_old (List.mem_append_right _ (by simp))
        hr_notMem
      omega
    · rw [List.mem_singleton.mp hy_r] at hxy; omega
  · intro u hu hnot w hw
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp at hnot
    · exact Finset.mem_insert_of_mem (h.popped_closed u hu' (by simp) w hw)
  · intro x y z hx hy hz hxy hyz hxz hnxy
    rw [hrev_eq] at hx hy hz hxy hyz ⊢
    rcases List.mem_append.mp hz with hz_old | hz_r
    · have hx_old : x ∈ revOrder.reverse := by
        rcases List.mem_append.mp hx with hx' | hx_r
        · exact hx'
        · rw [List.mem_singleton.mp hx_r] at hxy
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_old (List.mem_append_right _ (by simp))
            hr_notMem
          omega
      have hy_old : y ∈ revOrder.reverse := by
        rcases List.mem_append.mp hy with hy' | hy_r
        · exact hy'
        · rw [List.mem_singleton.mp hy_r] at hyz
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_old (List.mem_append_right _ (by simp))
            hr_notMem
          omega
      have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      have hyz' : revOrder.reverse.idxOf y < revOrder.reverse.idxOf z := by
        rwa [idxOf_eq_of_isPrefix hpref hy_old, idxOf_eq_of_isPrefix hpref hz_old] at hyz
      obtain ⟨d, hd, hxd, hdy, hadj⟩ := h.fourPoint x y z hx_old hy_old hz_old hxy' hyz' hxz hnxy
      refine ⟨d, List.mem_append_left _ hd, ?_, ?_, hadj⟩
      · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hd]
      · rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hy_old]
    · exfalso
      rw [List.mem_singleton.mp hz_r] at hxz hyz
      rcases List.mem_append.mp hx with hx_old | hx_r
      · exact hno_adj_old x hx_old hxz
      · rw [List.mem_singleton.mp hx_r] at hxy; omega
  · intro a ha hex hno
    rw [hrev_eq] at ha hno ⊢
    rcases List.mem_append.mp ha with ha_old | ha_r
    · have hno' : ∀ d ∈ revOrder.reverse,
          revOrder.reverse.idxOf d < revOrder.reverse.idxOf a → ¬ G.Adj d a := fun d hd hda ↦
        hno d (List.mem_append_left _ hd)
          (by rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref ha_old])
      have ⟨h1, h2⟩ := h.rootPriority a ha_old hex hno'
      refine ⟨fun w hw ↦ h1 w (fun hm ↦ hw (Finset.mem_insert_of_mem hm)), fun w hw haw ↦ ?_⟩
      rcases List.mem_append.mp hw with hw_old | hw_r
      · apply h2 w hw_old
        rwa [idxOf_eq_of_isPrefix hpref ha_old, idxOf_eq_of_isPrefix hpref hw_old] at haw
      · rw [List.mem_singleton.mp hw_r]; exact h1 r hr
    · rw [List.mem_singleton.mp ha_r]
      refine ⟨fun w hw ↦ ?_, fun w hw hrw ↦ ?_⟩
      · have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
        exact priority_le_of_find?_eq_some (List.Sublist.refl _) hfind (mem_priorityList π w)
          (by simp [hw'])
      · rcases List.mem_append.mp hw with hw_old | hw_r
        · exfalso
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hw_old (List.mem_append_right _ (by simp))
            hr_notMem
          omega
        · rw [List.mem_singleton.mp hw_r]
  · intro b x hb hx hbx hba hno
    rw [hrev_eq] at hb hx hbx hno ⊢
    rcases List.mem_append.mp hx with hx_old | hx_r
    · have hb_old : b ∈ revOrder.reverse := by
        rcases List.mem_append.mp hb with hb' | hb_r
        · exact hb'
        · rw [List.mem_singleton.mp hb_r] at hbx
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hx_old (List.mem_append_right _ (by simp))
            hr_notMem
          omega
      have hbx' : revOrder.reverse.idxOf b < revOrder.reverse.idxOf x := by
        rwa [idxOf_eq_of_isPrefix hpref hb_old, idxOf_eq_of_isPrefix hpref hx_old] at hbx
      have hno' : ∀ d ∈ revOrder.reverse,
          revOrder.reverse.idxOf b < revOrder.reverse.idxOf d →
          revOrder.reverse.idxOf d < revOrder.reverse.idxOf x → ¬ G.Adj d x := fun d hd hbd hdx ↦
        hno d (List.mem_append_left _ hd)
          (by rwa [idxOf_eq_of_isPrefix hpref hb_old, idxOf_eq_of_isPrefix hpref hd])
          (by rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hx_old])
      have ⟨h1, h2⟩ := h.parentPriority b x hb_old hx_old hbx' hba hno'
      refine ⟨fun w hw hbw ↦ h1 w (fun hm ↦ hw (Finset.mem_insert_of_mem hm)) hbw,
        fun y hy hxy hby ↦ ?_⟩
      rcases List.mem_append.mp hy with hy_old | hy_r
      · apply h2 y hy_old
        · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
        · exact hby
      · rw [List.mem_singleton.mp hy_r] at hby
        exact (hno_adj_old b hb_old hby).elim
    · exfalso
      rw [List.mem_singleton.mp hx_r] at hba hbx
      rcases List.mem_append.mp hb with hb_old | hb_r
      · exact hno_adj_old b hb_old hba
      · rw [List.mem_singleton.mp hb_r] at hbx; omega

private lemma dfsInv_step_pop {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {u : V} {stack : List (V × List V)}
    {visited : Finset V} {revOrder : List V}
    (h : DfsInv G π exempt ((u, []) :: stack) visited revOrder) :
    DfsInv G π exempt stack visited revOrder where
  nodup := h.nodup
  mem_visited := h.mem_visited
  stack_mem p hp := h.stack_mem p (List.mem_cons_of_mem _ hp)
  stack_sub p hp := h.stack_sub p (List.mem_cons_of_mem _ hp)
  stack_rem p hp := h.stack_rem p (List.mem_cons_of_mem _ hp)
  stack_order := (List.pairwise_cons.mp h.stack_order).2
  stack_desc x hx := h.stack_desc x (List.mem_cons_of_mem u hx)
  popped_closed x hx hnot w hw := by
    by_cases hxu : x = u
    · subst hxu
      rcases h.stack_rem (x, []) (List.mem_cons_self ..) w hw with hvw | hnil
      · exact hvw
      · simp at hnil
    · exact h.popped_closed x hx (by simp [hxu, hnot]) w hw
  fourPoint := h.fourPoint
  rootPriority := h.rootPriority
  parentPriority := h.parentPriority

private lemma dfsInv_step_skip {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {u v : V} {vs : List V}
    {stack : List (V × List V)} {visited : Finset V} {revOrder : List V}
    (h : DfsInv G π exempt ((u, v :: vs) :: stack) visited revOrder) (hv : v ∈ visited) :
    DfsInv G π exempt ((u, vs) :: stack) visited revOrder where
  nodup := h.nodup
  mem_visited := h.mem_visited
  stack_mem p hp := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.stack_mem (u, v :: vs) (List.mem_cons_self ..)
    · exact h.stack_mem p (List.mem_cons_of_mem _ hp')
  stack_sub p hp := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (List.sublist_cons_self v vs).trans (h.stack_sub (u, v :: vs) (List.mem_cons_self ..))
    · exact h.stack_sub p (List.mem_cons_of_mem _ hp')
  stack_rem p hp w hw := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases h.stack_rem (u, v :: vs) (List.mem_cons_self ..) w hw with hvw | hmem
      · exact Or.inl hvw
      · rcases List.mem_cons.mp hmem with rfl | hvs
        · exact Or.inl hv
        · exact Or.inr hvs
    · exact h.stack_rem p (List.mem_cons_of_mem _ hp') w hw
  stack_order := h.stack_order
  stack_desc := h.stack_desc
  popped_closed := h.popped_closed
  fourPoint := h.fourPoint
  rootPriority := h.rootPriority
  parentPriority := h.parentPriority

private lemma dfsInv_step_push {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} {exempt : Option V} {u v : V} {vs : List V}
    {stack : List (V × List V)} {visited : Finset V} {revOrder : List V}
    (h : DfsInv G π exempt ((u, v :: vs) :: stack) visited revOrder) (hnv : v ∉ visited) :
    DfsInv G π exempt ((v, adjList G π v) :: (u, vs) :: stack) (insert v visited)
      (v :: revOrder) := by
  have hv_notMem : v ∉ revOrder.reverse := fun hm ↦ hnv ((h.mem_visited v).mpr hm)
  have hrev_eq : (v :: revOrder).reverse = revOrder.reverse ++ [v] := List.reverse_cons
  have hpref : revOrder.reverse <+: revOrder.reverse ++ [v] := List.prefix_append _ _
  have huv : G.Adj u v :=
    (mem_adjList_iff G π).mp ((h.stack_sub (u, v :: vs) (List.mem_cons_self ..)).subset
      (List.mem_cons_self ..))
  have hu_vis : u ∈ visited := h.stack_mem (u, v :: vs) (List.mem_cons_self ..)
  have hu_old : u ∈ revOrder.reverse := (h.mem_visited u).mp hu_vis
  have hstack_le_u : ∀ x ∈ ((u, v :: vs) :: stack).map Prod.fst,
      revOrder.reverse.idxOf x ≤ revOrder.reverse.idxOf u := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp h.stack_order).1 x hx')
  have hnbr_on_stack : ∀ x ∈ revOrder.reverse, G.Adj x v →
      x ∈ ((u, v :: vs) :: stack).map Prod.fst := by
    intro x hx hxv
    by_contra hnot
    exact hnv (h.popped_closed x ((h.mem_visited x).mpr hx) hnot v hxv)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrev_eq, List.nodup_append]
    exact ⟨h.nodup, List.nodup_singleton v, fun a ha b hb hEq ↦ by
      rw [List.mem_singleton.mp hb] at hEq; exact hv_notMem (hEq ▸ ha)⟩
  · intro x
    rw [hrev_eq, Finset.mem_insert, List.mem_append, List.mem_singleton, h.mem_visited, or_comm]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact Finset.mem_insert_self ..
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact Finset.mem_insert_of_mem hu_vis
      · exact Finset.mem_insert_of_mem (h.stack_mem p (List.mem_cons_of_mem _ hp2))
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact List.Sublist.refl _
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact (List.sublist_cons_self v vs).trans (h.stack_sub (u, v :: vs) (List.mem_cons_self ..))
      · exact h.stack_sub p (List.mem_cons_of_mem _ hp2)
  · intro p hp w hw
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact Or.inr ((mem_adjList_iff G π).mpr hw)
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · rcases h.stack_rem (u, v :: vs) (List.mem_cons_self ..) w hw with hvw | hmem
        · exact Or.inl (Finset.mem_insert_of_mem hvw)
        · rcases List.mem_cons.mp hmem with rfl | hvs
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr hvs
      · rcases h.stack_rem p (List.mem_cons_of_mem _ hp2) w hw with hvw | hmem
        · exact Or.inl (Finset.mem_insert_of_mem hvw)
        · exact Or.inr hmem
  · rw [hrev_eq]
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · have hb_vis : b ∈ visited := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hu_vis
        · rcases List.mem_map.mp hb' with ⟨p, hp, rfl⟩
          exact h.stack_mem p (List.mem_cons_of_mem _ hp)
      exact idxOf_lt_of_isPrefix_mem_notMem hpref ((h.mem_visited b).mp hb_vis)
        (List.mem_append_right _ (by simp)) hv_notMem
    · have hord := h.stack_order
      have hpw_conv : ∀ l : List V, (∀ x ∈ l, x ∈ revOrder.reverse) →
          l.Pairwise (fun a b ↦ revOrder.reverse.idxOf b < revOrder.reverse.idxOf a) →
          l.Pairwise (fun a b ↦ (revOrder.reverse ++ [v]).idxOf b <
            (revOrder.reverse ++ [v]).idxOf a) := by
        intro l hl hpw
        induction hpw with
        | nil => simp
        | @cons a t hat _ iht =>
          rw [List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, iht (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))⟩
          rw [idxOf_eq_of_isPrefix hpref (hl b (List.mem_cons_of_mem a hb)),
            idxOf_eq_of_isPrefix hpref (hl a (List.mem_cons_self ..))]
          exact hat b hb
      have hpw := hpw_conv (u :: stack.map Prod.fst) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu_old
        · rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
          exact (h.mem_visited p.1).mp (h.stack_mem p (List.mem_cons_of_mem _ hp))) hord
      exact List.pairwise_cons.mp hpw
  · intro x hx y hy hxy hnxy
    rw [hrev_eq] at hy hxy ⊢
    rcases List.mem_cons.mp hx with rfl | hx_old_st
    · exfalso
      rcases List.mem_append.mp hy with hy_old | hy_v
      · have := idxOf_lt_of_isPrefix_mem_notMem hpref hy_old (List.mem_append_right _ (by simp))
          hv_notMem
        omega
      · rw [List.mem_singleton.mp hy_v] at hxy; omega
    · have hx_old : x ∈ revOrder.reverse := by
        rcases List.mem_cons.mp hx_old_st with rfl | hx'
        · exact hu_old
        · rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
          exact (h.mem_visited p.1).mp (h.stack_mem p (List.mem_cons_of_mem _ hp))
      rcases List.mem_append.mp hy with hy_old | hy_v
      · have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
          rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
        obtain ⟨d, hd, hxd, hdy, hadj⟩ := h.stack_desc x hx_old_st y hy_old hxy' hnxy
        refine ⟨d, List.mem_append_left _ hd, ?_, ?_, hadj⟩
        · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hd]
        · rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hy_old]
      · rw [List.mem_singleton.mp hy_v] at hnxy ⊢
        have hxu : x ≠ u := fun hEq ↦ hnxy (hEq ▸ huv)
        have hlt_xu : revOrder.reverse.idxOf x < revOrder.reverse.idxOf u := by
          rcases List.mem_cons.mp hx_old_st with rfl | hx'
          · exact (hxu rfl).elim
          · exact (List.pairwise_cons.mp h.stack_order).1 x hx'
        refine ⟨u, List.mem_append_left _ hu_old, ?_, ?_, huv⟩
        · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hu_old]
        · exact idxOf_lt_of_isPrefix_mem_notMem hpref hu_old (List.mem_append_right _ (by simp))
            hv_notMem
  · intro x hx hnot w hw
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp at hnot
    · exact Finset.mem_insert_of_mem (h.popped_closed x hx' (by
        intro hm; apply hnot; exact List.mem_cons_of_mem v hm) w hw)
  · intro x y z hx hy hz hxy hyz hxz hnxy
    rw [hrev_eq] at hx hy hz hxy hyz ⊢
    rcases List.mem_append.mp hz with hz_old | hz_v
    · have hx_old : x ∈ revOrder.reverse := by
        rcases List.mem_append.mp hx with hx' | hx_v
        · exact hx'
        · rw [List.mem_singleton.mp hx_v] at hxy
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_old (List.mem_append_right _ (by simp))
            hv_notMem
          omega
      have hy_old : y ∈ revOrder.reverse := by
        rcases List.mem_append.mp hy with hy' | hy_v
        · exact hy'
        · rw [List.mem_singleton.mp hy_v] at hyz
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hz_old (List.mem_append_right _ (by simp))
            hv_notMem
          omega
      have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      have hyz' : revOrder.reverse.idxOf y < revOrder.reverse.idxOf z := by
        rwa [idxOf_eq_of_isPrefix hpref hy_old, idxOf_eq_of_isPrefix hpref hz_old] at hyz
      obtain ⟨d, hd, hxd, hdy, hadj⟩ := h.fourPoint x y z hx_old hy_old hz_old hxy' hyz' hxz hnxy
      refine ⟨d, List.mem_append_left _ hd, ?_, ?_, hadj⟩
      · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hd]
      · rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hy_old]
    · rw [List.mem_singleton.mp hz_v] at hxz hyz
      have hx_old : x ∈ revOrder.reverse := by
        rcases List.mem_append.mp hx with hx' | hx_v
        · exact hx'
        · rw [List.mem_singleton.mp hx_v] at hxz; exact (G.loopless.irrefl v hxz).elim
      have hy_old : y ∈ revOrder.reverse := by
        rcases List.mem_append.mp hy with hy' | hy_v
        · exact hy'
        · rw [List.mem_singleton.mp hy_v] at hyz; omega
      have hxy' : revOrder.reverse.idxOf x < revOrder.reverse.idxOf y := by
        rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
      obtain ⟨d, hd, hxd, hdy, hadj⟩ :=
        h.stack_desc x (hnbr_on_stack x hx_old hxz) y hy_old hxy' hnxy
      refine ⟨d, List.mem_append_left _ hd, ?_, ?_, hadj⟩
      · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hd]
      · rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hy_old]
  · intro a ha hex hno
    rw [hrev_eq] at ha hno ⊢
    rcases List.mem_append.mp ha with ha_old | ha_v
    · have hno' : ∀ d ∈ revOrder.reverse,
          revOrder.reverse.idxOf d < revOrder.reverse.idxOf a → ¬ G.Adj d a := fun d hd hda ↦
        hno d (List.mem_append_left _ hd)
          (by rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref ha_old])
      have ⟨h1, h2⟩ := h.rootPriority a ha_old hex hno'
      refine ⟨fun w hw ↦ h1 w (fun hm ↦ hw (Finset.mem_insert_of_mem hm)), fun w hw haw ↦ ?_⟩
      rcases List.mem_append.mp hw with hw_old | hw_v
      · apply h2 w hw_old
        rwa [idxOf_eq_of_isPrefix hpref ha_old, idxOf_eq_of_isPrefix hpref hw_old] at haw
      · rw [List.mem_singleton.mp hw_v]; exact h1 v hnv
    · exfalso
      rw [List.mem_singleton.mp ha_v] at hno
      exact hno u (List.mem_append_left _ hu_old)
        (idxOf_lt_of_isPrefix_mem_notMem hpref hu_old (List.mem_append_right _ (by simp)) hv_notMem)
        huv
  · intro b x hb hx hbx hba hno
    rw [hrev_eq] at hb hx hbx hno ⊢
    rcases List.mem_append.mp hx with hx_old | hx_v
    · have hb_old : b ∈ revOrder.reverse := by
        rcases List.mem_append.mp hb with hb' | hb_v
        · exact hb'
        · rw [List.mem_singleton.mp hb_v] at hbx
          have := idxOf_lt_of_isPrefix_mem_notMem hpref hx_old (List.mem_append_right _ (by simp))
            hv_notMem
          omega
      have hbx' : revOrder.reverse.idxOf b < revOrder.reverse.idxOf x := by
        rwa [idxOf_eq_of_isPrefix hpref hb_old, idxOf_eq_of_isPrefix hpref hx_old] at hbx
      have hno' : ∀ d ∈ revOrder.reverse,
          revOrder.reverse.idxOf b < revOrder.reverse.idxOf d →
          revOrder.reverse.idxOf d < revOrder.reverse.idxOf x → ¬ G.Adj d x := fun d hd hbd hdx ↦
        hno d (List.mem_append_left _ hd)
          (by rwa [idxOf_eq_of_isPrefix hpref hb_old, idxOf_eq_of_isPrefix hpref hd])
          (by rwa [idxOf_eq_of_isPrefix hpref hd, idxOf_eq_of_isPrefix hpref hx_old])
      have ⟨h1, h2⟩ := h.parentPriority b x hb_old hx_old hbx' hba hno'
      refine ⟨fun w hw hbw ↦ h1 w (fun hm ↦ hw (Finset.mem_insert_of_mem hm)) hbw,
        fun y hy hxy hby ↦ ?_⟩
      rcases List.mem_append.mp hy with hy_old | hy_v
      · apply h2 y hy_old
        · rwa [idxOf_eq_of_isPrefix hpref hx_old, idxOf_eq_of_isPrefix hpref hy_old] at hxy
        · exact hby
      · rw [List.mem_singleton.mp hy_v] at hby ⊢
        exact h1 v hnv hby
    · -- x = v: b is the LAST neighbor of v before v, so b MUST equal u!
      rw [List.mem_singleton.mp hx_v] at hba hno hbx ⊢
      have hb_old : b ∈ revOrder.reverse := by
        rcases List.mem_append.mp hb with hb' | hb_v
        · exact hb'
        · rw [List.mem_singleton.mp hb_v] at hbx; omega
      have hbu : b = u := by
        have hle : revOrder.reverse.idxOf b ≤ revOrder.reverse.idxOf u :=
          hstack_le_u b (hnbr_on_stack b hb_old hba)
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hb_lt := List.idxOf_lt_length_of_mem hb_old
          have hu_lt := List.idxOf_lt_length_of_mem hu_old
          have : revOrder.reverse[revOrder.reverse.idxOf b]'hb_lt =
              revOrder.reverse[revOrder.reverse.idxOf u]'hu_lt := by simp [heq]
          simpa using this
        · exfalso
          exact hno u (List.mem_append_left _ hu_old)
            (by rwa [idxOf_eq_of_isPrefix hpref hb_old, idxOf_eq_of_isPrefix hpref hu_old])
            (idxOf_lt_of_isPrefix_mem_notMem hpref hu_old (List.mem_append_right _ (by simp))
              hv_notMem) huv
      subst hbu
      refine ⟨fun w hw hub ↦ ?_, fun y hy hvy _ ↦ ?_⟩
      · have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
        have hmem_vvs : w ∈ v :: vs :=
          (h.stack_rem (b, v :: vs) (List.mem_cons_self ..) w hub).resolve_left hw'
        rcases List.mem_cons.mp hmem_vvs with rfl | hw_vs
        · exact le_rfl
        · have hsub_all : (v :: vs).Sublist (priorityList π) :=
            (h.stack_sub (b, v :: vs) (List.mem_cons_self ..)).trans List.filter_sublist
          have hidx_v : (v :: vs).idxOf v = 0 := List.idxOf_cons_self
          have hidx_w : 0 < (v :: vs).idxOf w := by
            have hne : w ≠ v := fun heq ↦ hw (heq ▸ Finset.mem_insert_self ..)
            rw [List.idxOf_cons_ne _ hne.symm]
            omega
          exact le_of_lt (priority_lt_of_sublist_idxOf_lt hsub_all (List.mem_cons_self ..)
            (List.mem_cons_of_mem v hw_vs) (by omega))
      · exfalso
        rcases List.mem_append.mp hy with hy_old | hy_v
        · have := idxOf_lt_of_isPrefix_mem_notMem hpref hy_old (List.mem_append_right _ (by simp))
            hv_notMem
          omega
        · rw [List.mem_singleton.mp hy_v] at hvy; omega

omit [DecidableEq V] in
private lemma length_adjList_eq_degree [Fintype V] {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin n ≃ V) (v : V) :
    (adjList G π v).length = G.degree v := by
  classical
  have hnd : (adjList G π v).Nodup := (nodup_priorityList π).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]

omit [DecidableEq V] in
private lemma sum_length_adjList [Fintype V] {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin n ≃ V) :
    ∑ v : V, (adjList G π v).length = 2 * G.edgeFinset.card := by
  simp_rw [length_adjList_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

private lemma dfsLoop_complete [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (exempt : Option V) :
    ∀ fuel stack visited revOrder,
      DfsInv G π exempt stack visited revOrder →
      2 * (Fintype.card V - visited.card) + stack.length + stackRemLen stack +
        (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) + 1 ≤ fuel →
      let res := dfsLoop (adjList G π) (priorityList π) fuel stack visited revOrder
      res.Nodup ∧ (∀ v : V, v ∈ res) ∧ res.length = Fintype.card V ∧
      revOrder.reverse <+: res ∧
      (∀ x y z, res.idxOf x < res.idxOf y → res.idxOf y < res.idxOf z →
        G.Adj x z → ¬ G.Adj x y →
        ∃ d, res.idxOf x < res.idxOf d ∧ res.idxOf d < res.idxOf y ∧ G.Adj d y) ∧
      (∀ r, exempt ≠ some r → (∀ d, res.idxOf d < res.idxOf r → ¬ G.Adj d r) →
        ∀ w, res.idxOf r ≤ res.idxOf w → π.symm r ≤ π.symm w) ∧
      (∀ b x, res.idxOf b < res.idxOf x → G.Adj b x →
        (∀ d, res.idxOf b < res.idxOf d → res.idxOf d < res.idxOf x → ¬ G.Adj d x) →
        ∀ y, res.idxOf x < res.idxOf y → G.Adj b y → π.symm x ≤ π.symm y) ∧
      dfsLoopSteps (adjList G π) (priorityList π) fuel stack visited ≤
        2 * (Fintype.card V - visited.card) + stack.length + stackRemLen stack +
          (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro stack visited revOrder hinv hfuel
    have hcard_le : visited.card ≤ Fintype.card V := Finset.card_le_univ visited
    cases stack with
    | nil =>
      simp only [dfsLoop, dfsLoopSteps]
      cases hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) with
      | none =>
        have hall_vis : ∀ v : V, v ∈ visited := by
          intro v
          by_contra hnv
          have := List.find?_eq_none.mp hfind v (mem_priorityList π v)
          simp [hnv] at this
        have hall_mem : ∀ v : V, v ∈ revOrder.reverse := fun v ↦
          (hinv.mem_visited v).mp (hall_vis v)
        have hlen : revOrder.reverse.length = Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hinv.nodup]
          have : revOrder.reverse.toFinset = Finset.univ := by
            ext v; simpa using List.mem_reverse.mp (hall_mem v)
          rw [this, Finset.card_univ]
        refine ⟨hinv.nodup, hall_mem, hlen, List.prefix_refl _, ?_, ?_, ?_, by dsimp; omega⟩
        · intro x y z hxy hyz hxz hnxy
          obtain ⟨d, _, hxd, hdy, hadj⟩ := hinv.fourPoint x y z (hall_mem x) (hall_mem y)
            (hall_mem z) hxy hyz hxz hnxy
          exact ⟨d, hxd, hdy, hadj⟩
        · intro r hex hno w hrw
          exact (hinv.rootPriority r (hall_mem r) hex
            (fun d _ hdr ↦ hno d hdr)).2 w (hall_mem w) hrw
        · intro b x hbx hba hno y hxy hby
          exact (hinv.parentPriority b x (hall_mem b) (hall_mem x) hbx hba
            (fun d _ hbd hdx ↦ hno d hbd hdx)).2 y (hall_mem y) hxy hby
      | some r =>
        have hr_nvis : r ∉ visited := by simpa using List.find?_some hfind
        have hlt : visited.card < Fintype.card V := by
          have : visited.card < (insert r visited).card := by
            rw [Finset.card_insert_of_notMem hr_nvis]; omega
          exact lt_of_lt_of_le this (Finset.card_le_univ _)
        have hsum_eq :
            (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) =
            (adjList G π r).length +
              (Finset.univ \ insert r visited).sum (fun v ↦ (adjList G π v).length) := by
          have hmem : r ∈ Finset.univ \ visited := by simp [hr_nvis]
          have herase : (Finset.univ \ visited).erase r = Finset.univ \ insert r visited := by
            ext v; simp [not_or]
          rw [← Finset.add_sum_erase _ _ hmem, herase]
        have hpot :
            2 * (Fintype.card V - (insert r visited).card) +
              ([(r, adjList G π r)] : List (V × List V)).length +
              stackRemLen [(r, adjList G π r)] +
              (Finset.univ \ insert r visited).sum (fun v ↦ (adjList G π v).length) + 1 =
            2 * (Fintype.card V - visited.card) + ([] : List (V × List V)).length +
              stackRemLen ([] : List (V × List V)) +
              (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) := by
          rw [Finset.card_insert_of_notMem hr_nvis, hsum_eq]
          simp only [stackRemLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.length_cons, List.length_nil]
          omega
        have hstep := ih [(r, adjList G π r)] (insert r visited) (r :: revOrder)
          (dfsInv_step_root hinv hfind) (by omega)
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
          hstep.2.2.2.2.2.2.1, ?_⟩
        · exact (List.reverse_cons ▸ List.prefix_append revOrder.reverse [r]).trans
            hstep.2.2.2.1
        · have := hstep.2.2.2.2.2.2.2
          dsimp only
          omega
    | cons frame rest =>
      rcases frame with ⟨u, us⟩
      cases us with
      | nil =>
        simp only [dfsLoop, dfsLoopSteps]
        have hrem : stackRemLen ((u, []) :: rest) = stackRemLen rest := by
          simp [stackRemLen]
        have hstep := ih rest visited revOrder (dfsInv_step_pop hinv) (by
          simp only [List.length_cons, hrem] at hfuel ⊢; omega)
        exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
          hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, by
            have := hstep.2.2.2.2.2.2.2
            simp only [List.length_cons, hrem] at this ⊢; omega⟩
      | cons v vs =>
        simp only [dfsLoop, dfsLoopSteps]
        split_ifs with hv
        · have hrem : stackRemLen ((u, v :: vs) :: rest) =
              stackRemLen ((u, vs) :: rest) + 1 := by
            simp only [stackRemLen, List.map_cons, List.sum_cons, List.length_cons]
            omega
          have hstep := ih ((u, vs) :: rest) visited revOrder (dfsInv_step_skip hinv hv) (by
            simp only [List.length_cons, hrem] at hfuel ⊢; omega)
          exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
            hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, by
              have := hstep.2.2.2.2.2.2.2
              simp only [List.length_cons, hrem] at this ⊢; omega⟩
        · have hlt : visited.card < Fintype.card V := by
            have : visited.card < (insert v visited).card := by
              rw [Finset.card_insert_of_notMem hv]; omega
            exact lt_of_lt_of_le this (Finset.card_le_univ _)
          have hsum_eq :
              (Finset.univ \ visited).sum (fun w ↦ (adjList G π w).length) =
              (adjList G π v).length +
                (Finset.univ \ insert v visited).sum (fun w ↦ (adjList G π w).length) := by
            have hmem : v ∈ Finset.univ \ visited := by simp [hv]
            have herase : (Finset.univ \ visited).erase v = Finset.univ \ insert v visited := by
              ext w; simp [not_or]
            rw [← Finset.add_sum_erase _ _ hmem, herase]
          have hrem : stackRemLen ((v, adjList G π v) :: (u, vs) :: rest) + 1 =
              (adjList G π v).length + stackRemLen ((u, v :: vs) :: rest) := by
            simp only [stackRemLen, List.map_cons, List.sum_cons, List.length_cons]
            omega
          have hpot :
              2 * (Fintype.card V - (insert v visited).card) +
                ((v, adjList G π v) :: (u, vs) :: rest).length +
                stackRemLen ((v, adjList G π v) :: (u, vs) :: rest) +
                (Finset.univ \ insert v visited).sum (fun w ↦ (adjList G π w).length) + 2 =
              2 * (Fintype.card V - visited.card) +
                ((u, v :: vs) :: rest).length +
                stackRemLen ((u, v :: vs) :: rest) +
                (Finset.univ \ visited).sum (fun w ↦ (adjList G π w).length) := by
            rw [Finset.card_insert_of_notMem hv, hsum_eq]
            simp only [List.length_cons]
            omega
          have hstep := ih ((v, adjList G π v) :: (u, vs) :: rest) (insert v visited)
            (v :: revOrder) (dfsInv_step_push hinv hv) (by omega)
          refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
            hstep.2.2.2.2.2.2.1, ?_⟩
          · exact (List.reverse_cons ▸ List.prefix_append revOrder.reverse [v]).trans
              hstep.2.2.2.1
          · have := hstep.2.2.2.2.2.2.2
            omega

private lemma dfsList_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) :
    let res := dfsList G π
    res.Nodup ∧ (∀ v : V, v ∈ res) ∧ res.length = Fintype.card V ∧
    ([] : List V).reverse <+: res ∧
    (∀ x y z, res.idxOf x < res.idxOf y → res.idxOf y < res.idxOf z →
      G.Adj x z → ¬ G.Adj x y →
      ∃ d, res.idxOf x < res.idxOf d ∧ res.idxOf d < res.idxOf y ∧ G.Adj d y) ∧
    (∀ r, (none : Option V) ≠ some r → (∀ d, res.idxOf d < res.idxOf r → ¬ G.Adj d r) →
      ∀ w, res.idxOf r ≤ res.idxOf w → π.symm r ≤ π.symm w) ∧
    (∀ b x, res.idxOf b < res.idxOf x → G.Adj b x →
      (∀ d, res.idxOf b < res.idxOf d → res.idxOf d < res.idxOf x → ¬ G.Adj d x) →
      ∀ y, res.idxOf x < res.idxOf y → G.Adj b y → π.symm x ≤ π.symm y) ∧
    dfsSteps G π ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card + 1 := by
  have hsum : (Finset.univ \ (∅ : Finset V)).sum (fun v ↦ (adjList G π v).length) =
      2 * G.edgeFinset.card := by
    simpa using sum_length_adjList G π
  have h := dfsLoop_complete G π none (2 * Fintype.card V + 2 * G.edgeFinset.card + 2)
    [] ∅ [] (dfsInv_init G π) (by
      simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, stackRemLen, List.map_nil,
        List.sum_nil, hsum]; omega)
  simpa only [dfsList, dfsSteps, Finset.card_empty, Nat.sub_zero, List.length_nil, stackRemLen,
    List.map_nil, List.sum_nil, hsum, add_zero] using h

private lemma dfsFromList_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) :
    let res := dfsFromList G π r
    res.Nodup ∧ (∀ v : V, v ∈ res) ∧ res.length = Fintype.card V ∧
    ([r] : List V).reverse <+: res ∧
    (∀ x y z, res.idxOf x < res.idxOf y → res.idxOf y < res.idxOf z →
      G.Adj x z → ¬ G.Adj x y →
      ∃ d, res.idxOf x < res.idxOf d ∧ res.idxOf d < res.idxOf y ∧ G.Adj d y) ∧
    (∀ a, some r ≠ some a → (∀ d, res.idxOf d < res.idxOf a → ¬ G.Adj d a) →
      ∀ w, res.idxOf a ≤ res.idxOf w → π.symm a ≤ π.symm w) ∧
    (∀ b x, res.idxOf b < res.idxOf x → G.Adj b x →
      (∀ d, res.idxOf b < res.idxOf d → res.idxOf d < res.idxOf x → ¬ G.Adj d x) →
      ∀ y, res.idxOf x < res.idxOf y → G.Adj b y → π.symm x ≤ π.symm y) ∧
    dfsFromSteps G π r ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hsum : (adjList G π r).length +
      (Finset.univ \ ({r} : Finset V)).sum (fun v ↦ (adjList G π v).length) =
      2 * G.edgeFinset.card := by
    have hmem : r ∈ (Finset.univ : Finset V) := Finset.mem_univ r
    have herase : (Finset.univ : Finset V).erase r = Finset.univ \ {r} := by
      ext v; simp [and_comm]
    rw [← herase, Finset.add_sum_erase Finset.univ (fun v ↦ (adjList G π v).length) hmem]
    exact sum_length_adjList G π
  have hpot :
      2 * (Fintype.card V - ({r} : Finset V).card) +
        ([(r, adjList G π r)] : List (V × List V)).length +
        stackRemLen [(r, adjList G π r)] +
        (Finset.univ \ ({r} : Finset V)).sum (fun v ↦ (adjList G π v).length) + 1 =
      2 * Fintype.card V + 2 * G.edgeFinset.card := by
    simp only [Finset.card_singleton, List.length_singleton, stackRemLen, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have h := dfsLoop_complete G π (some r) (2 * Fintype.card V + 2 * G.edgeFinset.card + 2)
    [(r, adjList G π r)] {r} [r] (dfsInv_init_from G π r) (by omega)
  simpa only [dfsFromList, dfsFromSteps, hpot] using h

/-- `dfsList G π` has no duplicate vertices. -/
theorem dfsList_nodup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) : (dfsList G π).Nodup :=
  (dfsList_spec G π).1

/-- Every vertex belongs to `dfsList G π`. -/
theorem mem_dfsList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (v : V) : v ∈ dfsList G π :=
  (dfsList_spec G π).2.1 v

/-- `dfsList G π` has length `Fintype.card V`. -/
theorem length_dfsList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) : (dfsList G π).length = Fintype.card V :=
  (dfsList_spec G π).2.2.1

/-- `dfsFromList G π r` has no duplicate vertices. -/
theorem dfsFromList_nodup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) : (dfsFromList G π r).Nodup :=
  (dfsFromList_spec G π r).1

/-- Every vertex belongs to `dfsFromList G π r`. -/
theorem mem_dfsFromList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r v : V) : v ∈ dfsFromList G π r :=
  (dfsFromList_spec G π r).2.1 v

/-- `dfsFromList G π r` has length `Fintype.card V`. -/
theorem length_dfsFromList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) : (dfsFromList G π r).length = Fintype.card V :=
  (dfsFromList_spec G π r).2.2.1

/-- Linear-time work bound for `dfsList`: `O(|V| + |E|)` stack/adjacency-entry operations. -/
theorem dfsSteps_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) :
    dfsSteps G π ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card + 1 :=
  (dfsList_spec G π).2.2.2.2.2.2.2

/-- Linear-time work bound for `dfsFromList`: `O(|V| + |E|)` stack/adjacency-entry operations. -/
theorem dfsFromSteps_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) :
    dfsFromSteps G π r ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card :=
  (dfsFromList_spec G π r).2.2.2.2.2.2.2

/-- The DFS vertex ordering `Fin (Fintype.card V) ≃ V` produced by `dfsList G π`. -/
@[expose] def dfsEquiv [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) : Fin (Fintype.card V) ≃ V :=
  listToEquiv (dfsList G π) (length_dfsList G π) (dfsList_nodup G π) (mem_dfsList G π)

/-- The DFS vertex ordering `Fin (Fintype.card V) ≃ V` produced by `dfsFromList G π r`. -/
@[expose] def dfsFromEquiv [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) : Fin (Fintype.card V) ≃ V :=
  listToEquiv (dfsFromList G π r) (length_dfsFromList G π r)
    (dfsFromList_nodup G π r) (mem_dfsFromList G π r)

private lemma idxOf_dfsEquiv [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (t : Fin (Fintype.card V)) :
    (dfsList G π).idxOf (dfsEquiv G π t) = t.val := by
  rw [← listToEquiv_symm_val (hlen := length_dfsList G π) (hnd := dfsList_nodup G π)
    (hmem := mem_dfsList G π)]
  change ((dfsEquiv G π).symm (dfsEquiv G π t)).val = t.val
  simp

private lemma idxOf_dfsFromEquiv [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) (t : Fin (Fintype.card V)) :
    (dfsFromList G π r).idxOf (dfsFromEquiv G π r t) = t.val := by
  rw [← listToEquiv_symm_val (hlen := length_dfsFromList G π r)
    (hnd := dfsFromList_nodup G π r) (hmem := mem_dfsFromList G π r)]
  change ((dfsFromEquiv G π r).symm (dfsFromEquiv G π r t)).val = t.val
  simp

/-- `dfsFromEquiv G π r` visits `r` first (at index `0`). -/
theorem dfsFromEquiv_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) (h0 : 0 < Fintype.card V) :
    dfsFromEquiv G π r ⟨0, h0⟩ = r := by
  have hpref : [r] <+: dfsFromList G π r := by simpa using (dfsFromList_spec G π r).2.2.2.1
  rcases hpref with ⟨t, ht⟩
  rw [dfsFromEquiv, listToEquiv_apply]
  simp [← ht]

/-- Forward direction of the DFS 4-point condition for `dfsEquiv G π`. -/
theorem dfsEquiv_fourPoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) ⦃i j k : Fin (Fintype.card V)⦄
    (hij : i < j) (hjk : j < k) (hik : G.Adj (dfsEquiv G π i) (dfsEquiv G π k))
    (hnij : ¬ G.Adj (dfsEquiv G π i) (dfsEquiv G π j)) :
    ∃ d : Fin (Fintype.card V), i < d ∧ d < j ∧ G.Adj (dfsEquiv G π d) (dfsEquiv G π j) := by
  have h4 := (dfsList_spec G π).2.2.2.2.1
  have hidx := idxOf_dfsEquiv G π
  obtain ⟨d, hid, hdj, hadj⟩ := h4 (dfsEquiv G π i) (dfsEquiv G π j) (dfsEquiv G π k)
    (by rw [hidx i, hidx j]; exact hij)
    (by rw [hidx j, hidx k]; exact hjk) hik hnij
  refine ⟨(dfsEquiv G π).symm d, ?_, ?_, by simpa using hadj⟩
  · change i.val < ((dfsEquiv G π).symm d).val
    rw [← hidx ((dfsEquiv G π).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hid
  · change ((dfsEquiv G π).symm d).val < j.val
    rw [← hidx ((dfsEquiv G π).symm d), Equiv.apply_symm_apply, ← hidx j]; exact hdj

/-- Forward direction of the DFS 4-point condition for `dfsFromEquiv G π r`. -/
theorem dfsFromEquiv_fourPoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) ⦃i j k : Fin (Fintype.card V)⦄
    (hij : i < j) (hjk : j < k)
    (hik : G.Adj (dfsFromEquiv G π r i) (dfsFromEquiv G π r k))
    (hnij : ¬ G.Adj (dfsFromEquiv G π r i) (dfsFromEquiv G π r j)) :
    ∃ d : Fin (Fintype.card V),
      i < d ∧ d < j ∧ G.Adj (dfsFromEquiv G π r d) (dfsFromEquiv G π r j) := by
  have h4 := (dfsFromList_spec G π r).2.2.2.2.1
  have hidx := idxOf_dfsFromEquiv G π r
  obtain ⟨d, hid, hdj, hadj⟩ := h4 (dfsFromEquiv G π r i) (dfsFromEquiv G π r j)
    (dfsFromEquiv G π r k) (by rw [hidx i, hidx j]; exact hij)
    (by rw [hidx j, hidx k]; exact hjk) hik hnij
  refine ⟨(dfsFromEquiv G π r).symm d, ?_, ?_, by simpa using hadj⟩
  · change i.val < ((dfsFromEquiv G π r).symm d).val
    rw [← hidx ((dfsFromEquiv G π r).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hid
  · change ((dfsFromEquiv G π r).symm d).val < j.val
    rw [← hidx ((dfsFromEquiv G π r).symm d), Equiv.apply_symm_apply, ← hidx j]; exact hdj

/-- Component-root priority in `dfsEquiv G π`: any vertex with no earlier neighbor has highest
priority among all vertices at or after it. -/
theorem dfsEquiv_root_priority [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) {i j : Fin (Fintype.card V)}
    (hno : ∀ d < i, ¬ G.Adj (dfsEquiv G π d) (dfsEquiv G π i)) (hij : i ≤ j) :
    π.symm (dfsEquiv G π i) ≤ π.symm (dfsEquiv G π j) := by
  have hroot := (dfsList_spec G π).2.2.2.2.2.1
  have hidx := idxOf_dfsEquiv G π
  apply hroot (dfsEquiv G π i) (by simp)
  · intro d hdi
    have hd_lt : (dfsEquiv G π).symm d < i := by
      change ((dfsEquiv G π).symm d).val < i.val
      rw [← hidx ((dfsEquiv G π).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hdi
    simpa using hno _ hd_lt
  · rw [hidx i, hidx j]; exact hij

/-- Component-root priority in `dfsFromEquiv G π r`: any component root other than `r` has highest
priority among all vertices at or after it. -/
theorem dfsFromEquiv_root_priority [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) {i j : Fin (Fintype.card V)}
    (hne : dfsFromEquiv G π r i ≠ r)
    (hno : ∀ d < i, ¬ G.Adj (dfsFromEquiv G π r d) (dfsFromEquiv G π r i)) (hij : i ≤ j) :
    π.symm (dfsFromEquiv G π r i) ≤ π.symm (dfsFromEquiv G π r j) := by
  have hroot := (dfsFromList_spec G π r).2.2.2.2.2.1
  have hidx := idxOf_dfsFromEquiv G π r
  apply hroot (dfsFromEquiv G π r i) (fun h ↦ hne (Option.some.inj h).symm)
  · intro d hdi
    have hd_lt : (dfsFromEquiv G π r).symm d < i := by
      change ((dfsFromEquiv G π r).symm d).val < i.val
      rw [← hidx ((dfsFromEquiv G π r).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hdi
    simpa using hno _ hd_lt
  · rw [hidx i, hidx j]; exact hij

/-- Parent-choice tie-breaking in `dfsEquiv G π`: if `b < i` is the last earlier neighbor of
`dfsEquiv G π i` (its DFS parent) and `j > i` is also adjacent to `dfsEquiv G π b`, then
`π.symm (dfsEquiv G π i) ≤ π.symm (dfsEquiv G π j)`. -/
theorem dfsEquiv_parent_priority [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) {b i j : Fin (Fintype.card V)}
    (hbi : b < i) (hba : G.Adj (dfsEquiv G π b) (dfsEquiv G π i))
    (hlast : ∀ d, b < d → d < i → ¬ G.Adj (dfsEquiv G π d) (dfsEquiv G π i))
    (hij : i < j) (hbj : G.Adj (dfsEquiv G π b) (dfsEquiv G π j)) :
    π.symm (dfsEquiv G π i) ≤ π.symm (dfsEquiv G π j) := by
  have hpar := (dfsList_spec G π).2.2.2.2.2.2.1
  have hidx := idxOf_dfsEquiv G π
  apply hpar (dfsEquiv G π b) (dfsEquiv G π i)
    (by rw [hidx b, hidx i]; exact hbi) hba
  · intro d hbd hdi
    have hbd' : b < (dfsEquiv G π).symm d := by
      change b.val < ((dfsEquiv G π).symm d).val
      rw [← hidx ((dfsEquiv G π).symm d), Equiv.apply_symm_apply, ← hidx b]; exact hbd
    have hdi' : (dfsEquiv G π).symm d < i := by
      change ((dfsEquiv G π).symm d).val < i.val
      rw [← hidx ((dfsEquiv G π).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hdi
    simpa using hlast _ hbd' hdi'
  · rw [hidx i, hidx j]; exact hij
  · exact hbj

/-- Parent-choice tie-breaking in `dfsFromEquiv G π r`. -/
theorem dfsFromEquiv_parent_priority [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (r : V) {b i j : Fin (Fintype.card V)}
    (hbi : b < i) (hba : G.Adj (dfsFromEquiv G π r b) (dfsFromEquiv G π r i))
    (hlast : ∀ d, b < d → d < i → ¬ G.Adj (dfsFromEquiv G π r d) (dfsFromEquiv G π r i))
    (hij : i < j) (hbj : G.Adj (dfsFromEquiv G π r b) (dfsFromEquiv G π r j)) :
    π.symm (dfsFromEquiv G π r i) ≤ π.symm (dfsFromEquiv G π r j) := by
  have hpar := (dfsFromList_spec G π r).2.2.2.2.2.2.1
  have hidx := idxOf_dfsFromEquiv G π r
  apply hpar (dfsFromEquiv G π r b) (dfsFromEquiv G π r i)
    (by rw [hidx b, hidx i]; exact hbi) hba
  · intro d hbd hdi
    have hbd' : b < (dfsFromEquiv G π r).symm d := by
      change b.val < ((dfsFromEquiv G π r).symm d).val
      rw [← hidx ((dfsFromEquiv G π r).symm d), Equiv.apply_symm_apply, ← hidx b]; exact hbd
    have hdi' : (dfsFromEquiv G π r).symm d < i := by
      change ((dfsFromEquiv G π r).symm d).val < i.val
      rw [← hidx ((dfsFromEquiv G π r).symm d), Equiv.apply_symm_apply, ← hidx i]; exact hdi
    simpa using hlast _ hbd' hdi'
  · rw [hidx i, hidx j]; exact hij
  · exact hbj

/-- Converse of the DFS 4-point condition: any ordering `σ` satisfying the DFS 4-point condition
is reproduced by `dfsEquiv G σ`. -/
theorem dfsEquiv_of_fourPoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V)
    (h4 : ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
      G.Adj (σ i) (σ k) → ¬ G.Adj (σ i) (σ j) →
      ∃ d : Fin (Fintype.card V), i < d ∧ d < j ∧ G.Adj (σ d) (σ j)) :
    dfsEquiv G σ = σ := by
  classical
  set τ := dfsEquiv G σ with hτ_def
  ext t
  by_contra hne
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun k ↦ τ k ≠ σ k)
  have hS : S.Nonempty := ⟨t, by simp [S, hne]⟩
  let k := S.min' hS
  have hk_mem : k ∈ S := Finset.min'_mem S hS
  have hk_ne : τ k ≠ σ k := (Finset.mem_filter.mp hk_mem).2
  have hlt_eq : ∀ j : Fin (Fintype.card V), j < k → τ j = σ j := by
    intro j hj
    by_contra hjne
    have := Finset.min'_le S j (by simp [S, hjne])
    exact not_le_of_gt hj this
  set x := τ k
  set y := σ k
  set m := τ.symm y
  set r := σ.symm x
  have hτm : τ m = y := Equiv.apply_symm_apply τ y
  have hσr : σ r = x := Equiv.apply_symm_apply σ x
  have hkm : k < m := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hk_ne (by rw [← hτm, heq])
    · have := hlt_eq m hlt
      rw [hτm] at this
      exact absurd (σ.injective this.symm) (ne_of_lt hlt)
  have hkr : k < r := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hk_ne (by rw [← hσr, heq])
    · have := hlt_eq r hlt
      rw [hσr] at this
      exact absurd (τ.injective this) (ne_of_lt hlt)
  have hyx_lt : σ.symm y < σ.symm x := by
    simpa [y, r, Equiv.symm_apply_apply] using hkr
  let P : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun d ↦ d < k ∧ G.Adj (τ d) x)
  by_cases hP : P.Nonempty
  · let b := P.max' hP
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem P hP)
    have hbk : b < k := hb_mem.2.1
    have hbx : G.Adj (τ b) x := hb_mem.2.2
    have hlast : ∀ d, b < d → d < k → ¬ G.Adj (τ d) x := by
      intro d hbd hdk hdx
      have := Finset.le_max' P d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk, hdx⟩)
      exact not_le_of_gt hbd this
    by_cases hby : G.Adj (τ b) y
    · have hle : σ.symm (τ k) ≤ σ.symm (τ m) :=
        dfsEquiv_parent_priority G σ hbk hbx hlast hkm (by rwa [← hτ_def, hτm])
      rw [hτm] at hle
      exact not_lt_of_ge hle hyx_lt
    · have hσbx : G.Adj (σ b) (σ r) := by
        simpa [hlt_eq b hbk, hσr] using hbx
      have hσby : ¬ G.Adj (σ b) (σ k) := by simpa [hlt_eq b hbk, y] using hby
      obtain ⟨d, hbd, hdk, hdy⟩ := h4 hbk hkr hσbx hσby
      have hτdm : G.Adj (τ d) (τ m) := by
        simpa [hlt_eq d hdk, hτm, y] using hdy
      have hnd : ¬ G.Adj (τ d) (τ k) := hlast d hbd hdk
      obtain ⟨d', hdd', hd'k, hd'x⟩ := dfsEquiv_fourPoint G σ hdk hkm hτdm hnd
      exact hlast d' (lt_trans hbd hdd') hd'k hd'x
  · have hno : ∀ d < k, ¬ G.Adj (τ d) x := fun d hdk hdx ↦
      hP ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk, hdx⟩⟩
    have hle : σ.symm (τ k) ≤ σ.symm (τ m) :=
      dfsEquiv_root_priority G σ hno (le_of_lt hkm)
    rw [hτm] at hle
    exact not_lt_of_ge hle hyx_lt

/-- A vertex ordering `τ` is a DFS ordering of `G` if it is realized by `dfsEquiv G π` for some
static vertex priority ordering `π`. -/
def IsDFSOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, τ = dfsEquiv G π

/-- A vertex ordering `τ` is a `maxDFS` ordering of `G` (`main.tex:115`) if it is realized by
`dfsEquiv G π` for some non-increasing degree ordering `π`. -/
def IsMaxDFSOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = dfsEquiv G π

/-- A vertex ordering `τ` is a `minDFS` ordering of `G` (`main.tex:115`) if it is realized by
`dfsEquiv G π` for some non-decreasing degree ordering `π`. -/
def IsMinDFSOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = dfsEquiv G π

/-- A vertex ordering `τ` is a `maxDFS` ordering of `G` starting at `r`. -/
def IsMaxDFSOrderingFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = dfsFromEquiv G π r

/-- A vertex ordering `τ` is a `minDFS` ordering of `G` starting at `r`. -/
def IsMinDFSOrderingFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = dfsFromEquiv G π r

/-- A vertex ordering `τ` is a `minXFS` ordering of `G` starting at `r` (`main.tex:871`),
meaning either `minBFS` or `minDFS` starting from `r`. -/
def IsMinXFSOrderingFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (τ : Fin (Fintype.card V) ≃ V) : Prop :=
  IsMinBFSOrderingFrom G r τ ∨ IsMinDFSOrderingFrom G r τ

theorem isDFSOrdering_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsDFSOrdering G τ ↔ ∃ π : Fin (Fintype.card V) ≃ V, τ = dfsEquiv G π := Iff.rfl

theorem isMaxDFSOrdering_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMaxDFSOrdering G τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = dfsEquiv G π := Iff.rfl

theorem isMinDFSOrdering_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMinDFSOrdering G τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = dfsEquiv G π := Iff.rfl

theorem isMaxDFSOrderingFrom_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMaxDFSOrderingFrom G r τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = dfsFromEquiv G π r := Iff.rfl

theorem isMinDFSOrderingFrom_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMinDFSOrderingFrom G r τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π ∧ τ = dfsFromEquiv G π r := Iff.rfl

theorem isMinXFSOrderingFrom_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    {τ : Fin (Fintype.card V) ≃ V} :
    IsMinXFSOrderingFrom G r τ ↔ IsMinBFSOrderingFrom G r τ ∨ IsMinDFSOrderingFrom G r τ := Iff.rfl

/-- **Proposition 1 (DFS half)** (`\label{fourpoint}`, `main.tex:161-163`, Corneil–Krueger 2008):
an ordering `τ` is a DFS ordering of `G` if and only if for all `a < b < c`, whenever `ac ∈ E`
and `ab ∉ E`, there exists `d` with `a < d < b` and `db ∈ E`. -/
theorem isDFSOrdering_iff_fourPoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : Fin (Fintype.card V) ≃ V) :
    IsDFSOrdering G τ ↔
      ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
        G.Adj (τ i) (τ k) → ¬ G.Adj (τ i) (τ j) →
        ∃ d : Fin (Fintype.card V), i < d ∧ d < j ∧ G.Adj (τ d) (τ j) := by
  constructor
  · rintro ⟨π, rfl⟩
    exact dfsEquiv_fourPoint G π
  · intro h4
    exact ⟨τ, (dfsEquiv_of_fourPoint G τ h4).symm⟩

/-- Corollary of **Proposition 6** (`main.tex:666`): every ordering avoiding the two interval
patterns of Figure 6 is a DFS ordering. -/
theorem isDFSOrdering_of_avoidsIntervalPatterns [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : Fin (Fintype.card V) ≃ V) (h : AvoidsIntervalPatterns G τ) :
    IsDFSOrdering G τ :=
  (isDFSOrdering_iff_fourPoint G τ).mpr fun _ _ _ hij hjk hik hnij ↦
    (satisfiesPhiP_iff.mp (satisfiesPhiP_of_avoidsIntervalPatterns h
      (fun G σ i j _ ↦ ∃ d, i < d ∧ d < j ∧ G.Adj (σ d) (σ j)))) hij hjk hik hnij

/-- Complement duality for `minDFS` (**Remark 1**, `\label{complement}`, `main.tex:165-168`):
a `minDFS` ordering of `Gᶜ` is a DFS ordering of `Gᶜ` guided by a non-increasing degree ordering
of `G`. -/
theorem isMinDFSOrdering_compl_iff_exists_nonIncreasingDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (τ : Fin (Fintype.card V) ≃ V) :
    IsMinDFSOrdering Gᶜ τ ↔
      ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π ∧ τ = dfsEquiv Gᶜ π := by
  simp only [IsMinDFSOrdering, isNonDecreasingDegree_compl_iff]

end DfsSearch

end Papers.arxiv_2605_02387
