/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.Basic

/-!
# Directed Walk Segments and First/Last In-Cut Edges (arXiv:2602.01184v1, Section 2)

Develops initial and terminal directed-walk segments at a specified edge (`initialSegment`,
`terminalSegment`) together with first and last in-cut edge extraction along directed walks and
simple paths (`exists_last_inCut_edge`, `isPath_exists_first_inCut_edge`) for Jankó–Joó
(*Well-order a flame*, `arXiv:2602.01184v1`, Section 2).

## Main declarations

- **Initial and terminal segments**: `initialSegment`, `terminalSegment`,
  `initialSegment_edgeSet_subset`, `terminalSegment_edgeSet_subset`, `isPath_initialSegment`,
  `isPath_terminalSegment`, `initialSegment_edgeSet_union_terminalSegment`,
  `initialSegment_edgeSet_inter_terminalSegment`, `exists_cons_eq_initialSegment`,
  `exists_comp_eq_terminalSegment`, `lastEdge_mem_terminalSegment`.
- **First and last in-cut edges**: `exists_last_inCut_edge`, `isPath_exists_first_inCut_edge`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 2,
lines 195–200):
- Finite directed paths, initial/terminal segments, and first/last in-cut edges:
  `initialSegment`, `terminalSegment`, `exists_last_inCut_edge`, `isPath_exists_first_inCut_edge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

section WalkSegments

variable {V E : Type*}

/-! ### Initial and Terminal Segments at a Specified Edge -/

/-- The initial segment of `p` up to and including `e ∈ (edgeSet p)`. -/
noncomputable def initialSegment {G : DirectedMultigraph V E} :
    ∀ {s t : V} (p : ArrowWalk G.ArrowHom s t) (e : E), e ∈ (edgeSet p) →
      ArrowWalk G.ArrowHom s (G.tgt e)
  | _, _, .nil _, _, he => (by simp at he : False).elim
  | _, _, .cons q a, e, he => by
    classical
    exact if h : a.1 = e then q.cons ⟨e, h ▸ a.2.1, rfl⟩
    else initialSegment q e ((by simpa using he : e = a.1 ∨ e ∈ (edgeSet q)).resolve_left
      (fun hea ↦ h hea.symm))

/-- The terminal segment of `p` starting with `e ∈ (edgeSet p)`. -/
noncomputable def terminalSegment {G : DirectedMultigraph V E} :
    ∀ {s t : V} (p : ArrowWalk G.ArrowHom s t) (e : E), e ∈ (edgeSet p) →
      ArrowWalk G.ArrowHom (G.src e) t
  | _, _, .nil _, _, he => (by simp at he : False).elim
  | _, _, .cons q a, e, he => by
    classical
    exact if h : a.1 = e then (nil (G.src e)).cons ⟨e, rfl, h ▸ a.2.2⟩
    else (terminalSegment q e ((by simpa using he : e = a.1 ∨ e ∈ (edgeSet q)).resolve_left
      (fun hea ↦ h hea.symm))).cons a

theorem initialSegment_edgeSet_subset {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    (edgeSet (initialSegment p e he)) ⊆ (edgeSet p) := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change (edgeSet (initialSegment (q.cons a) e he)) ⊆ (edgeSet (q.cons a))
    simp only [initialSegment]
    split_ifs with h
    · intro y hy; simp only [edgeSet_cons, Set.mem_insert_iff] at hy ⊢
      exact hy.imp (fun hy' ↦ hy'.trans h.symm) id
    · intro y hy; rw [edgeSet_cons]; exact Set.mem_insert_of_mem _ (ih _ hy)

theorem terminalSegment_edgeSet_subset {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    (edgeSet (terminalSegment p e he)) ⊆ (edgeSet p) := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change (edgeSet (terminalSegment (q.cons a) e he)) ⊆ (edgeSet (q.cons a))
    simp only [terminalSegment]
    split_ifs with h
    · intro y hy; simp only [edgeSet_cons, edgeSet_nil, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at hy ⊢; exact Or.inl (hy.trans h.symm)
    · intro y hy; simp only [edgeSet_cons, Set.mem_insert_iff] at hy ⊢
      exact hy.elim Or.inl fun hyq ↦ Or.inr (ih _ hyq)

theorem mem_edgeSet_initialSegment {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    e ∈ (edgeSet (initialSegment p e he)) := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change e ∈ (edgeSet (initialSegment (q.cons a) e he))
    simp only [initialSegment]
    split_ifs with h <;> [simp; exact ih _]

theorem mem_edgeSet_terminalSegment {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    e ∈ (edgeSet (terminalSegment p e he)) := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change e ∈ (edgeSet (terminalSegment (q.cons a) e he))
    simp only [terminalSegment]
    split_ifs with h <;> [simp; simp [ih _]]

/-- Every initial segment of a simple path is a simple path. -/
theorem isPath_initialSegment {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (e : E) (he : e ∈ (edgeSet p)) :
    (initialSegment p e he).IsPath := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change (initialSegment (q.cons a) e he).IsPath
    simp only [initialSegment]
    split_ifs with h
    · have hxt : G.tgt e = x := h ▸ a.2.2
      rw [isPath_def, vertices_cons]
      exact ((isPath_def q).mp hp.of_cons).concat (hxt ▸ hp.target_notMem_vertices_of_cons)
    · exact ih hp.of_cons _

/-- Every terminal segment of a simple path is a simple path. -/
theorem isPath_terminalSegment {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (e : E) (he : e ∈ (edgeSet p)) :
    (terminalSegment p e he).IsPath := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change (terminalSegment (q.cons a) e he).IsPath
    simp only [terminalSegment]
    split_ifs with h
    · rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
      refine List.nodup_cons.mpr ⟨fun hloop ↦ ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton] at hloop
      apply hp.target_notMem_vertices_of_cons
      have hsrc : G.src e = u := h ▸ a.2.1
      rw [← hloop, hsrc]; exact @Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ q
    · have hq : e ∈ (edgeSet q) := (by simpa using he : e = a.1 ∨ e ∈ (edgeSet q)).resolve_left
        (fun hea ↦ h hea.symm)
      have hsub : (terminalSegment q e hq).vertices ⊆ q.vertices := fun v hv ↦ by
        rw [vertices_eq_cons_map_target_arrows] at hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact src_mem_vertices_of_mem_edgeSet hq
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
          have hbe : b.2.2.1 ∈ (edgeSet (terminalSegment q e hq)) := by
            rw [mem_edgeSet, DirectedMultigraph.walkEdges_def, List.mem_map]; exact ⟨b, hb, rfl⟩
          exact b.2.2.2.2 ▸ tgt_mem_vertices_of_mem_edgeSet
            (terminalSegment_edgeSet_subset q e hq hbe)
      rw [isPath_def, vertices_cons]
      exact ((isPath_def _).mp (ih hp.of_cons hq)).concat
        fun hx ↦ hp.target_notMem_vertices_of_cons (hsub hx)

/-- The initial and terminal segments at `e ∈ edgeSet p` together cover all edges of a path `p`. -/
theorem initialSegment_edgeSet_union_terminalSegment {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (e : E) (he : e ∈ (edgeSet p)) :
    (edgeSet (initialSegment p e he)) ∪ (edgeSet (terminalSegment p e he)) = (edgeSet p) := by
  classical
  refine Set.Subset.antisymm (Set.union_subset (initialSegment_edgeSet_subset p e he)
    (terminalSegment_edgeSet_subset p e he)) ?_
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    intro y hy
    change y ∈ (edgeSet (initialSegment (q.cons a) e he)) ∪
      (edgeSet (terminalSegment (q.cons a) e he))
    simp only [initialSegment, terminalSegment]
    split_ifs with h
    · simp only [edgeSet_cons, Set.mem_insert_iff] at hy
      rcases hy with rfl | hyq
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [hyq])
    · simp only [edgeSet_cons, Set.mem_insert_iff] at hy
      rcases hy with rfl | hyq
      · exact Or.inr (by simp)
      · rcases ih hp.of_cons _ hyq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [h2])

/-- The initial and terminal segments of a path `p` at `e` share only the splitting edge `e`. -/
theorem initialSegment_edgeSet_inter_terminalSegment {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (e : E) (he : e ∈ (edgeSet p)) :
    (edgeSet (initialSegment p e he)) ∩ (edgeSet (terminalSegment p e he)) = {e} := by
  classical
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨mem_edgeSet_initialSegment p e he, mem_edgeSet_terminalSegment p e he⟩)
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    intro y hy
    change y ∈ (edgeSet (initialSegment (q.cons a) e he)) ∩
      (edgeSet (terminalSegment (q.cons a) e he)) at hy
    simp only [initialSegment, terminalSegment] at hy
    split_ifs at hy with h
    · simpa using hy.2
    · rcases hy with ⟨hy₁, hy₂⟩
      simp only [edgeSet_cons, Set.mem_insert_iff] at hy₂
      rcases hy₂ with rfl | hy₂'
      · exfalso
        have hnodup := (isPath_nodup_walkEdges hp)
        rw [DirectedMultigraph.walkEdges_cons, List.nodup_append] at hnodup
        exact hnodup.2.2 a.1 (initialSegment_edgeSet_subset q e _ hy₁)
          a.1 (List.mem_singleton_self a.1) rfl
      · exact ih hp.of_cons _ ⟨hy₁, hy₂'⟩

/-- The initial segment of `p` at `e` terminates with the edge `e`. -/
theorem exists_cons_eq_initialSegment {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    ∃ q : ArrowWalk G.ArrowHom s (G.src e),
      initialSegment p e he = q.cons ⟨e, rfl, rfl⟩ := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change ∃ q' : ArrowWalk G.ArrowHom s (G.src e),
      initialSegment (q.cons a) e he = q'.cons ⟨e, rfl, rfl⟩
    simp only [initialSegment]
    split_ifs with h
    · obtain rfl : G.src e = u := h ▸ a.2.1; exact ⟨q, rfl⟩
    · exact ih _

/-- The terminal segment of `p` at `e` begins with the edge `e`. -/
theorem exists_comp_eq_terminalSegment {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    ∃ q : ArrowWalk G.ArrowHom (G.tgt e) t,
      terminalSegment p e he = ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp q := by
  classical
  induction p with
  | nil => simp at he
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change ∃ q' : ArrowWalk G.ArrowHom (G.tgt e) x,
      terminalSegment (q.cons a) e he =
        ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp q'
    simp only [terminalSegment]
    split_ifs with h
    · obtain rfl : G.tgt e = x := h ▸ a.2.2; exact ⟨nil (G.tgt e), rfl⟩
    · obtain ⟨q', hq'⟩ := ih _; exact ⟨q'.cons a, by rw [hq']; rfl⟩

/-- The final edge of a walk between distinct vertices lies in every terminal segment of the walk.
-/
theorem lastEdge_mem_terminalSegment {G : DirectedMultigraph V E} {s t : V} (hst : s ≠ t)
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he : e ∈ (edgeSet p)) :
    lastEdge p hst ∈ (edgeSet (terminalSegment p e he)) := by
  classical
  cases p with
  | nil => exact (hst rfl).elim
  | @cons u _ q a =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u t at a
    change lastEdge (q.cons a) hst ∈ (edgeSet (terminalSegment (q.cons a) e he))
    simp only [terminalSegment]
    split_ifs with h
    · rw [lastEdge_cons, h]; simp
    · rw [lastEdge_cons]; simp

/-- **Last in-cut edge of a walk**: any walk from `s ∉ X` to `t ∈ X` traverses an edge
`e ∈ inCut G Set.univ X` whose terminal segment stays inside `X` after `G.src e`. -/
theorem exists_last_inCut_edge {G : DirectedMultigraph V E} {X : Set V} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hs : s ∉ X) (ht : t ∈ X) :
    ∃ (e : E) (he : e ∈ (edgeSet p)), e ∈ inCut G Set.univ X ∧
      (∀ v ∈ (terminalSegment p e he).vertices, v ≠ G.src e → v ∈ X) ∧
      (edgeSet (terminalSegment p e he)) ∩ inCut G Set.univ X = {e} := by
  classical
  induction p with
  | nil => exact (hs ht).elim
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    by_cases hu : u ∈ X
    · obtain ⟨e, hqe, hecut, hver, hinter⟩ := ih hu
      have hne : a.1 ≠ e := fun h ↦ hecut.2.1 ((h ▸ a.2.1).symm ▸ hu)
      have ha_not : a.1 ∉ inCut G Set.univ X := fun h ↦ h.2.1 (a.2.1.symm ▸ hu)
      have hqe' : e ∈ edgeSet (q.cons a) := by rw [edgeSet_cons]; exact Set.mem_insert_of_mem _ hqe
      have hterm : terminalSegment (q.cons a) e hqe' = (terminalSegment q e hqe).cons a := by
        simp [terminalSegment, hne]
      refine ⟨e, hqe', hecut, fun v hv hvs ↦ ?_, ?_⟩
      · rw [hterm, vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
        exact hv.elim (fun hvq ↦ hver v hvq hvs) (fun hvt ↦ hvt ▸ ht)
      · ext y; simp only [hterm, edgeSet_cons, Set.mem_inter_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hy, hyc⟩ ↦ hy.elim (fun h ↦ (ha_not (h ▸ hyc)).elim) fun h ↦ ?_,
          fun hy ↦ ⟨Or.inr (hy ▸ mem_edgeSet_terminalSegment q e hqe), hy ▸ hecut⟩⟩
        rw [← Set.mem_singleton_iff, ← hinter]; exact ⟨h, hyc⟩
    · have ha_cut : a.1 ∈ inCut G Set.univ X := ⟨Set.mem_univ _, a.2.1.symm ▸ hu, a.2.2.symm ▸ ht⟩
      have ha_mem : a.1 ∈ (edgeSet (q.cons a)) := by simp
      have hterm : terminalSegment (q.cons a) a.1 ha_mem =
          (nil (G.src a.1)).cons ⟨a.1, rfl, a.2.2⟩ := by simp [terminalSegment]
      refine ⟨a.1, ha_mem, ha_cut, fun v hv hvs ↦ ?_, ?_⟩
      · rw [hterm, vertices_cons, vertices_nil, List.concat_eq_append, List.mem_append,
          List.mem_singleton, List.mem_singleton] at hv
        exact hv.elim (fun h1 ↦ (hvs h1).elim) (fun h2 ↦ h2 ▸ ht)
      · ext y; simp only [hterm, edgeSet_cons, edgeSet_nil, Set.mem_inter_iff, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ ha_cut⟩⟩

private theorem initialSegment_irrel {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (e : E) (he₁ he₂ : e ∈ (edgeSet p)) :
    initialSegment p e he₁ = initialSegment p e he₂ := by
  classical
  induction p with
  | nil => simp at he₁
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    change initialSegment (q.cons a) e he₁ =
      initialSegment (q.cons a) e he₂
    simp only [initialSegment]

private theorem initialSegment_congr {G : DirectedMultigraph V E} {s t : V}
    {p₁ p₂ : ArrowWalk G.ArrowHom s t} (hp : p₁ = p₂) (e : E)
    (he₁ : e ∈ (edgeSet p₁)) (he₂ : e ∈ (edgeSet p₂)) :
    initialSegment p₁ e he₁ = initialSegment p₂ e he₂ := by
  subst hp; exact initialSegment_irrel p₁ e he₁ he₂

private theorem initialSegment_comp_left {G : DirectedMultigraph V E} {s u t : V}
    {p₁ : ArrowWalk G.ArrowHom s u} {p₂ : ArrowWalk G.ArrowHom u t}
    (hp : (p₁.comp p₂).IsPath) (e : E) (he₁ : e ∈ (edgeSet p₁)) :
    initialSegment (p₁.comp p₂) e (by simp [he₁]) = initialSegment p₁ e he₁ := by
  classical
  induction p₂ with
  | nil => exact initialSegment_irrel p₁ e _ _
  | @cons w y q₂ a ih =>
    change ArrowWalk G.ArrowHom u w at q₂; change G.ArrowHom w y at a
    have hcons : p₁.comp (q₂.cons a) = (p₁.comp q₂).cons a := rfl
    have hnodup := (isPath_nodup_walkEdges hp)
    rw [hcons, DirectedMultigraph.walkEdges_cons, List.nodup_append] at hnodup
    have hmem : e ∈ G.walkEdges (p₁.comp q₂) := by
      rw [DirectedMultigraph.walkEdges_comp, List.mem_append]; exact Or.inl (mem_edgeSet.mp he₁)
    have hne : a.1 ≠ e := fun h ↦ hnodup.2.2 a.1 (h ▸ hmem) a.1
      (List.mem_singleton_self a.1) rfl
    have he_cons : e ∈ (edgeSet ((p₁.comp q₂).cons a)) :=
      mem_edgeSet.mpr (by
        rw [DirectedMultigraph.walkEdges_cons, List.mem_append]; exact Or.inl hmem)
    rw [initialSegment_congr hcons e _ he_cons]
    change initialSegment ((p₁.comp q₂).cons a) e he_cons =
      initialSegment p₁ e he₁
    simp only [initialSegment, hne, ↓reduceDIte]
    exact (initialSegment_irrel (p₁.comp q₂) e _ _).trans (ih hp.of_cons)

private theorem exists_first_inCut_edge_aux {G : DirectedMultigraph V E} {X : Set V} :
    ∀ (n : ℕ) {s t : V} (p : ArrowWalk G.ArrowHom s t), p.length = n → p.IsPath →
      s ∉ X → t ∈ X →
      ∃ (e : E) (he : e ∈ (edgeSet p)), e ∈ inCut G Set.univ X ∧
        (∀ v ∈ (initialSegment p e he).vertices, v ≠ G.tgt e → v ∉ X) ∧
        (edgeSet (initialSegment p e he)) ∩ inCut G Set.univ X = {e} := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t p hn hp hs ht
    cases p with
    | nil => exact (hs ht).elim
    | @cons u _ q a =>
      change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u t at a
      by_cases hvq : ∃ v ∈ q.vertices, v ∈ X
      · obtain ⟨v, hvmem, hvX⟩ := hvq
        obtain ⟨q₁, q₂, hqeq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.ArrowHom⟩ _ _ q v hvmem
        change ArrowWalk G.ArrowHom s v at q₁; change ArrowWalk G.ArrowHom v u at q₂
        have hqeq' : q = q₁.comp q₂ := hqeq
        have hlen1 : q₁.length < n := by
          have hl : q₁.length + q₂.length = q.length := by
            rw [hqeq']; exact (@Quiver.Path.length_comp V ⟨G.ArrowHom⟩ _ _ q₁ _ q₂).symm
          have hpn : q.length + 1 = n := hn; omega
        have hq₁_path : q₁.IsPath := by
          have := hp.of_cons; rw [hqeq'] at this; exact this.of_comp_left
        obtain ⟨e, hq₁e, hecut, hver, hinter⟩ := ih q₁.length hlen1 q₁ rfl hq₁_path hs hvX
        have hpeq : q.cons a = q₁.comp (q₂.cons a) := by rw [hqeq']; rfl
        have hpe : e ∈ (edgeSet (q.cons a)) := by rw [hpeq, edgeSet_comp]; exact Or.inl hq₁e
        have hpe' : e ∈ (edgeSet (q₁.comp (q₂.cons a))) := by simp [hq₁e]
        have hp' : (q₁.comp (q₂.cons a)).IsPath := by
          change (q.cons a).IsPath at hp; rwa [← hpeq]
        have hinit : initialSegment (q.cons a) e hpe = initialSegment q₁ e hq₁e :=
          (by simp only [hpeq] : initialSegment (q.cons a) e hpe =
            initialSegment (q₁.comp (q₂.cons a)) e hpe').trans
            (initialSegment_comp_left hp' e hq₁e)
        refine ⟨e, hpe, hecut, fun w hw hwt ↦ hver w (hinit ▸ hw) hwt, ?_⟩
        · simpa [hinit] using hinter
      · push Not at hvq
        have hu : u ∉ X := hvq u (@Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ q)
        have ha_cut : a.1 ∈ inCut G Set.univ X := ⟨Set.mem_univ _, a.2.1.symm ▸ hu, a.2.2.symm ▸ ht⟩
        have ha_mem : a.1 ∈ (edgeSet (q.cons a)) := by simp
        have hinit : initialSegment (q.cons a) a.1 ha_mem = q.cons ⟨a.1, a.2.1, rfl⟩ := by
          simp [initialSegment]
        refine ⟨a.1, ha_mem, ha_cut, fun v hv hvt ↦ ?_, ?_⟩
        · rw [hinit, vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hv
          exact hv.elim (hvq v) fun h ↦ (hvt h).elim
        · ext y; simp only [hinit, edgeSet_cons, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨hy, hyc⟩ ↦ hy.elim id fun hyq ↦
            (hvq (G.tgt y) (tgt_mem_vertices_of_mem_edgeSet hyq) hyc.2.2).elim,
            fun hy ↦ ⟨Or.inl hy, hy ▸ ha_cut⟩⟩

/-- **First in-cut edge of a simple path**: any simple path from `s ∉ X` to `t ∈ X` traverses an
edge `e ∈ inCut G Set.univ X` whose initial segment up to `e` stays outside `X` before `G.tgt e`.
-/
theorem isPath_exists_first_inCut_edge {G : DirectedMultigraph V E} {X : Set V} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (hs : s ∉ X) (ht : t ∈ X) :
    ∃ (e : E) (he : e ∈ (edgeSet p)), e ∈ inCut G Set.univ X ∧
      (∀ v ∈ (initialSegment p e he).vertices, v ≠ G.tgt e → v ∉ X) ∧
      (edgeSet (initialSegment p e he)) ∩ inCut G Set.univ X = {e} :=
  exists_first_inCut_edge_aux p.length p rfl hp hs ht

end WalkSegments

end Papers.arxiv_2602_01184
