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

public import Papers.arxiv_2602_01184.Flames

/-!
# Fillable Vertex Sets and Path-Splitting Helpers (arXiv:2602.01184v1, Section 3)

Develops simple directed `rX`-path helpers, fillable vertex sets (`IsFillable`, `IsFillableIn`),
fillability of the root complement, and the characterization of flames via singleton fillability
for Jankó–Joó (*Well-order a flame*, `arXiv:2602.01184v1`, Section 3).

## Main declarations

- **Path helpers**: `castEnd`, `src_ne_tgt_of_mem_edgeSet`, `src_inj_on_isPath`,
  `tgt_inj_on_isPath`, `eq_of_isPath_edgeSet_subset`, `initialSegment_self_of_tgt_eq`,
  `lastEdge_eq_of_tgt_eq`, `mem_terminalSegment_or_symm`,
  `terminalSegment_edgeSet_subset_sdiff_of_mem`, `isSetPath_root_iff`,
  `isSetPath_root_iff_inter_inCut`.
- **Fillable sets**: `IsFillable`, `IsFillableIn`, `isFillable_compl_singleton_root`,
  `isFillable_singleton_iff_isCoverable`, `isFlame_iff_forall_singleton_isFillable`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 214–223):
- Fillable sets and flame equivalence (lines 216–223): `IsFillable`, `IsFillableIn`,
  `isFillable_compl_singleton_root`, `isFillable_singleton_iff_isCoverable`,
  `isFlame_iff_forall_singleton_isFillable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Simple `rX`-Paths and Path-Splitting Helpers -/

section WalkHelpers

variable {V E : Type*}

/-- Transport the target endpoint of a walk along an equality `t₁ = t₂`. -/
def castEnd {G : DirectedMultigraph V E} {s t₁ t₂ : V} (h : t₁ = t₂)
    (p : ArrowWalk G.ArrowHom s t₁) : ArrowWalk G.ArrowHom s t₂ := h ▸ p

@[simp] theorem vertices_castEnd {G : DirectedMultigraph V E} {s t₁ t₂ : V}
    (h : t₁ = t₂) (p : ArrowWalk G.ArrowHom s t₁) :
    (castEnd h p).vertices = p.vertices := by cases h; rfl

@[simp] theorem edgeSet_castEnd {G : DirectedMultigraph V E} {s t₁ t₂ : V}
    (h : t₁ = t₂) (p : ArrowWalk G.ArrowHom s t₁) :
    edgeSet (castEnd h p) = edgeSet p := by cases h; rfl

@[simp] theorem isPath_castEnd {G : DirectedMultigraph V E} {s t₁ t₂ : V} (h : t₁ = t₂)
    (p : ArrowWalk G.ArrowHom s t₁) : (castEnd h p).IsPath ↔ p.IsPath := by
  cases h; rfl

/-- Transporting the target endpoint of a walk preserves `IsSetPath`. -/
theorem isSetPath_castEnd {G : DirectedMultigraph V E} {F : Set E}
    {A B : Set V} {s t₁ t₂ : V} (h : t₁ = t₂) (p : ArrowWalk G.ArrowHom s t₁) :
    IsSetPath G F A B (castEnd h p) ↔ IsSetPath G F A B p := by cases h; rfl

/-- Pushing a set-path forward from `restrict G F` to `G` characterizes `IsSetPath G F`. -/
theorem isSetPath_mapRestrict {G : DirectedMultigraph V E} {F : Set E} {A B : Set V}
    {s t : V} (p : ArrowWalk (restrict G F).ArrowHom s t) :
    IsSetPath G F A B (mapRestrict p) ↔ IsSetPath (restrict G F) Set.univ A B p := by
  simp only [isSetPath_iff, isPath_mapRestrict, vertices_mapRestrict, edgeSet_mapRestrict_subset,
    Set.subset_univ, true_and]

/-- Lifting a set-path from `G` to `restrict G F` characterizes `IsSetPath G F`. -/
theorem isSetPath_liftRestrict {G : DirectedMultigraph V E} {F : Set E} {A B : Set V}
    {s t : V} (p : ArrowWalk G.ArrowHom s t) (hp : edgeSet p ⊆ F) :
    IsSetPath (restrict G F) Set.univ A B (liftRestrict p hp) ↔ IsSetPath G F A B p := by
  rw [← isSetPath_mapRestrict, mapRestrict_liftRestrict]

/-- No edge of a simple path `p` from `s` to `t` has source equal to the target `t`. -/
theorem src_ne_tgt_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e : E} (he : e ∈ edgeSet p) :
    G.src e ≠ t := by
  rw [mem_edgeSet, ← mem_arrows_iff_mem_walkEdges (a := ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩)] at he
  exact hp.source_ne_target_of_mem_arrows he

/-- In a simple path, distinct edges have distinct sources. -/
theorem src_inj_on_isPath {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e₁ e₂ : E}
    (h₁ : e₁ ∈ edgeSet p) (h₂ : e₂ ∈ edgeSet p) (hs : G.src e₁ = G.src e₂) : e₁ = e₂ := by
  induction p with
  | nil => simp at h₁
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    have hnot : ∀ e ∈ edgeSet q, G.src e ≠ u := fun e he hsrc ↦ by
      obtain ⟨p₁, p₂, hqeq⟩ := exists_eq_comp_cons_comp_of_mem_edgeSet he
      have hr := ((hqeq ▸ hp.of_cons) : (p₁.comp (((nil (G.src e)).cons
        ⟨e, rfl, rfl⟩).comp p₂)).IsPath).of_comp_right
      rw [isPath_def, vertices_nil_cons_comp, List.nodup_cons] at hr
      exact hr.1 (hsrc ▸ @Quiver.Path.end_mem_vertices V ⟨G.ArrowHom⟩ _ _ p₂)
    simp only [edgeSet_cons, Set.mem_insert_iff] at h₁ h₂
    rcases h₁ with rfl | h₁q <;> rcases h₂ with rfl | h₂q
    · rfl
    · exact absurd (hs.symm.trans a.2.1) (hnot e₂ h₂q)
    · exact absurd (hs.trans a.2.1) (hnot e₁ h₁q)
    · exact ih hp.of_cons h₁q h₂q

/-- In a simple path, distinct edges have distinct targets. -/
theorem tgt_inj_on_isPath {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e₁ e₂ : E}
    (h₁ : e₁ ∈ edgeSet p) (h₂ : e₂ ∈ edgeSet p) (ht : G.tgt e₁ = G.tgt e₂) : e₁ = e₂ := by
  induction p with
  | nil => simp at h₁
  | @cons u x q a ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at a
    have hnot : ∀ e ∈ edgeSet q, G.tgt e ≠ x := fun e he hte ↦
      hp.target_notMem_vertices_of_cons (hte ▸ tgt_mem_vertices_of_mem_edgeSet he)
    simp only [edgeSet_cons, Set.mem_insert_iff] at h₁ h₂
    rcases h₁ with rfl | h₁q <;> rcases h₂ with rfl | h₂q
    · rfl
    · exact absurd (ht.symm.trans a.2.2) (hnot e₂ h₂q)
    · exact absurd (ht.trans a.2.2) (hnot e₁ h₁q)
    · exact ih hp.of_cons h₁q h₂q

/-- A simple path `p` determines any simple subpath `w` between `u` and `v` by its edge set. -/
theorem eq_of_isPath_edgeSet_subset {G : DirectedMultigraph V E} {s t u v : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath)
    {w₁ w₂ : ArrowWalk G.ArrowHom u v} (hw₁ : w₁.IsPath) (hw₂ : w₂.IsPath)
    (h₁ : edgeSet w₁ ⊆ edgeSet p) (h₂ : edgeSet w₂ ⊆ edgeSet p) : w₁ = w₂ := by
  induction w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | @cons y _ q₂ _ =>
      change ArrowWalk G.ArrowHom u y at q₂
      exact (hw₂.target_notMem_vertices_of_cons
        (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ q₂)).elim
  | @cons y₁ z q₁ a₁ ih =>
    change ArrowWalk G.ArrowHom u y₁ at q₁; change G.ArrowHom y₁ z at a₁
    cases w₂ with
    | nil =>
      exact (hw₁.target_notMem_vertices_of_cons
        (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ q₁)).elim
    | @cons y₂ _ q₂ a₂ =>
      change ArrowWalk G.ArrowHom u y₂ at q₂; change G.ArrowHom y₂ z at a₂
      have haeq := tgt_inj_on_isPath hp (h₁ (by simp)) (h₂ (by simp)) (a₁.2.2.trans a₂.2.2.symm)
      have hy : y₁ = y₂ := a₁.2.1.symm.trans (haeq ▸ a₂.2.1)
      subst hy; have ha_eq : a₁ = a₂ := Subtype.ext haeq; subst ha_eq
      exact congrArg (·.cons a₁) (ih hw₁.of_cons hw₂.of_cons
        (fun e he ↦ h₁ (by simp [he])) (fun e he ↦ h₂ (by simp [he])))

/-- The initial segment of a simple path at an edge ending at its target equals the full path. -/
theorem initialSegment_self_of_tgt_eq {G : DirectedMultigraph V E} {s : V} {e : E}
    {p : ArrowWalk G.ArrowHom s (G.tgt e)} (hp : p.IsPath) (he : e ∈ edgeSet p) :
    initialSegment p e he = p :=
  eq_of_isPath_edgeSet_subset hp (isPath_initialSegment hp e he) hp
    (initialSegment_edgeSet_subset p e he) Set.Subset.rfl

private theorem initialSegment_comp_left_of_isPath {G : DirectedMultigraph V E} {s u t : V}
    {p₁ : ArrowWalk G.ArrowHom s u} {p₂ : ArrowWalk G.ArrowHom u t}
    (hp : (p₁.comp p₂).IsPath) {e : E} (he₁ : e ∈ edgeSet p₁)
    (he : e ∈ edgeSet (p₁.comp p₂)) :
    initialSegment (p₁.comp p₂) e he = initialSegment p₁ e he₁ :=
  eq_of_isPath_edgeSet_subset hp (isPath_initialSegment hp e he)
    (isPath_initialSegment hp.of_comp_left e he₁)
    (initialSegment_edgeSet_subset _ e he)
    ((initialSegment_edgeSet_subset _ e he₁).trans (by simp))

/-- An edge of a simple path ending at the path target is its final edge. -/
theorem lastEdge_eq_of_tgt_eq {G : DirectedMultigraph V E} {s : V} {e : E}
    {p : ArrowWalk G.ArrowHom s (G.tgt e)} (hp : p.IsPath) (he : e ∈ edgeSet p)
    (hst : s ≠ G.tgt e) : lastEdge p hst = e :=
  ((isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hst hp he).mp rfl).symm

private theorem split_at_edge_segments {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e : E} (he : e ∈ edgeSet p) :
    ∃ (p₁ : ArrowWalk G.ArrowHom s (G.src e))
      (p₂ : ArrowWalk G.ArrowHom (G.tgt e) t),
      p = p₁.comp (((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp p₂) ∧
      initialSegment p e he = p₁.cons ⟨e, rfl, rfl⟩ ∧
      terminalSegment p e he = ((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp p₂ ∧
      e ∉ edgeSet p₁ ∧ e ∉ edgeSet p₂ := by
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_comp_cons_comp_of_mem_edgeSet he
  let mid : ArrowWalk G.ArrowHom (G.src e) (G.tgt e) := (nil (G.src e)).cons ⟨e, rfl, rfl⟩
  have hp_assoc : (p₁.comp mid).comp p₂ = p₁.comp (mid.comp p₂) :=
    @Quiver.Path.comp_assoc V ⟨G.ArrowHom⟩ _ _ _ _ p₁ mid p₂
  have hnodup := isPath_nodup_walkEdges hp
  rw [walkEdges_comp, walkEdges_comp, List.nodup_append, List.nodup_append] at hnodup
  exact ⟨p₁, p₂, rfl,
    eq_of_isPath_edgeSet_subset hp (isPath_initialSegment hp e he) (hp_assoc ▸ hp).of_comp_left
      (initialSegment_edgeSet_subset _ e he) (fun x hx ↦ by
        simp only [edgeSet_cons, edgeSet_comp, edgeSet_nil, Set.mem_insert_iff, Set.mem_union,
          Set.mem_empty_iff_false, or_false] at hx ⊢; tauto),
    eq_of_isPath_edgeSet_subset hp (isPath_terminalSegment hp e he) hp.of_comp_right
      (terminalSegment_edgeSet_subset _ e he) (fun x hx ↦ by
        simp only [edgeSet_comp, Set.mem_union] at hx ⊢; exact Or.inr hx),
    fun h ↦ hnodup.2.2 e h e (by simp) rfl, fun h ↦ hnodup.2.1.2.2 e (by simp) e h rfl⟩

/-- Of two distinct edges on a simple path, one lies in the terminal segment at the other. -/
theorem mem_terminalSegment_or_symm {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e₁ e₂ : E}
    (he₁ : e₁ ∈ edgeSet p) (he₂ : e₂ ∈ edgeSet p) (hne : e₁ ≠ e₂) :
    e₂ ∈ edgeSet (terminalSegment p e₁ he₁) ∨ e₁ ∈ edgeSet (terminalSegment p e₂ he₂) := by
  by_contra hnone; push Not at hnone
  obtain ⟨p₁, p₂, hpeq, hinit₁, -, he₁_not₁, -⟩ := split_at_edge_segments hp he₁
  have he₂_p₁ : e₂ ∈ edgeSet p₁ := by
    rcases (initialSegment_edgeSet_union_terminalSegment hp e₁ he₁).symm.subset he₂ with h | h
    · rw [hinit₁, edgeSet_cons, Set.mem_insert_iff] at h
      exact h.resolve_left (fun h' ↦ hne h'.symm)
    · exact (hnone.1 h).elim
  have hp_lr : (p₁.comp (((nil (G.src e₁)).cons ⟨e₁, rfl, rfl⟩).comp p₂)).IsPath := hpeq ▸ hp
  have he₂_comp : e₂ ∈ edgeSet (p₁.comp (((nil (G.src e₁)).cons ⟨e₁, rfl, rfl⟩).comp p₂)) :=
    hpeq ▸ he₂
  have he₁_in_init₂ : e₁ ∈ edgeSet (initialSegment p e₂ he₂) :=
    ((initialSegment_edgeSet_union_terminalSegment hp e₂ he₂).symm.subset he₁).resolve_right
      hnone.2
  apply he₁_not₁; apply initialSegment_edgeSet_subset p₁ e₂ he₂_p₁
  rw [← initialSegment_comp_left_of_isPath hp_lr he₂_p₁ he₂_comp]; subst hpeq; exact he₁_in_init₂

/-- The terminal segment at a later edge is strictly smaller than that at an earlier edge. -/
theorem terminalSegment_edgeSet_subset_sdiff_of_mem {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e₁ e₂ : E}
    (he₁ : e₁ ∈ edgeSet p) (he₂ : e₂ ∈ edgeSet p) (hne : e₁ ≠ e₂)
    (he₂_term : e₂ ∈ edgeSet (terminalSegment p e₁ he₁)) :
    edgeSet (terminalSegment p e₂ he₂) ⊆ edgeSet (terminalSegment p e₁ he₁) \ {e₁} := by
  obtain ⟨p₁, p₂, hpeq, _, hterm₁, _, he₁_not₂⟩ := split_at_edge_segments hp he₁
  have hp₂_mem : e₂ ∈ edgeSet p₂ := by
    rw [hterm₁, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at he₂_term
    exact he₂_term.resolve_left (fun h ↦ hne h.symm)
  have hp₂_path : p₂.IsPath := (hpeq ▸ hp).of_comp_right.of_comp_right
  obtain ⟨q₁, q₂, hqeq, _, _, -, -⟩ := split_at_edge_segments hp₂_path hp₂_mem
  let seg := ((nil (G.src e₂)).cons ⟨e₂, rfl, rfl⟩).comp q₂
  have hseg_sub_p₂ : edgeSet seg ⊆ edgeSet p₂ := fun x hx ↦ by
    rw [hqeq, edgeSet_comp]; exact Or.inr hx
  have hterm₂_eq : terminalSegment p e₂ he₂ = seg :=
    eq_of_isPath_edgeSet_subset hp (isPath_terminalSegment hp e₂ he₂)
      (hqeq ▸ hp₂_path).of_comp_right (terminalSegment_edgeSet_subset p e₂ he₂)
      (hseg_sub_p₂.trans fun x hx ↦ by rw [hpeq]; simp [hx])
  intro x hx; rw [hterm₂_eq] at hx
  have hxp₂ := hseg_sub_p₂ hx
  exact ⟨by rw [hterm₁, edgeSet_comp]; exact Or.inr hxp₂,
    fun hxe₁ ↦ he₁_not₂ (hxe₁ ▸ hxp₂)⟩

/-- Characterization of simple `rX`-paths (`r ∉ X`, `t ∈ X`): a simple directed path from `r`
to `t` whose vertices other than `t` all lie outside `X`. -/
theorem isSetPath_root_iff {G : DirectedMultigraph V E} {r : V} {X : Set V} (hrX : r ∉ X)
    {t : V} (ht : t ∈ X) (p : ArrowWalk G.ArrowHom r t) :
    IsSetPath G Set.univ {r} X p ↔ p.IsPath ∧ ∀ v ∈ p.vertices, v ≠ t → v ∉ X := by
  classical
  simp only [isSetPath_iff, Set.mem_singleton_iff, Set.subset_univ, true_and, ht]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun v hv hvt ↦ if hvr : v = r then hvr ▸ hrX else (h v hv hvr hvt).2⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun v hv hvr hvt ↦ ⟨hvr, h v hv hvt⟩⟩⟩

/-- Characterization of simple `rX`-paths (`r ∉ X`, `t ∈ X`) via the in-cut `inCut G Set.univ X`:
`p` is an `rX`-path iff it is a simple path meeting `inCut G Set.univ X` only at its last edge. -/
theorem isSetPath_root_iff_inter_inCut {G : DirectedMultigraph V E} {r : V} {X : Set V}
    (hrX : r ∉ X) {t : V} (ht : t ∈ X) (p : ArrowWalk G.ArrowHom r t) :
    IsSetPath G Set.univ {r} X p ↔
      p.IsPath ∧
        edgeSet p ∩ inCut G Set.univ X = {lastEdge p (fun h : r = t ↦ hrX (h ▸ ht))} := by
  have hrt : r ≠ t := fun h ↦ hrX (h ▸ ht)
  rw [isSetPath_root_iff hrX ht]
  constructor
  · rintro ⟨hp, hnot⟩; refine ⟨hp, Set.Subset.antisymm ?_ ?_⟩
    · intro e ⟨hep, hecut⟩
      have hvt : G.tgt e = t := by_contra fun hne ↦
        hnot (G.tgt e) (tgt_mem_vertices_of_mem_edgeSet hep) hne hecut.2.2
      exact Set.mem_singleton_iff.mpr
        ((isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hrt hp hep).mp hvt)
    · rw [Set.singleton_subset_iff]
      exact ⟨lastEdge_mem_edgeSet p hrt, Set.mem_univ _, hnot _
        (src_mem_vertices_of_mem_edgeSet (lastEdge_mem_edgeSet p hrt))
        (src_ne_tgt_of_mem_edgeSet hp (lastEdge_mem_edgeSet p hrt)), by simp [ht]⟩
  · rintro ⟨hp, hinter⟩; refine ⟨hp, fun v hv hvt hvX ↦ ?_⟩
    obtain ⟨p₁, p₂, hpeq⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.ArrowHom⟩ _ _ p v hv
    change ArrowWalk G.ArrowHom r v at p₁; change ArrowWalk G.ArrowHom v t at p₂
    obtain ⟨e, he₁, hecut, -⟩ := exists_last_inCut_edge p₁ hrX hvX
    have he_eq : e = lastEdge p hrt := Set.mem_singleton_iff.mp <| hinter.subset
      ⟨by rw [hpeq, edgeSet_comp]; exact Or.inl he₁, hecut⟩
    cases p₂ with
    | nil => exact hvt rfl
    | @cons u _ q₂ a =>
      change ArrowWalk G.ArrowHom v u at q₂; change G.ArrowHom u t at a
      have hcons : p = (p₁.comp q₂).cons a := by rw [hpeq]; rfl
      have hnodup := isPath_nodup_walkEdges hp
      rw [hcons, walkEdges_cons, List.nodup_append] at hnodup
      have ha_eq : lastEdge p hrt = a.1 := by rw [hcons, lastEdge_cons]
      have he_left : e ∈ G.walkEdges (p₁.comp q₂) := by
        rw [walkEdges_comp, List.mem_append]; exact Or.inl (mem_edgeSet.mp he₁)
      exact hnodup.2.2 a.1 (ha_eq ▸ he_eq ▸ he_left) a.1 (List.mem_singleton_self a.1) rfl

end WalkHelpers

/-! ### 2. Fillable Sets and Flame Equivalence -/

section Fillable

variable {V E : Type*}

/-- A vertex set `X` is `r`-**fillable** in `G` if `r ∉ X` and there exists a family of pairwise
edge-disjoint simple `rX`-paths in `G` indexed by `e ∈ inCut G Set.univ X` such that each path
terminates with `e`. -/
def IsFillable (G : DirectedMultigraph V E) (r : V) (X : Set V) : Prop :=
  r ∉ X ∧
    ∃ P : ∀ e : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt e.1),
      (∀ e, IsSetPath G Set.univ {r} X (P e)) ∧
      Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
      ∀ e : inCut G Set.univ X, e.1 ∈ edgeSet (P e)

theorem isFillable_def (G : DirectedMultigraph V E) (r : V) (X : Set V) :
    IsFillable G r X ↔
      r ∉ X ∧
        ∃ P : ∀ e : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt e.1),
          (∀ e, IsSetPath G Set.univ {r} X (P e)) ∧
          Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
          ∀ e : inCut G Set.univ X, e.1 ∈ edgeSet (P e) := Iff.rfl

theorem isFillable_iff {G : DirectedMultigraph V E} {r : V} {X : Set V} :
    IsFillable G r X ↔
      r ∉ X ∧
        ∃ P : ∀ e : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt e.1),
          (∀ e, IsSetPath G Set.univ {r} X (P e)) ∧
          Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
          ∀ e : inCut G Set.univ X, e.1 ∈ edgeSet (P e) := Iff.rfl

/-- Every `r`-fillable vertex set avoids `r`. -/
theorem IsFillable.root_notMem {G : DirectedMultigraph V E} {r : V} {X : Set V}
    (hX : IsFillable G r X) : r ∉ X := hX.1

/-- Characterization of `IsFillable G r X` stating explicitly that each path `P e` has `lastEdge`
equal to `e.1`. -/
theorem isFillable_iff_exists_lastEdge {G : DirectedMultigraph V E} {r : V} {X : Set V}
    (hrX : r ∉ X) :
    IsFillable G r X ↔
      ∃ P : ∀ e : inCut G Set.univ X, ArrowWalk G.ArrowHom r (G.tgt e.1),
        (∀ e, IsSetPath G Set.univ {r} X (P e)) ∧
        Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
        ∀ e : inCut G Set.univ X,
          lastEdge (P e) (fun h : r = G.tgt e.1 ↦ hrX (h ▸ e.2.2.2)) = e.1 := by
  rw [isFillable_iff]
  refine ⟨fun ⟨_, P, hsp, hdisj, hmem⟩ ↦ ⟨P, hsp, hdisj, fun e ↦
      lastEdge_eq_of_tgt_eq (isSetPath_iff.mp (hsp e)).2.2.1 (hmem e)
        (fun h : r = G.tgt e.1 ↦ hrX (h ▸ e.2.2.2))⟩,
    fun ⟨P, hsp, hdisj, hlast⟩ ↦ ⟨hrX, P, hsp, hdisj, fun e ↦ ?_⟩⟩
  have hm := lastEdge_mem_edgeSet (P e) (fun h : r = G.tgt e.1 ↦ hrX (h ▸ e.2.2.2))
  rwa [hlast e] at hm

/-- A vertex set `X` is `r`-fillable inside edge subset `F : Set E` if it is `r`-fillable in
`restrict G F`. -/
def IsFillableIn (G : DirectedMultigraph V E) (r : V) (F : Set E) (X : Set V) : Prop :=
  IsFillable (restrict G F) r X

theorem isFillableIn_def (G : DirectedMultigraph V E) (r : V) (F : Set E) (X : Set V) :
    IsFillableIn G r F X ↔ IsFillable (restrict G F) r X := Iff.rfl

/-- Characterization of `IsFillableIn G r F X` directly in terms of `G`-paths using edges in `F`.
-/
theorem isFillableIn_iff {G : DirectedMultigraph V E} {r : V} {F : Set E} {X : Set V} :
    IsFillableIn G r F X ↔
      r ∉ X ∧
        ∃ P : ∀ e : inCut G F X, ArrowWalk G.ArrowHom r (G.tgt e.1),
          (∀ e, IsSetPath G F {r} X (P e)) ∧
          Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
          ∀ e : inCut G F X, e.1 ∈ edgeSet (P e) := by
  rw [isFillableIn_def, isFillable_iff]
  refine and_congr Iff.rfl ⟨fun ⟨P, hsp, hdisj, hmem⟩ ↦ ?_, fun ⟨P, hsp, hdisj, hmem⟩ ↦ ?_⟩
  · let toCut (e : inCut G F X) : inCut (restrict G F) Set.univ X :=
      ⟨⟨e.1, e.2.1⟩, Set.mem_univ _, e.2.2⟩
    let Q (e : inCut G F X) : ArrowWalk G.ArrowHom r (G.tgt e.1) :=
      castEnd (restrict_tgt G F ⟨e.1, e.2.1⟩) (mapRestrict (P (toCut e)))
    refine ⟨Q, fun e ↦ (isSetPath_castEnd _ _).mpr ((isSetPath_mapRestrict _).mpr (hsp _)),
      fun e₁ e₂ hne ↦ ?_, fun e ↦ ?_⟩
    · simp only [Q, edgeSet_castEnd]
      exact disjoint_edgeSet_mapRestrict_iff.mpr
        (@hdisj (toCut e₁) (toCut e₂) fun h ↦ hne (Subtype.ext (congrArg (fun a ↦ a.1.1) h)))
    · simp only [Q, edgeSet_castEnd, edgeSet_mapRestrict]
      exact ⟨⟨e.1, e.2.1⟩, hmem (toCut e), rfl⟩
  · let fromCut (e : inCut (restrict G F) Set.univ X) : inCut G F X := ⟨e.1.1, e.1.2, e.2.2⟩
    let Q (e : inCut (restrict G F) Set.univ X) :
        ArrowWalk (restrict G F).ArrowHom r ((restrict G F).tgt e.1) :=
      castEnd (restrict_tgt G F e.1).symm
        (liftRestrict (P (fromCut e)) (isSetPath_iff.mp (hsp (fromCut e))).2.2.2.1)
    refine ⟨Q, fun e ↦ (isSetPath_castEnd _ _).mpr ((isSetPath_liftRestrict _ _).mpr (hsp _)),
      fun e₁ e₂ hne ↦ ?_, fun e ↦ ?_⟩
    · simp only [Q, edgeSet_castEnd, disjoint_edgeSet_liftRestrict_iff]
      exact @hdisj (fromCut e₁) (fromCut e₂)
        fun h ↦ hne (Subtype.ext (Subtype.ext (congrArg (fun a : inCut G F X ↦ a.1) h)))
    · have hsub : Subtype.val '' edgeSet (Q e) = edgeSet (P (fromCut e)) := by
        simp only [Q, edgeSet_castEnd, ← edgeSet_mapRestrict, mapRestrict_liftRestrict]
      obtain ⟨⟨a, haF⟩, ha, ha_eq⟩ := hsub.symm ▸ hmem (fromCut e)
      have ha' : (⟨a, haF⟩ : F) = e.1 := Subtype.ext ha_eq
      rwa [ha'] at ha

@[simp]
theorem isFillable_empty (G : DirectedMultigraph V E) (r : V) : IsFillable G r ∅ :=
  ⟨Set.notMem_empty r, fun e ↦ (Set.notMem_empty _ e.2.2.2).elim,
    fun e ↦ (Set.notMem_empty _ e.2.2.2).elim, fun e₁ ↦ (Set.notMem_empty _ e₁.2.2.2).elim,
    fun e ↦ (Set.notMem_empty _ e.2.2.2).elim⟩

/-- The complement `{r}ᶜ` of the root is always fillable in `G`. -/
theorem isFillable_compl_singleton_root (G : DirectedMultigraph V E) (r : V) :
    IsFillable G r ({r}ᶜ) := by
  have hr : r ∉ ({r}ᶜ : Set V) := Set.notMem_compl_iff.mpr rfl
  refine ⟨hr, fun e ↦ (nil r).cons ⟨e.1, Set.notMem_compl_iff.mp e.2.2.1, rfl⟩,
    fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e ↦ by simp⟩
  · refine ⟨rfl, e.2.2.2, ?_, Set.subset_univ _, fun v hv hvr hvt ↦ ?_⟩
    · rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
      exact List.nodup_cons.mpr ⟨fun h ↦ e.2.2.2 (List.mem_singleton.mp h).symm,
        List.nodup_singleton _⟩
    · rw [vertices_cons, vertices_nil, List.concat_eq_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      exact (hv.elim hvr hvt).elim
  · simp only [edgeSet_cons, edgeSet_nil, Set.disjoint_left, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false]
    intro x hx₁ hx₂; exact hne (Subtype.ext (hx₁.symm.trans hx₂))

/-- In a loopless digraph, `{v}` is `r`-fillable for `v ≠ r` iff `inEdgesAt G Set.univ v` is
coverable from `r`. -/
theorem isFillable_singleton_iff_isCoverable {G : DirectedMultigraph V E} (hG : G.IsLoopless)
    {r v : V} (hv : v ≠ r) :
    IsFillable G r {v} ↔ IsCoverable G r v (inEdgesAt G Set.univ v) := by
  rw [isFillable_iff, isCoverable_iff_exists_fun]
  have hcut : inCut G Set.univ {v} = inEdgesAt G Set.univ v :=
    inCut_singleton_eq_inEdgesAt hG Set.univ v
  refine ⟨fun ⟨_, P, hsp, hdisj, hmem⟩ ↦ ⟨Set.Subset.rfl, ?_⟩,
    fun ⟨_, P, hP, hdisj, hmem⟩ ↦ ⟨hv.symm, ?_⟩⟩
  · let Q (e : inEdgesAt G Set.univ v) := castEnd e.2.2 (P ⟨e.1, hcut.symm ▸ e.2⟩)
    refine ⟨Q, fun e ↦ (isPath_castEnd _ _).mpr (isSetPath_iff.mp (hsp _)).2.2.1,
      fun e₁ e₂ hne ↦ ?_, fun e ↦ (edgeSet_castEnd _ _).symm ▸ hmem _⟩
    simp only [Q, edgeSet_castEnd]
    exact @hdisj ⟨e₁.1, hcut.symm ▸ e₁.2⟩ ⟨e₂.1, hcut.symm ▸ e₂.2⟩
      fun h ↦ hne (Subtype.ext (congrArg (fun a : inCut G Set.univ {v} ↦ a.1) h))
  · let Q (e : inCut G Set.univ {v}) := castEnd e.2.2.2.symm (P ⟨e.1, hcut ▸ e.2⟩)
    refine ⟨Q, fun e ↦ (isSetPath_castEnd _ _).mpr
        ((isSetPath_singleton_iff G r v _).mpr ⟨rfl, rfl, hP _⟩),
      fun e₁ e₂ hne ↦ ?_, fun e ↦ (edgeSet_castEnd _ _).symm ▸ hmem _⟩
    simp only [Q, edgeSet_castEnd]
    exact @hdisj ⟨e₁.1, hcut ▸ e₁.2⟩ ⟨e₂.1, hcut ▸ e₂.2⟩
      fun h ↦ hne (Subtype.ext (congrArg (fun a : inEdgesAt G Set.univ v ↦ a.1) h))

/-- A loopless `r`-rooted directed multigraph `G` is a flame iff `{v}` is `r`-fillable for every
`v ≠ r`. -/
theorem isFlame_iff_forall_singleton_isFillable (G : DirectedMultigraph V E) {r : V}
    (hG : G.IsLoopless) (hr : G.IsRooted r) :
    IsFlame G r ↔ ∀ v ≠ r, IsFillable G r {v} := by
  rw [isFlame_iff]
  refine ⟨fun ⟨_, _, h⟩ v hv ↦ (isFillable_singleton_iff_isCoverable hG hv).mpr (h v hv),
    fun h ↦ ⟨hG, hr, fun v hv ↦ (isFillable_singleton_iff_isCoverable hG hv).mp (h v hv)⟩⟩

end Fillable

end Papers.arxiv_2602_01184
