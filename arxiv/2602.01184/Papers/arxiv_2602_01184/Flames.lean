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

public import Papers.arxiv_2602_01184.WalkSegments

import Mathlib.Tactic.FinCases

/-!
# Set-Paths, Coverability, Flames, and Transversals (arXiv:2602.01184v1, Section 2)

Develops the Section 2 $XY$-path, coverability $\mathcal{G}_D(v)$, flame, and transversal
definitions and API for Jankó–Joó (*Well-order a flame*, `arXiv:2602.01184v1`), together with the
finite-graph equivalence bridge to `TauCeti.ArrowSubgraph.IsFlame` and a concrete parallel-edge
witness on `Fin 3`.

## Main declarations

- **$XY$-paths, coverability, flames, and transversals**: `IsSetPath`, `IsCoverable`, `IsFlame`,
  `IsFlameIn`, `IsTransversal`.
- **Finite equivalence bridge & witnesses**: `toArrow`, `arrowFinset`,
  `isFlameIn_iff_arrowSubgraph_isFlame`, `isFlame_iff_arrowSubgraph_isFlame`,
  `fin3ParallelGraph`, `fin3Parallel_flame_witness`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 2,
lines 195–210):
- $XY$-paths, $\mathcal{G}_D(v)$, flames, and transversals: `IsSetPath`, `IsCoverable`, `IsFlame`,
  `IsFlameIn`, `IsTransversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 4. `XY`-Paths, Coverability `𝒢_D(v)`, Flames, and Transversals -/

section PathCoverFlameAndTransversal

variable {V E : Type*}

/-- An `XY`-path in `(V, F)`: a simple directed path starting in `X`, ending in `Y`, using only
edges in `F`, and visiting no internal vertex in `X ∪ Y`. -/
def IsSetPath (G : DirectedMultigraph V E) (F : Set E) (X Y : Set V) {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) : Prop :=
  s ∈ X ∧ t ∈ Y ∧ p.IsPath ∧ (edgeSet p) ⊆ F ∧
    ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ X ∧ v ∉ Y

theorem isSetPath_def (G : DirectedMultigraph V E) (F : Set E) (X Y : Set V) {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) :
    IsSetPath G F X Y p ↔
      s ∈ X ∧ t ∈ Y ∧ p.IsPath ∧ (edgeSet p) ⊆ F ∧
        ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ X ∧ v ∉ Y := Iff.rfl

@[simp, grind =]
theorem isSetPath_iff {G : DirectedMultigraph V E} {F : Set E} {X Y : Set V} {s t : V}
    {p : TauCeti.ArrowWalk G.ArrowHom s t} :
    IsSetPath G F X Y p ↔
      s ∈ X ∧ t ∈ Y ∧ p.IsPath ∧ (edgeSet p) ⊆ F ∧
        ∀ v ∈ p.vertices, v ≠ s → v ≠ t → v ∉ X ∧ v ∉ Y := Iff.rfl

theorem isSetPath_singleton_iff (G : DirectedMultigraph V E) (r v : V) {s t : V}
    (p : TauCeti.ArrowWalk G.ArrowHom s t) :
    IsSetPath G Set.univ {r} {v} p ↔ s = r ∧ t = v ∧ p.IsPath := by
  simp only [isSetPath_iff, Set.mem_singleton_iff, Set.subset_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun x _ hxs hxt ↦ ⟨h1 ▸ hxs, h2 ▸ hxt⟩⟩⟩

theorem IsSetPath.mono {G : DirectedMultigraph V E} {F₁ F₂ : Set E} (h : F₁ ⊆ F₂)
    {X Y : Set V} {s t : V} {p : TauCeti.ArrowWalk G.ArrowHom s t}
    (hp : IsSetPath G F₁ X Y p) : IsSetPath G F₂ X Y p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans h, hp.2.2.2.2⟩

/-- Membership `I ∈ 𝒢_D(v)`: `I ⊆ δ_D(v)` is covered by pairwise edge-disjoint simple
`rv`-paths in `G`. -/
def IsCoverable (G : DirectedMultigraph V E) (r v : V) (I : Set E) : Prop :=
  I ⊆ inEdgesAt G Set.univ v ∧
    ∃ Ps : Set (TauCeti.ArrowWalk G.ArrowHom r v),
      (∀ p ∈ Ps, p.IsPath) ∧
      Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
      I ⊆ ⋃ p ∈ Ps, (edgeSet p)

theorem isCoverable_def (G : DirectedMultigraph V E) (r v : V) (I : Set E) :
    IsCoverable G r v I ↔
      I ⊆ inEdgesAt G Set.univ v ∧
        ∃ Ps : Set (TauCeti.ArrowWalk G.ArrowHom r v),
          (∀ p ∈ Ps, p.IsPath) ∧
          Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
          I ⊆ ⋃ p ∈ Ps, (edgeSet p) := Iff.rfl

theorem isCoverable_iff {G : DirectedMultigraph V E} {r v : V} {I : Set E} :
    IsCoverable G r v I ↔
      I ⊆ inEdgesAt G Set.univ v ∧
        ∃ Ps : Set (TauCeti.ArrowWalk G.ArrowHom r v),
          (∀ p ∈ Ps, p.IsPath) ∧
          Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
          I ⊆ ⋃ p ∈ Ps, (edgeSet p) := Iff.rfl

@[simp] theorem isCoverable_empty (G : DirectedMultigraph V E) (r v : V) :
    IsCoverable G r v ∅ :=
  ⟨Set.empty_subset _, ∅, fun _ h ↦ h.elim, Set.pairwise_empty _, Set.empty_subset _⟩

theorem IsCoverable.mono {G : DirectedMultigraph V E} {r v : V} {I J : Set E} (hJI : J ⊆ I)
    (hI : IsCoverable G r v I) : IsCoverable G r v J :=
  ⟨hJI.trans hI.1, let ⟨Ps, hP, hdisj, hcov⟩ := hI.2; ⟨Ps, hP, hdisj, hJI.trans hcov⟩⟩

/-- Indexed path-family characterization of `IsCoverable G r v I`. -/
theorem isCoverable_iff_exists_fun (G : DirectedMultigraph V E) (r v : V) (I : Set E) :
    IsCoverable G r v I ↔
      I ⊆ inEdgesAt G Set.univ v ∧
        ∃ P : I → TauCeti.ArrowWalk G.ArrowHom r v,
          (∀ e, (P e).IsPath) ∧
          Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
          ∀ e : I, e.1 ∈ (edgeSet (P e)) := by
  classical
  constructor
  · rintro ⟨hI, Ps, hP, hdisj, hcov⟩
    have hex : ∀ e : I, ∃ p ∈ Ps, e.1 ∈ (edgeSet p) :=
      fun e ↦ by simpa only [Set.mem_iUnion, exists_prop] using hcov e.2
    choose P hPmem hPedge using hex
    refine ⟨hI, P, fun e ↦ hP _ (hPmem e), fun e₁ e₂ hne ↦ hdisj (hPmem e₁) (hPmem e₂) fun heq ↦
      hne (Subtype.ext ?_), hPedge⟩
    by_cases hrv : r = v
    · subst hrv; cases hq : P e₁ with
      | nil => have hm := hPedge e₁; rw [hq] at hm; simp at hm
      | @cons u _ q' a =>
        change TauCeti.ArrowWalk G.ArrowHom r u at q'; change G.ArrowHom u r at a
        have hp := hP _ (hPmem e₁); rw [hq] at hp
        exact (hp.target_notMem_vertices_of_cons
          (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ q')).elim
    · have ht₁ := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hrv (hP _ (hPmem e₁)) (hPedge e₁)).mp
        (hI e₁.2).2
      have ht₂ := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hrv (hP _ (hPmem e₁))
        (heq ▸ hPedge e₂)).mp (hI e₂.2).2
      exact ht₁.trans ht₂.symm
  · rintro ⟨hI, P, hP, hdisj, hmem⟩
    refine ⟨hI, Set.range P, by rintro _ ⟨e, rfl⟩; exact hP e,
      by rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne; exact hdisj fun heq ↦ hne (congrArg P heq),
      fun e he ↦ Set.mem_iUnion₂.mpr ⟨P ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩, hmem ⟨e, he⟩⟩⟩

/-- Characterization of `IsCoverable G r v I` where each edge `e ∈ I` is the last edge of `P e`. -/
theorem isCoverable_iff_exists_lastEdge (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r)
    (I : Set E) :
    IsCoverable G r v I ↔
      I ⊆ inEdgesAt G Set.univ v ∧
        ∃ P : I → TauCeti.ArrowWalk G.ArrowHom r v,
          (∀ e, (P e).IsPath) ∧
          Pairwise (fun e₁ e₂ ↦ Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))) ∧
          ∀ e : I, lastEdge (P e) hv.symm = e.1 := by
  rw [isCoverable_iff_exists_fun]
  refine and_congr_right fun hI ↦ ⟨fun ⟨P, hP, hdisj, hmem⟩ ↦ ⟨P, hP, hdisj, fun e ↦
      (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP e) (hmem e)).mp (hI e.2).2 |>.symm⟩,
    fun ⟨P, hP, hdisj, hlast⟩ ↦ ⟨P, hP, hdisj,
      fun e ↦ hlast e ▸ lastEdge_mem_edgeSet (P e) hv.symm⟩⟩

/-- An `r`-rooted loopless digraph `G` is a **flame** if for every `v ≠ r`, `δ_G(v) ∈ 𝒢_G(v)`. -/
def IsFlame (G : DirectedMultigraph V E) (r : V) : Prop :=
  G.IsLoopless ∧ G.IsRooted r ∧ ∀ v, v ≠ r → IsCoverable G r v (inEdgesAt G Set.univ v)

theorem isFlame_def (G : DirectedMultigraph V E) (r : V) :
    IsFlame G r ↔
      G.IsLoopless ∧ G.IsRooted r ∧ ∀ v, v ≠ r → IsCoverable G r v (inEdgesAt G Set.univ v) :=
  Iff.rfl

theorem isFlame_iff {G : DirectedMultigraph V E} {r : V} :
    IsFlame G r ↔
      G.IsLoopless ∧ G.IsRooted r ∧ ∀ v, v ≠ r → IsCoverable G r v (inEdgesAt G Set.univ v) :=
  Iff.rfl

theorem IsFlame.isLoopless {G : DirectedMultigraph V E} {r : V} (h : IsFlame G r) :
    G.IsLoopless := h.1

theorem IsFlame.isRooted {G : DirectedMultigraph V E} {r : V} (h : IsFlame G r) :
    G.IsRooted r := h.2.1

theorem IsFlame.isCoverable_inEdgesAt {G : DirectedMultigraph V E} {r : V} (h : IsFlame G r)
    (v : V) (hv : v ≠ r) : IsCoverable G r v (inEdgesAt G Set.univ v) := h.2.2 v hv

/-- A spanning edge subset `F : Set E` forms an `r`-flame in `G` if `restrict G F` is an
`r`-flame. -/
def IsFlameIn (G : DirectedMultigraph V E) (r : V) (F : Set E) : Prop :=
  IsFlame (restrict G F) r

theorem isFlameIn_def (G : DirectedMultigraph V E) (r : V) (F : Set E) :
    IsFlameIn G r F ↔ IsFlame (restrict G F) r := Iff.rfl

theorem IsFlameIn.isLoopless {G : DirectedMultigraph V E} {r : V} {F : Set E}
    (h : IsFlameIn G r F) : (restrict G F).IsLoopless := h.1

theorem IsFlameIn.isRooted {G : DirectedMultigraph V E} {r : V} {F : Set E}
    (h : IsFlameIn G r F) : (restrict G F).IsRooted r := h.2.1

theorem IsFlameIn.isCoverable_inEdgesAt {G : DirectedMultigraph V E} {r : V} {F : Set E}
    (h : IsFlameIn G r F) (v : V) (hv : v ≠ r) :
    IsCoverable (restrict G F) r v (inEdgesAt (restrict G F) Set.univ v) := h.2.2 v hv

/-- Characterization of `IsFlameIn G r F` directly in terms of `G`-paths whose edges lie in `F`. -/
theorem isFlameIn_iff (G : DirectedMultigraph V E) (r : V) (F : Set E) :
    IsFlameIn G r F ↔
      (∀ e ∈ F, G.src e ≠ G.tgt e) ∧
      (∀ e ∈ F, G.tgt e ≠ r) ∧
      ∀ v, v ≠ r → ∃ Ps : Set (TauCeti.ArrowWalk G.ArrowHom r v),
        (∀ p ∈ Ps, p.IsPath ∧ (edgeSet p) ⊆ F) ∧
        Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
        inEdgesAt G F v ⊆ ⋃ p ∈ Ps, (edgeSet p) := by
  rw [isFlameIn_def, isFlame_iff]
  simp only [isLoopless_def, restrict_src, restrict_tgt, Subtype.forall, isRooted_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun v _ ↦ ?_))
  rw [isCoverable_iff]
  constructor
  · rintro ⟨-, Ps, hP, hdisj, hcov⟩
    refine ⟨mapRestrict '' Ps, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨isPath_mapRestrict.mpr (hP p hp),
        edgeSet_mapRestrict_subset p⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact disjoint_edgeSet_mapRestrict_iff.mpr
        (hdisj hp hq fun hpq ↦ hne (congrArg _ hpq))
    · rintro e ⟨heF, het⟩
      obtain ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (hcov (⟨Set.mem_univ _, het⟩ :
        (⟨e, heF⟩ : F) ∈ inEdgesAt (restrict G F) Set.univ v))
      exact Set.mem_iUnion₂.mpr ⟨mapRestrict p, ⟨p, hp, rfl⟩,
        (edgeSet_mapRestrict p).symm ▸ ⟨⟨e, heF⟩, hpe, rfl⟩⟩
  · rintro ⟨Ps, hP, hdisj, hcov⟩
    let Ps' : Set (TauCeti.ArrowWalk (restrict G F).ArrowHom r v) :=
      {q | ∃ p, ∃ hp : p ∈ Ps, liftRestrict p (hP p hp).2 = q}
    refine ⟨fun _ he ↦ ⟨Set.mem_univ _, he.2⟩, Ps', ?_, ?_, ?_⟩
    · rintro q ⟨p, hp, rfl⟩
      exact (isPath_liftRestrict (hP p hp).2).mpr (hP p hp).1
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
      rw [disjoint_edgeSet_liftRestrict_iff]
      exact hdisj hp₁ hp₂ fun heq ↦ by apply hne; subst heq; rfl
    · rintro ⟨e, heF⟩ ⟨_, het⟩
      obtain ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (hcov ⟨heF, het⟩)
      refine Set.mem_iUnion₂.mpr ⟨liftRestrict p (hP p hp).2, ⟨p, hp, rfl⟩, ?_⟩
      have hsub : Subtype.val '' (edgeSet (liftRestrict p (hP p hp).2)) =
          (edgeSet p) := by
        rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
      obtain ⟨⟨a, haF⟩, ha, hae⟩ := hsub.symm ▸ hpe
      dsimp at hae; subst hae; exact ha

@[simp] theorem isFlameIn_empty (G : DirectedMultigraph V E) (r : V) : IsFlameIn G r ∅ := by
  rw [isFlameIn_iff]
  exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun v _ ↦ ⟨∅, fun _ h ↦ h.elim,
    Set.pairwise_empty _, fun e ⟨he, _⟩ ↦ he.elim⟩⟩

@[simp] theorem isFlameIn_univ_iff (G : DirectedMultigraph V E) (r : V) :
    IsFlameIn G r Set.univ ↔ IsFlame G r := by
  rw [isFlameIn_iff, isFlame_iff, isLoopless_def, isRooted_iff]
  refine and_congr (by simp) (and_congr (by simp) (forall₂_congr fun v _ ↦ ?_))
  rw [isCoverable_iff]; simp

/-- An edge set `S` is a **transversal** of a path system `Ps` if `S ⊆ ⋃ p ∈ Ps, (edgeSet p)` and
every path `p ∈ Ps` contains a unique edge of `S`. -/
def IsTransversal (G : DirectedMultigraph V E) {s t : V}
    (Ps : Set (TauCeti.ArrowWalk G.ArrowHom s t)) (S : Set E) : Prop :=
  S ⊆ (⋃ p ∈ Ps, (edgeSet p)) ∧ ∀ p ∈ Ps, ∃! e ∈ (edgeSet p), e ∈ S

theorem isTransversal_def (G : DirectedMultigraph V E) {s t : V}
    (Ps : Set (TauCeti.ArrowWalk G.ArrowHom s t)) (S : Set E) :
    IsTransversal G Ps S ↔
      S ⊆ (⋃ p ∈ Ps, (edgeSet p)) ∧ ∀ p ∈ Ps, ∃! e ∈ (edgeSet p), e ∈ S := Iff.rfl

theorem isTransversal_iff {G : DirectedMultigraph V E} {s t : V}
    {Ps : Set (TauCeti.ArrowWalk G.ArrowHom s t)} {S : Set E} :
    IsTransversal G Ps S ↔
      S ⊆ (⋃ p ∈ Ps, (edgeSet p)) ∧ ∀ p ∈ Ps, ∃! e ∈ (edgeSet p), e ∈ S := Iff.rfl

end PathCoverFlameAndTransversal

/-! ### 5. Finite-Graph Equivalence Bridge and Concrete Parallel-Edge Witness -/

section FiniteBridge

open TauCeti.ArrowSubgraph

variable {V E : Type*}

/-- Embed an edge `e : E` as a sigma-packed arrow of `G.ArrowHom`. -/
def toArrow (G : DirectedMultigraph V E) (e : E) : Σ u v, G.ArrowHom u v :=
  ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩

theorem toArrow_injective (G : DirectedMultigraph V E) : Function.Injective (toArrow G) :=
  fun _ _ h ↦ congrArg (fun a : Σ u v, G.ArrowHom u v ↦ a.2.2.1) h

/-- Finite arrow subset of `G.ArrowHom` corresponding to `F : Set E`. -/
noncomputable def arrowFinset (G : DirectedMultigraph V E) (F : Set E) [Fintype E] :
    Finset (Σ u v, G.ArrowHom u v) := by
  classical exact (Finset.univ.filter (· ∈ F)).image (toArrow G)

@[simp] theorem mem_arrowFinset {G : DirectedMultigraph V E} {F : Set E} [Fintype E]
    {a : Σ u v, G.ArrowHom u v} : a ∈ arrowFinset G F ↔ a.2.2.1 ∈ F := by
  classical
  rcases a with ⟨u, v, e, rfl, rfl⟩
  simp only [arrowFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨e', he', h⟩ ↦ (toArrow_injective G h) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

private def restrictHomWalkToWalk {G : DirectedMultigraph V E} {F : Set E} [Fintype E] {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s t →
      TauCeti.ArrowWalk G.ArrowHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (restrictHomWalkToWalk p).cons e.1

private def walkToRestrictHomWalk {G : DirectedMultigraph V E} {F : Set E} [Fintype E] {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk G.ArrowHom s t), (edgeSet p) ⊆ F →
      TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s t
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e, hp =>
    (walkToRestrictHomWalk p fun a ha ↦ hp (by simp [ha])).cons
      ⟨e, mem_arrowFinset.mpr (hp (by simp))⟩

private theorem restrictHomWalkToWalk_vertices {G : DirectedMultigraph V E} {F : Set E}
    [Fintype E] {s t : V} (p : TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s t) :
    (restrictHomWalkToWalk p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | @cons u x q a ih =>
    change TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s u at q
    change restrictHom (arrowFinset G F) u x at a
    have hcons : restrictHomWalkToWalk (q.cons a) = (restrictHomWalkToWalk q).cons a.1 := rfl
    rw [hcons, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

private theorem restrictHomWalkToWalk_isPath {G : DirectedMultigraph V E} {F : Set E} [Fintype E]
    {s t : V} {p : TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s t} :
    (restrictHomWalkToWalk p).IsPath ↔ p.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.isPath_def, restrictHomWalkToWalk_vertices]

private theorem mem_edgeSet_restrictHomWalkToWalk_iff {G : DirectedMultigraph V E} {F : Set E}
    [Fintype E] {s t : V} (p : TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s t) {e : E} :
    e ∈ (edgeSet (restrictHomWalkToWalk p)) ↔ ∃ a ∈ p.arrows, a.2.2.1.1 = e := by
  induction p with
  | nil => simp [restrictHomWalkToWalk]
  | @cons u x q a ih =>
    change TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s u at q
    change restrictHom (arrowFinset G F) u x at a
    have hcons : restrictHomWalkToWalk (q.cons a) = (restrictHomWalkToWalk q).cons a.1 := rfl
    rw [hcons, edgeSet_cons, Set.mem_insert_iff, ih,
      TauCeti.ArrowWalk.arrows_cons]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun he ↦ ⟨⟨u, x, a⟩, Or.inr rfl, he.symm⟩) fun ⟨b, hb, h⟩ ↦
        ⟨b, Or.inl hb, h⟩,
      fun ⟨b, hb, h⟩ ↦ hb.elim (fun hb ↦ Or.inr ⟨b, hb, h⟩) fun hb ↦ Or.inl (hb ▸ h).symm⟩

private theorem restrictHomWalkToWalk_disjoint_iff {G : DirectedMultigraph V E} {F : Set E}
    [Fintype E] {s₁ t₁ s₂ t₂ : V}
    {p₁ : TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s₁ t₁}
    {p₂ : TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) s₂ t₂} :
    Disjoint (edgeSet (restrictHomWalkToWalk p₁)) (edgeSet (restrictHomWalkToWalk p₂)) ↔
      p₁.arrows.Disjoint p₂.arrows := by
  have hinj :
      Function.Injective (fun a : Σ u v, restrictHom (arrowFinset G F) u v ↦ a.2.2.1.1) := by
    rintro ⟨u₁, v₁, ⟨e₁, hx₁, hy₁⟩, _⟩ ⟨u₂, v₂, ⟨e₂, hx₂, hy₂⟩, _⟩ heq
    dsimp at heq; subst heq
    obtain rfl : u₁ = u₂ := hx₁.symm.trans hx₂; obtain rfl : v₁ = v₂ := hy₁.symm.trans hy₂; rfl
  rw [Set.disjoint_left]
  exact ⟨fun h a ha₁ ha₂ ↦ h ((mem_edgeSet_restrictHomWalkToWalk_iff p₁).mpr ⟨a, ha₁, rfl⟩)
      ((mem_edgeSet_restrictHomWalkToWalk_iff p₂).mpr ⟨a, ha₂, rfl⟩),
    fun h e he₁ he₂ ↦ let ⟨a₁, ha₁, h₁⟩ := (mem_edgeSet_restrictHomWalkToWalk_iff p₁).mp he₁
      let ⟨a₂, ha₂, h₂⟩ := (mem_edgeSet_restrictHomWalkToWalk_iff p₂).mp he₂
      h ha₁ (hinj (h₁.trans h₂.symm) ▸ ha₂)⟩

private theorem restrictHomWalkToWalk_walkToRestrictHomWalk {G : DirectedMultigraph V E}
    {F : Set E} [Fintype E] {s t : V} (p : TauCeti.ArrowWalk G.ArrowHom s t)
    (hp : (edgeSet p) ⊆ F) :
    restrictHomWalkToWalk (walkToRestrictHomWalk p hp) = p := by
  induction p with
  | nil => rfl
  | @cons u x q e ih =>
    change TauCeti.ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at e
    change restrictHomWalkToWalk (walkToRestrictHomWalk (q.cons e) hp) = q.cons e
    simp only [walkToRestrictHomWalk, restrictHomWalkToWalk]
    congr 1; exact ih _

private theorem isCoverable_restrict_iff_localEdgeConn_eq [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (F : Set E) {r v : V} (hv : v ≠ r) :
    IsCoverable (restrict G F) r v (inEdgesAt (restrict G F) Set.univ v) ↔
      localEdgeConn (arrowFinset G F) r v = inDegree (arrowFinset G F) v := by
  classical
  constructor
  · intro hcov
    obtain ⟨_, P, -, hdisj, -⟩ := (isCoverable_iff_exists_fun _ r v _).mp hcov
    let mapArc : ↑(inArcs (arrowFinset G F) v) → ↑(inEdgesAt (restrict G F) Set.univ v) :=
      fun a ↦ ⟨⟨a.1.2.2.1, mem_arrowFinset.mp (mem_inArcs.mp a.2).1⟩, Set.mem_univ _,
        a.1.2.2.2.2.trans (mem_inArcs.mp a.2).2⟩
    have hmap_inj : Function.Injective mapArc := by
      rintro ⟨⟨u₁, v₁, ⟨e₁, hs₁, ht₁⟩⟩, _⟩ ⟨⟨u₂, v₂, ⟨e₂, hs₂, ht₂⟩⟩, _⟩ heq
      have he12 : e₁ = e₂ := congrArg (fun x ↦ x.1.1) heq; subst he12
      obtain rfl : u₁ = u₂ := hs₁.symm.trans hs₂; obtain rfl : v₁ = v₂ := ht₁.symm.trans ht₂; rfl
    let Q : ↑(inArcs (arrowFinset G F) v) →
        TauCeti.ArrowWalk (restrictHom (arrowFinset G F)) r v :=
      fun a ↦ walkToRestrictHomWalk (mapRestrict (P (mapArc a)))
        (edgeSet_mapRestrict_subset _)
    have hQdisj : Pairwise fun a b ↦ (Q a).arrows.Disjoint (Q b).arrows := fun a b hab ↦ by
      dsimp only
      rw [← restrictHomWalkToWalk_disjoint_iff, restrictHomWalkToWalk_walkToRestrictHomWalk,
        restrictHomWalkToWalk_walkToRestrictHomWalk,
        disjoint_edgeSet_mapRestrict_iff]
      exact hdisj fun heq ↦ hab (hmap_inj heq)
    have hle := card_le_localEdgeConn_of_paths (F := arrowFinset G F) hv hQdisj
    rw [Fintype.card_coe, ← inDegree_def] at hle
    exact le_antisymm (localEdgeConn_le_inDegree (arrowFinset G F) r v) hle
  · intro heq
    obtain ⟨P₀, hP₀, hdisj₀⟩ := exists_paths_eq_localEdgeConn (arrowFinset G F) hv
    let f : Fin (localEdgeConn (arrowFinset G F) r v) → ↑(inArcs (arrowFinset G F) v) :=
      fun i ↦ ⟨arrowIncl (arrowFinset G F) (lastArrow hv.symm (P₀ i)),
        mem_inArcs.mpr ⟨arrowIncl_mem _ _, lastArrow_target hv.symm _⟩⟩
    have hfinj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦ hdisj₀ hne
      (lastArrow_mem_arrows hv.symm (P₀ i))
      (((arrowIncl (arrowFinset G F)).injective (congrArg Subtype.val hij)) ▸
        lastArrow_mem_arrows hv.symm (P₀ j))
    have hfsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_coe, ← inDegree_def, heq]⟩ |>.2
    have hsubF : ∀ i, (edgeSet (restrictHomWalkToWalk (P₀ i))) ⊆ F := fun i e he ↦
      let ⟨a, _, ha⟩ := (mem_edgeSet_restrictHomWalkToWalk_iff (P₀ i)).mp he
      ha ▸ mem_arrowFinset.mp a.2.2.2
    let P : Fin (localEdgeConn (arrowFinset G F) r v) →
        TauCeti.ArrowWalk (restrict G F).ArrowHom r v :=
      fun i ↦ liftRestrict (restrictHomWalkToWalk (P₀ i)) (hsubF i)
    refine ⟨Set.Subset.rfl, Set.range P, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (isPath_liftRestrict _).mpr (restrictHomWalkToWalk_isPath.mpr (hP₀ i))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [disjoint_edgeSet_liftRestrict_iff, restrictHomWalkToWalk_disjoint_iff]
      exact hdisj₀ fun h ↦ hij (congrArg P h)
    · rintro ⟨e, heF⟩ ⟨_, het⟩
      obtain ⟨i, hi⟩ := hfsurj ⟨toArrow G e, mem_inArcs.mpr ⟨mem_arrowFinset.mpr heF, het⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨P i, ⟨i, rfl⟩, ?_⟩
      have hmem1 : e ∈ (edgeSet (restrictHomWalkToWalk (P₀ i))) :=
        (mem_edgeSet_restrictHomWalkToWalk_iff (P₀ i)).mpr ⟨lastArrow hv.symm (P₀ i),
          lastArrow_mem_arrows hv.symm (P₀ i), congrArg (fun x ↦ x.1.2.2.1) hi⟩
      have hsub : Subtype.val '' (edgeSet (P i)) = (edgeSet (restrictHomWalkToWalk (P₀ i))) := by
        rw [← edgeSet_mapRestrict]; simp [P]
      obtain ⟨⟨a, haF⟩, ha_mem, ha_eq⟩ := hsub.symm ▸ hmem1
      dsimp at ha_eq; subst ha_eq; exact ha_mem

/-- **Finite-graph equivalence bridge**: `IsFlameIn G r F` (i.e. `IsFlame (restrict G F) r`) holds
iff `(V, F)` is loopless, rooted at `r`, and `TauCeti.ArrowSubgraph.IsFlame r (arrowFinset G F)`
holds. -/
theorem isFlameIn_iff_arrowSubgraph_isFlame [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) (F : Set E) :
    IsFlameIn G r F ↔
      (restrict G F).IsLoopless ∧ (restrict G F).IsRooted r ∧
        TauCeti.ArrowSubgraph.IsFlame r (arrowFinset G F) := by
  rw [isFlameIn_def, isFlame_iff, TauCeti.ArrowSubgraph.isFlame_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall₂_congr fun v hv ↦ isCoverable_restrict_iff_localEdgeConn_eq G F hv))

/-- Finite-graph equivalence bridge for the full digraph `G`. -/
theorem isFlame_iff_arrowSubgraph_isFlame [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) :
    IsFlame G r ↔
      G.IsLoopless ∧ G.IsRooted r ∧ TauCeti.ArrowSubgraph.IsFlame r (arrowFinset G Set.univ) := by
  rw [← isFlameIn_univ_iff, isFlameIn_iff_arrowSubgraph_isFlame]
  exact and_congr (by simp [isLoopless_def]) (and_congr (by simp [isRooted_iff]) Iff.rfl)

end FiniteBridge

/-! ### 6. Concrete Positive and Negative Flame Witness on `Fin 3` with Parallel Edges -/

section Witness

/-- Concrete multigraph on `Fin 3` with two parallel edges `0 → 1` (`0, 1`) and two parallel
edges `1 → 2` (`2, 3`). -/
def fin3ParallelGraph : DirectedMultigraph (Fin 3) (Fin 4) where
  src e := if e.1 < 2 then 0 else 1
  tgt e := if e.1 < 2 then 1 else 2

theorem fin3ParallelGraph_src (e : Fin 4) :
    fin3ParallelGraph.src e = if e.1 < 2 then 0 else 1 := rfl

theorem fin3ParallelGraph_tgt (e : Fin 4) :
    fin3ParallelGraph.tgt e = if e.1 < 2 then 1 else 2 := rfl

/-- Positive and negative flame witnesses on `fin3ParallelGraph` rooted at `0`: the full multigraph
is a flame, whereas deleting one parallel edge `0 → 1` breaks the flame property at vertex `2`. -/
theorem fin3Parallel_flame_witness :
    IsFlame fin3ParallelGraph (0 : Fin 3) ∧
      ¬ IsFlameIn fin3ParallelGraph (0 : Fin 3) ({0, 2, 3} : Set (Fin 4)) := by
  refine ⟨⟨?_, ?_, fun v hv ↦ ?_⟩, fun hflame ↦ ?_⟩
  · rw [isLoopless_def]; intro e; fin_cases e <;> decide
  · rw [isRooted_iff]; intro e; fin_cases e <;> decide
  · fin_cases v
    · exact (hv rfl).elim
    · dsimp
      let p₀ : TauCeti.ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) 1 :=
        (TauCeti.ArrowWalk.nil 0).cons ⟨0, rfl, rfl⟩
      let p₁ : TauCeti.ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) 1 :=
        (TauCeti.ArrowWalk.nil 0).cons ⟨1, rfl, rfl⟩
      refine ⟨Set.Subset.rfl, {p₀, p₁}, ?_, ?_, fun e ⟨_, het⟩ ↦ ?_⟩
      · rintro p (rfl | rfl) <;> simp [TauCeti.ArrowWalk.isPath_def, p₀, p₁]
      · rintro p (rfl | rfl) q (rfl | rfl) hpq
        · exact (hpq rfl).elim
        · simp [p₀, p₁]
        · simp [p₀, p₁]
        · exact (hpq rfl).elim
      · have h01 : e = 0 ∨ e = 1 := by fin_cases e <;> simp_all [fin3ParallelGraph]
        rcases h01 with rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨p₀, Set.mem_insert _ _, by simp [p₀]⟩
        · exact Set.mem_iUnion₂.mpr ⟨p₁, Set.mem_insert_of_mem _ rfl, by simp [p₁]⟩
    · dsimp
      let q₀ : TauCeti.ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) 2 :=
        ((TauCeti.ArrowWalk.nil 0).cons ⟨0, rfl, rfl⟩).cons ⟨2, rfl, rfl⟩
      let q₁ : TauCeti.ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) 2 :=
        ((TauCeti.ArrowWalk.nil 0).cons ⟨1, rfl, rfl⟩).cons ⟨3, rfl, rfl⟩
      have hdisj_q : Disjoint (edgeSet q₀) (edgeSet q₁) := by
        rw [Set.disjoint_left]; intro e he₀ he₁
        simp only [q₀, q₁, edgeSet_cons, edgeSet_nil,
          Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at he₀ he₁
        rcases he₀ with rfl | rfl <;> rcases he₁ with h | h <;> cases h
      refine ⟨Set.Subset.rfl, {q₀, q₁}, ?_, ?_, fun e ⟨_, het⟩ ↦ ?_⟩
      · rintro p (rfl | rfl) <;> simp [TauCeti.ArrowWalk.isPath_def, q₀, q₁, fin3ParallelGraph]
      · rintro p (rfl | rfl) q (rfl | rfl) hpq
        · exact (hpq rfl).elim
        · exact hdisj_q
        · exact hdisj_q.symm
        · exact (hpq rfl).elim
      · have h23 : e = 2 ∨ e = 3 := by fin_cases e <;> simp_all [fin3ParallelGraph]
        rcases h23 with rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨q₀, Set.mem_insert _ _, by simp [q₀]⟩
        · exact Set.mem_iUnion₂.mpr ⟨q₁, Set.mem_insert_of_mem _ rfl, by simp [q₁]⟩
  · rw [isFlameIn_iff] at hflame
    obtain ⟨_, _, hcov⟩ := hflame
    obtain ⟨Ps, hP, hdisj, hsub⟩ := hcov (2 : Fin 3) (by decide)
    obtain ⟨p₂, hp₂, hp₂m⟩ := Set.mem_iUnion₂.mp (hsub (show (2 : Fin 4) ∈
      inEdgesAt fin3ParallelGraph ({0, 2, 3} : Set (Fin 4)) 2 by simp [fin3ParallelGraph]))
    obtain ⟨p₃, hp₃, hp₃m⟩ := Set.mem_iUnion₂.mp (hsub (show (3 : Fin 4) ∈
      inEdgesAt fin3ParallelGraph ({0, 2, 3} : Set (Fin 4)) 2 by simp [fin3ParallelGraph]))
    have hne : p₂ ≠ p₃ := by
      rintro rfl
      have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hP p₂ hp₂).1 hp₂m).mp
        (by decide : fin3ParallelGraph.tgt 2 = 2)
      have h3 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hP p₂ hp₂).1 hp₃m).mp
        (by decide : fin3ParallelGraph.tgt 3 = 2)
      exact absurd (h2.trans h3.symm) (by decide)
    have hzero : ∀ p ∈ Ps, (0 : Fin 4) ∈ (edgeSet p) := fun p hp ↦ by
      obtain ⟨e, he, hecut, -⟩ :=
        isPath_exists_first_inCut_edge (hP p hp).1 (X := ({1, 2} : Set (Fin 3)))
          (by decide) (by decide)
      rcases (hP p hp).2 he with rfl | rfl | rfl
      · exact he
      · exact absurd (by decide : fin3ParallelGraph.src 2 ∈ ({1, 2} : Set (Fin 3))) hecut.2.1
      · exact absurd (by decide : fin3ParallelGraph.src 3 ∈ ({1, 2} : Set (Fin 3))) hecut.2.1
    exact Set.disjoint_left.mp (hdisj hp₂ hp₃ hne) (hzero p₂ hp₂) (hzero p₃ hp₃)

end Witness

end Papers.arxiv_2602_01184
