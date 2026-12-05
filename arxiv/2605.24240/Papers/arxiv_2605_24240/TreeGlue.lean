module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernst Althaus, Benjamin Merlin Bumpus,
   James Fairbanks, Emilio Minichiello, Daniel Rosiak, "A Parameterized Algorithm for Testing
   whether the Limit of a Diagram is Empty", arXiv:2605.24240 (v1),
   https://arxiv.org/abs/2605.24240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Subobject.Basic
public import Papers.arxiv_2605_24240.StructuredCoDecomp

/-!
# Image Invariance Under Filtering and Glued Subdiagrams on Bridges

This module formalizes the categorical image-filtering invariance lemma and the glued-subdiagram
constructions from Section 3 of Althaus, Bumpus, Fairbanks, Minichiello, and Rosiak
(`arXiv:2605.24240`) under standard Lean axioms:

1. **Image Invariance Under Edge Filtering**:
   Proves that in any regular category `E`, `filterDiagram d e` and `d` define the same image
   subobject of `d` (`subobject_imageFilterDiagram_eq`), with canonical commuting isomorphism
   `imageFilterDiagramIso : imageDiagram (filterDiagram d e) ≅ imageDiagram d` and pointwise
   range equality in `FintypeCat`.
2. **Glued Subdiagrams**:
   Defines `SubCoDecomp d`, constructs `glueSubdiagram`, `glueImageDiagram`, and
   `filterGlueImageDiagram` with canonical monomorphisms into `d`, proves pointwise range
   characterizations in `FintypeCat`, and establishes congruence under subobject equality
   (`subobject_filterGlueSubdiagram_congr`).

## Main declarations

- `Papers.«arxiv-2605.24240».imageFilterDiagramIso`,
  `Papers.«arxiv-2605.24240».subobject_imageFilterDiagram_eq`,
  `Papers.«arxiv-2605.24240».range_imageFilterDiagram_app`.
- `Papers.«arxiv-2605.24240».SubCoDecomp`, `Papers.«arxiv-2605.24240».glueSubdiagram`,
  `Papers.«arxiv-2605.24240».glueSubdiagramHom`, `Papers.«arxiv-2605.24240».glueImageDiagram`,
  `Papers.«arxiv-2605.24240».glueImageDiagramHom`,
  `Papers.«arxiv-2605.24240».filterGlueImageDiagram`,
  `Papers.«arxiv-2605.24240».filterGlueImageDiagramHom`,
  `Papers.«arxiv-2605.24240».subobject_filterGlueSubdiagram_congr`.

## Source correspondence

References `main.tex` (`arXiv:2605.24240`):
- `\label{lem im d' = im d}` (`main.tex:661–669`): `imageFilterDiagramIso`,
  `subobject_imageFilterDiagram_eq`, `range_imageFilterDiagram_app`.
- Preliminaries for Proposition 3.10 (`main.tex:691–723`):
  `glueSubdiagram`, `glueImageDiagram`, `filterGlueImageDiagram`.
-/

@[expose] public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u w v₁ u₁ v₂ u₂

/-! ### 1. Subobject Range Characterizations and Image Invariance Under `Filter` -/

section SubobjectAndFilterImage

lemma mono_eqToHom {C : Type u₁} [Category.{v₁} C] {X Y : C} (h : X = Y) :
    Mono (eqToHom h) := by subst h; rw [eqToHom_refl]; infer_instance

lemma subobject_mk_comp_eq_of_eq {C : Type u₁} [Category.{v₁} C] {A₁ A₂ B D : C}
    {f₁ : A₁ ⟶ B} {f₂ : A₂ ⟶ B} (m : B ⟶ D) [Mono f₁] [Mono f₂] [Mono m]
    (h : Subobject.mk f₁ = Subobject.mk f₂) :
    have : Mono (f₁ ≫ m) := mono_comp f₁ m
    have : Mono (f₂ ≫ m) := mono_comp f₂ m
    Subobject.mk (f₁ ≫ m) = Subobject.mk (f₂ ≫ m) := by
  have : Mono (f₁ ≫ m) := mono_comp f₁ m; have : Mono (f₂ ≫ m) := mono_comp f₂ m
  refine le_antisymm
    (Subobject.mk_le_mk_of_comm (Subobject.ofMkLEMk f₁ f₂ h.le)
      (by rw [← Category.assoc, Subobject.ofMkLEMk_comp]))
    (Subobject.mk_le_mk_of_comm (Subobject.ofMkLEMk f₂ f₁ h.ge)
      (by rw [← Category.assoc, Subobject.ofMkLEMk_comp]))

/-- In `J ⥤ FintypeCat.{w}`, subobject inclusion `Subobject.mk f₁ ≤ Subobject.mk f₂` is equivalent
to objectwise set-theoretic range inclusion. -/
theorem subobject_mk_le_iff_forall_range_subset {J : Type u₁} [Category.{v₁} J]
    {F₁ F₂ d : J ⥤ FintypeCat.{w}} (f₁ : F₁ ⟶ d) (f₂ : F₂ ⟶ d) [Mono f₁] [Mono f₂] :
    Subobject.mk f₁ ≤ Subobject.mk f₂ ↔
      ∀ j : J, Set.range (f₁.app j) ⊆ Set.range (f₂.app j) := by
  refine ⟨fun h j x ⟨a, ha⟩ ↦ ⟨(Subobject.ofMkLEMk f₁ f₂ h).app j a, ?_⟩, fun hsub ↦ ?_⟩
  · exact (congrArg (fun m : F₁.obj j ⟶ d.obj j ↦ m a)
      (NatTrans.congr_app (Subobject.ofMkLEMk_comp h) j)).trans ha
  · have hmem (j : J) (a : F₁.obj j) : ∃ b : F₂.obj j, f₂.app j b = f₁.app j a := hsub j ⟨a, rfl⟩
    let kApp (j : J) : F₁.obj j ⟶ F₂.obj j := FintypeCat.homMk fun a ↦ (hmem j a).choose
    have hk (j : J) : kApp j ≫ f₂.app j = f₁.app j :=
      FintypeCat.hom_ext _ _ fun a ↦ (hmem j a).choose_spec
    refine Subobject.mk_le_mk_of_comm
      { app := kApp, naturality := fun {j₁ j₂} u ↦ ?_ } (NatTrans.ext (funext hk))
    have : Mono (f₂.app j₂) := mono_app_of_mono f₂ j₂
    refine (cancel_mono (f₂.app j₂)).mp ?_
    calc (F₁.map u ≫ kApp j₂) ≫ f₂.app j₂
        = F₁.map u ≫ f₁.app j₂ := by rw [Category.assoc, hk j₂]
      _ = kApp j₁ ≫ f₂.app j₁ ≫ d.map u := by rw [f₁.naturality u, ← Category.assoc, hk j₁]
      _ = (kApp j₁ ≫ F₂.map u) ≫ f₂.app j₂ := by rw [← f₂.naturality u, Category.assoc]

/-- In `J ⥤ FintypeCat.{w}`, two monomorphisms into `d` represent the same `Subobject` if and only
if their objectwise set-theoretic ranges coincide everywhere. -/
theorem subobject_mk_eq_iff_forall_range_eq {J : Type u₁} [Category.{v₁} J]
    {F₁ F₂ d : J ⥤ FintypeCat.{w}} (f₁ : F₁ ⟶ d) (f₂ : F₂ ⟶ d) [Mono f₁] [Mono f₂] :
    Subobject.mk f₁ = Subobject.mk f₂ ↔
      ∀ j : J, Set.range (f₁.app j) = Set.range (f₂.app j) := by
  rw [le_antisymm_iff, subobject_mk_le_iff_forall_range_subset,
    subobject_mk_le_iff_forall_range_subset]
  exact ⟨fun ⟨h₁, h₂⟩ j ↦ Set.Subset.antisymm (h₁ j) (h₂ j),
    fun h ↦ ⟨fun j ↦ (h j).le, fun j ↦ (h j).ge⟩⟩

/-- Canonical isomorphism `imageDiagram (filterDiagram d e) ≅ imageDiagram d` induced by
`limitFilterDiagramIso d e` in any regular category `E`. -/
noncomputable def imageFilterDiagramIso {V : Type u} [Finite V] {G : SimpleGraph V}
    {E : Type u₂} [Category.{v₂} E] [Regular E] (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    imageDiagram (filterDiagram d e) ≅ imageDiagram d := by
  let J := (BarycentricSubdivision G)ᵒᵖ; let d' := filterDiagram d e
  let e₁ : (Functor.const J).obj (limit d') ⟶ imageDiagram d' := (limitToImageDiagram J E).app d'
  let m₁ : imageDiagram d' ⟶ d := (imageDiagramToSelf J E).app d' ≫ filterDiagramHom d e
  let e₂ : (Functor.const J).obj (limit d') ⟶ imageDiagram d :=
    (Functor.const J).map (limitFilterDiagramIso d e).hom ≫ (limitToImageDiagram J E).app d
  let m₂ : imageDiagram d ⟶ d := (imageDiagramToSelf J E).app d
  have : StrongEpi e₁ := (isRegularEpi_iff_strongEpi e₁).mp inferInstance
  have : StrongEpi ((limitToImageDiagram J E).app d) :=
    (isRegularEpi_iff_strongEpi _).mp inferInstance
  have : StrongEpi e₂ := strongEpi_comp _ _; have : Mono m₁ := mono_comp _ _
  have hcomm : e₁ ≫ m₁ = e₂ ≫ m₂ := by
    ext u; dsimp only [e₁, m₁, e₂, m₂]
    simp only [NatTrans.comp_app, Functor.const_map_app, ← Category.assoc,
      limitToImageDiagram_app_comp_imageDiagramToSelf_app]
    rw [Category.assoc, limitToImageDiagram_app_comp_imageDiagramToSelf_app,
      limitFilterDiagramIso_hom_π]
  let sq₁ : CommSq e₂ e₁ m₂ m₁ := ⟨hcomm.symm⟩; let sq₂ : CommSq e₁ e₂ m₁ m₂ := ⟨hcomm⟩
  exact { hom := sq₁.lift, inv := sq₂.lift
          hom_inv_id := (cancel_mono m₁).mp
            (by rw [Category.assoc, sq₂.fac_right, sq₁.fac_right, Category.id_comp])
          inv_hom_id := (cancel_mono m₂).mp
            (by rw [Category.assoc, sq₁.fac_right, sq₂.fac_right, Category.id_comp]) }

/-- `imageFilterDiagramIso d e` commutes with the canonical monomorphisms into `d`. -/
@[reassoc (attr := simp)]
theorem imageFilterDiagramIso_hom_comp {V : Type u} [Finite V] {G : SimpleGraph V}
    {E : Type u₂} [Category.{v₂} E] [Regular E] (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    (imageFilterDiagramIso d e).hom ≫ (imageDiagramToSelf _ E).app d =
      (imageDiagramToSelf _ E).app (filterDiagram d e) ≫ filterDiagramHom d e := by
  let J := (BarycentricSubdivision G)ᵒᵖ; let d' := filterDiagram d e
  let e₁ : (Functor.const J).obj (limit d') ⟶ imageDiagram d' := (limitToImageDiagram J E).app d'
  let m₁ : imageDiagram d' ⟶ d := (imageDiagramToSelf J E).app d' ≫ filterDiagramHom d e
  let e₂ : (Functor.const J).obj (limit d') ⟶ imageDiagram d :=
    (Functor.const J).map (limitFilterDiagramIso d e).hom ≫ (limitToImageDiagram J E).app d
  have : StrongEpi e₁ := (isRegularEpi_iff_strongEpi e₁).mp inferInstance
  have hcomm : e₂ ≫ (imageDiagramToSelf J E).app d = e₁ ≫ m₁ := by
    ext u; dsimp only [e₁, m₁, e₂]
    simp only [NatTrans.comp_app, Functor.const_map_app, ← Category.assoc,
      limitToImageDiagram_app_comp_imageDiagramToSelf_app]
    rw [Category.assoc, limitToImageDiagram_app_comp_imageDiagramToSelf_app,
      limitFilterDiagramIso_hom_π]
  exact (CommSq.mk hcomm).fac_right

/-- Filtering an edge `e` preserves the image subobject inside `d` in any regular category `E`. -/
theorem subobject_imageFilterDiagram_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    {E : Type u₂} [Category.{v₂} E] [Regular E] (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    have : Mono ((imageDiagramToSelf _ E).app (filterDiagram d e) ≫ filterDiagramHom d e) :=
      mono_comp _ _
    Subobject.mk ((imageDiagramToSelf _ E).app (filterDiagram d e) ≫ filterDiagramHom d e) =
      Subobject.mk ((imageDiagramToSelf _ E).app d) := by
  have : Mono ((imageDiagramToSelf _ E).app (filterDiagram d e) ≫ filterDiagramHom d e) :=
    mono_comp _ _
  exact Subobject.mk_eq_mk_of_comm _ _ (imageFilterDiagramIso d e)
    (imageFilterDiagramIso_hom_comp d e)

/-- Pointwise set-theoretic range equality between `imageDiagram (filterDiagram d e)` and
`imageDiagram d` inside `d` in `FintypeCat.{w}`. -/
theorem range_imageFilterDiagram_app {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{w}) (e : G.edgeSet)
    (z : (BarycentricSubdivision G)ᵒᵖ) :
    Set.range (((imageDiagramToSelf _ _).app (filterDiagram d e) ≫ filterDiagramHom d e).app z) =
      Set.range (((imageDiagramToSelf _ _).app d).app z) := by
  have : Mono ((imageDiagramToSelf _ _).app (filterDiagram d e) ≫ filterDiagramHom d e) :=
    mono_comp _ _
  exact (subobject_mk_eq_iff_forall_range_eq _ _).mp (subobject_imageFilterDiagram_eq d e) z

end SubobjectAndFilterImage

/-! ### 2. Glued Subdiagrams, `glueImageDiagram`, and `filterGlueImageDiagram` -/

section GlueSubdiagrams

/-- Bundled monomorphic sub-diagram `diag ⟶ d` of a structured co-decomposition `d`. -/
structure SubCoDecomp {V : Type u} {G : SimpleGraph V} {E : Type u₂} [Category.{v₂} E]
    (d : StructuredCoDecomp G E) where
  /-- Underlying structured co-decomposition of the sub-diagram. -/
  diag : StructuredCoDecomp G E
  /-- Monomorphism embedding `diag` into `d`. -/
  ι : diag ⟶ d
  /-- Witness that `ι` is a monomorphism. -/
  mono : Mono ι := by infer_instance

attribute [instance] SubCoDecomp.mono

section GeneralGlueSubdiagram

variable {V : Type u} {G : SimpleGraph V} {E : Type u₂} [Category.{v₂} E] {x y : V}

/-- Glue a left sub-diagram `(s₁, ι₁)` on `bridgeLeftSet G x y` and a right sub-diagram `(s₂, ι₂)`
on `bridgeRightSet G x y` across a bridge `s(x, y)` of `G` via `d`'s cut-edge object and maps. -/
noncomputable def glueSubdiagram (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y))
    (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E)
    (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)) : StructuredCoDecomp G E :=
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  glueDiagram hadj hbr s₁ s₂ (d.obj (op (.edge eCut)))
    (ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ≫
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op)
    (ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ≫
      d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op)

lemma induce_edge_obj_eq (d : StructuredCoDecomp G E) {S : Set V}
    (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S) :
    (restrictInduceCoDecomp d S).obj (op (.edge (liftInduceEdge e he))) = d.obj (op (.edge e)) := by
  change d.obj (op (.edge ⟨Sym2.map Subtype.val (liftInduceEdge e he).1, _⟩)) = d.obj (op (.edge e))
  congr 2; exact congrArg BarycentricSubdivision.edge (Subtype.ext (map_coe_liftInduceEdge e he))

lemma induce_edge_map_eq (d : StructuredCoDecomp G E) {S : Set V}
    (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S) {v : V} (hv : v ∈ (e : Sym2 V)) :
    (restrictInduceCoDecomp d S).map
        (incHom (liftInduceEdge e he) ⟨v, he v hv⟩ (mem_liftInduceEdge e he hv)).op ≫
      eqToHom (induce_edge_obj_eq d e he) = d.map (incHom e v hv).op := by
  let e' : G.edgeSet := ⟨Sym2.map Subtype.val (liftInduceEdge e he).1,
    map_subtype_mem_edgeSet G S (liftInduceEdge e he)⟩
  have heEq : e' = e := Subtype.ext (map_coe_liftInduceEdge e he)
  have hmap : (restrictInduceCoDecomp d S).map
        (incHom (liftInduceEdge e he) ⟨v, he v hv⟩ (mem_liftInduceEdge e he hv)).op =
      d.map (incHom e' v (sym2_mem_map_of_mem Subtype.val (mem_liftInduceEdge e he hv))).op :=
    congrArg d.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom G S _ _ _))
  rw [hmap]
  have hsub : ∀ {e₁ e₂ : G.edgeSet} (h : e₁ = e₂) (hv₁ : v ∈ (e₁ : Sym2 V))
      (hv₂ : v ∈ (e₂ : Sym2 V)) (hobj : d.obj (op (.edge e₁)) = d.obj (op (.edge e₂))),
      d.map (incHom e₁ v hv₁).op ≫ eqToHom hobj = d.map (incHom e₂ v hv₂).op := by
    intro e₁ e₂ h hv₁ hv₂ hobj; subst h; simp
  exact hsub heEq _ hv _

/-- Objectwise component maps of `glueSubdiagramHom`. -/
noncomputable def glueSubdiagramHomApp (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y))
    (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E)
    (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)) :
    ∀ u : (BarycentricSubdivision G)ᵒᵖ,
      (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).obj u ⟶ d.obj u := fun u ↦ by
  classical
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let δ₁ := ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ≫
    d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op
  let δ₂ := ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ≫
    d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
  exact match u with
    | op (.vert v) =>
      if hv : v ∈ bridgeLeftSet G x y then
        eqToHom (glueDiagram_obj_vert_left hadj hbr s₁ s₂ _ δ₁ δ₂ hv) ≫ ι₁.app (op (.vert ⟨v, hv⟩))
      else
        eqToHom (glueDiagram_obj_vert_right hadj hbr s₁ s₂ _ δ₁ δ₂ hv) ≫
          ι₂.app (op (.vert ⟨v, hv⟩))
    | op (.edge e) =>
      if he : (e : Sym2 V) = s(x, y) then
        eqToHom (glueDiagram_obj_edge_cut hadj hbr s₁ s₂ _ δ₁ δ₂ e he) ≫
          eqToHom (congrArg (fun e' ↦ d.obj (op (.edge e'))) (Subtype.ext he.symm))
      else if he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y then
        eqToHom (glueDiagram_obj_edge_left hadj hbr s₁ s₂ _ δ₁ δ₂ e he₁) ≫
          ι₁.app (op (.edge (liftInduceEdge e he₁))) ≫ eqToHom (induce_edge_obj_eq d e he₁)
      else
        let he₂ := ((bridge_edge_trichotomy x y e).resolve_left he).resolve_left he₁
        eqToHom (glueDiagram_obj_edge_right hadj hbr s₁ s₂ _ δ₁ δ₂ e he₂) ≫
          ι₂.app (op (.edge (liftInduceEdge e he₂))) ≫ eqToHom (induce_edge_obj_eq d e he₂)

/-- Canonical natural transformation `glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂ ⟶ d` assembling `ι₁`,
`ι₂`, and `𝟙 (d(s(x, y)))`. -/
noncomputable def glueSubdiagramHom (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y))
    (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E)
    (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)) :
    glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂ ⟶ d where
  app := glueSubdiagramHomApp d hadj hbr s₁ ι₁ s₂ ι₂
  naturality {u₁ u₂} f := by
    classical
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    let δ₁ := ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ≫
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op
    let δ₂ := ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ≫
      d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
    rcases u₁ with ⟨v₁ | e₁⟩ <;> rcases u₂ with ⟨v₂ | e₂⟩
    · have hv : v₂ = v₁ := f.unop.le; subst hv; rw [Subsingleton.elim f (𝟙 _)]; simp
    · have hv_e : v₁ ∈ (e₂ : Sym2 V) := f.unop.le
      rw [Subsingleton.elim f (incHom e₂ v₁ hv_e).op]
      rcases bridge_edge_trichotomy x y e₂ with he | he₁ | he₂
      · have heEq : e₂ = eCut := Subtype.ext he; subst heEq
        rcases Sym2.mem_iff.mp hv_e with rfl | rfl
        · dsimp only [glueSubdiagram, glueSubdiagramHomApp]
          rw [glueDiagram_map_incHom_cut_left hadj hbr s₁ s₂ _ δ₁ δ₂ eCut rfl,
            dite_of_pos (rfl : (eCut : Sym2 V) = s(v₁, y)),
            dite_of_pos (mem_bridgeLeftSet_self G v₁ y)]
          dsimp only [δ₁]
          simp only [Category.assoc, eqToHom_refl, Category.comp_id, eqToHom_trans]
          have hCut : incHom eCut v₁ (mem_edge_left_of_eq rfl) = incHom eCut v₁ hv_e := rfl
          rw [hCut]
          exact (Category.assoc _ _ _).symm
        · dsimp only [glueSubdiagram, glueSubdiagramHomApp]
          rw [glueDiagram_map_incHom_cut_right hadj hbr s₁ s₂ _ δ₁ δ₂ eCut rfl,
            dite_of_pos (rfl : (eCut : Sym2 V) = s(x, v₁)),
            dite_of_neg (mem_bridgeRightSet_self hbr)]
          dsimp only [δ₂]
          simp only [Category.assoc, eqToHom_refl, Category.comp_id, eqToHom_trans]
          have hCut : incHom eCut v₁ (mem_edge_right_of_eq rfl) = incHom eCut v₁ hv_e := rfl
          rw [hCut]
          exact (Category.assoc _ _ _).symm
      · have hne : (e₂ : Sym2 V) ≠ s(x, y) := fun h ↦
          mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
        dsimp only [glueSubdiagram, glueSubdiagramHomApp]
        rw [glueDiagram_map_incHom_left hadj hbr s₁ s₂ _ δ₁ δ₂ e₂ he₁ hv_e,
          dite_of_pos (he₁ v₁ hv_e), dite_of_neg hne, dite_of_pos he₁]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hnat := ι₁.naturality (incHom (liftInduceEdge e₂ he₁) ⟨v₁, he₁ v₁ hv_e⟩
          (mem_liftInduceEdge e₂ he₁ hv_e)).op
        have hnat' : eqToHom (glueDiagram_obj_vert_left hadj hbr s₁ s₂ _ δ₁ δ₂ (he₁ v₁ hv_e)) ≫
            s₁.map (incHom (liftInduceEdge e₂ he₁) ⟨v₁, he₁ v₁ hv_e⟩
              (mem_liftInduceEdge e₂ he₁ hv_e)).op ≫
            ι₁.app (op (.edge (liftInduceEdge e₂ he₁))) ≫
            eqToHom (induce_edge_obj_eq d e₂ he₁) =
            (eqToHom (glueDiagram_obj_vert_left hadj hbr s₁ s₂ _ δ₁ δ₂ (he₁ v₁ hv_e)) ≫
            ι₁.app (op (.vert ⟨v₁, he₁ v₁ hv_e⟩))) ≫ d.map (incHom e₂ v₁ hv_e).op := by
          rw [← Category.assoc (s₁.map _), hnat, Category.assoc, induce_edge_map_eq d e₂ he₁ hv_e,
            Category.assoc]
          rfl
        exact hnat'
      · have hne : (e₂ : Sym2 V) ≠ s(x, y) := fun h ↦
          he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
        have hnotL : ¬ (∀ z ∈ (e₂ : Sym2 V), z ∈ bridgeLeftSet G x y) := fun hL ↦
          he₂ v₁ hv_e (hL v₁ hv_e)
        dsimp only [glueSubdiagram, glueSubdiagramHomApp]
        rw [glueDiagram_map_incHom_right hadj hbr s₁ s₂ _ δ₁ δ₂ e₂ he₂ hv_e,
          dite_of_neg (he₂ v₁ hv_e), dite_of_neg hne, dite_of_neg hnotL]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hnat := ι₂.naturality (incHom (liftInduceEdge e₂ he₂) ⟨v₁, he₂ v₁ hv_e⟩
          (mem_liftInduceEdge e₂ he₂ hv_e)).op
        have hnat' : eqToHom (glueDiagram_obj_vert_right hadj hbr s₁ s₂ _ δ₁ δ₂ (he₂ v₁ hv_e)) ≫
            s₂.map (incHom (liftInduceEdge e₂ he₂) ⟨v₁, he₂ v₁ hv_e⟩
              (mem_liftInduceEdge e₂ he₂ hv_e)).op ≫
            ι₂.app (op (.edge (liftInduceEdge e₂ he₂))) ≫
            eqToHom (induce_edge_obj_eq d e₂ he₂) =
            (eqToHom (glueDiagram_obj_vert_right hadj hbr s₁ s₂ _ δ₁ δ₂ (he₂ v₁ hv_e)) ≫
            ι₂.app (op (.vert ⟨v₁, he₂ v₁ hv_e⟩))) ≫ d.map (incHom e₂ v₁ hv_e).op := by
          rw [← Category.assoc (s₂.map _), hnat, Category.assoc, induce_edge_map_eq d e₂ he₂ hv_e,
            Category.assoc]
          rfl
        exact hnat'
    · exact False.elim f.unop.le
    · have he : e₂ = e₁ := f.unop.le; subst he; rw [Subsingleton.elim f (𝟙 _)]; simp

instance instMonoGlueSubdiagramHomApp [HasPullbacks E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y)) [Mono ι₁]
    (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E)
    (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)) [Mono ι₂]
    (u : (BarycentricSubdivision G)ᵒᵖ) :
    Mono ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app u) := by
  classical
  change Mono (glueSubdiagramHomApp d hadj hbr s₁ ι₁ s₂ ι₂ u)
  rcases u with ⟨v | e⟩
  · dsimp only [glueSubdiagramHomApp]
    by_cases hv : v ∈ bridgeLeftSet G x y
    · rw [dite_of_pos hv]
      exact mono_comp (eqToHom (glueDiagram_obj_vert_left hadj hbr s₁ s₂ _ _ _ hv))
        (ι₁.app (op (.vert ⟨v, hv⟩)))
    · rw [dite_of_neg hv]
      exact mono_comp (eqToHom (glueDiagram_obj_vert_right hadj hbr s₁ s₂ _ _ _ hv))
        (ι₂.app (op (.vert ⟨v, hv⟩)))
  · dsimp only [glueSubdiagramHomApp]
    rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
    · rw [dite_of_pos he]
      exact mono_comp (eqToHom (glueDiagram_obj_edge_cut hadj hbr s₁ s₂ _ _ _ e he))
        (eqToHom (congrArg (fun e' : G.edgeSet ↦ d.obj (op (.edge e'))) (Subtype.ext he.symm)))
    · have hne : (e : Sym2 V) ≠ s(x, y) := fun h ↦
        mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
      rw [dite_of_neg hne, dite_of_pos he₁]
      exact mono_comp (eqToHom (glueDiagram_obj_edge_left hadj hbr s₁ s₂ _ _ _ e he₁))
        (ι₁.app (op (.edge (liftInduceEdge e he₁))) ≫ eqToHom (induce_edge_obj_eq d e he₁))
    · have hne : (e : Sym2 V) ≠ s(x, y) := fun h ↦
        he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
      have hnotL : ¬ (∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) := fun hL ↦ by
        obtain ⟨z, hz⟩ := exists_mem_edge_sym2 e; exact he₂ z hz (hL z hz)
      rw [dite_of_neg hne, dite_of_neg hnotL]
      exact mono_comp (eqToHom (glueDiagram_obj_edge_right hadj hbr s₁ s₂ _ _ _ e he₂))
        (ι₂.app (op (.edge (liftInduceEdge e he₂))) ≫ eqToHom (induce_edge_obj_eq d e he₂))

instance instMonoGlueSubdiagramHom [HasPullbacks E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y)) [Mono ι₁]
    (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E)
    (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)) [Mono ι₂] :
    Mono (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂) :=
  NatTrans.mono_of_mono_app _

/-- Glued image sub-diagram `Glue(Im(d₁), δ₁, Im(d₂), δ₂)` across a bridge `s(x, y)` in any regular
category `E`. -/
noncomputable def glueImageDiagram [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) : StructuredCoDecomp G E :=
  glueSubdiagram d hadj hbr
    (imageDiagram (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
    ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
    (imageDiagram (restrictInduceCoDecomp d (bridgeRightSet G x y)))
    ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeRightSet G x y)))

/-- Canonical monomorphism `glueImageDiagram d hadj hbr ⟶ d`. -/
noncomputable def glueImageDiagramHom [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) : glueImageDiagram d hadj hbr ⟶ d :=
  glueSubdiagramHom d hadj hbr
    (imageDiagram (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
    ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
    (imageDiagram (restrictInduceCoDecomp d (bridgeRightSet G x y)))
    ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeRightSet G x y)))

lemma glueImageDiagramHom_def [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) :
    glueImageDiagramHom d hadj hbr =
      glueSubdiagramHom d hadj hbr
        (imageDiagram (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
        ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
        (imageDiagram (restrictInduceCoDecomp d (bridgeRightSet G x y)))
        ((imageDiagramToSelf _ E).app (restrictInduceCoDecomp d (bridgeRightSet G x y))) := rfl

instance instMonoGlueImageDiagramHom [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) : Mono (glueImageDiagramHom d hadj hbr) :=
  instMonoGlueSubdiagramHom d hadj hbr _ _ _ _

/-- Filtered glued-image sub-diagram `Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` in any regular
category `E`. -/
noncomputable def filterGlueImageDiagram [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) : StructuredCoDecomp G E :=
  filterDiagram (glueImageDiagram d hadj hbr) ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩

/-- Canonical monomorphism `filterGlueImageDiagram d hadj hbr ⟶ d`. -/
noncomputable def filterGlueImageDiagramHom [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) : filterGlueImageDiagram d hadj hbr ⟶ d :=
  filterDiagramHom (glueImageDiagram d hadj hbr) ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ ≫
    glueImageDiagramHom d hadj hbr

lemma filterGlueImageDiagramHom_def [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) :
    filterGlueImageDiagramHom d hadj hbr =
      filterDiagramHom (glueImageDiagram d hadj hbr) ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ ≫
        glueImageDiagramHom d hadj hbr := rfl

instance instMonoFilterGlueImageDiagramHom [Finite V] [Regular E] (d : StructuredCoDecomp G E)
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) :
    Mono (filterGlueImageDiagramHom d hadj hbr) := by
  dsimp only [filterGlueImageDiagramHom]
  exact mono_comp (filterDiagramHom (glueImageDiagram d hadj hbr) ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩)
    (glueImageDiagramHom d hadj hbr)

end GeneralGlueSubdiagram

section FintypeCatGlueRanges

variable {V : Type u} {G : SimpleGraph V} {x y : V}
  (d : StructuredCoDecomp G FintypeCat.{0}) (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
  (s₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) FintypeCat.{0})
  (ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y))
  (s₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) FintypeCat.{0})
  (ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y))

lemma range_eqToHom_comp_fintypeCat {A B C : FintypeCat.{w}} (h : A = B) (f : B ⟶ C) :
    Set.range (eqToHom h ≫ f) = Set.range f := by subst h; simp

lemma range_comp_eqToHom_fintypeCat {A B C : FintypeCat.{w}} (f : A ⟶ B) (h : B = C) :
    Set.range (f ≫ eqToHom h) = eqToHom h '' Set.range f := by subst h; simp

lemma range_glueSubdiagramHom_vert_left {v : V} (hv : v ∈ bridgeLeftSet G x y) :
    Set.range ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert v))) =
      Set.range (ι₁.app (op (.vert ⟨v, hv⟩)) : _ ⟶ d.obj (op (.vert v))) := by
  classical
  have hh : (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert v)) =
      eqToHom (glueDiagram_obj_vert_left hadj hbr s₁ s₂ _ _ _ hv) ≫
        (ι₁.app (op (.vert ⟨v, hv⟩)) : _ ⟶ d.obj (op (.vert v))) := by
    dsimp only [glueSubdiagramHom, glueSubdiagramHomApp]; exact dite_of_pos hv _ _
  rw [hh]; exact range_eqToHom_comp_fintypeCat _ _

lemma range_glueSubdiagramHom_vert_right {v : V} (hv : v ∈ bridgeRightSet G x y) :
    Set.range ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert v))) =
      Set.range (ι₂.app (op (.vert ⟨v, hv⟩)) : _ ⟶ d.obj (op (.vert v))) := by
  classical
  have hh : (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert v)) =
      eqToHom (glueDiagram_obj_vert_right hadj hbr s₁ s₂ _ _ _ hv) ≫
        (ι₂.app (op (.vert ⟨v, hv⟩)) : _ ⟶ d.obj (op (.vert v))) := by
    dsimp only [glueSubdiagramHom, glueSubdiagramHomApp]; exact dite_of_neg hv _ _
  rw [hh]; exact range_eqToHom_comp_fintypeCat _ _

lemma range_glueSubdiagramHom_edge_left
    (e : G.edgeSet) (he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) :
    Set.range ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge e))) =
      Set.range (ι₁.app (op (.edge (liftInduceEdge e he₁))) ≫
        eqToHom (induce_edge_obj_eq d e he₁)) := by
  classical
  have hne : (e : Sym2 V) ≠ s(x, y) := fun h ↦
    mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
  have hh : (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge e)) =
      eqToHom (glueDiagram_obj_edge_left hadj hbr s₁ s₂ _ _ _ e he₁) ≫
        (ι₁.app (op (.edge (liftInduceEdge e he₁))) ≫ eqToHom (induce_edge_obj_eq d e he₁)) := by
    dsimp only [glueSubdiagramHom, glueSubdiagramHomApp]
    rw [dite_of_neg hne, dite_of_pos he₁]
    exact Category.assoc (eqToHom (glueDiagram_obj_edge_left hadj hbr s₁ s₂ _ _ _ e he₁)) _ _
  rw [hh]; exact range_eqToHom_comp_fintypeCat _ _

lemma range_glueSubdiagramHom_edge_right
    (e : G.edgeSet) (he₂ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) :
    Set.range ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge e))) =
      Set.range (ι₂.app (op (.edge (liftInduceEdge e he₂))) ≫
        eqToHom (induce_edge_obj_eq d e he₂)) := by
  classical
  have hne : (e : Sym2 V) ≠ s(x, y) := fun h ↦
    he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
  have hnotL : ¬ (∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) := fun hL ↦ by
    obtain ⟨z, hz⟩ := exists_mem_edge_sym2 e; exact he₂ z hz (hL z hz)
  have hh : (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge e)) =
      eqToHom (glueDiagram_obj_edge_right hadj hbr s₁ s₂ _ _ _ e he₂) ≫
        (ι₂.app (op (.edge (liftInduceEdge e he₂))) ≫ eqToHom (induce_edge_obj_eq d e he₂)) := by
    dsimp only [glueSubdiagramHom, glueSubdiagramHomApp]
    rw [dite_of_neg hne, dite_of_neg hnotL]
    exact Category.assoc (eqToHom (glueDiagram_obj_edge_right hadj hbr s₁ s₂ _ _ _ e he₂)) _ _
  rw [hh]; exact range_eqToHom_comp_fintypeCat _ _

lemma range_filterGlueSubdiagram_of_not_cospan {z : BarycentricSubdivision G}
    (hz : ¬ IsEdgeCospanObj ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ z) :
    Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂)
        ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ ≫
      glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op z)) =
      Set.range ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op z)) :=
  (Set.range_eq_univ.mp (range_filterDiagramHom_app_of_not_cospan _ _ hz)).range_comp _

section WithMono

variable [Mono ι₁] [Mono ι₂]

omit [Mono ι₁] [Mono ι₂] in
private lemma glueSubdiagramHom_map_cut_left
    (a₀ : (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).obj (op (.vert x))) :
    (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩))
        ((glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).map
          (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op a₀) =
      d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
        ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert x)) a₀) := by
  have hnat := (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).naturality
    (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
  exact congrArg (fun k : (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).obj (op (.vert x)) ⟶
      d.obj (op (.edge ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩)) ↦ k a₀) hnat

omit [Mono ι₁] [Mono ι₂] in
private lemma glueSubdiagramHom_map_cut_right
    (b₀ : (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).obj (op (.vert y))) :
    (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩))
        ((glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).map
          (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op b₀) =
      d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
        ((glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert y)) b₀) := by
  have hnat := (glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).naturality
    (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
  exact congrArg (fun k : (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂).obj (op (.vert y)) ⟶
      d.obj (op (.edge ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩)) ↦ k b₀) hnat

lemma range_filterGlueSubdiagram_vert_cut_left :
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂) eCut ≫
        glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert x))) =
      { a ∈ Set.range (ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) :
            _ ⟶ d.obj (op (.vert x))) |
        ∃ b ∈ Set.range (ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) :
            _ ⟶ d.obj (op (.vert y))),
          d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op a =
            d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op b } := by
  intro eCut
  let g := glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂
  let m := glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂
  have hm_inj : Function.Injective (m.app (op (.edge eCut))) :=
    (mono_fintypeCat_iff_injective _).mp inferInstance
  rw [← range_glueSubdiagramHom_vert_left d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeLeftSet_self G x y),
    ← range_glueSubdiagramHom_vert_right d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeRightSet_self hbr)]
  ext a; simp only [NatTrans.comp_app]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨⟨a₀, ha₀⟩, _, ⟨b₀, hb₀⟩, hab⟩ ↦ ?_⟩
  · subst hp
    obtain ⟨q, hq⟩ := (range_filterDiagramHom_app_vert_left g eCut rfl).le ⟨p, rfl⟩
    refine ⟨⟨_, rfl⟩, m.app (op (.vert y)) q, ⟨q, rfl⟩, ?_⟩
    change d.map _ (m.app _ ((filterDiagramHom g eCut).app _ p)) = d.map _ (m.app _ q)
    rw [← glueSubdiagramHom_map_cut_left, ← glueSubdiagramHom_map_cut_right, hq]
  · subst ha₀; subst hb₀
    obtain ⟨p, hp⟩ := (range_filterDiagramHom_app_vert_left g eCut rfl).ge
      ⟨b₀, hm_inj ((glueSubdiagramHom_map_cut_left d hadj hbr s₁ ι₁ s₂ ι₂ a₀).trans
        (hab.trans (glueSubdiagramHom_map_cut_right d hadj hbr s₁ ι₁ s₂ ι₂ b₀).symm))⟩
    exact ⟨p, congrArg (m.app (op (.vert x))) hp⟩

lemma range_filterGlueSubdiagram_vert_cut_right :
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂) eCut ≫
        glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.vert y))) =
      { b ∈ Set.range (ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) :
            _ ⟶ d.obj (op (.vert y))) |
        ∃ a ∈ Set.range (ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) :
            _ ⟶ d.obj (op (.vert x))),
          d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op a =
            d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op b } := by
  intro eCut
  let g := glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂
  let m := glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂
  have hm_inj : Function.Injective (m.app (op (.edge eCut))) :=
    (mono_fintypeCat_iff_injective _).mp inferInstance
  rw [← range_glueSubdiagramHom_vert_left d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeLeftSet_self G x y),
    ← range_glueSubdiagramHom_vert_right d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeRightSet_self hbr)]
  ext b; simp only [NatTrans.comp_app]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨⟨b₀, hb₀⟩, _, ⟨a₀, ha₀⟩, hab⟩ ↦ ?_⟩
  · subst hp
    obtain ⟨q, hq⟩ := (range_filterDiagramHom_app_vert_right g eCut rfl).le ⟨p, rfl⟩
    refine ⟨⟨_, rfl⟩, m.app (op (.vert x)) q, ⟨q, rfl⟩, ?_⟩
    change d.map _ (m.app _ q) = d.map _ (m.app _ ((filterDiagramHom g eCut).app _ p))
    rw [← glueSubdiagramHom_map_cut_left, ← glueSubdiagramHom_map_cut_right, hq]
  · subst ha₀; subst hb₀
    obtain ⟨p, hp⟩ := (range_filterDiagramHom_app_vert_right g eCut rfl).ge
      ⟨a₀, hm_inj ((glueSubdiagramHom_map_cut_left d hadj hbr s₁ ι₁ s₂ ι₂ a₀).trans
        (hab.trans (glueSubdiagramHom_map_cut_right d hadj hbr s₁ ι₁ s₂ ι₂ b₀).symm))⟩
    exact ⟨p, congrArg (m.app (op (.vert y))) hp⟩

lemma range_filterGlueSubdiagram_edge_cut :
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂) eCut ≫
        glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂).app (op (.edge eCut))) =
      { c : d.obj (op (.edge eCut)) |
        ∃ a ∈ Set.range (ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) :
              _ ⟶ d.obj (op (.vert x))),
          ∃ b ∈ Set.range (ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) :
                _ ⟶ d.obj (op (.vert y))),
            d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op a = c ∧
              d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op b = c } := by
  intro eCut
  let g := glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂
  let m := glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂
  have hm_inj : Function.Injective (m.app (op (.edge eCut))) :=
    (mono_fintypeCat_iff_injective _).mp inferInstance
  have hm_surj : Function.Surjective (m.app (op (.edge eCut))) := by
    classical
    intro c
    have hh : m.app (op (.edge eCut)) =
        eqToHom (glueDiagram_obj_edge_cut hadj hbr s₁ s₂ _ _ _ eCut rfl) := by
      dsimp only [m, glueSubdiagramHom, glueSubdiagramHomApp]
      rw [dite_of_pos (rfl : (eCut : Sym2 V) = s(x, y))]
      exact Category.comp_id _
    rw [hh]
    let hEq := glueDiagram_obj_edge_cut hadj hbr s₁ s₂ (d.obj (op (.edge eCut)))
      (ι₁.app (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ≫
        d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op)
      (ι₂.app (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ≫
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op) eCut rfl
    exact ⟨eqToHom hEq.symm c,
      congrArg (fun k : d.obj (op (.edge eCut)) ⟶ d.obj (op (.edge eCut)) ↦ k c)
        (eqToHom_trans hEq.symm hEq)⟩
  rw [← range_glueSubdiagramHom_vert_left d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeLeftSet_self G x y),
    ← range_glueSubdiagramHom_vert_right d hadj hbr s₁ ι₁ s₂ ι₂ (mem_bridgeRightSet_self hbr)]
  ext c; simp only [NatTrans.comp_app, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨_, ⟨a₀, ha₀⟩, _, ⟨b₀, hb₀⟩, hac, hbc⟩ ↦ ?_⟩
  · subst hp
    obtain ⟨a₀, b₀, ha₀, hb₀⟩ := (range_filterDiagramHom_app_edge g eCut rfl).le ⟨p, rfl⟩
    exact ⟨m.app (op (.vert x)) a₀, ⟨a₀, rfl⟩, m.app (op (.vert y)) b₀, ⟨b₀, rfl⟩,
      (glueSubdiagramHom_map_cut_left d hadj hbr s₁ ι₁ s₂ ι₂ a₀).symm.trans
        (congrArg (m.app (op (.edge eCut))) ha₀),
      (glueSubdiagramHom_map_cut_right d hadj hbr s₁ ι₁ s₂ ι₂ b₀).symm.trans
        (congrArg (m.app (op (.edge eCut))) hb₀)⟩
  · subst ha₀; subst hb₀
    obtain ⟨c₀, rfl⟩ := hm_surj c
    obtain ⟨p, hp⟩ := (range_filterDiagramHom_app_edge g eCut rfl).ge
      ⟨a₀, b₀, hm_inj ((glueSubdiagramHom_map_cut_left d hadj hbr s₁ ι₁ s₂ ι₂ a₀).trans hac),
        hm_inj ((glueSubdiagramHom_map_cut_right d hadj hbr s₁ ι₁ s₂ ι₂ b₀).trans hbc)⟩
    exact ⟨p, congrArg (m.app (op (.edge eCut))) hp⟩

end WithMono

theorem subobject_filterGlueSubdiagram_congr
    {s₁ s'₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) FintypeCat.{0}}
    {ι₁ : s₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y)}
    {ι'₁ : s'₁ ⟶ restrictInduceCoDecomp d (bridgeLeftSet G x y)} [Mono ι₁] [Mono ι'₁]
    {s₂ s'₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) FintypeCat.{0}}
    {ι₂ : s₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)}
    {ι'₂ : s'₂ ⟶ restrictInduceCoDecomp d (bridgeRightSet G x y)} [Mono ι₂] [Mono ι'₂]
    (h₁ : Subobject.mk ι₁ = Subobject.mk ι'₁) (h₂ : Subobject.mk ι₂ = Subobject.mk ι'₂) :
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    have : Mono (filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂) eCut ≫
        glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂) := mono_comp _ _
    have : Mono (filterDiagramHom (glueSubdiagram d hadj hbr s'₁ ι'₁ s'₂ ι'₂) eCut ≫
        glueSubdiagramHom d hadj hbr s'₁ ι'₁ s'₂ ι'₂) := mono_comp _ _
    Subobject.mk (filterDiagramHom (glueSubdiagram d hadj hbr s₁ ι₁ s₂ ι₂) eCut ≫
        glueSubdiagramHom d hadj hbr s₁ ι₁ s₂ ι₂) =
      Subobject.mk (filterDiagramHom (glueSubdiagram d hadj hbr s'₁ ι'₁ s'₂ ι'₂) eCut ≫
        glueSubdiagramHom d hadj hbr s'₁ ι'₁ s'₂ ι'₂) := by
  intro eCut _ _
  have hr₁ := (subobject_mk_eq_iff_forall_range_eq ι₁ ι'₁).mp h₁
  have hr₂ := (subobject_mk_eq_iff_forall_range_eq ι₂ ι'₂).mp h₂
  rw [subobject_mk_eq_iff_forall_range_eq]
  intro ⟨z⟩
  cases z with
  | vert v =>
    by_cases hvx : v = x
    · subst hvx
      rw [range_filterGlueSubdiagram_vert_cut_left, range_filterGlueSubdiagram_vert_cut_left]
      erw [hr₁ (op (.vert _)), hr₂ (op (.vert _))]
    · by_cases hvy : v = y
      · subst hvy
        rw [range_filterGlueSubdiagram_vert_cut_right, range_filterGlueSubdiagram_vert_cut_right]
        erw [hr₁ (op (.vert _)), hr₂ (op (.vert _))]
      · have hz : ¬ IsEdgeCospanObj eCut (.vert v) := by
          intro hv_in
          rcases Sym2.mem_iff.mp hv_in with rfl | rfl <;> [exact hvx rfl; exact hvy rfl]
        rw [range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz,
          range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz]
        by_cases hvL : v ∈ bridgeLeftSet G x y
        · rw [range_glueSubdiagramHom_vert_left _ _ _ _ _ _ _ hvL,
            range_glueSubdiagramHom_vert_left _ _ _ _ _ _ _ hvL]
          exact hr₁ (op (.vert ⟨v, hvL⟩))
        · rw [range_glueSubdiagramHom_vert_right _ _ _ _ _ _ _ hvL,
            range_glueSubdiagramHom_vert_right _ _ _ _ _ _ _ hvL]
          exact hr₂ (op (.vert ⟨v, hvL⟩))
  | edge e =>
    rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
    · have heEq : e = eCut := Subtype.ext he; subst heEq
      rw [range_filterGlueSubdiagram_edge_cut, range_filterGlueSubdiagram_edge_cut]
      erw [hr₁ (op (.vert _)), hr₂ (op (.vert _))]
    · have hne : e ≠ eCut := fun h ↦
        mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      rw [range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz,
        range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz,
        range_glueSubdiagramHom_edge_left _ _ _ _ _ _ _ e he₁,
        range_glueSubdiagramHom_edge_left _ _ _ _ _ _ _ e he₁,
        range_comp_eqToHom_fintypeCat, range_comp_eqToHom_fintypeCat,
        hr₁ (op (.edge (liftInduceEdge e he₁)))]
    · have hne : e ≠ eCut := fun h ↦
        he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      rw [range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz,
        range_filterGlueSubdiagram_of_not_cospan _ _ _ _ _ _ _ hz,
        range_glueSubdiagramHom_edge_right _ _ _ _ _ _ _ e he₂,
        range_glueSubdiagramHom_edge_right _ _ _ _ _ _ _ e he₂,
        range_comp_eqToHom_fintypeCat, range_comp_eqToHom_fintypeCat,
        hr₂ (op (.edge (liftInduceEdge e he₂)))]

end FintypeCatGlueRanges

end GlueSubdiagrams

end Papers.arxiv_2605_24240
