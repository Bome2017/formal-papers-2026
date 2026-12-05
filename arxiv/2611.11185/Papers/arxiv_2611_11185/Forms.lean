module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11185.Defs

/-!
# Noetherian Forms, Morphisms, Operators, and the Subgroup Form

This module formalizes Section 1 of Dayaram, Janelidze, and Kerario's paper *On proximity
subgroups of groups* (`arXiv:2611.11185v1`), developing functorial forms, the bifibration
equivalence for subgroup forms, morphisms and operators of Noetherian forms, the classification
of embeddings and projections in `GrpCat`, and fibre-completeness of the standard subgroup form.

## Main declarations

- `Papers.arxiv_2611_11185.FunctorialForm.relLift_unique`: uniqueness of lifts in a functorial
  form (`def:form`).
- `Papers.arxiv_2611_11185.SubgroupForm.toFunctorialForm_relLift_iff`: equivalence between lifts
  in `F.toFunctorialForm` and direct-image inclusion `F.dir f S ≤ T` (`eq:galois`).
- `Papers.arxiv_2611_11185.FormOperator.toTotalFunctor`,
  `Papers.arxiv_2611_11185.FullOperator.toTotalFunctor_full`: functors on total categories
  induced by form operators and fullness for full operators.
- `Papers.arxiv_2611_11185.NoetherianFormMorphism.mapObj_ker`, `mapObj_im`,
  `isEmbeddingOf_iff_ker_eq_bot_and_im_eq`, `isProjectionOf_iff_im_eq_top_and_ker_eq`,
  `map_isEmbeddingOf`, `map_isProjectionOf`, `map_isEmbedding`, `map_isProjection`: preservation of
  kernels, images, embeddings, and projections by Noetherian form morphisms (`lem:preserve`).
- `Papers.arxiv_2611_11185.FullOperator.mapObj_le_iff`,
  `Papers.arxiv_2611_11185.FullOperator.mapObj_injective`,
  `Papers.arxiv_2611_11185.FormIso.ofInverseFullOperators`: order-embedding properties of full
  operators and construction of form isomorphisms.
- `Papers.arxiv_2611_11185.grp_isEmbedding_iff_mono`, `grp_isEmbedding_iff_injective`,
  `grp_isProjection_iff_epi`, `grp_isProjection_iff_surjective`: characterization of embeddings and
  projections in any Noetherian form over `GrpCat` (`prop:grpclasses`).
- `Papers.arxiv_2611_11185.subgroupFormS`,
  `Papers.arxiv_2611_11185.instIsFibreCompleteSubgroupFormS`: the standard subgroup form on
  `GrpCat` and its fibre-completeness.

## Source correspondence

Corresponds to Section 1 (lines 88--182) of `paper.tex`
(`def:form`, `eq:galois`, `def:nf`, `def:nfmorphism`, `lem:preserve`, `prop:grpclasses`).
-/

public section

namespace Papers.arxiv_2611_11185

open CategoryTheory

universe u v w w₁ w₂ uA vA

/-! ### Functorial forms and total category equivalence (`def:form`, `eq:galois`) -/

/-- Any two lifts of the same morphism `f : X ⟶ Y` between the same fibres `S` and `T` in a
functorial form are equal. -/
theorem FunctorialForm.relLift_unique {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) {X Y : C}
    {S : F.Fibre X} {f : X ⟶ Y} {T : F.Fibre Y}
    {φ₁ φ₂ : S.1 ⟶ T.1}
    (h₁ : F.functor.map φ₁ = eqToHom S.2 ≫ f ≫ eqToHom T.2.symm)
    (h₂ : F.functor.map φ₂ = eqToHom S.2 ≫ f ≫ eqToHom T.2.symm) :
    φ₁ = φ₂ :=
  F.functor.map_injective (h₁.trans h₂.symm)

/-- In the functorial form associated to a `SubgroupForm`, `S ≤_f T` holds if and only if
`F.dir f S ≤ T`. -/
theorem SubgroupForm.toFunctorialForm_relLift_iff {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w} C) {X Y : C} (f : X ⟶ Y) (S : F.Sub X) (T : F.Sub Y) :
    (SubgroupForm.toFunctorialForm F).RelLift ⟨⟨X, S⟩, rfl⟩ f ⟨⟨Y, T⟩, rfl⟩ ↔
      F.dir f S ≤ T := by
  refine (FunctorialForm.relLift_iff (SubgroupForm.toFunctorialForm F)
    ⟨⟨X, S⟩, rfl⟩ f ⟨⟨Y, T⟩, rfl⟩).trans ?_
  constructor
  · rintro ⟨φ, hφ⟩
    let φ' : SubgroupFormTotal.mk X S ⟶ SubgroupFormTotal.mk Y T := φ
    change φ'.hom = 𝟙 X ≫ f ≫ 𝟙 Y at hφ
    simp only [Category.id_comp, Category.comp_id] at hφ
    rw [← hφ]
    exact φ'.le_dir
  · intro h
    refine ⟨(⟨f, h⟩ : SubgroupFormTotal.mk X S ⟶ SubgroupFormTotal.mk Y T), ?_⟩
    change (subgroupFormForget F).map
      (⟨f, h⟩ : SubgroupFormTotal.mk X S ⟶ SubgroupFormTotal.mk Y T) = 𝟙 X ≫ f ≫ 𝟙 Y
    simp only [subgroupFormForget_map, Category.id_comp, Category.comp_id]
    rfl

/-- In the functorial form associated to a `SubgroupForm`, `S ≤_f T` holds if and only if
`S ≤ F.inv f T`. -/
theorem SubgroupForm.toFunctorialForm_relLift_iff_le_inv {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w} C) {X Y : C} (f : X ⟶ Y) (S : F.Sub X) (T : F.Sub Y) :
    (SubgroupForm.toFunctorialForm F).RelLift ⟨⟨X, S⟩, rfl⟩ f ⟨⟨Y, T⟩, rfl⟩ ↔
      S ≤ F.inv f T :=
  (SubgroupForm.toFunctorialForm_relLift_iff F f S T).trans (F.gc f S T)

/-- Every operator of subgroup forms `α : FormOperator F F'` induces a functor between total
categories commuting with the forgetful functors to `C`. -/
@[expose] def FormOperator.toTotalFunctor {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C} (α : FormOperator F F') :
    SubgroupFormTotal F ⥤ SubgroupFormTotal F' where
  obj X := ⟨X.base, α.mapObj X.base X.cluster⟩
  map f := ⟨f.hom, α.map_rel f.hom f.le_dir⟩
  map_id _ := SubgroupFormTotalHom.ext rfl
  map_comp _ _ := SubgroupFormTotalHom.ext rfl

/-- Object action of `FormOperator.toTotalFunctor`. -/
@[simp]
lemma FormOperator.toTotalFunctor_obj {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C} (α : FormOperator F F')
    (X : SubgroupFormTotal F) :
    α.toTotalFunctor.obj X = ⟨X.base, α.mapObj X.base X.cluster⟩ :=
  rfl

/-- Morphism action of `FormOperator.toTotalFunctor`. -/
@[simp]
lemma FormOperator.toTotalFunctor_map {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C} (α : FormOperator F F')
    {X Y : SubgroupFormTotal F} (f : X ⟶ Y) :
    α.toTotalFunctor.map f = ⟨f.hom, α.map_rel f.hom f.le_dir⟩ :=
  rfl

/-- The total functor of a form operator commutes strictly with the forgetful functors to `C`. -/
@[simp]
lemma FormOperator.toTotalFunctor_comp_forget {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C} (α : FormOperator F F') :
    α.toTotalFunctor ⋙ subgroupFormForget F' = subgroupFormForget F :=
  rfl

/-- The functor between total categories induced by a `FullOperator` is full. -/
lemma FullOperator.toTotalFunctor_full {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C} (α : FullOperator F F') :
    α.toFormOperator.toTotalFunctor.Full :=
  ⟨fun g ↦ ⟨⟨g.hom, α.reflect_rel g.hom g.le_dir⟩, SubgroupFormTotalHom.ext rfl⟩⟩

/-! ### Preservation by Noetherian form morphisms (`lem:preserve`) -/

/-- A morphism of Noetherian forms preserves kernels. -/
@[simp]
theorem NoetherianFormMorphism.mapObj_ker {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {X Y : C} (f : X ⟶ Y) :
    α.mapObj X (F.ker f) = F'.ker f := by
  rw [F.ker_def, α.inv_map, map_bot, ← F'.ker_def]

/-- A morphism of Noetherian forms preserves images. -/
@[simp]
theorem NoetherianFormMorphism.mapObj_im {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {X Y : C} (f : X ⟶ Y) :
    α.mapObj Y (F.im f) = F'.im f := by
  rw [F.im_def, α.dir_map, map_top, ← F'.im_def]

/-- A morphism of Noetherian forms preserves normal clusters. -/
theorem NoetherianFormMorphism.map_isNormal {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {X : C} {S : F.Sub X} (hS : F.IsNormal S) :
    F'.IsNormal (α.mapObj X S) := by
  rcases hS with ⟨Y, f, rfl⟩
  rw [α.mapObj_ker]
  exact F'.isNormal_ker f

/-- A morphism of Noetherian forms preserves conormal clusters. -/
theorem NoetherianFormMorphism.map_isConormal {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {X : C} {S : F.Sub X} (hS : F.IsConormal S) :
    F'.IsConormal (α.mapObj X S) := by
  rcases hS with ⟨E, f, rfl⟩
  rw [α.mapObj_im]
  exact F'.isConormal_im f

/-- In a Noetherian form, a morphism `ι : E ⟶ G` is an associated embedding of a conormal cluster
`S` if and only if `F.ker ι = ⊥` and `F.im ι = S`. -/
theorem NoetherianFormMorphism.isEmbeddingOf_iff_ker_eq_bot_and_im_eq {C : Type u} [Category.{v} C]
    (F : NoetherianForm.{w} C) {E G : C} (ι : E ⟶ G) {S : F.Sub G} (hS : F.IsConormal S) :
    F.IsEmbeddingOf ι S ↔ F.ker ι = ⊥ ∧ F.im ι = S := by
  constructor
  · intro hι
    exact ⟨NoetherianForm.IsEmbeddingOf.ker_eq_bot hι,
      NoetherianForm.IsEmbeddingOf.im_eq hι hS⟩
  · rintro ⟨hker, him⟩
    rw [← him]
    exact F.isEmbeddingOf_im_of_ker_eq_bot hker

/-- In a Noetherian form, a morphism `π : G ⟶ Q` is an associated projection of a normal cluster
`S` if and only if `F.im π = ⊤` and `F.ker π = S`. -/
theorem NoetherianFormMorphism.isProjectionOf_iff_im_eq_top_and_ker_eq {C : Type u} [Category.{v} C]
    (F : NoetherianForm.{w} C) {G Q : C} (π : G ⟶ Q) {S : F.Sub G} (hS : F.IsNormal S) :
    F.IsProjectionOf π S ↔ F.im π = ⊤ ∧ F.ker π = S := by
  constructor
  · intro hπ
    exact ⟨NoetherianForm.IsProjectionOf.im_eq_top hπ,
      NoetherianForm.IsProjectionOf.ker_eq hπ hS⟩
  · rintro ⟨him, hker⟩
    rw [← hker]
    exact F.isProjectionOf_ker_of_im_eq_top him

/-- A morphism of Noetherian forms preserves associated embeddings of conormal clusters. -/
theorem NoetherianFormMorphism.map_isEmbeddingOf {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hS : F.IsConormal S) (hι : F.IsEmbeddingOf ι S) :
    F'.IsEmbeddingOf ι (α.mapObj G S) := by
  obtain ⟨hker, him⟩ := (NoetherianFormMorphism.isEmbeddingOf_iff_ker_eq_bot_and_im_eq F ι hS).mp hι
  rw [NoetherianFormMorphism.isEmbeddingOf_iff_ker_eq_bot_and_im_eq F' ι (α.map_isConormal hS)]
  refine ⟨?_, ?_⟩
  · rw [← α.mapObj_ker ι, hker, map_bot]
  · rw [← α.mapObj_im ι, him]

/-- A morphism of Noetherian forms preserves associated projections of normal clusters. -/
theorem NoetherianFormMorphism.map_isProjectionOf {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hS : F.IsNormal S) (hπ : F.IsProjectionOf π S) :
    F'.IsProjectionOf π (α.mapObj G S) := by
  obtain ⟨him, hker⟩ :=
    (NoetherianFormMorphism.isProjectionOf_iff_im_eq_top_and_ker_eq F π hS).mp hπ
  rw [NoetherianFormMorphism.isProjectionOf_iff_im_eq_top_and_ker_eq F' π (α.map_isNormal hS)]
  refine ⟨?_, ?_⟩
  · rw [← α.mapObj_im π, him, map_top]
  · rw [← α.mapObj_ker π, hker]

/-- A morphism of Noetherian forms preserves embeddings. -/
theorem NoetherianFormMorphism.map_isEmbedding {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {E G : C} {ι : E ⟶ G} (hι : F.IsEmbedding ι) :
    F'.IsEmbedding ι := by
  rw [F.isEmbedding_iff_ker_eq_bot] at hι
  rw [F'.isEmbedding_iff_ker_eq_bot, ← α.mapObj_ker ι, hι, map_bot]

/-- A morphism of Noetherian forms preserves projections. -/
theorem NoetherianFormMorphism.map_isProjection {C : Type u} [Category.{v} C]
    {F : NoetherianForm.{w₁} C} {F' : NoetherianForm.{w₂} C}
    (α : NoetherianFormMorphism F F') {G Q : C} {π : G ⟶ Q} (hπ : F.IsProjection π) :
    F'.IsProjection π := by
  rw [F.isProjection_iff_im_eq_top] at hπ
  rw [F'.isProjection_iff_im_eq_top, ← α.mapObj_im π, hπ, map_top]

/-! ### Full operators and form isomorphisms -/

/-- Every fibre map of a full operator is an order embedding. -/
@[simp]
theorem FullOperator.mapObj_le_iff {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C}
    (α : FullOperator F F') (X : C) (S T : F.Sub X) :
    α.mapObj X S ≤ α.mapObj X T ↔ S ≤ T := by
  constructor
  · intro h
    have h' : F'.dir (𝟙 X) (α.mapObj X S) ≤ α.mapObj X T := by
      rwa [F'.dir_id]
    have h'' := α.reflect_rel (𝟙 X) h'
    rwa [F.dir_id] at h''
  · intro h
    have h' : F.dir (𝟙 X) S ≤ T := by
      rwa [F.dir_id]
    have h'' := α.map_rel (𝟙 X) h'
    rwa [F'.dir_id] at h''

/-- Every fibre map of a full operator is injective. -/
theorem FullOperator.mapObj_injective {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C}
    (α : FullOperator F F') (X : C) :
    Function.Injective (α.mapObj X) := by
  intro S T h
  exact le_antisymm ((α.mapObj_le_iff X S T).mp h.le) ((α.mapObj_le_iff X T S).mp h.ge)

/-- An inverse pair of full operators induces an isomorphism of subgroup forms. -/
def FormIso.ofInverseFullOperators {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C}
    (a : FullOperator F F') (b : FullOperator F' F)
    (hab : a.comp b = FullOperator.id F) (hba : b.comp a = FullOperator.id F') :
    FormIso F F' where
  hom := a.toFormOperator
  inv := b.toFormOperator
  hom_inv_id := congrArg FullOperator.toFormOperator hab
  inv_hom_id := congrArg FullOperator.toFormOperator hba

/-- The forward operator of a `FormIso` is a full operator. -/
def FormIso.toFullOperator {C : Type u} [Category.{v} C]
    {F : SubgroupForm.{w₁} C} {F' : SubgroupForm.{w₂} C}
    (e : FormIso F F') : FullOperator F F' where
  toFormOperator := e.hom
  reflect_rel {_ _} f {S T} h := by
    have h' := e.inv.map_rel f h
    have hS : e.inv.mapObj _ (e.hom.mapObj _ S) = S := by
      change (e.hom.comp e.inv).mapObj _ S = S
      rw [e.hom_inv_id, FormOperator.id_mapObj]
    have hT : e.inv.mapObj _ (e.hom.mapObj _ T) = T := by
      change (e.hom.comp e.inv).mapObj _ T = T
      rw [e.hom_inv_id, FormOperator.id_mapObj]
    rwa [hS, hT] at h'

/-! ### Embeddings and projections in Noetherian forms over `GrpCat` (`prop:grpclasses`) -/

/-- In any Noetherian form over `GrpCat`, embeddings coincide with monomorphisms. -/
theorem grp_isEmbedding_iff_mono (F : NoetherianForm.{w} GrpCat.{u})
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    F.IsEmbedding f ↔ Mono f := by
  constructor
  · intro hf
    exact NoetherianForm.IsEmbedding.mono hf
  · intro hf
    obtain ⟨E, ι, hι⟩ := F.exists_embedding (F.isConormal_im f)
    obtain ⟨Q, π, hπ⟩ := F.exists_projection (F.isNormal_ker f)
    obtain ⟨h, hh⟩ := F.exists_factorization f ι π hι hπ
    have hmonoπ : Mono π := mono_of_mono_fac hh
    have hepiπ : Epi π := NoetherianForm.IsProjectionOf.epi hπ
    have hinj : Function.Injective π.hom := (GrpCat.mono_iff_injective π).mp hmonoπ
    have hsurj : Function.Surjective π.hom := (GrpCat.epi_iff_surjective π).mp hepiπ
    have hisoπ : IsIso π := (MulEquiv.ofBijective π.hom ⟨hinj, hsurj⟩).toGrpIso.isIso_hom
    have hisoComp : IsIso (π ≫ h.hom) := inferInstance
    have hcomp : (asIso (π ≫ h.hom)).hom ≫ ι = f := by
      simpa [Category.assoc] using hh
    have hι' : F.IsEmbeddingOf f (F.im f) := by
      nth_rw 1 [← hcomp]
      exact hι.comp_iso (asIso (π ≫ h.hom))
    exact hι'.isEmbedding (F.isConormal_im f)

/-- In any Noetherian form over `GrpCat`, embeddings coincide with injective homomorphisms. -/
theorem grp_isEmbedding_iff_injective (F : NoetherianForm.{w} GrpCat.{u})
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    F.IsEmbedding f ↔ Function.Injective f.hom :=
  (grp_isEmbedding_iff_mono F f).trans (GrpCat.mono_iff_injective f)

/-- In any Noetherian form over `GrpCat`, projections coincide with epimorphisms. -/
theorem grp_isProjection_iff_epi (F : NoetherianForm.{w} GrpCat.{u})
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    F.IsProjection f ↔ Epi f := by
  constructor
  · intro hf
    exact NoetherianForm.IsProjection.epi hf
  · intro hf
    obtain ⟨E, ι, hι⟩ := F.exists_embedding (F.isConormal_im f)
    obtain ⟨Q, π, hπ⟩ := F.exists_projection (F.isNormal_ker f)
    obtain ⟨h, hh⟩ := F.exists_factorization f ι π hι hπ
    have hfac : (π ≫ h.hom) ≫ ι = f := by simpa [Category.assoc] using hh
    have hepiι : Epi ι := epi_of_epi_fac hfac
    have hmonoι : Mono ι := NoetherianForm.IsEmbeddingOf.mono hι
    have hinj : Function.Injective ι.hom := (GrpCat.mono_iff_injective ι).mp hmonoι
    have hsurj : Function.Surjective ι.hom := (GrpCat.epi_iff_surjective ι).mp hepiι
    have hisoι : IsIso ι := (MulEquiv.ofBijective ι.hom ⟨hinj, hsurj⟩).toGrpIso.isIso_hom
    have hisoComp : IsIso (h.hom ≫ ι) := inferInstance
    have hcomp : π ≫ (asIso (h.hom ≫ ι)).hom = f := by
      simpa [Category.assoc] using hh
    have hπ' : F.IsProjectionOf f (F.ker f) := by
      nth_rw 1 [← hcomp]
      exact hπ.iso_comp (asIso (h.hom ≫ ι))
    exact hπ'.isProjection (F.isNormal_ker f)

/-- In any Noetherian form over `GrpCat`, projections coincide with surjective homomorphisms. -/
theorem grp_isProjection_iff_surjective (F : NoetherianForm.{w} GrpCat.{u})
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    F.IsProjection f ↔ Function.Surjective f.hom :=
  (grp_isProjection_iff_epi F f).trans (GrpCat.epi_iff_surjective f)

/-! ### The standard subgroup form `S` on `GrpCat` -/

/-- The standard subgroup form `S` on `GrpCat`, given by `GrpCat.noetherianForm`. -/
noncomputable abbrev subgroupFormS : NoetherianForm.{u} GrpCat.{u} :=
  GrpCat.noetherianForm.{u}

/-- The standard subgroup form `GrpCat.noetherianForm` is fibre-complete, with arbitrary joins
and meets given by `sSup` and `sInf` in `Subgroup G`. -/
noncomputable instance instIsFibreCompleteSubgroupFormS :
    IsFibreComplete GrpCat.noetherianForm.{u} where
  sSup G S := (sSup (S : Set (Subgroup G)) : Subgroup G)
  sInf G S := (sInf (S : Set (Subgroup G)) : Subgroup G)
  le_sSup _ _ _ hA := le_sSup (α := Subgroup _) hA
  sSup_le _ _ _ hA := sSup_le (α := Subgroup _) hA
  sInf_le _ _ _ hA := sInf_le (α := Subgroup _) hA
  le_sInf _ _ _ hA := le_sInf (α := Subgroup _) hA

end Papers.arxiv_2611_11185
