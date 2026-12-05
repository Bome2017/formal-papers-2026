module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25460.Monadicity
public import Papers.arxiv_2607_25460.SpecialEndofunctor

/-!
# Monadicity of Forgetful Functors from Pointed and Special Algebras

This module formalizes Corollary 4.10 and Corollary 5.9 of Benno van den Berg, *Initial algebras
from constructive
ordinals* (`arXiv:2607.25460`), proving via Beck's monadicity theorem and the shifted endofunctor
`X ↦ A ⨿ F.obj X` that the forgetful functors from `PointedAlgebra F η` and
`SpecialAlgebra F G η σ τ` to `C` are monadic whenever `C` is cocomplete and `F` (resp. `F` and
`G`) preserves colimits of shape `⇓ λ` for an inhabited constructive limit ordinal `λ`.

## Main declarations

- `Papers.arxiv_2607_25460.monadicOfEquivFullSubcategory`: transport of Beck's monadicity
  theorem across an equivalence `D ≌ P.FullSubcategory` over `C` when `P` is closed under split
  coequalizers of underlying `F`-algebras.
- `Papers.arxiv_2607_25460.monadicRightAdjoint_forget_pointedAlgebra`: monadicity of
  `PointedAlgebra.forget F η` (Corollary 4.10, ).
- `Papers.arxiv_2607_25460.monadicRightAdjoint_forget_specialAlgebra`: monadicity of
  `SpecialAlgebra.forget F G η σ τ` (Corollary 5.9, ).

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `monadicRightAdjoint_forget_pointedAlgebra`
- : `monadicRightAdjoint_forget_specialAlgebra`

## Formalization notes

Both `monadicRightAdjoint_forget_pointedAlgebra` (Corollary 4.10) and
`monadicRightAdjoint_forget_specialAlgebra` (Corollary 5.9) require `Nonempty (Ord.Downset lam)`
so that `X ↦ A ⨿ F.obj X` preserves `⇓ λ`-colimits; without it, both fail at `λ = Ord.zero.{0}`
(see `Papers/arxiv_2607_25460/ZeroLimitCounterexamples.lean` and
`Papers/arxiv_2607_25460/README.md`).
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits

theorem hasBinaryCoproducts_of_hasColimitsOfSize {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] : HasBinaryCoproducts C := by
  have : HasColimitsOfShape (Discrete (ULift.{w} WalkingPair)) C := inferInstance
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})

theorem hasPushouts_of_hasColimitsOfSize {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] : HasPushouts C := by
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  infer_instance

section SubcategoryTransport

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- Beck's monadicity theorem transported across an equivalence `e : D ≌ P.FullSubcategory`
commuting strictly with the forgetful functors to `C`, when `P` is closed under
`algebraSplitCoequalizerObj` and `U : D ⥤ C` is a right adjoint. -/
@[instance_reducible]
noncomputable def monadicOfEquivFullSubcategory {D : Type*} [Category D] (U : D ⥤ C)
    (P : ObjectProperty (Endofunctor.Algebra F)) (e : D ≌ P.FullSubcategory)
    (hU : U = e.functor ⋙ (P.ι ⋙ Endofunctor.Algebra.forget F))
    (hclosed : ∀ {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
      (q : CategoryTheory.IsSplitCoequalizer
        ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h),
      P Y → P (algebraSplitCoequalizerObj q))
    [U.IsRightAdjoint] : MonadicRightAdjoint U := by
  subst hU
  let U' := P.ι ⋙ Endofunctor.Algebra.forget F
  have _ : U'.ReflectsIsomorphisms := reflectsIsomorphisms_fullSubcategory_forget P
  have _ : (e.functor ⋙ U').ReflectsIsomorphisms := inferInstance
  have _ : Monad.HasCoequalizerOfIsSplitPair U' :=
    hasCoequalizerOfIsSplitPair_fullSubcategory_forget P hclosed
  have _ : Monad.PreservesColimitOfIsSplitPair U' :=
    preservesColimitOfIsSplitPair_fullSubcategory_forget P hclosed
  have _ : Monad.HasCoequalizerOfIsSplitPair (e.functor ⋙ U') :=
    { out := fun {Z Y} f g _ ↦ by
        have _ : U'.IsSplitPair (e.functor.map f) (e.functor.map g) :=
          ‹(e.functor ⋙ U').IsSplitPair f g›
        have _ : HasCoequalizer (e.functor.map f) (e.functor.map g) :=
          Monad.HasCoequalizerOfIsSplitPair.out (G := U') (e.functor.map f) (e.functor.map g)
        have _ : HasColimit (parallelPair (e.functor.map f) (e.functor.map g) ⋙ e.inverse) :=
          ⟨⟨_, isColimitOfPreserves e.inverse (colimit.isColimit _)⟩⟩
        exact hasColimit_of_iso (parallelPair.ext (F := parallelPair f g)
          (G := parallelPair (e.functor.map f) (e.functor.map g) ⋙ e.inverse)
          (e.unitIso.app Z) (e.unitIso.app Y) (e.unit.naturality f) (e.unit.naturality g)) }
  have _ : Monad.PreservesColimitOfIsSplitPair (e.functor ⋙ U') :=
    { out := fun {Z Y} f g _ ↦ by
        have _ : U'.IsSplitPair (e.functor.map f) (e.functor.map g) :=
          ‹(e.functor ⋙ U').IsSplitPair f g›
        have hpres : PreservesColimit (parallelPair (e.functor.map f) (e.functor.map g)) U' :=
          (inferInstance : Monad.PreservesColimitOfIsSplitPair U').out (e.functor.map f)
            (e.functor.map g)
        have _ : PreservesColimit (parallelPair ((parallelPair f g ⋙ e.functor).map
            WalkingParallelPairHom.left) ((parallelPair f g ⋙ e.functor).map
            WalkingParallelPairHom.right)) U' := hpres
        have _ : PreservesColimit (parallelPair f g ⋙ e.functor) U' :=
          preservesColimit_of_iso_diagram U'
            (diagramIsoParallelPair (parallelPair f g ⋙ e.functor)).symm
        exact inferInstance }
  exact Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (e.functor ⋙ U'))

end SubcategoryTransport

section MonadicityPointedFAlg

variable {C : Type u} [Category.{v} C]

/-- Object property on `Endofunctor.Algebra F` characterizing pointed `(F, η)`-algebras. -/
def pointedObjectProperty (F : C ⥤ C) (η : 𝟭 C ⟶ F) :
    ObjectProperty (Endofunctor.Algebra F) :=
  fun X ↦ η.app X.a ≫ X.str = 𝟙 X.a

/-- Pointed `(F, η)`-algebras are closed under split coequalizers of `F`-algebras. -/
theorem pointedObjectProperty_closed (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
    (q : CategoryTheory.IsSplitCoequalizer
      ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h)
    (hY : pointedObjectProperty F η Y) :
    pointedObjectProperty F η (algebraSplitCoequalizerObj q) := by
  let s : X ⟶ Y.a := q.rightSection
  have hnat : s ≫ η.app Y.a = η.app X ≫ F.map s := η.naturality s
  change η.app X ≫ F.map s ≫ Y.str ≫ h = 𝟙 X
  rw [← Category.assoc, ← hnat, Category.assoc, ← Category.assoc (η.app Y.a), hY,
    ← Category.assoc, Category.comp_id]
  exact q.rightSection_π

/-- Equivalence between `PointedAlgebra F η` and `(pointedObjectProperty F η).FullSubcategory`. -/
def pointedAlgebraEquivFullSubcategory (F : C ⥤ C) (η : 𝟭 C ⟶ F) :
    PointedAlgebra F η ≌ (pointedObjectProperty F η).FullSubcategory where
  functor :=
    { obj := fun A ↦ ⟨A.toAlgebra, A.unit⟩
      map := fun f ↦ (pointedObjectProperty F η).homMk { f := f.f, h := f.h } }
  inverse :=
    { obj := fun X ↦ { a := X.obj.a, str := X.obj.str, unit := X.property }
      map := fun f ↦ { f := f.hom.f, h := f.hom.h } }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)

/-- Shifted pointing `η_X ≫ coprod.inr : X ⟶ A ⨿ F.obj X` on `shiftedEndofunctor A F`. -/
@[simps]
noncomputable def shiftedPointing [HasBinaryCoproducts C] (A : C) {F : C ⥤ C} (η : 𝟭 C ⟶ F) :
    𝟭 C ⟶ shiftedEndofunctor A F where
  app X := η.app X ≫ coprod.inr
  naturality {X Y} f := by
    have hnat : f ≫ η.app Y = η.app X ≫ F.map f := η.naturality f
    change f ≫ η.app Y ≫ coprod.inr = (η.app X ≫ coprod.inr) ≫ coprod.map (𝟙 A) (F.map f)
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
    exact congrArg (η.app X ≫ ·) (coprod.inr_map (𝟙 A) (F.map f)).symm

/-- Equivalence between shifted pointed algebras and `StructuredArrow A (forget F η)`. -/
noncomputable def pointedAlgebraShiftedEquivStructuredArrow [HasBinaryCoproducts C]
    (A : C) (F : C ⥤ C) (η : 𝟭 C ⟶ F) :
    PointedAlgebra (shiftedEndofunctor A F) (shiftedPointing A η) ≌
      StructuredArrow A (PointedAlgebra.forget F η) where
  functor :=
    { obj := fun X ↦
        let sX : A ⨿ F.obj X.a ⟶ X.a := X.str
        StructuredArrow.mk (coprod.inl ≫ sX :
          A ⟶ (PointedAlgebra.forget F η).obj
            { a := X.a, str := coprod.inr ≫ sX
              unit := by
                have hu : (η.app X.a ≫ coprod.inr) ≫ sX = 𝟙 X.a := X.unit
                rw [Category.assoc] at hu
                exact hu })
      map := fun {X₁ X₂} f ↦
        let s₁ : A ⨿ F.obj X₁.a ⟶ X₁.a := X₁.str
        let s₂ : A ⨿ F.obj X₂.a ⟶ X₂.a := X₂.str
        have hfh : coprod.map (𝟙 A) (F.map f.f) ≫ s₂ = s₁ ≫ f.f := f.h
        StructuredArrow.homMk
          { f := f.f, h := by
              change F.map f.f ≫ coprod.inr ≫ s₂ = (coprod.inr ≫ s₁) ≫ f.f
              rw [← Category.assoc, ← coprod.inr_map (𝟙 A) (F.map f.f), Category.assoc, hfh,
                Category.assoc] }
          (by change (coprod.inl ≫ s₁) ≫ f.f = coprod.inl ≫ s₂
              rw [Category.assoc, ← hfh, ← Category.assoc, coprod.inl_map, Category.id_comp]) }
  inverse :=
    { obj := fun Y ↦
        let yhom : A ⟶ Y.right.a := Y.hom
        { a := Y.right.a, str := coprod.desc yhom Y.right.str
          unit := by
            change (η.app Y.right.a ≫ coprod.inr) ≫ coprod.desc yhom Y.right.str = 𝟙 Y.right.a
            rw [Category.assoc, coprod.inr_desc]
            exact Y.right.unit }
      map := fun {Y₁ Y₂} g ↦
        let yhom₁ : A ⟶ Y₁.right.a := Y₁.hom
        let yhom₂ : A ⟶ Y₂.right.a := Y₂.hom
        have hw : yhom₁ ≫ g.right.f = yhom₂ := StructuredArrow.w g
        have hgh : F.map g.right.f ≫ Y₂.right.str = Y₁.right.str ≫ g.right.f := g.right.h
        { f := g.right.f
          h := by
            change coprod.map (𝟙 A) (F.map g.right.f) ≫ coprod.desc yhom₂ Y₂.right.str =
              coprod.desc yhom₁ Y₁.right.str ≫ g.right.f
            apply coprod.hom_ext
            · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc,
                coprod.inl_desc_assoc, hw]
            · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, hgh] } }
  unitIso := NatIso.ofComponents
    (fun X ↦
      let xstr : A ⨿ F.obj X.a ⟶ X.a := X.str
      have hdesc : coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) = xstr := by
        apply coprod.hom_ext <;> simp
      { hom :=
          { f := 𝟙 X.a
            h := by
              change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫
                coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) = xstr ≫ 𝟙 X.a
              rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
        inv :=
          { f := 𝟙 X.a
            h := by
              change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫ xstr =
                coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) ≫ 𝟙 X.a
              rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun Y ↦
      let yhom : A ⟶ Y.right.a := Y.hom
      { hom := StructuredArrow.homMk
          { f := 𝟙 Y.right.a, h := by
              change F.map (𝟙 Y.right.a) ≫ Y.right.str =
                (coprod.inr ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a
              rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
          (by change (coprod.inl ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a = yhom
              rw [coprod.inl_desc, Category.comp_id])
        inv := StructuredArrow.homMk
          { f := 𝟙 Y.right.a, h := by
              change F.map (𝟙 Y.right.a) ≫ (coprod.inr ≫ coprod.desc yhom Y.right.str) =
                Y.right.str ≫ 𝟙 Y.right.a
              rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
          (by change yhom ≫ 𝟙 Y.right.a = coprod.inl ≫ coprod.desc yhom Y.right.str
              rw [Category.comp_id, coprod.inl_desc])
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by ext; exact Category.comp_id _

/-- Existence of an initial object in `StructuredArrow A (PointedAlgebra.forget F η)`. -/
theorem hasInitial_structuredArrow_forget_pointedAlgebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) [PreservesColimitsOfShape (Ord.Downset lam) F] (A : C) :
    HasInitial (StructuredArrow A (PointedAlgebra.forget F η)) := by
  let _ : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimitsOfSize.{w}
  let _ : PreservesColimitsOfShape (Ord.Downset lam) (shiftedEndofunctor A F) :=
    preservesColimitsOfShape_shiftedEndofunctor lam hlam hne A F
  obtain ⟨I, ⟨hI⟩⟩ :=
    exists_isInitial_pointedAlgebra lam hlam (shiftedEndofunctor A F) (shiftedPointing A η)
  exact (hI.isInitialObj (pointedAlgebraShiftedEquivStructuredArrow A F η).functor I).hasInitial

/-- Corollary : monadicity of `PointedAlgebra.forget F η`. -/
@[instance_reducible]
noncomputable def monadicRightAdjoint_forget_pointedAlgebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) [PreservesColimitsOfShape (Ord.Downset lam) F] :
    MonadicRightAdjoint (PointedAlgebra.forget F η) :=
  let _ : ∀ A : C, HasInitial (StructuredArrow A (PointedAlgebra.forget F η)) :=
    hasInitial_structuredArrow_forget_pointedAlgebra lam hlam hne F η
  let _ : (PointedAlgebra.forget F η).IsRightAdjoint :=
    (adjunctionOfStructuredArrowInitials (PointedAlgebra.forget F η)).isRightAdjoint
  monadicOfEquivFullSubcategory (PointedAlgebra.forget F η) (pointedObjectProperty F η)
    (pointedAlgebraEquivFullSubcategory F η) rfl (pointedObjectProperty_closed F η)

end MonadicityPointedFAlg

section MonadicitySpecialFAlg

variable {C : Type u} [Category.{v} C]

/-- Object property on `Endofunctor.Algebra F` characterizing special `(F, G, η, σ, τ)`-algebras. -/
def specialObjectProperty (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    ObjectProperty (Endofunctor.Algebra F) :=
  fun X ↦ η.app X.a ≫ X.str = 𝟙 X.a ∧ σ.app X.a ≫ F.map X.str ≫ X.str = τ.app X.a ≫ X.str

/-- Special `(F, G, η, σ, τ)`-algebras are closed under split coequalizers of `F`-algebras. -/
theorem specialObjectProperty_closed (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    {Z Y : Endofunctor.Algebra F} (f g : Z ⟶ Y) {X : C} (h : Y.a ⟶ X)
    (q : CategoryTheory.IsSplitCoequalizer
      ((Endofunctor.Algebra.forget F).map f) ((Endofunctor.Algebra.forget F).map g) h)
    (hY : specialObjectProperty F G η σ τ Y) :
    specialObjectProperty F G η σ τ (algebraSplitCoequalizerObj q) := by
  refine ⟨pointedObjectProperty_closed F η f g h q hY.1, ?_⟩
  let s : X ⟶ Y.a := q.rightSection
  have hhom : F.map h ≫ F.map s ≫ Y.str ≫ h = Y.str ≫ h := (algebraSplitCoequalizerHom q).h
  have hnatσ : G.map s ≫ σ.app Y.a = σ.app X ≫ F.map (F.map s) := σ.naturality s
  have hnatτ : G.map s ≫ τ.app Y.a = τ.app X ≫ F.map s := τ.naturality s
  change σ.app X ≫ F.map (F.map s ≫ Y.str ≫ h) ≫ F.map s ≫ Y.str ≫ h =
    τ.app X ≫ F.map s ≫ Y.str ≫ h
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hhom, ← Category.assoc,
    ← Category.assoc, ← hnatσ, Category.assoc, Category.assoc, ← Category.assoc (F.map Y.str),
    ← Category.assoc (σ.app Y.a), hY.2, ← Category.assoc _ _ h, ← Category.assoc (G.map s),
    hnatτ, Category.assoc, Category.assoc]

/-- Equivalence between `SpecialAlgebra F G η σ τ` and `specialObjectProperty` subcategory. -/
def specialAlgebraEquivFullSubcategory (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    SpecialAlgebra F G η σ τ ≌ (specialObjectProperty F G η σ τ).FullSubcategory where
  functor :=
    { obj := fun A ↦ ⟨A.toAlgebra, ⟨A.unit, A.special⟩⟩
      map := fun f ↦ (specialObjectProperty F G η σ τ).homMk { f := f.f, h := f.h } }
  inverse :=
    { obj := fun X ↦
        { a := X.obj.a, str := X.obj.str, unit := X.property.1, special := X.property.2 }
      map := fun f ↦ { f := f.hom.f, h := f.hom.h } }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)

/-- Shifted transformation `σ_X ≫ F(inr) ≫ inr : G X ⟶ A ⨿ F(A ⨿ F X)`. -/
@[simps]
noncomputable def shiftedSigma [HasBinaryCoproducts C] (A : C) (F : C ⥤ C) {G : C ⥤ C}
    (σ : G ⟶ F ⋙ F) : G ⟶ shiftedEndofunctor A F ⋙ shiftedEndofunctor A F where
  app X := σ.app X ≫ F.map coprod.inr ≫ coprod.inr
  naturality {X Y} f := by
    have hnat : G.map f ≫ σ.app Y = σ.app X ≫ F.map (F.map f) := σ.naturality f
    change G.map f ≫ σ.app Y ≫ F.map coprod.inr ≫ coprod.inr =
      (σ.app X ≫ F.map coprod.inr ≫ coprod.inr) ≫
        coprod.map (𝟙 A) (F.map (coprod.map (𝟙 A) (F.map f)))
    have h1 : (coprod.inr : F.obj (A ⨿ F.obj X) ⟶ A ⨿ F.obj (A ⨿ F.obj X)) ≫
        coprod.map (𝟙 A) (F.map (coprod.map (𝟙 A) (F.map f))) =
        F.map (coprod.map (𝟙 A) (F.map f)) ≫ coprod.inr := coprod.inr_map _ _
    have h2 : F.map (F.map f) ≫ F.map coprod.inr =
        F.map coprod.inr ≫ F.map (coprod.map (𝟙 A) (F.map f)) := by
      rw [← F.map_comp, ← coprod.inr_map (𝟙 A) (F.map f), F.map_comp]
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
    refine congrArg (σ.app X ≫ ·) ?_
    rw [← Category.assoc, h2, Category.assoc, Category.assoc]
    exact congrArg (F.map coprod.inr ≫ ·) h1.symm

/-- Shifted transformation `τ_X ≫ inr : G X ⟶ A ⨿ F X`. -/
@[simps]
noncomputable def shiftedTau [HasBinaryCoproducts C] (A : C) (F : C ⥤ C) {G : C ⥤ C}
    (τ : G ⟶ F) : G ⟶ shiftedEndofunctor A F where
  app X := τ.app X ≫ coprod.inr
  naturality {X Y} f := by
    have hnat : G.map f ≫ τ.app Y = τ.app X ≫ F.map f := τ.naturality f
    change G.map f ≫ τ.app Y ≫ coprod.inr = (τ.app X ≫ coprod.inr) ≫ coprod.map (𝟙 A) (F.map f)
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
    exact congrArg (τ.app X ≫ ·) (coprod.inr_map (𝟙 A) (F.map f)).symm

/-- Equivalence between `SpecialAlgebra (shiftedEndofunctor A F) G (shiftedPointing A η)
(shiftedSigma A F σ) (shiftedTau A F τ)` and `StructuredArrow A (SpecialAlgebra.forget ...)`. -/
noncomputable def specialAlgebraShiftedEquivStructuredArrow [HasBinaryCoproducts C]
    (A : C) (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F) :
    SpecialAlgebra (shiftedEndofunctor A F) G (shiftedPointing A η)
      (shiftedSigma A F σ) (shiftedTau A F τ) ≌
      StructuredArrow A (SpecialAlgebra.forget F G η σ τ) where
  functor :=
    { obj := fun X ↦
        let xstr : A ⨿ F.obj X.a ⟶ X.a := X.str
        have hu : η.app X.a ≫ coprod.inr ≫ xstr = 𝟙 X.a := by
          have h : (η.app X.a ≫ coprod.inr) ≫ xstr = 𝟙 X.a := X.unit
          rw [Category.assoc] at h
          exact h
        have h0 : (σ.app X.a ≫ F.map coprod.inr ≫ coprod.inr) ≫
            coprod.map (𝟙 A) (F.map xstr) ≫ xstr = (τ.app X.a ≫ coprod.inr) ≫ xstr := X.special
        have hsp : σ.app X.a ≫ F.map (coprod.inr ≫ xstr) ≫ coprod.inr ≫ xstr =
            τ.app X.a ≫ coprod.inr ≫ xstr := by
          rw [F.map_comp, Category.assoc (F.map coprod.inr)]
          have h1 : F.map xstr ≫ coprod.inr ≫ xstr =
              coprod.inr ≫ coprod.map (𝟙 A) (F.map xstr) ≫ xstr := by
            rw [← Category.assoc, ← coprod.inr_map (𝟙 A) (F.map xstr), Category.assoc]
          rw [h1]
          simpa only [Category.assoc] using h0
        StructuredArrow.mk (coprod.inl ≫ xstr :
          A ⟶ (SpecialAlgebra.forget F G η σ τ).obj
            { a := X.a, str := coprod.inr ≫ xstr, unit := hu, special := hsp })
      map := fun {X₁ X₂} f ↦
        let xstr₁ : A ⨿ F.obj X₁.a ⟶ X₁.a := X₁.str
        let xstr₂ : A ⨿ F.obj X₂.a ⟶ X₂.a := X₂.str
        have hfh : coprod.map (𝟙 A) (F.map f.f) ≫ xstr₂ = xstr₁ ≫ f.f := f.h
        StructuredArrow.homMk
          { f := f.f, h := by
              change F.map f.f ≫ coprod.inr ≫ xstr₂ = (coprod.inr ≫ xstr₁) ≫ f.f
              rw [← Category.assoc, ← coprod.inr_map (𝟙 A) (F.map f.f), Category.assoc, hfh,
                Category.assoc] }
          (by change (coprod.inl ≫ xstr₁) ≫ f.f = coprod.inl ≫ xstr₂
              rw [Category.assoc, ← hfh, ← Category.assoc, coprod.inl_map, Category.id_comp]) }
  inverse :=
    { obj := fun Y ↦
        let yhom : A ⟶ Y.right.a := Y.hom
        { a := Y.right.a, str := coprod.desc yhom Y.right.str
          unit := by
            change (η.app Y.right.a ≫ coprod.inr) ≫ coprod.desc yhom Y.right.str = 𝟙 Y.right.a
            rw [Category.assoc, coprod.inr_desc]
            exact Y.right.unit
          special := by
            change (σ.app Y.right.a ≫ F.map coprod.inr ≫ coprod.inr) ≫
              coprod.map (𝟙 A) (F.map (coprod.desc yhom Y.right.str)) ≫
              coprod.desc yhom Y.right.str =
              (τ.app Y.right.a ≫ coprod.inr) ≫ coprod.desc yhom Y.right.str
            rw [Category.assoc, Category.assoc, coprod.inr_map_assoc, Category.assoc,
              coprod.inr_desc, ← Category.assoc (F.map coprod.inr), ← F.map_comp,
              coprod.inr_desc, Y.right.special] }
      map := fun {Y₁ Y₂} g ↦
        let yhom₁ : A ⟶ Y₁.right.a := Y₁.hom
        let yhom₂ : A ⟶ Y₂.right.a := Y₂.hom
        have hw : yhom₁ ≫ g.right.f = yhom₂ := StructuredArrow.w g
        have hgh : F.map g.right.f ≫ Y₂.right.str = Y₁.right.str ≫ g.right.f := g.right.h
        { f := g.right.f
          h := by
            change coprod.map (𝟙 A) (F.map g.right.f) ≫ coprod.desc yhom₂ Y₂.right.str =
              coprod.desc yhom₁ Y₁.right.str ≫ g.right.f
            apply coprod.hom_ext
            · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc,
                coprod.inl_desc_assoc, hw]
            · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, hgh] } }
  unitIso := NatIso.ofComponents
    (fun X ↦
      let xstr : A ⨿ F.obj X.a ⟶ X.a := X.str
      have hdesc : coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) = xstr := by
        apply coprod.hom_ext <;> simp
      { hom :=
          { f := 𝟙 X.a
            h := by
              change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫
                coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) = xstr ≫ 𝟙 X.a
              rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
        inv :=
          { f := 𝟙 X.a
            h := by
              change coprod.map (𝟙 A) (F.map (𝟙 X.a)) ≫ xstr =
                coprod.desc (coprod.inl ≫ xstr) (coprod.inr ≫ xstr) ≫ 𝟙 X.a
              rw [F.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id, hdesc] }
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun Y ↦
      let yhom : A ⟶ Y.right.a := Y.hom
      { hom := StructuredArrow.homMk
          { f := 𝟙 Y.right.a, h := by
              change F.map (𝟙 Y.right.a) ≫ Y.right.str =
                (coprod.inr ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a
              rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
          (by change (coprod.inl ≫ coprod.desc yhom Y.right.str) ≫ 𝟙 Y.right.a = yhom
              rw [coprod.inl_desc, Category.comp_id])
        inv := StructuredArrow.homMk
          { f := 𝟙 Y.right.a, h := by
              change F.map (𝟙 Y.right.a) ≫ (coprod.inr ≫ coprod.desc yhom Y.right.str) =
                Y.right.str ≫ 𝟙 Y.right.a
              rw [F.map_id, Category.id_comp, Category.comp_id, coprod.inr_desc] }
          (by change yhom ≫ 𝟙 Y.right.a = coprod.inl ≫ coprod.desc yhom Y.right.str
              rw [Category.comp_id, coprod.inl_desc])
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun {Y₁ Y₂} g ↦ by
      apply StructuredArrow.hom_ext
      apply SpecialAlgebra.Hom.ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by
    apply StructuredArrow.hom_ext
    apply SpecialAlgebra.Hom.ext
    exact Category.comp_id _

/-- Existence of an initial object in `StructuredArrow A (SpecialAlgebra.forget F G η σ τ)`. -/
theorem hasInitial_structuredArrow_forget_specialAlgebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    [PreservesColimitsOfShape (Ord.Downset lam) F] [PreservesColimitsOfShape (Ord.Downset lam) G]
    (A : C) : HasInitial (StructuredArrow A (SpecialAlgebra.forget F G η σ τ)) := by
  let _ : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimitsOfSize.{w}
  let _ : PreservesColimitsOfShape (Ord.Downset lam) (shiftedEndofunctor A F) :=
    preservesColimitsOfShape_shiftedEndofunctor lam hlam hne A F
  obtain ⟨I, ⟨hI⟩⟩ := exists_isInitial_specialAlgebra lam hlam (shiftedEndofunctor A F) G
    (shiftedPointing A η) (shiftedSigma A F σ) (shiftedTau A F τ)
  exact (hI.isInitialObj
    (specialAlgebraShiftedEquivStructuredArrow A F G η σ τ).functor I).hasInitial

/-- Corollary : monadicity of `SpecialAlgebra.forget`. -/
@[instance_reducible]
noncomputable def monadicRightAdjoint_forget_specialAlgebra [HasColimitsOfSize.{w, w} C]
    (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam) (hne : Nonempty (Ord.Downset lam))
    (F G : C ⥤ C) (η : 𝟭 C ⟶ F) (σ : G ⟶ F ⋙ F) (τ : G ⟶ F)
    [PreservesColimitsOfShape (Ord.Downset lam) F] [PreservesColimitsOfShape (Ord.Downset lam) G] :
    MonadicRightAdjoint (SpecialAlgebra.forget F G η σ τ) :=
  let _ : ∀ A : C, HasInitial (StructuredArrow A (SpecialAlgebra.forget F G η σ τ)) :=
    hasInitial_structuredArrow_forget_specialAlgebra lam hlam hne F G η σ τ
  let _ : (SpecialAlgebra.forget F G η σ τ).IsRightAdjoint :=
    (adjunctionOfStructuredArrowInitials (SpecialAlgebra.forget F G η σ τ)).isRightAdjoint
  monadicOfEquivFullSubcategory (SpecialAlgebra.forget F G η σ τ)
    (specialObjectProperty F G η σ τ) (specialAlgebraEquivFullSubcategory F G η σ τ) rfl
    (specialObjectProperty_closed F G η σ τ)

end MonadicitySpecialFAlg

end Papers.arxiv_2607_25460
