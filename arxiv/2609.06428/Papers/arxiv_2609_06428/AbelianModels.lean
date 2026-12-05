module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2609_06428.AbelianCategories
public import Papers.arxiv_2609_06428.CoherentSaturation
public import Papers.arxiv_2609_06428.NonSelfDualSnake
public import Papers.arxiv_2609_06428.QuiverCounterexamples

import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Two-Dimensional Abelian Models: `AbCat` and `SatCat`

Formalizes the 2-categorical theory of small abelian categories (`AbCat`) and small saturated
abelian categories (`SatCat`) from Sections 8.1–8.5 and 9.6 of Caviglia–Mesiti–Van der Linden,
*A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

- **Strict 2-categories `AbCat.{u}` and `SatCat.{u}` (`\label{Conv Size}`, `\label{D:SAT}`)**:
  small (saturated) abelian categories, exact functors, and natural transformations.
- **2-z-exact structure and normal 1-morphisms in `AbCat.{u}` (`§8.1`)**:
  strong bizero object `abCatBizero` (`\label{P:AbCatBizero}`), Serre-kernel 2-kernels
  (`\label{P:AbCatKernel}`), Serre-quotient 2-cokernels (`\label{P:AbCatCokernel}`),
  `instIsTwoZExactAbCat`, and normal 2-monomorphism / 2-epimorphism characterizations
  (`\label{C:AbCatNormal}`).
- **Saturation characterization of `(DI2)` and failure on `AbCat.{u}` (`§8.2`)**:
  pointwise, objectwise, and global correspondence between normality of antinormal composites /
  dinversions and Serre saturation (`\label{P:DIabcat}`), and refutation `not_isTwoDiExact_abCat`
  (`\label{P:AbCatFails}`).
- **2-di-exactness of `SatCat.{u}` and populated models (`§8.3–8.5`)**:
  `instIsTwoDiExactSatCat` (`\label{T:SatModel}`), concrete objects `SatCat.ofFGModuleCat` and
  `SatCat.ofCoherentSheaf` with non-triviality witnesses (`\label{C:Populated}`), and the
  specialized Two-Categorical Snake Lemma `snake_lemma_satCat`.
- **Homological self-duality and failure of `(DPN)` in `AbCat.{u}` (`§9.6`)**:
  closure of normal 2-monomorphisms and normal 2-epimorphisms under composition
  (`\label{P:AbCatComposition}`), `instIsHomologicallySelfDualAbCat` and
  `instIsTwoGrandisHomologicalAbCat` (`\label{P:AbCatHSD}`), refutation
  `not_dinversionPreservesNormality_abCat` (`\label{P:AbCatNotDPN}`), and hierarchy strictness
  `hsd_strict_abCat` (`\label{C:HSDstrict}`).

## Main declarations

- `AbCat`, `AbCat.Hom`, `ExactFunctor`, `SatCat`, `SatCat.incl`
- `abCatBizero`, `isStrongBizero_abCatBizero`, `instHasStrongBizeroAbCat`, `isEssNull_abCat_iff`
- `serreKer`, `serreIm`, `isTwoKernel_abCat_serreIncl`, `isTwoCokernel_abCat_serreProj`,
  `instIsTwoZExactAbCat`, `isNormalTwoMono_abCat_iff`, `isNormalTwoEpi_abCat_iff`
- `isNormal1Cell_serreIncl_comp_serreProj_iff`, `isNormal1Cell_dinversion_serreIncl_serreProj_iff`,
  `forall_antinormal_at_abCat_iff_isSaturatedAbelian`, `isTwoDiExact_abCat_iff`,
  `not_isTwoDiExact_abCat`
- `satCatBizero`, `instHasStrongBizeroSatCat`, `instIsTwoZExactSatCat`, `instIsTwoDiExactSatCat`,
  `SatCat.ofFGModuleCat`, `SatCat.ofCoherentSheaf`, `not_isBizero_ofFGModuleCat_ulift_int`,
  `snake_lemma_satCat`
- `instIsNormalTwoMonoClosedAbCat`, `instIsNormalTwoEpiClosedAbCat`,
  `instIsHomologicallySelfDualAbCat`, `instIsTwoGrandisHomologicalAbCat`,
  `not_dinversionPreservesNormality_abCat`, `hsd_strict_abCat`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits CategoryTheory.ObjectProperty
  ZeroObject
open scoped Papers.arxiv_2609_06428

universe u

/-! ### 1. The Strict 2-Categories `AbCat.{u}` and `SatCat.{u}` -/

/-- Bundled small abelian categories in universe `u`, forming the objects of the strict 2-category
`AbCat.{u}` (`\AbCat` in `arXiv:2609.06428v1`, `\label{Conv Size}`). -/
structure AbCat.{u₁} where
  /-- Construct an object of `AbCat` from a small abelian category. -/
  of ::
  /-- Underlying object type of the small abelian category. -/
  carrier : Type u₁
  /-- Small category structure on `carrier`. -/
  [instSmallCategory : SmallCategory carrier]
  /-- Abelian category structure on `carrier`. -/
  [instAbelian : Abelian carrier]

attribute [scoped instance] AbCat.instSmallCategory AbCat.instAbelian

@[simp]
theorem AbCat.carrier_of (C : Type u) [SmallCategory C] [Abelian C] :
    (AbCat.of C).carrier = C := rfl

/-- Exact functors between small abelian categories, forming the 1-morphisms of `AbCat.{u}`. -/
structure AbCat.Hom (A B : AbCat.{u}) where
  /-- Package a functor preserving finite limits and finite colimits as a 1-morphism of `AbCat`. -/
  ofFunctor ::
  /-- Underlying functor `A.carrier ⥤ B.carrier`. -/
  func : A.carrier ⥤ B.carrier
  /-- Preservation of finite limits (left exactness). -/
  [instPreservesFiniteLimits : PreservesFiniteLimits func]
  /-- Preservation of finite colimits (right exactness). -/
  [instPreservesFiniteColimits : PreservesFiniteColimits func]

attribute [scoped instance] AbCat.Hom.instPreservesFiniteLimits
  AbCat.Hom.instPreservesFiniteColimits

/-- Synonym for `AbCat.Hom`: exact functors between bundled small abelian categories. -/
abbrev ExactFunctor (A B : AbCat.{u}) : Type u := AbCat.Hom A B

/-- Every exact 1-morphism in `AbCat.{u}` has an additive underlying functor. -/
scoped instance instAdditiveAbCatHomFunc {A B : AbCat.{u}} (F : AbCat.Hom A B) :
    F.func.Additive :=
  Functor.additive_of_preserves_binary_products F.func

@[ext]
theorem AbCat.Hom.ext {A B : AbCat.{u}} {F G : AbCat.Hom A B} (h : F.func = G.func) : F = G := by
  cases F; cases G; cases h; rfl

/-- Underlying 1-morphism composition and identities on `AbCat.{u}`. -/
scoped instance instCategoryStructAbCat : CategoryStruct.{u} AbCat.{u} where
  Hom := AbCat.Hom
  id A := ⟨𝟭 A.carrier⟩
  comp F G := ⟨F.func ⋙ G.func⟩

@[simp]
theorem AbCat.id_func (A : AbCat.{u}) : AbCat.Hom.func (𝟙 A : A ⟶ A) = 𝟭 A.carrier := rfl

@[simp]
theorem AbCat.comp_func {A B C : AbCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    AbCat.Hom.func (F ≫ G) = F.func ⋙ G.func := rfl

/-- Hom-categories of `AbCat.{u}`, with 2-morphisms given directly by natural transformations
`F.func ⟶ G.func`. -/
scoped instance instHomCategoryAbCat (A B : AbCat.{u}) : Category.{u} (A ⟶ B) where
  Hom F G := F.func ⟶ G.func
  id F := 𝟙 F.func
  comp η θ := @CategoryStruct.comp (A.carrier ⥤ B.carrier) _ _ _ _ η θ

@[simp]
theorem AbCat.id₂_app {A B : AbCat.{u}} (F : A ⟶ B) (X : A.carrier) :
    NatTrans.app (𝟙 F : F ⟶ F) X = 𝟙 (F.func.obj X) := rfl

@[simp]
theorem AbCat.comp₂_app {A B : AbCat.{u}} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H)
    (X : A.carrier) : NatTrans.app (η ≫ θ) X = NatTrans.app η X ≫ NatTrans.app θ X := rfl

theorem AbCat.hom₂_ext {A B : AbCat.{u}} {F G : A ⟶ B} {η θ : F ⟶ G}
    (h : ∀ X : A.carrier, NatTrans.app η X = NatTrans.app θ X) : η = θ :=
  NatTrans.ext (funext h)

/-- Promote a natural isomorphism `F.func ≅ G.func` to an invertible 2-cell `F ≅ G` in `AbCat`. -/
@[simps]
def AbCat.Hom.isoMk {A B : AbCat.{u}} {F G : A ⟶ B} (e : F.func ≅ G.func) : F ≅ G where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Extract the underlying natural isomorphism `F.func ≅ G.func` from `F ≅ G` in `AbCat`. -/
@[simps]
def AbCat.Hom.toNatIso {A B : AbCat.{u}} {F G : A ⟶ B} (e : F ≅ G) : F.func ≅ G.func where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Bicategory structure on `AbCat.{u}`. -/
scoped instance instBicategoryAbCat : Bicategory.{u, u} AbCat.{u} where
  homCategory := instHomCategoryAbCat
  whiskerLeft F _ _ η := Functor.whiskerLeft F.func η
  whiskerRight η H := Functor.whiskerRight η H.func
  associator F G H := AbCat.Hom.isoMk (Functor.associator F.func G.func H.func)
  leftUnitor F := AbCat.Hom.isoMk (Functor.leftUnitor F.func)
  rightUnitor F := AbCat.Hom.isoMk (Functor.rightUnitor F.func)
  whiskerLeft_id := by intros; apply NatTrans.ext; ext; simp
  whiskerLeft_comp := by intros; apply NatTrans.ext; ext; simp
  id_whiskerLeft := by intros; apply NatTrans.ext; ext; simp
  comp_whiskerLeft := by intros; apply NatTrans.ext; ext; simp
  id_whiskerRight := by intros; apply NatTrans.ext; ext; simp
  comp_whiskerRight := by intros; apply NatTrans.ext; ext; simp
  whiskerRight_id := by intros; apply NatTrans.ext; ext; simp
  whiskerRight_comp := by intros; apply NatTrans.ext; ext; simp
  whisker_assoc := by intros; apply NatTrans.ext; ext; simp
  whisker_exchange := by
    intros _ _ _ _ _ _ _ η θ
    exact NatTrans.ext (funext fun X ↦ (NatTrans.naturality θ (NatTrans.app η X)).symm)
  pentagon := by intros; apply NatTrans.ext; ext; simp
  triangle := by intros; apply NatTrans.ext; ext; simp

@[simp]
theorem AbCat.whiskerLeft_app {A B C : AbCat.{u}} (F : A ⟶ B) {G H : B ⟶ C} (η : G ⟶ H)
    (X : A.carrier) : NatTrans.app (F ◁ η) X = NatTrans.app η (F.func.obj X) := rfl

@[simp]
theorem AbCat.whiskerRight_app {A B C : AbCat.{u}} {F G : A ⟶ B} (η : F ⟶ G) (H : B ⟶ C)
    (X : A.carrier) : NatTrans.app (η ▷ H) X = H.func.map (NatTrans.app η X) := rfl

/-- `AbCat.{u}` is a strict 2-category (`Bicategory.Strict`). -/
scoped instance instStrictBicategoryAbCat : Bicategory.Strict AbCat.{u} where
  id_comp F := AbCat.Hom.ext (Functor.id_comp F.func)
  comp_id F := AbCat.Hom.ext (Functor.comp_id F.func)
  assoc F G H := AbCat.Hom.ext (Functor.assoc F.func G.func H.func)
  leftUnitor_eqToIso F := by cases F; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)
  rightUnitor_eqToIso F := by cases F; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)
  associator_eqToIso F G H := by
    cases F; cases G; cases H; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)

/-- Bundled small saturated abelian categories in universe `u`, forming the full sub-2-category
`SatCat.{u}` of `AbCat.{u}` (`\Sat` in `arXiv:2609.06428v1`, `\label{D:SAT}`). -/
structure SatCat.{u₁} extends AbCat.{u₁} where
  /-- Saturation of the underlying small abelian category (`IsSaturatedAbelian`). -/
  [instIsSaturatedAbelian : IsSaturatedAbelian carrier]

attribute [scoped instance] SatCat.instIsSaturatedAbelian

/-- Construct an object of `SatCat.{u}` directly from a small saturated abelian category. -/
@[reducible]
def SatCat.of (C : Type u) [SmallCategory C] [Abelian C] [IsSaturatedAbelian C] : SatCat.{u} :=
  ⟨AbCat.of C⟩

@[simp]
theorem SatCat.carrier_of (C : Type u) [SmallCategory C] [Abelian C] [IsSaturatedAbelian C] :
    (SatCat.of C).carrier = C := rfl

/-- Full 1-morphism structure on `SatCat.{u}` inherited from `AbCat.{u}`. -/
scoped instance instCategoryStructSatCat : CategoryStruct.{u} SatCat.{u} where
  Hom A B := A.toAbCat ⟶ B.toAbCat
  id A := 𝟙 A.toAbCat
  comp F G := @CategoryStruct.comp AbCat.{u} _ _ _ _ F G

@[simp]
theorem SatCat.id_func (A : SatCat.{u}) : AbCat.Hom.func (𝟙 A : A ⟶ A) = 𝟭 A.carrier := rfl

@[simp]
theorem SatCat.comp_func {A B C : SatCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    AbCat.Hom.func (F ≫ G) = F.func ⋙ G.func := rfl

/-- Full 2-morphism category structure on `SatCat.{u}` inherited from `AbCat.{u}`. -/
scoped instance instHomCategorySatCat (A B : SatCat.{u}) : Category.{u} (A ⟶ B) :=
  instHomCategoryAbCat A.toAbCat B.toAbCat

@[simp]
theorem SatCat.id₂_app {A B : SatCat.{u}} (F : A ⟶ B) (X : A.carrier) :
    NatTrans.app (𝟙 F : F ⟶ F) X = 𝟙 (F.func.obj X) := rfl

@[simp]
theorem SatCat.comp₂_app {A B : SatCat.{u}} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H)
    (X : A.carrier) : NatTrans.app (η ≫ θ) X = NatTrans.app η X ≫ NatTrans.app θ X := rfl

/-- Full sub-bicategory structure on `SatCat.{u}`. -/
scoped instance instBicategorySatCat : Bicategory.{u, u} SatCat.{u} where
  homCategory := instHomCategorySatCat
  whiskerLeft F _ _ η := Functor.whiskerLeft F.func η
  whiskerRight η H := Functor.whiskerRight η H.func
  associator F G H := AbCat.Hom.isoMk (Functor.associator F.func G.func H.func)
  leftUnitor F := AbCat.Hom.isoMk (Functor.leftUnitor F.func)
  rightUnitor F := AbCat.Hom.isoMk (Functor.rightUnitor F.func)
  whiskerLeft_id := by intros; apply NatTrans.ext; ext; simp
  whiskerLeft_comp := by intros; apply NatTrans.ext; ext; simp
  id_whiskerLeft := by intros; apply NatTrans.ext; ext; simp
  comp_whiskerLeft := by intros; apply NatTrans.ext; ext; simp
  id_whiskerRight := by intros; apply NatTrans.ext; ext; simp
  comp_whiskerRight := by intros; apply NatTrans.ext; ext; simp
  whiskerRight_id := by intros; apply NatTrans.ext; ext; simp
  whiskerRight_comp := by intros; apply NatTrans.ext; ext; simp
  whisker_assoc := by intros; apply NatTrans.ext; ext; simp
  whisker_exchange := by
    intros _ _ _ _ _ _ _ η θ
    exact NatTrans.ext (funext fun X ↦ (NatTrans.naturality θ (NatTrans.app η X)).symm)
  pentagon := by intros; apply NatTrans.ext; ext; simp
  triangle := by intros; apply NatTrans.ext; ext; simp

/-- `SatCat.{u}` is a strict 2-category (`Bicategory.Strict`). -/
scoped instance instStrictBicategorySatCat : Bicategory.Strict SatCat.{u} where
  id_comp F := AbCat.Hom.ext (Functor.id_comp F.func)
  comp_id F := AbCat.Hom.ext (Functor.comp_id F.func)
  assoc F G H := AbCat.Hom.ext (Functor.assoc F.func G.func H.func)
  leftUnitor_eqToIso F := by cases F; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)
  rightUnitor_eqToIso F := by cases F; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)
  associator_eqToIso F G H := by
    cases F; cases G; cases H; apply Iso.ext; exact NatTrans.ext (funext fun _ ↦ rfl)

/-- Strict 2-categorical inclusion `SatCat.{u} ⥤ᵖ AbCat.{u}` of the full sub-2-category of
saturated abelian categories. -/
def SatCat.incl : SatCat.{u} ⥤ᵖ AbCat.{u} where
  obj A := A.toAbCat
  map F := F
  map₂ η := η
  mapId A := Iso.refl (𝟙 A.toAbCat)
  mapComp F G := Iso.refl (@CategoryStruct.comp AbCat.{u} _ _ _ _ F G)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by intros; apply NatTrans.ext; ext; dsimp; simp; rfl
  map₂_whisker_right := by intros; apply NatTrans.ext; ext; dsimp; simp; rfl
  map₂_associator := by intros; apply NatTrans.ext; ext; dsimp; simp; rfl
  map₂_left_unitor := by intros; apply NatTrans.ext; ext; dsimp; simp; rfl
  map₂_right_unitor := by intros; apply NatTrans.ext; ext; dsimp; simp; rfl

/-! #### Internal Equivalences in `AbCat.{u}` and `SatCat.{u}` -/

/-- A 1-morphism `F` in `AbCat.{u}` is an internal equivalence iff `F.func` is an equivalence of
categories. -/
theorem AbCat.isEquivalence_iff {A B : AbCat.{u}} (F : A ⟶ B) :
    Bicategory.IsEquivalence F ↔ F.func.IsEquivalence := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · let e := Bicategory.IsEquivalence.asEquivalence F
    exact Functor.IsEquivalence.mk' e.inv.func (Hom.toNatIso e.unit) (Hom.toNatIso e.counit)
  · let G : B ⟶ A := Hom.ofFunctor F.func.inv
    exact ⟨⟨Bicategory.Equivalence.mkOfAdjointifyUnit
      (f := F) (g := G) (Hom.isoMk F.func.asEquivalence.unitIso)
      (Hom.isoMk F.func.asEquivalence.counitIso), rfl⟩⟩

/-- In the full sub-2-category `SatCat.{u}`, internal equivalences coincide with those of
`AbCat.{u}` and with equivalences of underlying categories. -/
theorem SatCat.isEquivalence_iff {A B : SatCat.{u}} (F : A ⟶ B) :
    Bicategory.IsEquivalence (B := SatCat.{u}) F ↔ F.func.IsEquivalence := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · let e := @Bicategory.IsEquivalence.asEquivalence SatCat.{u} _ _ _ F inferInstance
    exact Functor.IsEquivalence.mk' e.inv.func
      (AbCat.Hom.toNatIso e.unit) (AbCat.Hom.toNatIso e.counit)
  · let G : B ⟶ A := AbCat.Hom.ofFunctor F.func.inv
    exact ⟨⟨@Bicategory.Equivalence.mkOfAdjointifyUnit SatCat.{u} _ _ _ F G
      (AbCat.Hom.isoMk F.func.asEquivalence.unitIso)
      (AbCat.Hom.isoMk F.func.asEquivalence.counitIso), rfl⟩⟩

/-! ### 2. Bizero, 2-Kernels, 2-Cokernels, and Normality in `AbCat.{u}` (§8.1) -/

section DiscretePUnitAbelian

/-- Preadditive structure on the one-object discrete category `Discrete PUnit.{u + 1}`. -/
scoped instance instPreadditiveDiscretePUnit : Preadditive (Discrete PUnit.{u + 1}) where
  homGroup X Y :=
    { add := fun _ _ ↦ eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      add_assoc := fun _ _ _ ↦ Subsingleton.elim _ _
      zero := eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      zero_add := fun _ ↦ Subsingleton.elim _ _
      add_zero := fun _ ↦ Subsingleton.elim _ _
      nsmul := fun _ _ ↦ eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      nsmul_zero := fun _ ↦ Subsingleton.elim _ _
      nsmul_succ := fun _ _ ↦ Subsingleton.elim _ _
      neg := fun _ ↦ eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      sub := fun _ _ ↦ eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      sub_eq_add_neg := fun _ _ ↦ Subsingleton.elim _ _
      zsmul := fun _ _ ↦ eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
      zsmul_zero' := fun _ ↦ Subsingleton.elim _ _
      zsmul_succ' := fun _ _ ↦ Subsingleton.elim _ _
      zsmul_neg' := fun _ _ ↦ Subsingleton.elim _ _
      neg_add_cancel := fun _ ↦ Subsingleton.elim _ _
      add_comm := fun _ _ ↦ Subsingleton.elim _ _ }
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

private lemma isLimit_cone_discretePUnit {J : Type*} [Category* J]
    {D : J ⥤ Discrete PUnit.{u + 1}} (c : Cone D) : Nonempty (IsLimit c) :=
  ⟨{ lift := fun s ↦ eqToHom (Discrete.ext (Subsingleton.elim s.pt.as c.pt.as))
     fac := fun _ _ ↦ Subsingleton.elim _ _
     uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

private lemma isColimit_cocone_discretePUnit {J : Type*} [Category* J]
    {D : J ⥤ Discrete PUnit.{u + 1}} (c : Cocone D) : Nonempty (IsColimit c) :=
  ⟨{ desc := fun s ↦ eqToHom (Discrete.ext (Subsingleton.elim c.pt.as s.pt.as))
     fac := fun _ _ ↦ Subsingleton.elim _ _
     uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- `Discrete PUnit.{u + 1}` admits all limits of any shape. -/
scoped instance instHasLimitsOfShapeDiscretePUnit (J : Type*) [Category* J] :
    HasLimitsOfShape J (Discrete PUnit.{u + 1}) where
  has_limit D := ⟨⟨{ pt := ⟨PUnit.unit⟩
                     π := { app := fun j ↦ eqToHom (Discrete.ext (Subsingleton.elim _ (D.obj j).as))
                            naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } },
    (isLimit_cone_discretePUnit _).some⟩⟩

/-- `Discrete PUnit.{u + 1}` admits all colimits of any shape. -/
scoped instance instHasColimitsOfShapeDiscretePUnit (J : Type*) [Category* J] :
    HasColimitsOfShape J (Discrete PUnit.{u + 1}) where
  has_colimit D := ⟨⟨{ pt := ⟨PUnit.unit⟩
                       ι := { app := fun j ↦
                                eqToHom (Discrete.ext (Subsingleton.elim (D.obj j).as _))
                              naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } },
    (isColimit_cocone_discretePUnit _).some⟩⟩

/-- Abelian category structure on `Discrete PUnit.{u + 1}`. -/
noncomputable scoped instance instAbelianDiscretePUnit : Abelian (Discrete PUnit.{u + 1}) := by
  have _ : HasFiniteProducts (Discrete PUnit.{u + 1}) := ⟨fun _ ↦ inferInstance⟩
  have _ : HasKernels (Discrete PUnit.{u + 1}) := hasKernels_of_hasEqualizers _
  have _ : HasCokernels (Discrete PUnit.{u + 1}) := hasCokernels_of_hasCoequalizers _
  have _ : ∀ {X Y : Discrete PUnit.{u + 1}} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun {_ _} _ ↦
    ⟨⟨eqToHom (Discrete.ext (Subsingleton.elim _ _)),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact Abelian.ofCoimageImageComparisonIsIso

private lemma isZero_discretePUnit (X : Discrete PUnit.{u + 1}) : IsZero X where
  unique_to Y := ⟨{ default := eqToHom (Discrete.ext (Subsingleton.elim X.as Y.as))
                    uniq := fun _ ↦ Subsingleton.elim _ _ }⟩
  unique_from Y := ⟨{ default := eqToHom (Discrete.ext (Subsingleton.elim Y.as X.as))
                      uniq := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- The zero abelian category `Discrete PUnit.{u + 1}` is trivially saturated. -/
scoped instance instIsSaturatedAbelianDiscretePUnit :
    IsSaturatedAbelian (Discrete PUnit.{u + 1}) where
  isSerreClass_serreSaturation := by
    intro K S _ _
    have htop : serreSaturation K S = ⊤ := top_unique fun X _ ↦
      le_serreSaturation_left K S X (K.prop_of_isZero (isZero_discretePUnit X))
    rw [htop]; infer_instance

end DiscretePUnitAbelian

/-- The one-object zero abelian category `Discrete PUnit.{u + 1}` in `AbCat.{u}`
(`\label{P:AbCatBizero}`). -/
@[reducible]
noncomputable def abCatBizero : AbCat.{u} := AbCat.of (Discrete PUnit.{u + 1})

private noncomputable def toAbCatBizeroHom (A : AbCat.{u}) : A ⟶ abCatBizero.{u} := by
  let pt : Discrete PUnit.{u + 1} := ⟨PUnit.unit⟩
  let G : A.carrier ⥤ Discrete PUnit.{u + 1} := (Functor.const A.carrier).obj pt
  have _ : PreservesLimitsOfSize.{0, 0} G :=
    ⟨fun {_ _} ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ isLimit_cone_discretePUnit _⟩⟩⟩
  have _ : PreservesColimitsOfSize.{0, 0} G :=
    ⟨fun {_ _} ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ isColimit_cocone_discretePUnit _⟩⟩⟩
  exact AbCat.Hom.ofFunctor G

private noncomputable def fromAbCatBizeroHom (A : AbCat.{u}) : abCatBizero.{u} ⟶ A := by
  let pt : Discrete PUnit.{u + 1} := ⟨PUnit.unit⟩
  let G : Discrete PUnit.{u + 1} ⥤ A.carrier := (Functor.const _).obj (0 : A.carrier)
  have hadjL : G ⊣ (Functor.const A.carrier).obj pt := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun _ ↦ eqToHom (Discrete.ext (Subsingleton.elim _ _))
          invFun := fun _ ↦ (isZero_zero A.carrier).to_ Y
          left_inv := fun _ ↦ (isZero_zero A.carrier).eq_of_src _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ (isZero_zero A.carrier).eq_of_src _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }
  have hadjR : (Functor.const A.carrier).obj pt ⊣ G := Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦
        { toFun := fun _ ↦ (isZero_zero A.carrier).from_ X
          invFun := fun _ ↦ eqToHom (Discrete.ext (Subsingleton.elim _ _))
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ (isZero_zero A.carrier).eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ (isZero_zero A.carrier).eq_of_tgt _ _ }
  have _ : PreservesLimitsOfSize.{0, 0} G := hadjR.rightAdjoint_preservesLimits
  have _ : PreservesColimitsOfSize.{0, 0} G := hadjL.leftAdjoint_preservesColimits
  exact AbCat.Hom.ofFunctor G

private lemma isZero_obj_from_abCatBizero {A : AbCat.{u}} (F : abCatBizero.{u} ⟶ A)
    (X : Discrete PUnit.{u + 1}) : IsZero (F.func.obj X) := by
  have _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) F.func :=
    (AbCat.Hom.instPreservesFiniteLimits F).preservesFiniteLimits _
  exact (isZero_zero A.carrier).of_iso
    ((IsTerminal.isTerminalObj F.func X (isZero_discretePUnit X).isTerminal).uniqueUpToIso
      (isZero_zero A.carrier).isTerminal)

/-- `abCatBizero` is a strong bizero object of `AbCat.{u}` (`\label{P:AbCatBizero}`). -/
theorem isStrongBizero_abCatBizero : IsStrongBizero abCatBizero.{u} := by
  have hbiz : IsBizero abCatBizero.{u} := by
    rw [isBizero_iff_unique]; intro A
    refine ⟨⟨⟨toAbCatBizeroHom A⟩, fun f g ↦ ?_⟩, ⟨⟨fromAbCatBizeroHom A⟩, fun f g ↦ ?_⟩⟩
    · refine ⟨{ default := { app := fun _ ↦ eqToHom (Discrete.ext (Subsingleton.elim _ _))
                             naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
                uniq := fun _ ↦ AbCat.hom₂_ext fun _ ↦ Subsingleton.elim _ _ }⟩
    · refine ⟨{ default := { app := fun X ↦ (isZero_obj_from_abCatBizero f X).to_ _
                             naturality := fun _ _ _ ↦
                               (isZero_obj_from_abCatBizero f _).eq_of_src _ _ }
                uniq := fun _ ↦ AbCat.hom₂_ext fun X ↦
                  (isZero_obj_from_abCatBizero f X).eq_of_src _ _ }⟩
  refine ⟨hbiz, fun A C f g hf hg ↦ ?_⟩
  rcases hf with ⟨t₁, i₁, rfl⟩; rcases hg with ⟨t₂, i₂, rfl⟩
  have hi₁ : ∀ X : A.carrier, IsZero ((t₁ ≫ i₁).func.obj X) :=
    fun X ↦ isZero_obj_from_abCatBizero i₁ (t₁.func.obj X)
  exact ⟨{ default := { app := fun X ↦ (hi₁ X).to_ _
                        naturality := fun _ _ _ ↦ (hi₁ _).eq_of_src _ _ }
           uniq := fun _ ↦ AbCat.hom₂_ext fun X ↦ (hi₁ X).eq_of_src _ _ }⟩

/-- `AbCat.{u}` admits a strong bizero object (`\label{P:AbCatBizero}`). -/
scoped instance instHasStrongBizeroAbCat : HasStrongBizero AbCat.{u} :=
  ⟨⟨abCatBizero.{u}, isStrongBizero_abCatBizero⟩⟩

/-- A 1-morphism `F : A ⟶ B` in `AbCat.{u}` is essentially null iff `F.func` sends every object of
`A` to a zero object of `B` (`\label{P:AbCatBizero}`). -/
theorem isEssNull_abCat_iff {A B : AbCat.{u}} (F : A ⟶ B) :
    IsEssNull F ↔ ∀ X : A.carrier, IsZero (F.func.obj X) := by
  rw [isEssNull_iff_exists_iso_factorsThrough isStrongBizero_abCatBizero.1]
  refine ⟨fun ⟨_, ⟨t, i, h⟩, ⟨e⟩⟩ X ↦ by
      subst h
      exact (isZero_obj_from_abCatBizero i (t.func.obj X)).of_iso ((AbCat.Hom.toNatIso e).app X),
    fun hF ↦ ?_⟩
  let n : A ⟶ B := toAbCatBizeroHom A ≫ fromAbCatBizeroHom B
  have hn : ∀ X : A.carrier, IsZero (n.func.obj X) :=
    fun X ↦ isZero_obj_from_abCatBizero (fromAbCatBizeroHom B) ((toAbCatBizeroHom A).func.obj X)
  exact ⟨n, ⟨toAbCatBizeroHom A, fromAbCatBizeroHom B, rfl⟩,
    ⟨AbCat.Hom.isoMk (NatIso.ofComponents (fun X ↦ (hF X).iso (hn X))
      (fun _ ↦ (hn _).eq_of_tgt _ _))⟩⟩

/-- An object `A : AbCat.{u}` is a bizero object iff every object of `A.carrier` is zero. -/
theorem isBizero_abCat_iff (A : AbCat.{u}) :
    IsBizero A ↔ ∀ X : A.carrier, IsZero X := by
  rw [← isTrivialObj_iff_isBizero, isTrivialObj_iff, isEssNull_abCat_iff]; rfl

/-! #### Explicit 2-Kernels and 2-Cokernels in `AbCat.{u}` (`\label{P:AbCatKernel}`,
`\label{P:AbCatCokernel}`) -/

/-- The Serre kernel `serreKer F = {X | IsZero (F.obj X)}` of an exact functor `F : C ⥤ D`
(`\label{P:AbCatKernel}`). -/
def serreKer {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    ObjectProperty C :=
  ObjectProperty.inverseImage (IsZero (C := D)) F

@[simp, grind =]
theorem mem_serreKer_iff {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (X : C) : serreKer F X ↔ IsZero (F.obj X) := Iff.rfl

/-- `serreKer F` is a Serre class when `F` is exact (`\label{P:AbCatKernel}`). -/
scoped instance instIsSerreClassSerreKer {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (serreKer F).IsSerreClass :=
  inferInstanceAs ((ObjectProperty.inverseImage (IsZero (C := D)) F).IsSerreClass)

/-- The Serre closure `serreIm F` of the essential image of `F : C ⥤ D`
(`\label{P:AbCatCokernel}`). -/
def serreIm {C D : Type*} [Category* C] [Category* D] [Abelian D] (F : C ⥤ D) :
    ObjectProperty D :=
  serreClosure ((⊤ : ObjectProperty C).map F)

/-- `serreIm F` is a Serre class (`\label{P:AbCatCokernel}`). -/
scoped instance instIsSerreClassSerreIm {C D : Type*} [Category* C] [Category* D] [Abelian D]
    (F : C ⥤ D) : (serreIm F).IsSerreClass :=
  inferInstanceAs (serreClosure _).IsSerreClass

theorem mem_serreIm_obj {C D : Type*} [Category* C] [Category* D] [Abelian D]
    (F : C ⥤ D) (X : C) : serreIm F (F.obj X) :=
  le_serreClosure _ _ (ObjectProperty.prop_map_obj (⊤ : ObjectProperty C) F trivial)

/-- Bundled object `K.FullSubcategory` in `AbCat.{u}` for a Serre class `K` of `A.carrier`. -/
@[reducible]
noncomputable def AbCat.serreSubcatObj (A : AbCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : AbCat.{u} :=
  AbCat.of K.FullSubcategory

/-- Exact inclusion 1-morphism `K.ι : serreSubcatObj A K ⟶ A` in `AbCat.{u}`. -/
@[reducible]
noncomputable def AbCat.serreIncl (A : AbCat.{u}) (K : ObjectProperty A.carrier) [K.IsSerreClass] :
    AbCat.serreSubcatObj A K ⟶ A :=
  AbCat.Hom.ofFunctor K.ι

/-- Bundled Serre quotient `SerreQuotient S` in `AbCat.{u}` for a Serre class `S` of
`B.carrier`. -/
@[reducible]
noncomputable def AbCat.serreQuotObj (B : AbCat.{u}) (S : ObjectProperty B.carrier)
    [S.IsSerreClass] : AbCat.{u} :=
  AbCat.of (SerreQuotient S)

/-- Exact Serre localization 1-morphism `S.isoModSerre.Q : B ⟶ serreQuotObj B S` in `AbCat.{u}`. -/
@[reducible]
noncomputable def AbCat.serreProj (B : AbCat.{u}) (S : ObjectProperty B.carrier)
    [S.IsSerreClass] : B ⟶ AbCat.serreQuotObj B S :=
  AbCat.Hom.ofFunctor S.isoModSerre.Q

/-- Every 1-morphism in `AbCat.{u}` with fully faithful underlying functor is a 2-monomorphism. -/
theorem AbCat.isTwoMono_of_full_of_faithful {A B : AbCat.{u}} (m : A ⟶ B)
    [m.func.Full] [m.func.Faithful] : IsTwoMono m := by
  intro Z u v lam
  refine ⟨{ app := fun X ↦ m.func.preimage (NatTrans.app lam X)
            naturality := fun {_ _} g ↦ m.func.map_injective (by
              have hnat := NatTrans.naturality lam g
              change m.func.map (u.func.map g) ≫ NatTrans.app lam _ =
                NatTrans.app lam _ ≫ m.func.map (v.func.map g) at hnat
              simp [hnat]) },
    AbCat.hom₂_ext fun X ↦ m.func.map_preimage (NatTrans.app lam X),
    fun μ hμ ↦ AbCat.hom₂_ext fun X ↦ m.func.map_injective (by
      have hX := congrArg (fun ξ : u ≫ m ⟶ v ≫ m ↦ NatTrans.app ξ X) hμ
      simpa using hX)⟩

/-- Every Serre quotient projection `AbCat.serreProj B S` is a 2-epimorphism in `AbCat.{u}`. -/
theorem AbCat.isTwoEpi_serreProj (B : AbCat.{u}) (S : ObjectProperty B.carrier) [S.IsSerreClass] :
    IsTwoEpi (AbCat.serreProj B S) := by
  intro Z u v lam
  let ff := Localization.fullyFaithfulWhiskeringLeft S.isoModSerre.Q S.isoModSerre Z.carrier
  exact ⟨ff.preimage lam, ff.map_preimage lam,
    fun μ hμ ↦ ff.map_injective (hμ.trans (ff.map_preimage lam).symm)⟩

/-- **Explicit 2-kernels in `AbCat.{u}` (`\label{P:AbCatKernel}`)**: for any exact functor
`F : A ⟶ B`, the inclusion of `serreKer F.func` is a 2-kernel of `F`. -/
theorem isTwoKernel_abCat_serreIncl {A B : AbCat.{u}} (F : A ⟶ B) :
    IsTwoKernel (AbCat.serreIncl A (serreKer F.func)) F := by
  rw [isTwoKernel_iff]
  refine ⟨(isEssNull_abCat_iff _).mpr fun X ↦ X.property, fun Z z hz ↦ ?_,
    AbCat.isTwoMono_of_full_of_faithful _⟩
  have hzK : ∀ X : Z.carrier, serreKer F.func (z.func.obj X) :=
    (isEssNull_abCat_iff (z ≫ F)).mp hz
  let uFunc : Z.carrier ⥤ (serreKer F.func).FullSubcategory := (serreKer F.func).lift z.func hzK
  have _ : PreservesFiniteLimits (uFunc ⋙ (serreKer F.func).ι) :=
    preservesFiniteLimits_of_natIso ((serreKer F.func).liftCompιIso z.func hzK).symm
  have _ : PreservesFiniteColimits (uFunc ⋙ (serreKer F.func).ι) :=
    preservesFiniteColimits_of_natIso ((serreKer F.func).liftCompιIso z.func hzK).symm
  have _ : PreservesFiniteLimits uFunc :=
    preservesFiniteLimits_of_reflects_of_preserves uFunc (serreKer F.func).ι
  have _ : PreservesFiniteColimits uFunc :=
    preservesFiniteColimits_of_reflects_of_preserves uFunc (serreKer F.func).ι
  exact ⟨AbCat.Hom.ofFunctor uFunc,
    ⟨AbCat.Hom.isoMk ((serreKer F.func).liftCompιIso z.func hzK).symm⟩⟩

/-- **Explicit 2-cokernels in `AbCat.{u}` (`\label{P:AbCatCokernel}`)**: for any exact functor
`F : A ⟶ B`, the Serre quotient projection onto `B / serreIm F.func` is a 2-cokernel of `F`. -/
theorem isTwoCokernel_abCat_serreProj {A B : AbCat.{u}} (F : A ⟶ B) :
    IsTwoCokernel F (AbCat.serreProj B (serreIm F.func)) := by
  rw [isTwoCokernel_iff]
  refine ⟨(isEssNull_abCat_iff _).mpr fun X ↦
      (SerreClassLocalization.isZero_obj_iff (serreIm F.func).isoModSerre.Q
        (serreIm F.func) (F.func.obj X)).mpr (mem_serreIm_obj F.func X),
    fun Z z hz ↦ ?_, AbCat.isTwoEpi_serreProj B (serreIm F.func)⟩
  have hz0 : ∀ X : A.carrier, IsZero (z.func.obj (F.func.obj X)) :=
    (isEssNull_abCat_iff (F ≫ z)).mp hz
  have hMap : (⊤ : ObjectProperty A.carrier).map F.func ≤ serreKer z.func := by
    rintro Y ⟨X, -, ⟨e⟩⟩
    exact (hz0 X).of_iso (z.func.mapIso e.symm)
  have hS : ∀ Y : B.carrier, serreIm F.func Y → IsZero (z.func.obj Y) :=
    serreClosure_le (Q := serreKer z.func) hMap
  exact ⟨AbCat.Hom.ofFunctor (serreQuotientDesc (serreIm F.func) z.func hS),
    ⟨AbCat.Hom.isoMk (serreQuotientDescCompIso (serreIm F.func) z.func hS).symm⟩⟩

/-- `AbCat.{u}` is 2-z-exact (`\label{P:AbCatBizero}`, `\label{P:AbCatKernel}`,
`\label{P:AbCatCokernel}`). -/
scoped instance instIsTwoZExactAbCat : IsTwoZExact AbCat.{u} where
  exists_twoKernel _ _ F := ⟨AbCat.serreSubcatObj _ (serreKer F.func),
    AbCat.serreIncl _ (serreKer F.func), isTwoKernel_abCat_serreIncl F⟩
  exists_twoCokernel _ _ F := ⟨AbCat.serreQuotObj _ (serreIm F.func),
    AbCat.serreProj _ (serreIm F.func), isTwoCokernel_abCat_serreProj F⟩

/-! #### Characterizations of Normal 2-Monomorphisms and Normal 2-Epimorphisms
(`\label{C:AbCatNormal}`) -/

private lemma isTwoKernel_abCat_serreIncl_congr {A B : AbCat.{u}} {F : A ⟶ B}
    {K₁ K₂ : ObjectProperty A.carrier} [h₁ : K₁.IsSerreClass] [h₂ : K₂.IsSerreClass]
    (hEq : K₁ = K₂) (hk : IsTwoKernel (AbCat.serreIncl A K₁) F) :
    IsTwoKernel (AbCat.serreIncl A K₂) F := by
  subst hEq
  have hInst : h₁ = h₂ := Subsingleton.elim _ _
  subst hInst
  exact hk

private lemma isTwoCokernel_abCat_serreProj_congr {A B : AbCat.{u}} {F : A ⟶ B}
    {S₁ S₂ : ObjectProperty B.carrier} [h₁ : S₁.IsSerreClass] [h₂ : S₂.IsSerreClass]
    (hEq : S₁ = S₂) (hq : IsTwoCokernel F (AbCat.serreProj B S₁)) :
    IsTwoCokernel F (AbCat.serreProj B S₂) := by
  subst hEq
  have hInst : h₁ = h₂ := Subsingleton.elim _ _
  subst hInst
  exact hq

/-- For any Serre class `K` of `A`, `(serreIncl A K, serreProj A K)` is a short 2-exact sequence in
`AbCat.{u}`. -/
theorem isShortTwoExact_abCat_serreIncl_serreProj (A : AbCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : IsShortTwoExact (AbCat.serreIncl A K) (AbCat.serreProj A K) := by
  have hKerEq : serreKer (AbCat.serreProj A K).func = K := by
    ext X
    exact SerreClassLocalization.isZero_obj_iff K.isoModSerre.Q K X
  have hImEq : serreIm (AbCat.serreIncl A K).func = K := by
    have hMap : (⊤ : ObjectProperty K.FullSubcategory).map K.ι = K := by
      ext X
      exact ⟨fun ⟨Y, _, ⟨e⟩⟩ ↦ K.prop_of_iso e Y.property,
        fun hX ↦ ⟨⟨X, hX⟩, trivial, ⟨Iso.refl X⟩⟩⟩
    rw [serreIm, hMap, serreClosure_eq_self]
  exact ⟨isTwoKernel_abCat_serreIncl_congr hKerEq
      (isTwoKernel_abCat_serreIncl (AbCat.serreProj A K)),
    isTwoCokernel_abCat_serreProj_congr hImEq
      (isTwoCokernel_abCat_serreProj (AbCat.serreIncl A K))⟩

theorem isNormalTwoMono_abCat_serreIncl (A : AbCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : IsNormalTwoMono (AbCat.serreIncl A K) :=
  ⟨AbCat.serreQuotObj A K, AbCat.serreProj A K,
    (isShortTwoExact_abCat_serreIncl_serreProj A K).1⟩

theorem isNormalTwoEpi_abCat_serreProj (A : AbCat.{u}) (S : ObjectProperty A.carrier)
    [S.IsSerreClass] : IsNormalTwoEpi (AbCat.serreProj A S) :=
  ⟨AbCat.serreSubcatObj A S, AbCat.serreIncl A S,
    (isShortTwoExact_abCat_serreIncl_serreProj A S).2⟩

/-- **Characterization of normal 2-monomorphisms in `AbCat.{u}` (`\label{C:AbCatNormal}`)**:
`m : M ⟶ A` is a normal 2-monomorphism iff it is 2-isomorphic to a Serre subcategory inclusion
precomposed with an internal equivalence. -/
theorem isNormalTwoMono_abCat_iff {M A : AbCat.{u}} (m : M ⟶ A) :
    IsNormalTwoMono m ↔
      ∃ (K : ObjectProperty A.carrier) (_ : K.IsSerreClass)
        (u : M ⟶ AbCat.serreSubcatObj A K),
        Bicategory.IsEquivalence u ∧ Nonempty (m ≅ u ≫ AbCat.serreIncl A K) := by
  refine ⟨fun ⟨B, F, hF⟩ ↦ ?_, fun ⟨K, _, u, hu, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨u, hu, ⟨e⟩⟩ := hF.exists_equivalence (isTwoKernel_abCat_serreIncl F)
    exact ⟨serreKer F.func, inferInstance, u, hu, ⟨e⟩⟩
  · have _ : Bicategory.IsEquivalence u := hu
    exact ((isNormalTwoMono_abCat_serreIncl A K).comp_equiv_left u).of_iso e.symm

/-- Intrinsic essential-image form of `\label{C:AbCatNormal}` for normal 2-monomorphisms:
`m : M ⟶ A` is a normal 2-monomorphism iff `m.func` is full and faithful and its essential image
is a Serre class of `A.carrier`. -/
theorem isNormalTwoMono_abCat_iff_essImage {M A : AbCat.{u}} (m : M ⟶ A) :
    IsNormalTwoMono m ↔
      m.func.Full ∧ m.func.Faithful ∧
        ((⊤ : ObjectProperty M.carrier).map m.func).IsSerreClass := by
  refine ⟨fun hm ↦ ?_, fun ⟨hFull, hFaith, hSerre⟩ ↦ ?_⟩
  · obtain ⟨K, _, u, hu, ⟨e⟩⟩ := (isNormalTwoMono_abCat_iff m).mp hm
    have _ : u.func.IsEquivalence := (AbCat.isEquivalence_iff u).mp hu
    let isoF : m.func ≅ u.func ⋙ K.ι := AbCat.Hom.toNatIso e
    have _ : (u.func ⋙ K.ι).Full := Functor.Full.comp u.func K.ι
    have _ : (u.func ⋙ K.ι).Faithful := Functor.Faithful.comp u.func K.ι
    have hEq : (⊤ : ObjectProperty M.carrier).map m.func = K := by
      ext X
      refine ⟨fun ⟨Y, _, ⟨i⟩⟩ ↦ K.prop_of_iso (isoF.symm.app Y ≪≫ i) (u.func.obj Y).property,
        fun hKX ↦ ?_⟩
      let X' : K.FullSubcategory := ⟨X, hKX⟩
      exact ⟨u.func.objPreimage X', trivial,
        ⟨isoF.app _ ≪≫ K.ι.mapIso (u.func.objObjPreimageIso X')⟩⟩
    exact ⟨Functor.Full.of_iso isoF.symm, Functor.Faithful.of_iso isoF.symm, hEq ▸ inferInstance⟩
  · let K : ObjectProperty A.carrier := (⊤ : ObjectProperty M.carrier).map m.func
    have _ : m.func.Full := hFull; have _ : m.func.Faithful := hFaith
    have _ : K.IsSerreClass := hSerre
    let uFunc : M.carrier ⥤ K.FullSubcategory :=
      K.lift m.func fun X ↦ ⟨X, trivial, ⟨Iso.refl (m.func.obj X)⟩⟩
    have hIso : uFunc ⋙ K.ι ≅ m.func := K.liftCompιIso m.func _
    have _ : (uFunc ⋙ K.ι).Full := Functor.Full.of_iso hIso.symm
    have _ : (uFunc ⋙ K.ι).Faithful := Functor.Faithful.of_iso hIso.symm
    have _ : uFunc.Full := Functor.Full.of_comp_faithful uFunc K.ι
    have _ : uFunc.Faithful := Functor.Faithful.of_comp uFunc K.ι
    have _ : uFunc.EssSurj := ⟨fun Y ↦ by
      obtain ⟨X, -, ⟨i⟩⟩ := Y.property
      exact ⟨X, ⟨K.fullyFaithfulι.preimageIso (hIso.app X ≪≫ i)⟩⟩⟩
    have _ : uFunc.IsEquivalence := {}
    have _ : PreservesFiniteLimits (uFunc ⋙ K.ι) := preservesFiniteLimits_of_natIso hIso.symm
    have _ : PreservesFiniteColimits (uFunc ⋙ K.ι) := preservesFiniteColimits_of_natIso hIso.symm
    have _ : PreservesFiniteLimits uFunc :=
      preservesFiniteLimits_of_reflects_of_preserves uFunc K.ι
    have _ : PreservesFiniteColimits uFunc :=
      preservesFiniteColimits_of_reflects_of_preserves uFunc K.ι
    let u : M ⟶ AbCat.serreSubcatObj A K := AbCat.Hom.ofFunctor uFunc
    have hu : Bicategory.IsEquivalence u := (AbCat.isEquivalence_iff u).mpr inferInstance
    exact (isNormalTwoMono_abCat_iff m).mpr ⟨K, inferInstance, u, hu, ⟨AbCat.Hom.isoMk hIso.symm⟩⟩

/-- **Characterization of normal 2-epimorphisms in `AbCat.{u}` (`\label{C:AbCatNormal}`)**:
`q : B ⟶ Q` is a normal 2-epimorphism iff it is 2-isomorphic to a Serre quotient projection
postcomposed with an internal equivalence. -/
theorem isNormalTwoEpi_abCat_iff {B Q : AbCat.{u}} (q : B ⟶ Q) :
    IsNormalTwoEpi q ↔
      ∃ (S : ObjectProperty B.carrier) (_ : S.IsSerreClass)
        (v : AbCat.serreQuotObj B S ⟶ Q),
        Bicategory.IsEquivalence v ∧ Nonempty (q ≅ AbCat.serreProj B S ≫ v) := by
  refine ⟨fun ⟨A, F, hF⟩ ↦ ?_, fun ⟨S, _, v, hv, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨v, hv, ⟨e⟩⟩ := (isTwoCokernel_abCat_serreProj F).exists_equivalence hF
    exact ⟨serreIm F.func, inferInstance, v, hv, ⟨e⟩⟩
  · have _ : Bicategory.IsEquivalence v := hv
    exact ((isNormalTwoEpi_abCat_serreProj B S).comp_equiv_right v).of_iso e.symm

/-! ### 3. Di-Exactness vs. Serre Saturation and Failure on `AbCat.{u}` (§8.2) -/

private lemma essSurj_of_natIso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) [F.EssSurj] : G.EssSurj :=
  ⟨fun Y ↦ ⟨F.objPreimage Y, ⟨(e.app (F.objPreimage Y)).symm ≪≫ F.objObjPreimageIso Y⟩⟩⟩

/-- Induced exact subquotient inclusion `K / (K ∩ S) ⟶ A / S` packaged as a 1-morphism of
`AbCat.{u}`. -/
@[reducible]
noncomputable def AbCat.serreSubquotIncl (A : AbCat.{u}) (K S : ObjectProperty A.carrier)
    [K.IsSerreClass] [S.IsSerreClass] :
    AbCat.serreQuotObj (AbCat.serreSubcatObj A K) (S.inverseImage K.ι) ⟶
      AbCat.serreQuotObj A S :=
  AbCat.Hom.ofFunctor (serreSubquotientInclusion K S)

/-- Factorisation helper for `\label{P:DIabcat}` and `\label{T:SatModel}`: when
`(serreSaturation K S).IsSerreClass`, `serreSubquotientInclusion K S` factors as an equivalence
onto the Serre full subcategory `(serreSaturation K S).map S.isoModSerre.Q` followed by its
inclusion. -/
private theorem exists_equiv_serreSubquotientInclusion (A : AbCat.{u})
    (K S : ObjectProperty A.carrier) [K.IsSerreClass] [S.IsSerreClass]
    [((serreSaturation K S).map S.isoModSerre.Q).IsSerreClass] :
    ∃ u : AbCat.serreQuotObj (AbCat.serreSubcatObj A K) (S.inverseImage K.ι) ⟶
        AbCat.serreSubcatObj (AbCat.serreQuotObj A S)
          ((serreSaturation K S).map S.isoModSerre.Q),
      u.func.IsEquivalence ∧
        Nonempty (AbCat.serreSubquotIncl A K S ≅
          u ≫ AbCat.serreIncl (AbCat.serreQuotObj A S)
            ((serreSaturation K S).map S.isoModSerre.Q)) := by
  let T := (serreSaturation K S).map S.isoModSerre.Q
  let K_S := S.inverseImage K.ι
  let q₀ := K_S.isoModSerre.Q
  let c := serreSubquotientInclusion K S
  let cIso := serreSubquotientInclusionCompIso K S
  have _ := Localization.essSurj q₀ K_S.isoModSerre
  have hc_mem : ∀ U : SerreQuotient K_S, T (c.obj U) := fun U ↦ by
    let X := q₀.objPreimage U
    have hTX : T (S.isoModSerre.Q.obj X.obj) :=
      (serreSaturation K S).prop_map_obj S.isoModSerre.Q (le_serreSaturation_left K S X.obj X.2)
    exact T.prop_of_iso ((cIso.app X).symm ≪≫ c.mapIso (q₀.objObjPreimageIso U)) hTX
  let uFunc : SerreQuotient K_S ⥤ T.FullSubcategory := T.lift c hc_mem
  let hIso : uFunc ⋙ T.ι ≅ c := T.liftCompιIso c hc_mem
  have _ : (uFunc ⋙ T.ι).Full := Functor.Full.of_iso hIso.symm
  have _ : (uFunc ⋙ T.ι).Faithful := Functor.Faithful.of_iso hIso.symm
  have _ : uFunc.Full := Functor.Full.of_comp_faithful uFunc T.ι
  have _ : uFunc.Faithful := Functor.Faithful.of_comp uFunc T.ι
  have _ : uFunc.EssSurj := ⟨fun V ↦ by
    obtain ⟨Z, ⟨Y, hKY, ⟨eYZ⟩⟩, ⟨eZV⟩⟩ := V.property
    let Y' : K.FullSubcategory := ⟨Y, hKY⟩
    exact ⟨q₀.obj Y',
      ⟨T.fullyFaithfulι.preimageIso (hIso.app (q₀.obj Y') ≪≫ cIso.app Y' ≪≫ eYZ ≪≫ eZV)⟩⟩⟩
  have _ : uFunc.IsEquivalence := {}
  have _ : PreservesFiniteLimits (uFunc ⋙ T.ι) := preservesFiniteLimits_of_natIso hIso.symm
  have _ : PreservesFiniteColimits (uFunc ⋙ T.ι) := preservesFiniteColimits_of_natIso hIso.symm
  have _ : PreservesFiniteLimits uFunc :=
    preservesFiniteLimits_of_reflects_of_preserves uFunc T.ι
  have _ : PreservesFiniteColimits uFunc :=
    preservesFiniteColimits_of_reflects_of_preserves uFunc T.ι
  let uHom : AbCat.serreQuotObj (AbCat.serreSubcatObj A K) K_S ⟶
      AbCat.serreSubcatObj (AbCat.serreQuotObj A S) T :=
    AbCat.Hom.ofFunctor uFunc
  exact ⟨uHom, inferInstance,
    ⟨AbCat.Hom.isoMk (F := AbCat.serreSubquotIncl A K S)
      (G := uHom ≫ AbCat.serreIncl (AbCat.serreQuotObj A S) T) hIso.symm⟩⟩

/-- **Pointwise saturation criterion (`\label{P:DIabcat}`)**: for Serre classes `K` and `S` of
`A : AbCat.{u}`, the antinormal composite `serreIncl A K ≫ serreProj A S` is normal iff
`serreSaturation K S` is a Serre class. -/
theorem isNormal1Cell_serreIncl_comp_serreProj_iff (A : AbCat.{u})
    (K S : ObjectProperty A.carrier) [K.IsSerreClass] [S.IsSerreClass] :
    IsNormal1Cell (AbCat.serreIncl A K ≫ AbCat.serreProj A S) ↔
      (serreSaturation K S).IsSerreClass := by
  let w := AbCat.serreIncl A K ≫ AbCat.serreProj A S
  refine ⟨fun hw ↦ ?_, fun hSat ↦ ?_⟩
  · obtain ⟨I, e', m', he', hm', ⟨αw⟩⟩ := hw
    obtain ⟨S₀, _, v₀, hv₀, ⟨αe⟩⟩ := (isNormalTwoEpi_abCat_iff e').mp he'
    obtain ⟨T, _, u₀, hu₀, ⟨αm⟩⟩ := (isNormalTwoMono_abCat_iff m').mp hm'
    have _ : v₀.func.IsEquivalence := (AbCat.isEquivalence_iff v₀).mp hv₀
    have _ : u₀.func.IsEquivalence := (AbCat.isEquivalence_iff u₀).mp hu₀
    have _ := Localization.essSurj S₀.isoModSerre.Q S₀.isoModSerre
    have _ : (AbCat.serreProj _ S₀ ≫ v₀).func.EssSurj :=
      inferInstanceAs (S₀.isoModSerre.Q ⋙ v₀.func).EssSurj
    have _ : e'.func.EssSurj := essSurj_of_natIso (AbCat.Hom.toNatIso αe).symm
    let natW : K.ι ⋙ S.isoModSerre.Q ≅ (e'.func ⋙ u₀.func) ⋙ T.ι :=
      AbCat.Hom.toNatIso (αw ≪≫ whiskerLeftIso e' αm ≪≫ (α_ e' u₀ (AbCat.serreIncl _ T)).symm)
    have hEq : serreSaturation K S = T.inverseImage S.isoModSerre.Q := by
      ext X
      refine ⟨fun ⟨Y, hKY, ⟨eYX⟩⟩ ↦ ?_, fun hTX ↦ ?_⟩
      · let Y' : K.FullSubcategory := ⟨Y, hKY⟩
        exact T.prop_of_iso ((natW.app Y').symm ≪≫ eYX)
          ((e'.func ⋙ u₀.func).obj Y').property
      · let V : T.FullSubcategory := ⟨S.isoModSerre.Q.obj X, hTX⟩
        let Y' := (e'.func ⋙ u₀.func).objPreimage V
        exact ⟨Y'.obj, Y'.property,
          ⟨natW.app Y' ≪≫ T.ι.mapIso ((e'.func ⋙ u₀.func).objObjPreimageIso V)⟩⟩
    rw [hEq]; infer_instance
  · have _ := hSat
    have _ : ((serreSaturation K S).map S.isoModSerre.Q).IsSerreClass :=
      isSerreClass_map_isoModSerre_Q (le_serreSaturation_right K S)
    obtain ⟨u, hu, ⟨αc⟩⟩ := exists_equiv_serreSubquotientInclusion A K S
    have _ : Bicategory.IsEquivalence u := (AbCat.isEquivalence_iff u).mpr hu
    let q₀ := AbCat.serreProj (AbCat.serreSubcatObj A K) (S.inverseImage K.ι)
    let cHom := AbCat.serreSubquotIncl A K S
    have hc_mono : IsNormalTwoMono cHom :=
      ((isNormalTwoMono_abCat_serreIncl _ _).comp_equiv_left u).of_iso αc.symm
    exact ⟨_, q₀, cHom, isNormalTwoEpi_abCat_serreProj _ _, hc_mono,
      ⟨AbCat.Hom.isoMk (serreSubquotientInclusionCompIso K S).symm⟩⟩

/-- **Pointwise dinversion saturation criterion (`\label{P:DIabcat}`)**: for Serre classes `S` and
`T` of `A : AbCat.{u}`, `dinversion (serreIncl A S) (serreProj A T)` is normal iff
`serreSaturation T S` is a Serre class. -/
theorem isNormal1Cell_dinversion_serreIncl_serreProj_iff (A : AbCat.{u})
    (S T : ObjectProperty A.carrier) [S.IsSerreClass] [T.IsSerreClass] :
    IsNormal1Cell (dinversion (AbCat.serreIncl A S) (AbCat.serreProj A T)) ↔
      (serreSaturation T S).IsSerreClass := by
  obtain ⟨u, hu, ⟨αu⟩⟩ := (twoKer_isTwoKernel (AbCat.serreProj A T)).exists_equivalence
    (isShortTwoExact_abCat_serreIncl_serreProj A T).1
  obtain ⟨v, hv, ⟨αv⟩⟩ := (isShortTwoExact_abCat_serreIncl_serreProj A S).2.exists_equivalence
    (twoCoker_isTwoCokernel (AbCat.serreIncl A S))
  have _ : Bicategory.IsEquivalence u := hu; have _ : Bicategory.IsEquivalence v := hv
  have hiso : dinversion (AbCat.serreIncl A S) (AbCat.serreProj A T) ≅
      u ≫ (AbCat.serreIncl A T ≫ AbCat.serreProj A S) ≫ v :=
    whiskerRightIso αu _ ≪≫ whiskerLeftIso (u ≫ AbCat.serreIncl A T) αv ≪≫
      α_ u (AbCat.serreIncl A T) (AbCat.serreProj A S ≫ v) ≪≫
      whiskerLeftIso u (α_ (AbCat.serreIncl A T) (AbCat.serreProj A S) v).symm
  rw [isNormal1Cell_iff_comp_equiv u v hiso, isNormal1Cell_serreIncl_comp_serreProj_iff]

/-- **Objectwise `(DI2)` vs. `IsSaturatedAbelian` (`\label{P:DIabcat}`)**: at a fixed `A : AbCat`,
every antinormal composite through `A` is normal iff `IsSaturatedAbelian A.carrier`. -/
theorem forall_antinormal_at_abCat_iff_isSaturatedAbelian (A : AbCat.{u}) :
    (∀ ⦃M Q : AbCat.{u}⦄ (m : M ⟶ A) (e : A ⟶ Q),
      IsNormalTwoMono m → IsNormalTwoEpi e → IsNormal1Cell (m ≫ e)) ↔
      IsSaturatedAbelian A.carrier := by
  refine ⟨fun h ↦ ⟨fun K S _ _ ↦ (isNormal1Cell_serreIncl_comp_serreProj_iff A K S).mp
    (h _ _ (isNormalTwoMono_abCat_serreIncl A K) (isNormalTwoEpi_abCat_serreProj A S))⟩,
    fun hSat M Q m e hm he ↦ ?_⟩
  obtain ⟨K, _, u, hu, ⟨αm⟩⟩ := (isNormalTwoMono_abCat_iff m).mp hm
  obtain ⟨S, _, v, hv, ⟨αe⟩⟩ := (isNormalTwoEpi_abCat_iff e).mp he
  have _ : Bicategory.IsEquivalence u := hu; have _ : Bicategory.IsEquivalence v := hv
  have hiso : m ≫ e ≅ u ≫ (AbCat.serreIncl A K ≫ AbCat.serreProj A S) ≫ v :=
    whiskerRightIso αm e ≪≫ whiskerLeftIso (u ≫ AbCat.serreIncl A K) αe ≪≫
      α_ u (AbCat.serreIncl A K) (AbCat.serreProj A S ≫ v) ≪≫
      whiskerLeftIso u (α_ (AbCat.serreIncl A K) (AbCat.serreProj A S) v).symm
  exact (isNormal1Cell_iff_comp_equiv u v hiso).mpr
    ((isNormal1Cell_serreIncl_comp_serreProj_iff A K S).mpr
      (hSat.isSerreClass_serreSaturation K S))

/-- **Global `(DI2)` criterion on `AbCat.{u}` (`\label{P:DIabcat}`)**: `AbCat.{u}` is 2-di-exact iff
every small abelian category in universe `u` is saturated. -/
theorem isTwoDiExact_abCat_iff :
    IsTwoDiExact AbCat.{u} ↔ ∀ A : AbCat.{u}, IsSaturatedAbelian A.carrier := by
  rw [isTwoDiExact_iff]
  refine ⟨fun ⟨_, hDI2⟩ A ↦ (forall_antinormal_at_abCat_iff_isSaturatedAbelian A).mp
    fun _ _ m e hm he ↦ hDI2 ⟨A, m, e, hm, he, ⟨Iso.refl _⟩⟩,
    fun hAll ↦ ⟨inferInstance, fun _ _ f ⟨A, m, e, hm, he, ⟨α⟩⟩ ↦
      ((forall_antinormal_at_abCat_iff_isSaturatedAbelian A).mpr (hAll A) m e hm he).of_iso α.symm⟩⟩

/-- **Failure of 2-di-exactness on `AbCat.{u}` (`\label{P:AbCatFails}`)**: `AbCat.{u}` is not
2-di-exact in any universe `u`, witnessed by `SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})`. -/
theorem not_isTwoDiExact_abCat : ¬ IsTwoDiExact AbCat.{u} := fun h ↦
  not_isSaturatedAbelian_smallModel_quiverAlgR5.{u}
    ((isTwoDiExact_abCat_iff.{u}.mp h)
      (AbCat.of (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u}))))

/-! ### 4. The Saturated 2-Di-Exact Model `SatCat.{u}` and Populated Examples (§8.3–8.5) -/

/-- The zero saturated abelian category `Discrete PUnit.{u + 1}` in `SatCat.{u}`. -/
noncomputable def satCatBizero : SatCat.{u} := SatCat.of (Discrete PUnit.{u + 1})

/-- `satCatBizero` is a strong bizero object of `SatCat.{u}` (`\label{T:SatModel}`). -/
theorem isStrongBizero_satCatBizero : IsStrongBizero satCatBizero.{u} := by
  obtain ⟨hbiz, hstrong⟩ := isStrongBizero_abCatBizero.{u}
  rw [isBizero_iff_unique] at hbiz
  refine ⟨(isBizero_iff_unique satCatBizero.{u}).mpr fun A ↦ hbiz A.toAbCat,
    fun A C f g hf hg ↦ @hstrong A.toAbCat C.toAbCat f g
      (let ⟨t, i, h⟩ := hf; ⟨t, i, h⟩) (let ⟨t, i, h⟩ := hg; ⟨t, i, h⟩)⟩

/-- `SatCat.{u}` admits a strong bizero object (`\label{T:SatModel}`). -/
scoped instance instHasStrongBizeroSatCat : HasStrongBizero SatCat.{u} :=
  ⟨⟨satCatBizero.{u}, isStrongBizero_satCatBizero⟩⟩

/-- A 1-morphism `F : A ⟶ B` in `SatCat.{u}` is essentially null iff it is essentially null in
`AbCat.{u}` (iff `∀ X, IsZero (F.func.obj X)`). -/
theorem isEssNull_satCat_iff {A B : SatCat.{u}} (F : A ⟶ B) :
    IsEssNull (B := SatCat.{u}) F ↔ ∀ X : A.carrier, IsZero (F.func.obj X) := by
  rw [isEssNull_iff_exists_iso_factorsThrough isStrongBizero_satCatBizero.1,
    ← isEssNull_abCat_iff (A := A.toAbCat) (B := B.toAbCat) F,
    isEssNull_iff_exists_iso_factorsThrough isStrongBizero_abCatBizero.1]
  exact ⟨fun ⟨n, ⟨t, i, h⟩, ⟨e⟩⟩ ↦ ⟨n, ⟨t, i, h⟩, ⟨e⟩⟩,
    fun ⟨n, ⟨t, i, h⟩, ⟨e⟩⟩ ↦ ⟨n, ⟨t, i, h⟩, ⟨e⟩⟩⟩

/-- An object `A : SatCat.{u}` is a bizero object iff every object of `A.carrier` is zero. -/
theorem isBizero_satCat_iff (A : SatCat.{u}) :
    IsBizero A ↔ ∀ X : A.carrier, IsZero X := by
  rw [← isTrivialObj_iff_isBizero, isTrivialObj_iff, isEssNull_satCat_iff]; rfl

/-- Bundled Serre full subcategory `K.FullSubcategory` in `SatCat.{u}` (`\label{P:SATclosed}`). -/
@[reducible]
noncomputable def SatCat.serreSubcatObj (A : SatCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : SatCat.{u} :=
  ⟨AbCat.serreSubcatObj A.toAbCat K⟩

/-- Exact Serre inclusion `serreSubcatObj A K ⟶ A` in `SatCat.{u}`. -/
@[reducible]
noncomputable def SatCat.serreIncl (A : SatCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : SatCat.serreSubcatObj A K ⟶ A :=
  AbCat.serreIncl A.toAbCat K

/-- Bundled Serre quotient `SerreQuotient S` in `SatCat.{u}` (`\label{P:SATclosed}`). -/
@[reducible]
noncomputable def SatCat.serreQuotObj (B : SatCat.{u}) (S : ObjectProperty B.carrier)
    [S.IsSerreClass] : SatCat.{u} :=
  ⟨AbCat.serreQuotObj B.toAbCat S⟩

/-- Exact Serre quotient projection `B ⟶ serreQuotObj B S` in `SatCat.{u}`. -/
@[reducible]
noncomputable def SatCat.serreProj (B : SatCat.{u}) (S : ObjectProperty B.carrier)
    [S.IsSerreClass] : B ⟶ SatCat.serreQuotObj B S :=
  AbCat.serreProj B.toAbCat S

private lemma isTwoMono_satCat_of_abCat {A B : SatCat.{u}} {m : A ⟶ B}
    (hm : IsTwoMono (B := AbCat.{u}) m) : IsTwoMono (B := SatCat.{u}) m :=
  fun Z _ _ lam ↦ @hm Z.toAbCat _ _ lam

private lemma isTwoEpi_satCat_of_abCat {A B : SatCat.{u}} {q : A ⟶ B}
    (hq : IsTwoEpi (B := AbCat.{u}) q) : IsTwoEpi (B := SatCat.{u}) q :=
  fun Z _ _ lam ↦ @hq Z.toAbCat _ _ lam

/-- **2-kernels in `SatCat.{u}` (`\label{P:SATclosed}`, `\label{T:SatModel}`)**: the Serre kernel
inclusion `SatCat.serreIncl A (serreKer F.func)` is a 2-kernel of `F` in `SatCat.{u}`. -/
theorem isTwoKernel_satCat_serreIncl {A B : SatCat.{u}} (F : A ⟶ B) :
    IsTwoKernel (B := SatCat.{u}) (SatCat.serreIncl A (serreKer F.func)) F := by
  have hk := isTwoKernel_abCat_serreIncl (A := A.toAbCat) (B := B.toAbCat) F
  refine ⟨(isEssNull_satCat_iff _).mpr ((isEssNull_abCat_iff _).mp hk.1),
    fun Z z hz ↦ hk.2.1 (Z := Z.toAbCat) z
      ((isEssNull_abCat_iff _).mpr ((isEssNull_satCat_iff (A := Z) (B := B) _).mp hz)),
    isTwoMono_satCat_of_abCat hk.2.2⟩

/-- **2-cokernels in `SatCat.{u}` (`\label{P:SATclosed}`, `\label{T:SatModel}`)**: the Serre
quotient projection `SatCat.serreProj B (serreIm F.func)` is a 2-cokernel of `F` in
`SatCat.{u}`. -/
theorem isTwoCokernel_satCat_serreProj {A B : SatCat.{u}} (F : A ⟶ B) :
    IsTwoCokernel (B := SatCat.{u}) F (SatCat.serreProj B (serreIm F.func)) := by
  have hq := isTwoCokernel_abCat_serreProj (A := A.toAbCat) (B := B.toAbCat) F
  refine ⟨(isEssNull_satCat_iff _).mpr ((isEssNull_abCat_iff _).mp hq.1),
    fun Z z hz ↦ hq.2.1 (Z := Z.toAbCat) z
      ((isEssNull_abCat_iff _).mpr ((isEssNull_satCat_iff (A := A) (B := Z) _).mp hz)),
    isTwoEpi_satCat_of_abCat hq.2.2⟩

/-- `SatCat.{u}` is 2-z-exact (`DI1`, `\label{T:SatModel}`). -/
scoped instance instIsTwoZExactSatCat : IsTwoZExact SatCat.{u} where
  exists_twoKernel _ _ F := ⟨SatCat.serreSubcatObj _ (serreKer F.func),
    SatCat.serreIncl _ (serreKer F.func), isTwoKernel_satCat_serreIncl F⟩
  exists_twoCokernel _ _ F := ⟨SatCat.serreQuotObj _ (serreIm F.func),
    SatCat.serreProj _ (serreIm F.func), isTwoCokernel_satCat_serreProj F⟩

private lemma isTwoKernel_satCat_serreIncl_congr {A B : SatCat.{u}} {F : A ⟶ B}
    {K₁ K₂ : ObjectProperty A.carrier} [h₁ : K₁.IsSerreClass] [h₂ : K₂.IsSerreClass]
    (hEq : K₁ = K₂) (hk : IsTwoKernel (B := SatCat.{u}) (SatCat.serreIncl A K₁) F) :
    IsTwoKernel (B := SatCat.{u}) (SatCat.serreIncl A K₂) F := by
  subst hEq
  have hInst : h₁ = h₂ := Subsingleton.elim _ _
  subst hInst
  exact hk

private lemma isTwoCokernel_satCat_serreProj_congr {A B : SatCat.{u}} {F : A ⟶ B}
    {S₁ S₂ : ObjectProperty B.carrier} [h₁ : S₁.IsSerreClass] [h₂ : S₂.IsSerreClass]
    (hEq : S₁ = S₂) (hq : IsTwoCokernel (B := SatCat.{u}) F (SatCat.serreProj B S₁)) :
    IsTwoCokernel (B := SatCat.{u}) F (SatCat.serreProj B S₂) := by
  subst hEq
  have hInst : h₁ = h₂ := Subsingleton.elim _ _
  subst hInst
  exact hq

theorem isNormalTwoMono_satCat_serreIncl (A : SatCat.{u}) (K : ObjectProperty A.carrier)
    [K.IsSerreClass] : IsNormalTwoMono (B := SatCat.{u}) (SatCat.serreIncl A K) := by
  have hKerEq : serreKer (SatCat.serreProj A K).func = K := by
    ext X; exact SerreClassLocalization.isZero_obj_iff K.isoModSerre.Q K X
  exact ⟨SatCat.serreQuotObj A K, SatCat.serreProj A K,
    isTwoKernel_satCat_serreIncl_congr hKerEq
      (isTwoKernel_satCat_serreIncl (SatCat.serreProj A K))⟩

theorem isNormalTwoEpi_satCat_serreProj (A : SatCat.{u}) (S : ObjectProperty A.carrier)
    [S.IsSerreClass] : IsNormalTwoEpi (B := SatCat.{u}) (SatCat.serreProj A S) := by
  have hImEq : serreIm (SatCat.serreIncl A S).func = S := by
    have hMap : (⊤ : ObjectProperty S.FullSubcategory).map S.ι = S := by
      ext X
      exact ⟨fun ⟨Y, _, ⟨e⟩⟩ ↦ S.prop_of_iso e Y.property,
        fun hX ↦ ⟨⟨X, hX⟩, trivial, ⟨Iso.refl X⟩⟩⟩
    rw [serreIm, hMap, serreClosure_eq_self]
  exact ⟨SatCat.serreSubcatObj A S, SatCat.serreIncl A S,
    isTwoCokernel_satCat_serreProj_congr hImEq
      (isTwoCokernel_satCat_serreProj (SatCat.serreIncl A S))⟩

/-- **Theorem `\label{T:SatModel}`**: the strict 2-category `SatCat.{u}` of small saturated abelian
categories, exact functors, and natural transformations is 2-di-exact. -/
scoped instance instIsTwoDiExactSatCat : IsTwoDiExact SatCat.{u} where
  isNormal1Cell_of_isAntinormal1Cell := by
    rintro M Q f ⟨A, m, e, ⟨B, Fm, hFm⟩, ⟨D, Fe, hFe⟩, ⟨αf⟩⟩
    obtain ⟨u, hu, ⟨αm⟩⟩ := hFm.exists_equivalence (isTwoKernel_satCat_serreIncl Fm)
    obtain ⟨v, hv, ⟨αe⟩⟩ := (isTwoCokernel_satCat_serreProj Fe).exists_equivalence hFe
    have _ : Bicategory.IsEquivalence (B := SatCat.{u}) u := hu
    have _ : Bicategory.IsEquivalence (B := SatCat.{u}) v := hv
    let K := serreKer Fm.func
    let S := serreIm Fe.func
    have _ : (serreSaturation K S).IsSerreClass := inferInstance
    have _ : ((serreSaturation K S).map S.isoModSerre.Q).IsSerreClass :=
      isSerreClass_map_isoModSerre_Q (le_serreSaturation_right K S)
    obtain ⟨w, hw, ⟨αc⟩⟩ := exists_equiv_serreSubquotientInclusion A.toAbCat K S
    let KSObj := SatCat.serreQuotObj (SatCat.serreSubcatObj A K) (S.inverseImage K.ι)
    let TObj := SatCat.serreSubcatObj (SatCat.serreQuotObj A S)
      ((serreSaturation K S).map S.isoModSerre.Q)
    let wSat : KSObj ⟶ TObj := w
    have _ : Bicategory.IsEquivalence (B := SatCat.{u}) wSat :=
      (SatCat.isEquivalence_iff wSat).mpr hw
    let cSat : KSObj ⟶ SatCat.serreQuotObj A S :=
      AbCat.Hom.ofFunctor (serreSubquotientInclusion K S)
    have hc_mono : IsNormalTwoMono (B := SatCat.{u}) cSat :=
      ((isNormalTwoMono_satCat_serreIncl (SatCat.serreQuotObj A S)
        ((serreSaturation K S).map S.isoModSerre.Q)).comp_equiv_left wSat).of_iso αc.symm
    have hw_norm : IsNormal1Cell (B := SatCat.{u}) (SatCat.serreIncl A K ≫ SatCat.serreProj A S) :=
      ⟨KSObj, SatCat.serreProj (SatCat.serreSubcatObj A K) (S.inverseImage K.ι), cSat,
        isNormalTwoEpi_satCat_serreProj _ _, hc_mono,
        ⟨AbCat.Hom.isoMk (serreSubquotientInclusionCompIso K S).symm⟩⟩
    have hiso : m ≫ e ≅ u ≫ (SatCat.serreIncl A K ≫ SatCat.serreProj A S) ≫ v :=
      whiskerRightIso αm e ≪≫ whiskerLeftIso (u ≫ SatCat.serreIncl A K) αe ≪≫
        α_ u (SatCat.serreIncl A K) (SatCat.serreProj A S ≫ v) ≪≫
        whiskerLeftIso u (α_ (SatCat.serreIncl A K) (SatCat.serreProj A S) v).symm
    exact ((isNormal1Cell_iff_comp_equiv (B := SatCat.{u}) u v hiso).mpr hw_norm).of_iso αf.symm

/-! #### Populated Examples and Snake Lemma Specialization (`\label{C:Populated}`) -/

/-- Small model in `SatCat.{u}` of the category `FGModuleCat.{u} R` of finitely generated modules
over a commutative Noetherian ring `R` (`\label{C:Populated}`). -/
@[reducible]
noncomputable def SatCat.ofFGModuleCat (R : Type u) [CommRing R] [IsNoetherianRing R] :
    SatCat.{u} :=
  SatCat.of (SmallModel.{u} (FGModuleCat.{u} R))

/-- Small model in `SatCat.{u}` of the category `CoherentSheaf X` of coherent `𝒪_X`-modules on a
Noetherian scheme `X : Scheme.{u}` (`\label{C:Populated}`). -/
@[reducible]
noncomputable def SatCat.ofCoherentSheaf (X : AlgebraicGeometry.Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] : SatCat.{u} :=
  SatCat.of (SmallModel.{u} (TauCeti.AlgebraicGeometry.CoherentSheaf X))

/-- Over any nontrivial commutative Noetherian ring `R`, `SatCat.ofFGModuleCat R` is not a bizero
object of `SatCat.{u}` (`\label{C:Populated}`). -/
theorem not_isBizero_ofFGModuleCat (R : Type u) [CommRing R] [IsNoetherianRing R] [Nontrivial R] :
    ¬ IsBizero (SatCat.ofFGModuleCat R) := by
  rw [isBizero_satCat_iff]
  intro hAll
  let e := equivSmallModel.{u} (FGModuleCat.{u} R)
  let M : FGModuleCat.{u} R := FGModuleCat.of R R
  have hZM : IsZero M :=
    (e.inverse.map_isZero (hAll (e.functor.obj M))).of_iso (e.unitIso.app M)
  exact not_subsingleton R (FGModuleCat.isZero_iff_subsingleton.mp hZM)

/-- `ULift.{u} R` inherits `IsNoetherianRing` from `R`. -/
scoped instance instIsNoetherianRingULift (R : Type*) [Ring R] [IsNoetherianRing R] :
    IsNoetherianRing (ULift.{u} R) :=
  isNoetherianRing_of_surjective R (ULift.{u} R)
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    ULift.up_surjective

/-- Explicit universe-polymorphic non-degeneracy witness: `SatCat.ofFGModuleCat (ULift.{u} ℤ)` is a
non-bizero object of `SatCat.{u}` (`\label{C:Populated}`). -/
theorem not_isBizero_ofFGModuleCat_ulift_int :
    ¬ IsBizero (SatCat.ofFGModuleCat (ULift.{u} ℤ)) :=
  not_isBizero_ofFGModuleCat (ULift.{u} ℤ)

/-- **Two-Categorical Snake Lemma in `SatCat.{u}` (`\label{T:SatModel}`,
`\label{Snake General 2D}`)**: every snake ladder in `SatCat.{u}` with 2-exact rows and normal
verticals admits a normal connecting exact functor making the six-term snake sequence 2-exact at all
four interior positions and preserving outer 2-kernels and 2-cokernels. -/
theorem snake_lemma_satCat (L : SnakeLadder SatCat.{u})
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  L.snake_lemma_twoDiExact htop hb_epi hc_mono hbot hf hg hh

/-! ### 5. Homological Self-Duality and Failure of `(DPN)` in `AbCat.{u}` (§9.6) -/

/-- Normal 2-monomorphisms in `AbCat.{u}` are closed under composition
(`\label{P:AbCatComposition}`). -/
scoped instance instIsNormalTwoMonoClosedAbCat : IsNormalTwoMonoClosed AbCat.{u} where
  comp A B C m₁ m₂ hm₁ hm₂ := by
    obtain ⟨L, _, u₂, hu₂, ⟨α₂⟩⟩ := (isNormalTwoMono_abCat_iff m₂).mp hm₂
    have _ : Bicategory.IsEquivalence u₂ := hu₂
    obtain ⟨K', _, u₁, hu₁, ⟨α₁⟩⟩ :=
      (isNormalTwoMono_abCat_iff (m₁ ≫ u₂)).mp (hm₁.comp_equiv_right u₂)
    have _ : Bicategory.IsEquivalence u₁ := hu₁
    let compIncl := AbCat.serreIncl (AbCat.serreSubcatObj C L) K' ≫ AbCat.serreIncl C L
    have _ : compIncl.func.Full := Functor.Full.comp K'.ι L.ι
    have _ : compIncl.func.Faithful := Functor.Faithful.comp K'.ι L.ι
    have hMapEq : (⊤ : ObjectProperty K'.FullSubcategory).map compIncl.func = K'.map L.ι := by
      ext X
      exact ⟨fun ⟨Y, _, ⟨e⟩⟩ ↦ ⟨K'.ι.obj Y, Y.property, ⟨e⟩⟩,
        fun ⟨Z, hKZ, ⟨e⟩⟩ ↦ ⟨⟨Z, hKZ⟩, trivial, ⟨e⟩⟩⟩
    have hCompMono : IsNormalTwoMono compIncl :=
      (isNormalTwoMono_abCat_iff_essImage compIncl).mpr
        ⟨inferInstance, inferInstance, hMapEq ▸ isSerreClass_map_ι K'⟩
    have hiso : m₁ ≫ m₂ ≅ u₁ ≫ compIncl :=
      whiskerLeftIso m₁ α₂ ≪≫ (α_ m₁ u₂ (AbCat.serreIncl C L)).symm ≪≫
        whiskerRightIso α₁ (AbCat.serreIncl C L) ≪≫
        α_ u₁ (AbCat.serreIncl _ K') (AbCat.serreIncl C L)
    exact (hCompMono.comp_equiv_left u₁).of_iso hiso.symm

private theorem isNormalTwoEpi_serreProj_comp_aux (A : AbCat.{u})
    {S T : ObjectProperty A.carrier} [S.IsSerreClass] [T.IsSerreClass] (hST : S ≤ T)
    {T' : ObjectProperty (SerreQuotient S)} [T'.IsSerreClass]
    (hEq : T.map S.isoModSerre.Q = T') :
    IsNormalTwoEpi (AbCat.serreProj A S ≫ AbCat.serreProj (AbCat.serreQuotObj A S) T') := by
  subst hEq
  let eqv := serreQuotientIteratedEquiv hST
  let v : AbCat.serreQuotObj A T ⟶
      AbCat.serreQuotObj (AbCat.serreQuotObj A S) (T.map S.isoModSerre.Q) :=
    AbCat.Hom.ofFunctor eqv.inverse
  have _ : Bicategory.IsEquivalence v := (AbCat.isEquivalence_iff v).mpr inferInstance
  have hNat : (S.isoModSerre.Q ⋙ (T.map S.isoModSerre.Q).isoModSerre.Q) ≅
      T.isoModSerre.Q ⋙ eqv.inverse :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ eqv.unitIso ≪≫
      (Functor.associator _ eqv.functor eqv.inverse).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.associator S.isoModSerre.Q _ eqv.functor) ≪≫
          serreQuotientIteratedEquivCompIso hST) eqv.inverse
  exact ((isNormalTwoEpi_abCat_serreProj A T).comp_equiv_right v).of_iso (AbCat.Hom.isoMk hNat.symm)

/-- Normal 2-epimorphisms in `AbCat.{u}` are closed under composition
(`\label{P:AbCatComposition}`). -/
scoped instance instIsNormalTwoEpiClosedAbCat : IsNormalTwoEpiClosed AbCat.{u} where
  comp A B C e₁ e₂ he₁ he₂ := by
    obtain ⟨S, _, v₁, hv₁, ⟨α₁⟩⟩ := (isNormalTwoEpi_abCat_iff e₁).mp he₁
    have _ : Bicategory.IsEquivalence v₁ := hv₁
    obtain ⟨T', _, v₂, hv₂, ⟨α₂⟩⟩ :=
      (isNormalTwoEpi_abCat_iff (v₁ ≫ e₂)).mp (he₂.comp_equiv_left v₁)
    have _ : Bicategory.IsEquivalence v₂ := hv₂
    let T : ObjectProperty A.carrier := T'.inverseImage S.isoModSerre.Q
    have hCompEpi : IsNormalTwoEpi
        (AbCat.serreProj A S ≫ AbCat.serreProj (AbCat.serreQuotObj A S) T') :=
      isNormalTwoEpi_serreProj_comp_aux A (le_inverseImage_isoModSerre_Q S T')
        (map_isoModSerre_Q_inverseImage S T')
    have hiso : e₁ ≫ e₂ ≅
        (AbCat.serreProj A S ≫ AbCat.serreProj (AbCat.serreQuotObj A S) T') ≫ v₂ :=
      whiskerRightIso α₁ e₂ ≪≫ α_ (AbCat.serreProj A S) v₁ e₂ ≪≫
        whiskerLeftIso (AbCat.serreProj A S) α₂ ≪≫
        (α_ (AbCat.serreProj A S) (AbCat.serreProj _ T') v₂).symm
    exact (hCompEpi.comp_equiv_right v₂).of_iso hiso.symm

/-- **`AbCat.{u}` is homologically self-dual (`\label{P:AbCatHSD}`)**: whenever `m ≫ e` is
essentially null for a normal 2-monomorphism `m` and normal 2-epimorphism `e`, the underlying Serre
classes satisfy `K ≤ S`, so `serreSaturation S K = S` is a Serre class and `dinversion m e` is
normal. -/
scoped instance instIsHomologicallySelfDualAbCat : IsHomologicallySelfDual AbCat.{u} where
  isNormal1Cell_dinversion_of_isEssNull M X R m e hm he hme := by
    obtain ⟨K, _, u, hu, ⟨αm⟩⟩ := (isNormalTwoMono_abCat_iff m).mp hm
    obtain ⟨S, _, v, hv, ⟨αe⟩⟩ := (isNormalTwoEpi_abCat_iff e).mp he
    have _ : Bicategory.IsEquivalence u := hu; have _ : Bicategory.IsEquivalence v := hv
    have hiso_me : m ≫ e ≅ u ≫ (AbCat.serreIncl X K ≫ AbCat.serreProj X S) ≫ v :=
      whiskerRightIso αm e ≪≫ whiskerLeftIso (u ≫ AbCat.serreIncl X K) αe ≪≫
        α_ u (AbCat.serreIncl X K) (AbCat.serreProj X S ≫ v) ≪≫
        whiskerLeftIso u (α_ (AbCat.serreIncl X K) (AbCat.serreProj X S) v).symm
    have hNull : IsEssNull (AbCat.serreIncl X K ≫ AbCat.serreProj X S) :=
      (IsEquivalence.isTwoMono v).reflectsNull _
        ((IsEquivalence.isTwoEpi u).coreflectsNull _ (hme.of_iso hiso_me))
    have hKS : K ≤ S := fun Y hKY ↦
      (SerreClassLocalization.isZero_obj_iff S.isoModSerre.Q S Y).mp
        ((isEssNull_abCat_iff _).mp hNull ⟨Y, hKY⟩)
    have hke : IsTwoKernel (AbCat.serreIncl X S) e :=
      (isTwoKernel_iff_of_comp_isTwoMono _ αe (IsEquivalence.isTwoMono v)).mpr
        (isShortTwoExact_abCat_serreIncl_serreProj X S).1
    have hqm : IsTwoCokernel m (AbCat.serreProj X K) :=
      (isTwoCokernel_iff_of_comp_isTwoEpi _ αm (IsEquivalence.isTwoEpi u)).mpr
        (isShortTwoExact_abCat_serreIncl_serreProj X K).2
    obtain ⟨w₁, hw₁, ⟨α₁⟩⟩ := (twoKer_isTwoKernel e).exists_equivalence hke
    obtain ⟨w₂, hw₂, ⟨α₂⟩⟩ := hqm.exists_equivalence (twoCoker_isTwoCokernel m)
    have _ : Bicategory.IsEquivalence w₁ := hw₁; have _ : Bicategory.IsEquivalence w₂ := hw₂
    have hiso_dinv : dinversion m e ≅ w₁ ≫ (AbCat.serreIncl X S ≫ AbCat.serreProj X K) ≫ w₂ :=
      whiskerRightIso α₁ _ ≪≫ whiskerLeftIso (w₁ ≫ AbCat.serreIncl X S) α₂ ≪≫
        α_ w₁ (AbCat.serreIncl X S) (AbCat.serreProj X K ≫ w₂) ≪≫
        whiskerLeftIso w₁ (α_ (AbCat.serreIncl X S) (AbCat.serreProj X K) w₂).symm
    exact (isNormal1Cell_iff_comp_equiv w₁ w₂ hiso_dinv).mpr
      ((isNormal1Cell_serreIncl_comp_serreProj_iff X S K).mpr
        (isSerreClass_serreSaturation_of_le hKS))

/-- `AbCat.{u}` is a 2-Grandis-homological 2-category (`\label{Rem Grandis}`,
`\label{P:AbCatComposition}`, `\label{P:AbCatHSD}`). -/
scoped instance instIsTwoGrandisHomologicalAbCat : IsTwoGrandisHomological AbCat.{u} :=
  (isTwoGrandisHomological_iff (B := AbCat.{u})).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Failure of `(DPN)` on `AbCat.{u}` (`\label{P:AbCatNotDPN}`)**: `AbCat.{u}` does not satisfy
`DinversionPreservesNormality` in any universe `u`, witnessed by the 5-dimensional quiver algebra
`quiverAlgR5.{u}`. -/
theorem not_dinversionPreservesNormality_abCat : ¬ DinversionPreservesNormality AbCat.{u} := by
  intro hDPN
  let A : AbCat.{u} := AbCat.of (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u}))
  let m := AbCat.serreIncl A quiverSmallClassK.{u}
  let e := AbCat.serreProj A quiverSmallClassS.{u}
  have hdinv : IsNormal1Cell (dinversion m e) :=
    (isNormal1Cell_dinversion_serreIncl_serreProj_iff A
      quiverSmallClassK.{u} quiverSmallClassS.{u}).mpr
      isSerreClass_serreSaturation_quiverSmallClassS_quiverSmallClassK.{u}
  have hcomp : IsNormal1Cell (m ≫ e) :=
    (hDPN.isNormal1Cell_comp_iff_dinversion
      (isNormalTwoMono_abCat_serreIncl A quiverSmallClassK.{u})
      (isNormalTwoEpi_abCat_serreProj A quiverSmallClassS.{u})).mpr hdinv
  exact not_isSerreClass_serreSaturation_quiverSmallClassK_quiverSmallClassS.{u}
    ((isNormal1Cell_serreIncl_comp_serreProj_iff A
      quiverSmallClassK.{u} quiverSmallClassS.{u}).mp hcomp)

/-- **Strictness of homological self-duality (`\label{C:HSDstrict}`)**: `AbCat.{u}` is
homologically self-dual and closed under composition of normal 2-monomorphisms and normal
2-epimorphisms, yet satisfies neither `DinversionPreservesNormality` nor `IsTwoDiExact`. -/
theorem hsd_strict_abCat :
    IsHomologicallySelfDual AbCat.{u} ∧
    IsNormalTwoMonoClosed AbCat.{u} ∧
    IsNormalTwoEpiClosed AbCat.{u} ∧
    ¬ DinversionPreservesNormality AbCat.{u} ∧
    ¬ IsTwoDiExact AbCat.{u} :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_dinversionPreservesNormality_abCat, not_isTwoDiExact_abCat⟩

end Papers.arxiv_2609_06428
