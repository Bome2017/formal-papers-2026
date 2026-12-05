module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Enriched.EnrichedCatLimits
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2602_09241.VAutAndActionRep

/-!
# `(V-Cat)`-Enrichment of `V`-Groups and Enriched Functor Category `VGrp^Y`

This module formalizes the `(EnrichedCat V)`-enrichment and enriched functor category `VGrpPow V Y`
(`VGrp^Y`) of Section 5 of Clementino--Montoli (*Algebraic exponentiation and action
representability for $V$-groups*, `arXiv:2602.09241v1`) over a cartesian quantale `V`:

- Explicit cartesian monoidal structure `VCatCartesianMonoidal.instCartesianMonoidalCategory` on
  `EnrichedCat V` (`V-Cat`), canonical `(EnrichedCat V)`-enrichment of `SingleObj Y` for any
  `Y : VGroupCat V`, and canonical `(EnrichedCat V)`-enrichment of `VGroupCat V` via pointwise
  infima `d̃(f, g) = ⨅ z : Z, (f z ⟶[V] g z)`.
- The category `VGrpPow V Y` (`VGrp^Y`) of `(EnrichedCat V)`-enriched functors `SingleObj Y →
  VGroupCat V` and enriched natural transformations, together with the precomposition functor
  `precompVGrpPow h : VGrpPow V Y ⥤ VGrpPow V X` (`L_h = VGrp^h`).

## Main declarations

- `Papers.arxiv_2602_09241.VGroupHomVCat`,
  `Papers.arxiv_2602_09241.VCatCartesianMonoidal.instCartesianMonoidalCategory`,
  `Papers.arxiv_2602_09241.VCatCartesianMonoidal.instEnrichedOrdinaryCategorySingleObj`,
  `Papers.arxiv_2602_09241.VCatCartesianMonoidal.instEnrichedOrdinaryCategoryVGroupCat`:
  `(V-Cat)`-enrichment of one-object `V`-groups and `VGroupCat V`.
- `Papers.arxiv_2602_09241.VGrpPow`, `Papers.arxiv_2602_09241.singleObjEnrichedMap`,
  `Papers.arxiv_2602_09241.precompVGrpPow`: enriched functor category `VGrp^Y` and
  precomposition `L_h`.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 5, L316--336.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MonoidalCategory MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u

section VCatEnrichment

/-- Pointwise infimum `V`-category carrier on `Z ⟶ W` in `VGroupCat V`, with hom-value
`⨅ z : Z, (f z ⟶[V] g z)`. -/
structure VGroupHomVCat {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (Z W : VGroupCat.{w, u} V) where
  /-- Underlying `V`-group homomorphism `Z ⟶ W`. -/
  hom : Z ⟶ W

namespace VGroupHomVCat

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
variable {Z W : VGroupCat.{w, u} V}

@[ext]
lemma ext {f g : VGroupHomVCat Z W} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

/-- Pointwise infimum `V`-category structure `d̃(f, g) = ⨅ z : Z, (f z ⟶[V] g z)` on
`VGroupHomVCat Z W`. -/
@[expose, instance_reducible]
def instEnrichedCategory (Z W : VGroupCat.{w, u} V) :
    EnrichedCategory V (VGroupHomVCat Z W) :=
  enrichedCategoryOfQuantaleRel
    (fun f g : VGroupHomVCat Z W ↦ ⨅ z : Z, (f.hom z ⟶[V] g.hom z))
    (fun f ↦ le_iInf fun z ↦ eHom_refl (f.hom z))
    (fun f g h ↦ le_iInf fun z ↦
      (mul_le_mul' (iInf_le _ z) (iInf_le _ z)).trans (eHom_trans (f.hom z) (g.hom z) (h.hom z)))

attribute [local instance] instEnrichedCategory

lemma eHom_def (f g : VGroupHomVCat Z W) :
    (f ⟶[V] g) = ⨅ z : Z, (f.hom z ⟶[V] g.hom z) := rfl

end VGroupHomVCat

namespace VCatCartesianMonoidal

section QuantaleVCat

variable (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Direct explicit cartesian monoidal structure on `EnrichedCat.{w, w, u} V` with tensor unit
`EnrichedCat.terminalVCat V` and tensor product `EnrichedCat.prodVCat`. -/
@[expose, instance_reducible]
noncomputable def instCartesianMonoidalCategory :
    CartesianMonoidalCategory (EnrichedCat.{w, w, u} V) :=
  let T : EnrichedCat.{w, w, u} V := EnrichedCat.terminalVCat.{w, w, u} V
  let hT : IsTerminal T := EnrichedCat.terminalVCatIsTerminal.{w, w, u} V
  let tHom {A₁ B₁ A₂ B₂ : EnrichedCat.{w, w, u} V} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
      EnrichedCat.prodVCat A₁ A₂ ⟶ EnrichedCat.prodVCat B₁ B₂ :=
    EnrichedCat.prodLift (EnrichedCat.prodFst A₁ A₂ ≫ f) (EnrichedCat.prodSnd A₁ A₂ ≫ g)
  let lUnit (A : EnrichedCat.{w, w, u} V) : EnrichedCat.prodVCat T A ≅ A :=
    { hom := EnrichedCat.prodSnd T A
      inv := EnrichedCat.prodLift (EnrichedCat.terminalVCatTo A) (𝟙 A)
      hom_inv_id := EnrichedCat.prod_hom_ext
        (Subsingleton.elim _ _)
        (by rw [Category.assoc, EnrichedCat.prodLift_snd, Category.comp_id, Category.id_comp])
      inv_hom_id := EnrichedCat.prodLift_snd _ _ }
  let rUnit (A : EnrichedCat.{w, w, u} V) : EnrichedCat.prodVCat A T ≅ A :=
    { hom := EnrichedCat.prodFst A T
      inv := EnrichedCat.prodLift (𝟙 A) (EnrichedCat.terminalVCatTo A)
      hom_inv_id := EnrichedCat.prod_hom_ext
        (by rw [Category.assoc, EnrichedCat.prodLift_fst, Category.comp_id, Category.id_comp])
        (Subsingleton.elim _ _)
      inv_hom_id := EnrichedCat.prodLift_fst _ _ }
  let assocIso (A B C : EnrichedCat.{w, w, u} V) :
      EnrichedCat.prodVCat (EnrichedCat.prodVCat A B) C ≅
        EnrichedCat.prodVCat A (EnrichedCat.prodVCat B C) :=
    { hom := EnrichedCat.prodLift
        (EnrichedCat.prodFst _ _ ≫ EnrichedCat.prodFst A B)
        (EnrichedCat.prodLift (EnrichedCat.prodFst _ _ ≫ EnrichedCat.prodSnd A B)
          (EnrichedCat.prodSnd _ _))
      inv := EnrichedCat.prodLift
        (EnrichedCat.prodLift (EnrichedCat.prodFst _ _)
          (EnrichedCat.prodSnd _ _ ≫ EnrichedCat.prodFst B C))
        (EnrichedCat.prodSnd _ _ ≫ EnrichedCat.prodSnd B C)
      hom_inv_id := EnrichedCat.hom_ext
        (fun _ ↦ rfl)
        (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := EnrichedCat.hom_ext
        (fun _ ↦ rfl)
        (fun _ _ ↦ Subsingleton.elim _ _) }
  { tensorObj A B := EnrichedCat.prodVCat A B
    whiskerLeft A _ _ g := tHom (𝟙 A) g
    whiskerRight f B := tHom f (𝟙 B)
    tensorHom f g := tHom f g
    tensorUnit := T
    associator := assocIso
    leftUnitor := lUnit
    rightUnitor := rUnit
    tensorHom_def _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    id_tensorHom_id _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    tensorHom_comp_tensorHom _ _ _ _ :=
      EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    whiskerLeft_id _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    id_whiskerRight _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    associator_naturality _ _ _ :=
      EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    leftUnitor_naturality _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rightUnitor_naturality _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    pentagon _ _ _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    triangle _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    isTerminalTensorUnit := hT
    fst A B := EnrichedCat.prodFst A B
    snd A B := EnrichedCat.prodSnd A B
    fst_def _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    snd_def _ _ := EnrichedCat.hom_ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    tensorProductIsBinaryProduct A B := EnrichedCat.prodIsLimit A B }

attribute [scoped instance] instCartesianMonoidalCategory

end QuantaleVCat

section QuantaleVCatHelpers

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

private lemma prod_eHom_eq_inf {A B : EnrichedCat.{w, w, u} V}
    (x y : (EnrichedCat.prodVCat A B : EnrichedCat.{w, w, u} V)) :
    (x ⟶[V] y) = (x.1 ⟶[V] y.1) ⊓ (x.2 ⟶[V] y.2) := by
  let p1 : (x ⟶[V] y) ⟶ (x.1 ⟶[V] y.1) := (EnrichedCat.prodFst A B).map x y
  let p2 : (x ⟶[V] y) ⟶ (x.2 ⟶[V] y.2) := (EnrichedCat.prodSnd A B).map x y
  apply le_antisymm (le_inf p1.le p2.le)
  let h1 : ((x.1 ⟶[V] y.1) ⊓ (x.2 ⟶[V] y.2) : V) ⟶ (x.1 ⟶[V] y.1) := homOfLE inf_le_left
  let h2 : ((x.1 ⟶[V] y.1) ⊓ (x.2 ⟶[V] y.2) : V) ⟶ (x.2 ⟶[V] y.2) := homOfLE inf_le_right
  exact (Limits.prod.lift h1 h2 : _ ⟶ (x ⟶[V] y)).le

/-- Construct a morphism `A ⟶ B` in `EnrichedCat V` from an object map satisfying the `V`-functor
inequality. -/
@[expose]
def vCatHomMk {A B : EnrichedCat.{w, w, u} V} (f : A → B)
    (hf : ∀ x y : A, (x ⟶[V] y) ≤ (f x ⟶[V] f y)) : A ⟶ B :=
  (enrichedFunctorMk f hf : EnrichedFunctor V A B)

/-- Construct a binary morphism `EnrichedCat.prodVCat A B ⟶ C` in `EnrichedCat V` from
`f : A → B → C` satisfying `(a ⟶[V] a') ⊓ (b ⟶[V] b') ≤ (f a b ⟶[V] f a' b')`. -/
@[expose]
noncomputable def vCatBinaryHomMk {A B C : EnrichedCat.{w, w, u} V} (f : A → B → C)
    (hf : ∀ a a' : A, ∀ b b' : B, (a ⟶[V] a') ⊓ (b ⟶[V] b') ≤ (f a b ⟶[V] f a' b')) :
    EnrichedCat.prodVCat A B ⟶ C :=
  vCatHomMk (A := EnrichedCat.prodVCat A B) (B := C) (fun p : A × B ↦ f p.1 p.2) fun x y ↦ by
    rw [prod_eHom_eq_inf]
    exact hf x.1 y.1 x.2 y.2

end QuantaleVCatHelpers

section CartesianVCatEnrichment

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

/-- Morphisms `EnrichedCat.terminalVCat V ⟶ A` identify bijectively with objects of `A` when `V`
is cartesian (`1 = ⊤`). -/
@[expose]
noncomputable def unitHomEquiv (A : EnrichedCat.{w, w, u} V) :
    (EnrichedCat.terminalVCat.{w, w, u} V ⟶ A) ≃ A where
  toFun f := f.obj EnrichedCat.TerminalVCatObj.mk
  invFun a :=
    (EnrichedFunctor.mk (fun _ ↦ a)
      (fun _ _ ↦ homOfLE (le_top.trans (by rw [← one_eq_top]; exact eHom_refl a)))
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ ↦ Subsingleton.elim _ _) :
      EnrichedFunctor V EnrichedCat.TerminalVCatObj.{u} A)
  left_inv f := EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V) (B := A)
    (fun x : EnrichedCat.TerminalVCatObj.{u} ↦ by cases x; rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)
  right_inv _ := rfl

-- Note: EnrichedCat.hom_ext signature is `{f g : A ⟶ B} (h_obj : ...) (h_map : ...)`!
/-- Bundled `V`-category `EnrichedCat.of V Y` underlying a `V`-group `Y`. -/
@[expose]
def singleObjVCat (Y : VGroupCat.{w, u} V) : EnrichedCat.{w, w, u} V :=
  EnrichedCat.of V Y

/-- Composition morphism `(y₁, y₂) ↦ y₂ * y₁` on `singleObjVCat Y` in `EnrichedCat V`. -/
@[expose]
noncomputable def singleObjVComp (Y : VGroupCat.{w, u} V) :
    EnrichedCat.prodVCat (singleObjVCat Y) (singleObjVCat Y) ⟶ singleObjVCat Y :=
  vCatBinaryHomMk (A := singleObjVCat Y) (B := singleObjVCat Y) (C := singleObjVCat Y)
    (fun (y₁ : Y) (y₂ : Y) ↦ @HMul.hMul Y Y Y instHMul y₂ y₁) fun y₁ y₁' y₂ y₂' ↦ by
      have hmul : ((y₂ : Y) ⟶[V] (y₂' : Y)) * ((y₁ : Y) ⟶[V] (y₁' : Y)) ≤
          ((@HMul.hMul Y Y Y instHMul y₂ y₁ : Y) ⟶[V] (@HMul.hMul Y Y Y instHMul y₂' y₁' : Y)) :=
        @IsVGroup.mul_functor V _ _ _ Y Y.grp Y.eCat Y.vGrp y₂ y₂' y₁ y₁'
      rwa [IsCartesianQuantale.mul_eq_inf, inf_comm] at hmul

/-- Canonical `(EnrichedCat V)`-enrichment of a `V`-group `Y` viewed as a one-object category
`SingleObj Y`, with `(* ⟶ *) = singleObjVCat Y` and composition `(y, y') ↦ y' * y` matching
`SingleObj` composition `y ≫ y' = y' * y`. -/
@[expose, instance_reducible]
noncomputable def instEnrichedOrdinaryCategorySingleObj (Y : VGroupCat.{w, u} V) :
    EnrichedOrdinaryCategory (EnrichedCat.{w, w, u} V) (SingleObj Y) where
  Hom _ _ := singleObjVCat Y
  id _ := (unitHomEquiv (singleObjVCat Y)).symm (1 : Y)
  comp _ _ _ := singleObjVComp Y
  id_comp _ _ := EnrichedCat.hom_ext (A := singleObjVCat Y) (B := singleObjVCat Y)
    (fun y : Y ↦ mul_one y)
    (fun _ _ ↦ Subsingleton.elim _ _)
  comp_id _ _ := EnrichedCat.hom_ext (A := singleObjVCat Y) (B := singleObjVCat Y)
    (fun y : Y ↦ one_mul y)
    (fun _ _ ↦ Subsingleton.elim _ _)
  assoc _ _ _ _ := EnrichedCat.hom_ext
    (A := EnrichedCat.prodVCat (singleObjVCat Y)
      (EnrichedCat.prodVCat (singleObjVCat Y) (singleObjVCat Y)))
    (B := singleObjVCat Y)
    (fun p : Y × (Y × Y) ↦ (mul_assoc p.2.2 p.2.1 p.1).symm)
    (fun _ _ ↦ Subsingleton.elim _ _)
  homEquiv := (unitHomEquiv (singleObjVCat Y)).symm
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V) (B := singleObjVCat Y)
    (fun _ ↦ rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

attribute [scoped instance] instEnrichedOrdinaryCategorySingleObj

/-- Bundled `V`-category `EnrichedCat.of V (VGroupHomVCat Z W)` of `V`-group homomorphisms
`Z ⟶ W`. -/
@[expose]
def vGroupHomVCatObj (Z W : VGroupCat.{w, u} V) : EnrichedCat.{w, w, u} V :=
  @EnrichedCat.of V _ _ (VGroupHomVCat Z W) (VGroupHomVCat.instEnrichedCategory Z W)

/-- Composition morphism `(f, g) ↦ f ≫ g` on `vGroupHomVCatObj` in `EnrichedCat V`. -/
@[expose]
noncomputable def vGroupHomVComp (X Y Z : VGroupCat.{w, u} V) :
    EnrichedCat.prodVCat (vGroupHomVCatObj X Y) (vGroupHomVCatObj Y Z) ⟶ vGroupHomVCatObj X Z :=
  let instXY := VGroupHomVCat.instEnrichedCategory X Y
  let instYZ := VGroupHomVCat.instEnrichedCategory Y Z
  let instXZ := VGroupHomVCat.instEnrichedCategory X Z
  vCatBinaryHomMk
    (A := vGroupHomVCatObj X Y)
    (B := vGroupHomVCatObj Y Z)
    (C := vGroupHomVCatObj X Z)
    (fun f g ↦ ⟨f.hom ≫ g.hom⟩)
    fun f₁ f₂ g₁ g₂ ↦ by
      refine le_iInf fun x : X ↦ ?_
      rw [← IsCartesianQuantale.mul_eq_inf]
      have hf : (f₁ ⟶[V] f₂) ≤ (f₁.hom x ⟶[V] f₂.hom x) := iInf_le _ x
      have hg : (g₁ ⟶[V] g₂) ≤ (g₁.hom (f₂.hom x) ⟶[V] g₂.hom (f₂.hom x)) :=
        iInf_le _ (f₂.hom x)
      have hf' : (f₁.hom x ⟶[V] f₂.hom x) ≤
          (g₁.hom (f₁.hom x) ⟶[V] g₁.hom (f₂.hom x)) :=
        VGroupCat.map_le g₁.hom _ _
      exact (mul_le_mul' (hf.trans hf') hg).trans (eHom_trans _ _ _)

/-- Canonical `(EnrichedCat V)`-enrichment of `VGroupCat V`, with hom-object
`vGroupHomVCatObj Z W` carrying the pointwise infimum `V`-category structure. -/
@[expose, instance_reducible]
noncomputable def instEnrichedOrdinaryCategoryVGroupCat :
    EnrichedOrdinaryCategory (EnrichedCat.{w, w, u} V) (VGroupCat.{w, u} V) where
  Hom Z W := vGroupHomVCatObj Z W
  id Z := (unitHomEquiv (vGroupHomVCatObj Z Z)).symm ⟨𝟙 Z⟩
  comp X Y Z := vGroupHomVComp X Y Z
  id_comp X Y := EnrichedCat.hom_ext
    (A := vGroupHomVCatObj X Y) (B := vGroupHomVCatObj X Y)
    (fun f : VGroupHomVCat X Y ↦ VGroupHomVCat.ext (Category.id_comp f.hom))
    (fun _ _ ↦ Subsingleton.elim _ _)
  comp_id X Y := EnrichedCat.hom_ext
    (A := vGroupHomVCatObj X Y) (B := vGroupHomVCatObj X Y)
    (fun f : VGroupHomVCat X Y ↦ VGroupHomVCat.ext (Category.comp_id f.hom))
    (fun _ _ ↦ Subsingleton.elim _ _)
  assoc W X Y Z := EnrichedCat.hom_ext
    (A := EnrichedCat.prodVCat (vGroupHomVCatObj W X)
      (EnrichedCat.prodVCat (vGroupHomVCatObj X Y) (vGroupHomVCatObj Y Z)))
    (B := vGroupHomVCatObj W Z)
    (fun p : VGroupHomVCat W X × (VGroupHomVCat X Y × VGroupHomVCat Y Z) ↦
      VGroupHomVCat.ext (Category.assoc p.1.hom p.2.1.hom p.2.2.hom))
    (fun _ _ ↦ Subsingleton.elim _ _)
  homEquiv {X Y} :=
    { toFun f := (unitHomEquiv (vGroupHomVCatObj X Y)).symm ⟨f⟩
      invFun u := (unitHomEquiv (vGroupHomVCatObj X Y) u).hom
      left_inv _ := rfl
      right_inv u := EnrichedCat.hom_ext
        (A := EnrichedCat.terminalVCat.{w, w, u} V) (B := vGroupHomVCatObj X Y)
        (fun x : EnrichedCat.TerminalVCatObj.{u} ↦ by cases x; exact VGroupHomVCat.ext rfl)
        (fun _ _ ↦ Subsingleton.elim _ _) }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V) (B := vGroupHomVCatObj _ _)
    (fun _ ↦ rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

attribute [scoped instance] instEnrichedOrdinaryCategoryVGroupCat

end CartesianVCatEnrichment

end VCatCartesianMonoidal

end VCatEnrichment

section VGrpPowAndEquivalence

open scoped Papers.arxiv_2602_09241.VCatCartesianMonoidal

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

variable (V) in
/-- The category `VGrp^Y` of `(EnrichedCat V)`-enriched functors `(Y, b) ⟶ VGrp` and enriched
natural transformations between them. -/
abbrev VGrpPow (Y : VGroupCat.{w, u} V) :=
  EnrichedFunctor (EnrichedCat.{w, w, u} V) (SingleObj Y) (VGroupCat.{w, u} V)

namespace VGrpPow

/-- Underlying target `V`-group `Φ(*)` of `Φ : VGrpPow V Y`. -/
@[expose]
def carrierObj {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) : VGroupCat.{w, u} V :=
  Φ.obj (SingleObj.star Y)

/-- Action endomorphism `Φ_y : Φ(*) ⟶ Φ(*)` in `VGroupCat V` associated to `y : Y`. -/
@[expose]
def actHom {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y : Y) :
    carrierObj Φ ⟶ carrierObj Φ :=
  ((Φ.map (SingleObj.star Y) (SingleObj.star Y)).obj y).hom

lemma actHom_one {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    actHom Φ 1 = 𝟙 (carrierObj Φ) :=
  congrArg VGroupHomVCat.hom
    (EnrichedCat.congr_obj (Φ.map_id (SingleObj.star Y)) EnrichedCat.TerminalVCatObj.mk)

lemma actHom_mul {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y₁ y₂ : Y) :
    actHom Φ (y₁ * y₂) = actHom Φ y₂ ≫ actHom Φ y₁ :=
  congrArg VGroupHomVCat.hom
    (EnrichedCat.congr_obj (Φ.map_comp (SingleObj.star Y) (SingleObj.star Y) (SingleObj.star Y))
      ((y₂, y₁) : Y × Y))

@[simp]
lemma actHom_one_apply {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (x : carrierObj Φ) :
    actHom Φ 1 x = x := by
  rw [actHom_one]
  rfl

@[simp]
lemma actHom_mul_apply {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y₁ y₂ : Y)
    (x : carrierObj Φ) :
    actHom Φ (y₁ * y₂) x = actHom Φ y₁ (actHom Φ y₂ x) := by
  rw [actHom_mul]
  rfl

/-- Every `actHom Φ y` is an isomorphism in `VGroupCat V` with inverse `actHom Φ y⁻¹`, giving a
`V`-group automorphism in `VAut V (carrierObj Φ)`. -/
@[expose]
def actVAut {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y : Y) : VAut V (carrierObj Φ) where
  toMulAut :=
    { toFun := actHom Φ y
      invFun := actHom Φ y⁻¹
      left_inv x := by rw [← actHom_mul_apply, inv_mul_cancel, actHom_one_apply]
      right_inv x := by rw [← actHom_mul_apply, mul_inv_cancel, actHom_one_apply]
      map_mul' a b := map_mul (actHom Φ y) a b }
  map_eHom_eq' x x' := le_antisymm
    (by
      have h := VGroupCat.map_le (actHom Φ y⁻¹) (actHom Φ y x) (actHom Φ y x')
      rwa [← actHom_mul_apply, ← actHom_mul_apply, inv_mul_cancel,
        actHom_one_apply, actHom_one_apply] at h)
    (VGroupCat.map_le (actHom Φ y) x x')

/-- Enriched-hom inequality `(y ⟶[V] y') ≤ ⨅ x : Φ(*), (Φ_y x ⟶[V] Φ_{y'} x)` of
`Φ : VGrpPow V Y`. -/
lemma map_eHom_le {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y y' : Y) :
    (y ⟶[V] y') ≤ ⨅ x : carrierObj Φ, (actHom Φ y x ⟶[V] actHom Φ y' x) :=
  ((Φ.map (SingleObj.star Y) (SingleObj.star Y)).map y y').le

lemma map_eHom_le_apply {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (y y' : Y)
    (x : carrierObj Φ) :
    (y ⟶[V] y') ≤ (actHom Φ y x ⟶[V] actHom Φ y' x) :=
  (map_eHom_le Φ y y').trans (iInf_le _ x)

/-- Extract the underlying `V`-group homomorphism `Y ⟶ VAutObj (carrierObj Φ)` from
`Φ : VGrpPow V Y`. -/
@[expose]
def toVAutHom {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) : Y ⟶ VAutObj (carrierObj Φ) where
  toMonoidHom :=
    { toFun y := (VAutObj.equiv (carrierObj Φ)).symm (actVAut Φ y)
      map_one' := VAutObj.ext fun x ↦ by
        rw [VAutObj.equiv_symm_apply, VAutObj.equiv_one_apply]
        exact actHom_one_apply Φ x
      map_mul' y₁ y₂ := VAutObj.ext fun x ↦ by
        rw [VAutObj.equiv_symm_apply, VAutObj.equiv_mul_apply,
          VAutObj.equiv_symm_apply, VAutObj.equiv_symm_apply]
        exact actHom_mul_apply Φ y₁ y₂ x }
  map_le' y y' := by
    rw [vAutObj_eHom]
    exact le_iInf fun x ↦ map_eHom_le_apply Φ y y' x

/-- Construct an enriched functor `Φ : VGrpPow V Y` from a `V`-group `X` and a `V`-homomorphism
`ψ : Y ⟶ VAutObj X`. -/
@[expose]
noncomputable def ofVAutHom {Y X : VGroupCat.{w, u} V} (ψ : Y ⟶ VAutObj X) : VGrpPow V Y where
  obj _ := X
  map _ _ :=
    VCatCartesianMonoidal.vCatHomMk
      (A := VCatCartesianMonoidal.singleObjVCat Y)
      (B := VCatCartesianMonoidal.vGroupHomVCatObj X X)
      (fun y : Y ↦ ⟨(vAutEquivAut X (ψ y)).asIso.hom⟩)
      fun y y' ↦ by
        have h := VGroupCat.map_le ψ y y'
        rw [vAutObj_eHom] at h
        exact h
  map_id _ := EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V)
    (B := VCatCartesianMonoidal.vGroupHomVCatObj X X)
    (fun _ ↦ VGroupHomVCat.ext (VGroupCat.hom_ext fun x ↦ by
      change VAutObj.equiv X (ψ 1) x = x
      rw [map_one]
      rfl))
    (fun _ _ ↦ Subsingleton.elim _ _)
  map_comp _ _ _ := EnrichedCat.hom_ext
    (A := EnrichedCat.prodVCat (VCatCartesianMonoidal.singleObjVCat Y)
      (VCatCartesianMonoidal.singleObjVCat Y))
    (B := VCatCartesianMonoidal.vGroupHomVCatObj X X)
    (fun p : Y × Y ↦ VGroupHomVCat.ext (VGroupCat.hom_ext fun x ↦ by
      change VAutObj.equiv X (ψ (p.2 * p.1)) x =
        VAutObj.equiv X (ψ p.2) (VAutObj.equiv X (ψ p.1) x)
      rw [map_mul]
      rfl))
    (fun _ _ ↦ Subsingleton.elim _ _)

@[simp]
lemma ofVAutHom_carrierObj {Y X : VGroupCat.{w, u} V} (ψ : Y ⟶ VAutObj X) :
    carrierObj (ofVAutHom ψ) = X := rfl

lemma ofVAutHom_actHom_apply {Y X : VGroupCat.{w, u} V} (ψ : Y ⟶ VAutObj X) (y : Y)
    (x : X) :
    actHom (ofVAutHom ψ) y x = VAutObj.equiv X (ψ y) x := rfl

/-- Underlying component `α_* : Φ(*) ⟶ Ψ(*)` in `VGroupCat V` of an enriched natural
transformation `α : Φ ⟶ Ψ` in `VGrpPow V Y`. -/
@[expose]
noncomputable def homApp {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y} (α : Φ ⟶ Ψ) :
    carrierObj Φ ⟶ carrierObj Ψ :=
  (VCatCartesianMonoidal.unitHomEquiv
    (VCatCartesianMonoidal.vGroupHomVCatObj (carrierObj Φ) (carrierObj Ψ))
      (ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V)
        (α.out.app (ForgetEnrichment.of (EnrichedCat.{w, w, u} V) (SingleObj.star Y))))).hom

lemma homApp_comm {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y} (α : Φ ⟶ Ψ) (y : Y) :
    actHom Φ y ≫ homApp α = homApp α ≫ actHom Ψ y := by
  let s₀ := ForgetEnrichment.of (EnrichedCat.{w, w, u} V) (SingleObj.star Y)
  let fy : s₀ ⟶ s₀ := ForgetEnrichment.homOf (EnrichedCat.{w, w, u} V)
    ((VCatCartesianMonoidal.unitHomEquiv (VCatCartesianMonoidal.singleObjVCat Y)).symm y)
  have hnat := α.out.naturality fy
  have hhom := congrArg (ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V)) hnat
  have hobj := EnrichedCat.congr_obj hhom EnrichedCat.TerminalVCatObj.mk
  exact congrArg VGroupHomVCat.hom hobj

lemma homApp_comm_apply {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y} (α : Φ ⟶ Ψ)
    (y : Y) (x : carrierObj Φ) :
    homApp α (actHom Φ y x) = actHom Ψ y (homApp α x) :=
  congrArg (fun m : carrierObj Φ ⟶ carrierObj Ψ ↦ m x) (homApp_comm α y)

private lemma forgetSingleObj_eq_star {Y : VGroupCat.{w, u} V}
    (s : ForgetEnrichment (EnrichedCat.{w, w, u} V) (SingleObj Y)) :
    s = ForgetEnrichment.of (EnrichedCat.{w, w, u} V) (SingleObj.star Y) := by
  have hto : ForgetEnrichment.to (EnrichedCat.{w, w, u} V) s = SingleObj.star Y :=
    Subsingleton.elim _ _
  calc s = ForgetEnrichment.of (EnrichedCat.{w, w, u} V)
        (ForgetEnrichment.to (EnrichedCat.{w, w, u} V) s) :=
        (ForgetEnrichment.of_to (EnrichedCat.{w, w, u} V) s).symm
    _ = ForgetEnrichment.of (EnrichedCat.{w, w, u} V) (SingleObj.star Y) := by rw [hto]

/-- Construct a morphism `Φ ⟶ Ψ` in `VGrpPow V Y` from a `Y`-equivariant morphism
`f : Φ(*) ⟶ Ψ(*)` in `VGroupCat V`. -/
@[expose]
noncomputable def homMk {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y}
    (f : carrierObj Φ ⟶ carrierObj Ψ)
    (hf : ∀ y : Y, actHom Φ y ≫ f = f ≫ actHom Ψ y) : Φ ⟶ Ψ :=
  ⟨{ app := fun s ↦ by
       have hs : ForgetEnrichment.to (EnrichedCat.{w, w, u} V) s = SingleObj.star Y :=
         Subsingleton.elim _ _
       let f' : Φ.obj (ForgetEnrichment.to _ s) ⟶ Ψ.obj (ForgetEnrichment.to _ s) :=
         eqToHom (congrArg Φ.obj hs) ≫ f ≫ eqToHom (congrArg Ψ.obj hs.symm)
       exact ForgetEnrichment.homOf (EnrichedCat.{w, w, u} V)
         ((VCatCartesianMonoidal.unitHomEquiv
           (VCatCartesianMonoidal.vGroupHomVCatObj _ _)).symm ⟨f'⟩)
     naturality := fun s₁ s₂ g ↦ by
       rcases forgetSingleObj_eq_star (Y := Y) s₁ with rfl
       rcases forgetSingleObj_eq_star (Y := Y) s₂ with rfl
       let gTo : EnrichedCat.terminalVCat.{w, w, u} V ⟶ VCatCartesianMonoidal.singleObjVCat Y :=
         ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V) g
       let y : Y := VCatCartesianMonoidal.unitHomEquiv (VCatCartesianMonoidal.singleObjVCat Y) gTo
       change ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V) _ =
         ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V) _
       refine EnrichedCat.hom_ext
         (A := EnrichedCat.terminalVCat.{w, w, u} V)
         (B := VCatCartesianMonoidal.vGroupHomVCatObj _ _)
         (fun _ ↦ VGroupHomVCat.ext ?_)
         (fun _ _ ↦ Subsingleton.elim _ _)
       refine VGroupCat.hom_ext fun x ↦ ?_
       exact congrArg (fun m : carrierObj Φ ⟶ carrierObj Ψ ↦ m x) (hf y) }⟩

@[simp]
lemma homApp_homMk {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y}
    (f : carrierObj Φ ⟶ carrierObj Ψ)
    (hf : ∀ y : Y, actHom Φ y ≫ f = f ≫ actHom Ψ y) :
    homApp (homMk f hf) = f :=
  VGroupCat.hom_ext fun _ ↦ rfl

@[ext]
lemma hom_ext {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y} {α β : Φ ⟶ Ψ}
    (h : homApp α = homApp β) : α = β := by
  refine EnrichedFunctor.hom_ext fun s ↦ ?_
  rcases forgetSingleObj_eq_star (V := V) (Y := Y) s with rfl
  let s₀ := ForgetEnrichment.of (EnrichedCat.{w, w, u} V) (SingleObj.star Y)
  change ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V) (α.out.app s₀) =
    ForgetEnrichment.homTo (EnrichedCat.{w, w, u} V) (β.out.app s₀)
  refine EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V)
    (B := VCatCartesianMonoidal.vGroupHomVCatObj _ _)
    (fun x : EnrichedCat.TerminalVCatObj.{u} ↦ by cases x; exact VGroupHomVCat.ext h)
    (fun _ _ ↦ Subsingleton.elim _ _)

@[simp]
lemma homApp_id {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    homApp (𝟙 Φ) = 𝟙 (carrierObj Φ) := rfl

@[simp]
lemma homApp_comp {Y : VGroupCat.{w, u} V} {Φ Ψ Θ : VGrpPow V Y} (α : Φ ⟶ Ψ) (β : Ψ ⟶ Θ) :
    homApp (α ≫ β) = homApp α ≫ homApp β := rfl

/-- Construct an isomorphism `Φ ≅ Ψ` in `VGrpPow V Y` from a `Y`-equivariant isomorphism
`e : Φ(*) ≅ Ψ(*)` in `VGroupCat V`. -/
@[expose]
noncomputable def isoMk {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y}
    (e : carrierObj Φ ≅ carrierObj Ψ)
    (he : ∀ y : Y, actHom Φ y ≫ e.hom = e.hom ≫ actHom Ψ y) : Φ ≅ Ψ where
  hom := homMk e.hom he
  inv := homMk e.inv fun y ↦ by
    rw [Iso.comp_inv_eq, Category.assoc, he y, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  hom_inv_id := hom_ext (by rw [homApp_comp, homApp_homMk, homApp_homMk, homApp_id, e.hom_inv_id])
  inv_hom_id := hom_ext (by rw [homApp_comp, homApp_homMk, homApp_homMk, homApp_id, e.inv_hom_id])

end VGrpPow

/-- View a morphism `h : X ⟶ Y` in `VGroupCat V` as an `(EnrichedCat V)`-enriched functor
`SingleObj X → SingleObj Y`. -/
@[expose]
noncomputable def singleObjEnrichedMap {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    EnrichedFunctor (EnrichedCat.{w, w, u} V) (SingleObj X) (SingleObj Y) where
  obj _ := SingleObj.star Y
  map _ _ := VCatCartesianMonoidal.vCatHomMk
    (A := VCatCartesianMonoidal.singleObjVCat X)
    (B := VCatCartesianMonoidal.singleObjVCat Y)
    (fun x : X ↦ h x) (VGroupCat.map_le h)
  map_id _ := EnrichedCat.hom_ext
    (A := EnrichedCat.terminalVCat.{w, w, u} V)
    (B := VCatCartesianMonoidal.singleObjVCat Y)
    (fun _ ↦ map_one h)
    (fun _ _ ↦ Subsingleton.elim _ _)
  map_comp _ _ _ := EnrichedCat.hom_ext
    (A := EnrichedCat.prodVCat (VCatCartesianMonoidal.singleObjVCat X)
      (VCatCartesianMonoidal.singleObjVCat X))
    (B := VCatCartesianMonoidal.singleObjVCat Y)
    (fun p : X × X ↦ map_mul h p.2 p.1)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Precomposition functor `L_h = VGrp^h : VGrpPow V Y ⥤ VGrpPow V X` along `h : X ⟶ Y` in
`VGroupCat V`. -/
@[expose]
noncomputable def precompVGrpPow {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    VGrpPow V Y ⥤ VGrpPow V X where
  obj Φ := (singleObjEnrichedMap h).comp (EnrichedCat.{w, w, u} V) Φ
  map {Φ Ψ} α := VGrpPow.homMk
    (Φ := (singleObjEnrichedMap h).comp (EnrichedCat.{w, w, u} V) Φ)
    (Ψ := (singleObjEnrichedMap h).comp (EnrichedCat.{w, w, u} V) Ψ)
    (VGrpPow.homApp (Φ := Φ) (Ψ := Ψ) α) fun x ↦ VGrpPow.homApp_comm α (h x)
  map_id _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ rfl)
  map_comp _ _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ rfl)

@[simp]
lemma precompVGrpPow_carrierObj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Φ : VGrpPow V Y) :
    VGrpPow.carrierObj ((precompVGrpPow h).obj Φ) = VGrpPow.carrierObj Φ := rfl

@[simp]
lemma precompVGrpPow_actHom {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Φ : VGrpPow V Y) (x : X) :
    VGrpPow.actHom ((precompVGrpPow h).obj Φ) x = VGrpPow.actHom Φ (h x) := rfl

@[simp]
lemma precompVGrpPow_map_homApp {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) {Φ Ψ : VGrpPow V Y}
    (α : Φ ⟶ Ψ) :
    VGrpPow.homApp ((precompVGrpPow h).map α) = VGrpPow.homApp α :=
  VGroupCat.hom_ext fun _ ↦ rfl

end VGrpPowAndEquivalence

end Papers.arxiv_2602_09241
