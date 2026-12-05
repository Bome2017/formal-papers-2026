module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Cockett, Durgesh Kumar, Priyaa
   Varshinee Srinivasan, "Unitary, Inner product, and Dagger categories", arXiv:2603.27614,
   https://arxiv.org/abs/2603.27614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.CategoryTheory.Dagger.Basic
public import PaperLib.CategoryTheory.Dagger.Involutive
public import PaperLib.CategoryTheory.Dagger.InvolutiveFunctor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.Real.Star
public import Mathlib.CategoryTheory.Category.RelCat
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Examples of Involutive Categories, Involutive Functors, and Achiral Transformations

This module formalizes Section 2 and Appendix A of Robin Cockett, Durgesh Kumar, and Priyaa
Varshinee Srinivasan, *Unitary, Inner Product, and Dagger Categories* (`arXiv:2603.27614v1`),
covering the catalog of strict and non-strict achiral involutive categories (Example 2.1, Remark
2.2), involutive functors and why preservator invertibility must be required in the contravariant
setting (Definition 2.3, Remark 2.4), achiral transformations and unitary 2-cells on dagger
categories (Definition 2.5, Remark 2.7), and the involutor achiral transformation (Lemma 2.9,
Appendix A.1).

## Main declarations

- `Papers.arxiv_2603_27614.remark2_2_dualityEquivalenceSymm`,
  `Papers.arxiv_2603_27614.remark2_2_rightOpAdjunction`,
  `Papers.arxiv_2603_27614.InverseCategory`, `InverseCategory.instDaggerCategory`,
  `Groupoid.instInverseCategory`, `Groupoid.ofGroupoid_eq_inverseCategory`
- `Papers.arxiv_2603_27614.PInjCat`, `PInjCat.instInverseCategory`, `PInjCat.not_isGroupoid`,
  `relCat_dagger_eq_unopFunctor`, `relCat_not_isGroupoid`, `relCat_not_nonempty_inverseCategory`
- `Papers.arxiv_2603_27614.MatObj`, `MatObj.instDaggerCategory`, `MatObj.commDaggerCategory`,
  `MatObj.real_dagger_eq_transpose`, `MatObj.complex_dagger_ne_transpose`,
  `MatObj.not_isGroupoid_complex`
- `Papers.arxiv_2603_27614.rightDualContraFunctor`, `pivotalToInvolutiveCategory`,
  `compactClosedInvolutiveCategory`, `FGModuleCat.involutiveCategory`, `StarAutonomousCategory`,
  `StarAutonomousCategory.toInvolutiveCategory`, `BooleanPoset`,
  `BooleanPoset.not_nonempty_rigidCategory`, `BooleanPoset.not_isStrictInvolutive`
- `Papers.arxiv_2603_27614.SRGraph`, `SRGraph.instInvolutiveCategory`,
  `SRGraph.daggerObj_eq_self_iff_subsingleton`, `SRGraph.not_isStrictInvolutive`,
  `SRGraph.not_isGroupoid`
- `Papers.arxiv_2603_27614.Preorder.involutiveCategoryOfAntitone`, `Int.instInvolutiveCategory`,
  `Int.daggerObj_eq_self_iff`, `Int.not_isStrictInvolutive`, `Fin.instInvolutiveCategory`,
  `Fin.isStrictInvolutive_iff`, `Fin.not_isStrictInvolutive`
- `Papers.arxiv_2603_27614.remark2_4_emptyPreservatorNatTrans`,
  `Papers.arxiv_2603_27614.remark2_4_nonIso_preservator_coherent`,
  `Papers.arxiv_2603_27614.remark2_7_invertible_achiral_dagger_iff`,
  `Papers.arxiv_2603_27614.lemma2_9_involutor_achiral_iso`

## Source correspondence

Corresponds to `arXiv:2603.27614v1`, Section 2 and Appendix A, lines 202–302 and 792–834 of
`ACT2026-main.tex`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27614

open CategoryTheory _root_.Opposite MonoidalCategory MonoidalClosed
open scoped DaggerCategory SetRel

universe v u

/-! ### 1. Adjoint equivalence presentation of an involutive category -/

section AdjointEquivalence
variable (C : Type u) [Category.{v} C] [InvolutiveCategory C]

/-- Remark 2.2 recall: symmetric anti-equivalence `C ≌ Cᵒᵖ` of an involutive category. -/
abbrev remark2_2_dualityEquivalenceSymm : C ≌ Cᵒᵖ :=
  InvolutiveCategory.dualityEquivalenceSymm C

/-- Remark 2.2 recall: adjunction `(dagger).rightOp ⊣ dagger` of an involutive category. -/
abbrev remark2_2_rightOpAdjunction :
    (InvolutiveCategory.dagger (C := C)).rightOp ⊣ InvolutiveCategory.dagger (C := C) :=
  InvolutiveCategory.rightOpAdjunction C
end AdjointEquivalence

/-! ### 2. Groupoids, inverse categories, and partial injections -/

/-- An inverse category is a category in which every morphism `f : X ⟶ Y` admits a unique
generalized inverse `invHom f : Y ⟶ X` satisfying `f ≫ invHom f ≫ f = f` and
`invHom f ≫ f ≫ invHom f = invHom f`. -/
class InverseCategory (C : Type u) [Category.{v} C] where
  /-- The unique generalized inverse `f^{(-1)} : Y ⟶ X` of a morphism `f : X ⟶ Y`. -/
  invHom {X Y : C} : (X ⟶ Y) → (Y ⟶ X)
  /-- First generalized-inverse identity `f ≫ invHom f ≫ f = f`. -/
  comp_invHom_comp {X Y : C} (f : X ⟶ Y) : f ≫ invHom f ≫ f = f := by cat_disch
  /-- Second generalized-inverse identity `invHom f ≫ f ≫ invHom f = invHom f`. -/
  invHom_comp_invHom {X Y : C} (f : X ⟶ Y) : invHom f ≫ f ≫ invHom f = invHom f := by cat_disch
  /-- Uniqueness of the generalized inverse of `f`. -/
  eq_invHom {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    (h₁ : f ≫ g ≫ f = f) (h₂ : g ≫ f ≫ g = g) : g = invHom f := by cat_disch

export InverseCategory (invHom eq_invHom)

/-- First generalized-inverse law `f ≫ invHom f ≫ f = f`. -/
@[simp, grind =]
theorem comp_invHom_comp {C : Type u} [Category.{v} C] [InverseCategory C] {X Y : C}
    (f : X ⟶ Y) : f ≫ invHom f ≫ f = f :=
  InverseCategory.comp_invHom_comp f

/-- Second generalized-inverse law `invHom f ≫ f ≫ invHom f = invHom f`. -/
@[simp, grind =]
theorem invHom_comp_invHom {C : Type u} [Category.{v} C] [InverseCategory C] {X Y : C}
    (f : X ⟶ Y) : invHom f ≫ f ≫ invHom f = invHom f :=
  InverseCategory.invHom_comp_invHom f

section InverseCategoryAPI
variable {C : Type u} [Category.{v} C]

/-- At most one `InverseCategory` structure can exist on any category `C`. -/
@[ext] theorem InverseCategory.ext {inst₁ inst₂ : InverseCategory C} : inst₁ = inst₂ := by
  rcases inst₁ with ⟨_, c₁, d₁, _⟩
  rcases inst₂ with ⟨_, _, _, u₂⟩
  congr
  funext _ _ f
  exact u₂ (c₁ f) (d₁ f)

/-- `InverseCategory C` is a `Subsingleton` for every category `C`. -/
instance InverseCategory.instSubsingleton : Subsingleton (InverseCategory C) :=
  ⟨fun _ _ ↦ InverseCategory.ext⟩

/-- Construct an `InverseCategory` structure from unique existence of generalized inverses. -/
@[instance_reducible] noncomputable def InverseCategory.ofExistsUnique
    (h : ∀ {X Y : C} (f : X ⟶ Y), ∃! g : Y ⟶ X, f ≫ g ≫ f = f ∧ g ≫ f ≫ g = g) :
    InverseCategory C :=
  ⟨fun f ↦ (h f).choose, fun f ↦ (h f).choose_spec.1.1, fun f ↦ (h f).choose_spec.1.2,
    fun h₁ h₂ ↦ (h _).choose_spec.2 _ ⟨h₁, h₂⟩⟩

variable [InverseCategory C]

/-- Every morphism `f : X ⟶ Y` in an inverse category has a unique generalized inverse. -/
theorem InverseCategory.existsUnique_inv {X Y : C} (f : X ⟶ Y) :
    ∃! g : Y ⟶ X, f ≫ g ≫ f = f ∧ g ≫ f ≫ g = g :=
  ⟨invHom f, ⟨comp_invHom_comp f, invHom_comp_invHom f⟩, fun _ ⟨h₁, h₂⟩ ↦ eq_invHom h₁ h₂⟩

@[simp, grind =] theorem invHom_invHom {X Y : C} (f : X ⟶ Y) : invHom (invHom f) = f :=
  (eq_invHom (invHom_comp_invHom f) (comp_invHom_comp f)).symm

/-- Every idempotent endomorphism in an inverse category equals its own generalized inverse. -/
theorem invHom_eq_self_of_idempotent {X : C} {e : X ⟶ X} (he : e ≫ e = e) : invHom e = e :=
  (eq_invHom (by rw [he, he]) (by rw [he, he])).symm

@[simp, grind =] theorem invHom_id (X : C) : invHom (𝟙 X) = 𝟙 X :=
  invHom_eq_self_of_idempotent (Category.id_comp (𝟙 X))

/-- In an inverse category, the composite of two idempotent endomorphisms is idempotent. -/
theorem InverseCategory.idempotent_comp_of_idempotent {X : C} {e d : X ⟶ X}
    (he : e ≫ e = e) (hd : d ≫ d = d) : (e ≫ d) ≫ (e ≫ d) = e ≫ d := by
  let u := invHom (e ≫ d)
  have hu₁ : u ≫ e = u := eq_invHom
    (calc (e ≫ d) ≫ (u ≫ e) ≫ e ≫ d = (e ≫ d) ≫ u ≫ (e ≫ e) ≫ d := by simp only [Category.assoc]
      _ = e ≫ d := by rw [he, comp_invHom_comp])
    (calc (u ≫ e) ≫ (e ≫ d) ≫ u ≫ e = u ≫ (e ≫ e) ≫ d ≫ u ≫ e := by simp only [Category.assoc]
      _ = (u ≫ (e ≫ d) ≫ u) ≫ e := by
        rw [he]
        simp only [Category.assoc]
      _ = u ≫ e := by rw [invHom_comp_invHom])
  have hu₂ : d ≫ u = u := eq_invHom
    (calc (e ≫ d) ≫ (d ≫ u) ≫ e ≫ d = e ≫ (d ≫ d) ≫ u ≫ e ≫ d := by simp only [Category.assoc]
      _ = (e ≫ d) ≫ u ≫ e ≫ d := by
        rw [hd]
        simp only [Category.assoc]
      _ = e ≫ d := comp_invHom_comp (e ≫ d))
    (calc (d ≫ u) ≫ (e ≫ d) ≫ d ≫ u = d ≫ u ≫ e ≫ (d ≫ d) ≫ u := by simp only [Category.assoc]
      _ = d ≫ (u ≫ (e ≫ d) ≫ u) := by
        rw [hd]
        simp only [Category.assoc]
      _ = d ≫ u := by rw [invHom_comp_invHom])
  have hu_idem : u ≫ u = u := by
    calc u ≫ u = (u ≫ e) ≫ d ≫ u := by rw [hu₁, hu₂]
      _ = u ≫ (e ≫ d) ≫ u := by simp only [Category.assoc]
      _ = u := invHom_comp_invHom (e ≫ d)
  have hed_eq : e ≫ d = u :=
    (invHom_invHom (e ≫ d)).symm.trans (invHom_eq_self_of_idempotent hu_idem)
  simpa [hed_eq] using hu_idem

/-- Idempotent endomorphisms on the same object commute in any inverse category. -/
theorem InverseCategory.commute_of_idempotent {X : C} {e d : X ⟶ X}
    (he : e ≫ e = e) (hd : d ≫ d = d) : e ≫ d = d ≫ e := by
  have hed := idempotent_comp_of_idempotent he hd
  have hde := idempotent_comp_of_idempotent hd he
  rw [← invHom_eq_self_of_idempotent hed]
  symm
  refine eq_invHom ?_ ?_
  · calc (e ≫ d) ≫ (d ≫ e) ≫ e ≫ d = e ≫ (d ≫ d) ≫ (e ≫ e) ≫ d := by simp only [Category.assoc]
      _ = (e ≫ d) ≫ e ≫ d := by
        rw [hd, he]
        simp only [Category.assoc]
      _ = e ≫ d := hed
  · calc (d ≫ e) ≫ (e ≫ d) ≫ d ≫ e = d ≫ (e ≫ e) ≫ (d ≫ d) ≫ e := by simp only [Category.assoc]
      _ = (d ≫ e) ≫ d ≫ e := by
        rw [he, hd]
        simp only [Category.assoc]
      _ = d ≫ e := hde

@[simp, grind =] theorem invHom_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    invHom (f ≫ g) = invHom g ≫ invHom f := by
  have hf : (invHom f ≫ f) ≫ invHom f ≫ f = invHom f ≫ f :=
    (by simp only [Category.assoc] : _ = (invHom f ≫ f ≫ invHom f) ≫ f).trans
      (by rw [invHom_comp_invHom])
  have hg : (g ≫ invHom g) ≫ g ≫ invHom g = g ≫ invHom g :=
    (by simp only [Category.assoc] : _ = g ≫ (invHom g ≫ g ≫ invHom g)).trans
      (by rw [invHom_comp_invHom])
  have hcomm := InverseCategory.commute_of_idempotent hf hg
  symm
  refine eq_invHom ?_ ?_
  · calc (f ≫ g) ≫ (invHom g ≫ invHom f) ≫ f ≫ g
      _ = f ≫ ((g ≫ invHom g) ≫ (invHom f ≫ f)) ≫ g := by simp only [Category.assoc]
      _ = f ≫ ((invHom f ≫ f) ≫ (g ≫ invHom g)) ≫ g := by rw [← hcomm]
      _ = (f ≫ invHom f ≫ f) ≫ (g ≫ invHom g ≫ g) := by simp only [Category.assoc]
      _ = f ≫ g := by rw [comp_invHom_comp, comp_invHom_comp]
  · calc (invHom g ≫ invHom f) ≫ (f ≫ g) ≫ invHom g ≫ invHom f
      _ = invHom g ≫ ((invHom f ≫ f) ≫ (g ≫ invHom g)) ≫ invHom f := by simp only [Category.assoc]
      _ = invHom g ≫ ((g ≫ invHom g) ≫ (invHom f ≫ f)) ≫ invHom f := by rw [hcomm]
      _ = (invHom g ≫ g ≫ invHom g) ≫ (invHom f ≫ f ≫ invHom f) := by simp only [Category.assoc]
      _ = invHom g ≫ invHom f := by rw [invHom_comp_invHom, invHom_comp_invHom]
end InverseCategoryAPI

/-- Every inverse category is canonically a dagger category with `f† := invHom f`. -/
@[expose, instance_reducible]
def InverseCategory.instDaggerCategory
    (C : Type u) [Category.{v} C] [InverseCategory C] : DaggerCategory C :=
  ⟨invHom, invHom_id, invHom_comp, invHom_invHom⟩

/-- Scoped `DaggerCategory` instance from `InverseCategory` within `Papers.arxiv_2603_27614`. -/
scoped instance (priority := 100) instInverseCategoryDaggerCategory
    (C : Type u) [Category.{v} C] [InverseCategory C] : DaggerCategory C :=
  InverseCategory.instDaggerCategory C

/-- Definitional agreement `f† = invHom f` on an inverse category. -/
theorem InverseCategory.dagger_eq_invHom {C : Type u} [Category.{v} C] [InverseCategory C]
    {X Y : C} (f : X ⟶ Y) : f† = invHom f := rfl

/-- Every groupoid is an inverse category with `invHom := Groupoid.inv`. -/
@[expose, instance_reducible]
def Groupoid.instInverseCategory (G : Type u) [Groupoid.{v} G] : InverseCategory G where
  invHom := Groupoid.inv
  comp_invHom_comp _ := by simp
  invHom_comp_invHom _ := by simp
  eq_invHom {_ Y f g} h₁ _ := by
    have hfg : g ≫ f = 𝟙 Y := (cancel_epi f).mp (by rw [h₁, Category.comp_id])
    rw [Groupoid.inv_eq_inv]
    exact IsIso.eq_inv_of_inv_hom_id hfg

/-- Scoped `InverseCategory` instance on groupoids within `Papers.arxiv_2603_27614`. -/
scoped instance instGroupoidInverseCategory (G : Type u) [Groupoid.{v} G] : InverseCategory G :=
  Groupoid.instInverseCategory G

@[simp, grind =] theorem Groupoid.invHom_eq_inv {G : Type u} [Groupoid.{v} G] {X Y : G}
    (f : X ⟶ Y) : invHom f = CategoryTheory.inv f := Groupoid.inv_eq_inv f

/-- On any groupoid, `DaggerCategory.ofGroupoid` equals `InverseCategory.instDaggerCategory`. -/
theorem Groupoid.ofGroupoid_eq_inverseCategory (G : Type u) [Groupoid.{v} G] :
    DaggerCategory.ofGroupoid G = InverseCategory.instDaggerCategory G := rfl

/-- Bundled object wrapper for the category `PInjCat` of types and partial bijections (`PEquiv`). -/
@[ext]
structure PInjCat : Type (u + 1) where
  /-- Wrap a type as an object of `PInjCat`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u

namespace PInjCat

/-- Coerce an object of `PInjCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PInjCat.{u} (Type u) := ⟨PInjCat.carrier⟩

/-- Default inhabitant `of PUnit` of `PInjCat`. -/
instance instInhabited : Inhabited PInjCat.{u} := ⟨of PUnit⟩

/-- Morphisms in `PInjCat` are partial bijections `X ≃. Y` (`PEquiv`). -/
@[ext]
structure Hom (X Y : PInjCat.{u}) : Type u where
  /-- Build a morphism in `PInjCat` from a partial equivalence. -/
  ofPEquiv ::
  /-- The underlying partial equivalence `X ≃. Y`. -/
  toPEquiv : X ≃. Y

/-- `PInjCat` is a large category under identity `PEquiv.refl` and composition `PEquiv.trans`. -/
instance instLargeCategory : LargeCategory PInjCat.{u} where
  Hom := Hom
  id X := .ofPEquiv (.refl X)
  comp f g := .ofPEquiv (f.toPEquiv.trans g.toPEquiv)
  id_comp _ := Hom.ext (PEquiv.refl_trans _)
  comp_id _ := Hom.ext (PEquiv.trans_refl _)
  assoc _ _ _ := Hom.ext (PEquiv.trans_assoc _ _ _)

@[simp, grind =] theorem id_toPEquiv (X : PInjCat.{u}) :
    (𝟙 X : X ⟶ X).toPEquiv = PEquiv.refl X := rfl
@[simp, grind =] theorem comp_toPEquiv {X Y Z : PInjCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toPEquiv = f.toPEquiv.trans g.toPEquiv := rfl

private lemma pequiv_trans_symm_trans {α β : Type u} (f : α ≃. β) :
    (f.trans f.symm).trans f = f := by
  ext x
  cases hfx : f x with
  | none => simp [PEquiv.trans, hfx]
  | some y => simp [PEquiv.trans, hfx, (f.eq_some_iff).mpr hfx]

private lemma pequiv_mem_symm_of_sandwich {α β : Type u} {f : α ≃. β} {g : β ≃. α}
    (hgf : g.trans (f.trans g) = g) {y : β} {x : α} (hgy : g y = some x) :
    f.symm y = some x := by
  have h₂y : (g.trans (f.trans g)) y = some x := by rwa [hgf]
  rw [PEquiv.trans_eq_some] at h₂y
  obtain ⟨_, hgy', hfg⟩ := h₂y
  cases Option.some.inj (hgy'.symm.trans hgy)
  rw [PEquiv.trans_eq_some] at hfg
  obtain ⟨_, hfx, hgy'⟩ := hfg
  cases g.inj hgy' hgy
  exact (f.eq_some_iff).mpr hfx

/-- `PInjCat` is an inverse category with `invHom` given by `PEquiv.symm`. -/
instance instInverseCategory : InverseCategory PInjCat.{u} where
  invHom f := .ofPEquiv f.toPEquiv.symm
  comp_invHom_comp f := Hom.ext (by
    simp only [comp_toPEquiv, ← PEquiv.trans_assoc]
    exact pequiv_trans_symm_trans f.toPEquiv)
  invHom_comp_invHom f := Hom.ext (by
    simp only [comp_toPEquiv, ← PEquiv.trans_assoc]
    exact pequiv_trans_symm_trans f.toPEquiv.symm)
  eq_invHom {X Y f g} h₁ h₂ := by
    refine Hom.ext <| PEquiv.ext fun y ↦ Option.ext fun x ↦ ?_
    exact ⟨pequiv_mem_symm_of_sandwich (congrArg Hom.toPEquiv h₂) (f := f.toPEquiv),
      fun hs ↦ (g.toPEquiv.eq_some_iff).mp <|
        pequiv_mem_symm_of_sandwich (f := g.toPEquiv) (g := f.toPEquiv)
          (congrArg Hom.toPEquiv h₁) ((f.toPEquiv.eq_some_iff).mp hs)⟩

@[simp, grind =] theorem invHom_toPEquiv {X Y : PInjCat.{u}} (f : X ⟶ Y) :
    (invHom f).toPEquiv = f.toPEquiv.symm := rfl
@[simp, grind =] theorem dagger_toPEquiv {X Y : PInjCat.{u}} (f : X ⟶ Y) :
    (f† : Y ⟶ X).toPEquiv = f.toPEquiv.symm := rfl

/-- The nowhere-defined partial endobijection on `X : PInjCat`. -/
def botEnd (X : PInjCat.{u}) : X ⟶ X := .ofPEquiv ⊥

/-- The nowhere-defined partial bijection on `of PUnit` is not an isomorphism in `PInjCat`. -/
theorem not_isIso_botEnd : ¬ IsIso (botEnd (of PUnit.{u + 1})) := fun ⟨⟨_, hg, _⟩⟩ ↦ by
  have hid := congrArg (fun k : of PUnit.{u + 1} ⟶ of PUnit.{u + 1} ↦ k.toPEquiv PUnit.unit) hg
  simp [botEnd] at hid

/-- `PInjCat` is not a groupoid, witnessing that inverse categories generalize groupoids. -/
theorem not_isGroupoid : ¬ IsGroupoid PInjCat.{u} := fun _ ↦ not_isIso_botEnd inferInstance
end PInjCat

/-! ### 3. The category of relations (`RelCat`) -/

section RelCat

/-- The contravariant functor `InvolutiveCategory.dagger : RelCatᵒᵖ ⥤ RelCat` coincides with
`RelCat.unopFunctor`. -/
theorem relCat_dagger_eq_unopFunctor :
    (InvolutiveCategory.dagger (C := RelCat.{u})) = RelCat.unopFunctor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
  refine RelCat.Hom.ext _ _ ?_
  ext ⟨_, _⟩
  simp [RelCat.unopFunctor]

/-- The empty binary relation as an endomorphism of `X : RelCat`. -/
def relCat_emptyEnd (X : RelCat.{u}) : X ⟶ X := RelCat.Hom.ofRel ∅

/-- The empty binary relation on any nonempty type is not an isomorphism in `RelCat`. -/
theorem relCat_not_isIso_emptyEnd {X : RelCat.{u}} [Nonempty X] : ¬ IsIso (relCat_emptyEnd X) :=
  fun ⟨⟨g, hg, _⟩⟩ ↦ by
    let x : X := Classical.arbitrary X
    have hrel : (∅ : SetRel X X) ○ g.rel = SetRel.id := congrArg RelCat.Hom.rel hg
    have hx : (x, x) ∈ (∅ : SetRel X X) ○ g.rel := hrel.symm ▸ (rfl : (x, x) ∈ SetRel.id)
    obtain ⟨_, hmem, _⟩ := hx
    exact hmem

/-- `RelCat` is not a groupoid (witnessed on `ULift Bool`). -/
theorem relCat_not_isGroupoid : ¬ IsGroupoid RelCat.{u} := fun h ↦
  relCat_not_isIso_emptyEnd (X := (ULift.{u} Bool : RelCat.{u}))
    (@IsGroupoid.all_isIso RelCat.{u} _ h _ _ _)

/-- `RelCat` does not admit an `InverseCategory` structure because the universal relation on
`ULift Bool` has distinct singleton generalized inverses. -/
theorem relCat_not_nonempty_inverseCategory : ¬ Nonempty (InverseCategory RelCat.{u}) := by
  rintro ⟨inst⟩
  let B : RelCat.{u} := ULift.{u} Bool
  let u : B ⟶ B := RelCat.Hom.ofRel Set.univ
  let g₀ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up false, ULift.up false)}
  let g₁ : B ⟶ B := RelCat.Hom.ofRel {(ULift.up true, ULift.up true)}
  have hu₀ : u ≫ g₀ ≫ u = u := by
    ext ⟨_, _⟩
    simp [u, g₀]
  have hg₀ : g₀ ≫ u ≫ g₀ = g₀ := by
    ext ⟨_, _⟩
    simp [u, g₀]
  have hu₁ : u ≫ g₁ ≫ u = u := by
    ext ⟨_, _⟩
    simp [u, g₁]
  have hg₁ : g₁ ≫ u ≫ g₁ = g₁ := by
    ext ⟨_, _⟩
    simp [u, g₁]
  have heq : g₀ = g₁ :=
    (@InverseCategory.eq_invHom _ _ inst _ _ u g₀ hu₀ hg₀).trans
      (@InverseCategory.eq_invHom _ _ inst _ _ u g₁ hu₁ hg₁).symm
  have hmem := congrArg (fun k : B ⟶ B ↦ (ULift.up false, ULift.up false) ∈ k.rel) heq
  simp [g₀, g₁] at hmem
end RelCat

/-! ### 4. The category of matrices (`MatObj R`) -/

/-- Formal dimension object `n : ℕ` for the category of finite matrices over a semiring `R`. -/
@[ext]
structure MatObj (R : Type u) : Type where
  /-- The matrix dimension (number of coordinates). -/
  dim : ℕ

namespace MatObj
open Matrix

/-- Default zero-dimensional matrix object. -/
instance instInhabited (R : Type u) : Inhabited (MatObj R) := ⟨⟨0⟩⟩

section Semiring
variable {R : Type u} [Semiring R]

/-- Finite matrices over any `Semiring R` form a category with `A ≫ B := A * B`. -/
instance instCategory : Category.{u} (MatObj R) where
  Hom m n := Matrix (Fin m.dim) (Fin n.dim) R
  id n := (1 : Matrix (Fin n.dim) (Fin n.dim) R)
  comp A B := A * B
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

/-- View a morphism `A : m ⟶ n` in `MatObj R` as an explicit `m.dim × n.dim` matrix over `R`. -/
abbrev toMatrix {m n : MatObj R} (A : m ⟶ n) : Matrix (Fin m.dim) (Fin n.dim) R := A

@[simp, grind =] theorem toMatrix_id (n : MatObj R) : toMatrix (𝟙 n) = 1 := rfl
@[simp, grind =] theorem toMatrix_comp {l m n : MatObj R} (A : l ⟶ m) (B : m ⟶ n) :
    toMatrix (A ≫ B) = toMatrix A * toMatrix B := rfl

section StarRing
variable [StarRing R]

/-- Over any semiring `R` with `[StarRing R]`, `MatObj R` is a dagger category under `Aᴴ`. -/
instance instDaggerCategory : DaggerCategory (MatObj R) :=
  ⟨fun A ↦ Aᴴ, fun _ ↦ Matrix.conjTranspose_one, fun A B ↦ Matrix.conjTranspose_mul A B,
    Matrix.conjTranspose_conjTranspose⟩

@[simp, grind =] theorem toMatrix_dagger {m n : MatObj R} (A : m ⟶ n) :
    toMatrix (A†) = (toMatrix A)ᴴ := rfl
@[simp, grind =] theorem dagger_apply {m n : MatObj R} (A : m ⟶ n) (j : Fin n.dim)
    (i : Fin m.dim) : toMatrix (A†) j i = star (toMatrix A i j) := rfl

/-- Under `[TrivialStar R]`, the matrix dagger reduces to the ordinary transpose `Aᵀ`. -/
theorem dagger_eq_transpose [TrivialStar R] {m n : MatObj R} (A : m ⟶ n) :
    A† = (toMatrix A)ᵀ := Matrix.ext fun j i ↦ star_trivial (toMatrix A i j)
end StarRing
end Semiring

/-- Every `CommSemiring R` equips `MatObj R` with a transpose dagger via `starRingOfComm`. -/
@[expose, instance_reducible]
def commDaggerCategory (R : Type u) [CommSemiring R] : DaggerCategory (MatObj R) :=
  let _ : StarRing R := starRingOfComm
  inferInstance

/-- Under `commDaggerCategory R`, `A†` is the ordinary matrix transpose. -/
theorem commDaggerCategory_dagger {R : Type u} [CommSemiring R] {m n : MatObj R} (A : m ⟶ n) :
    @DaggerCategory.dagger (MatObj R) (commDaggerCategory R) m n A = (toMatrix A)ᵀ := rfl

/-- Over `ℝ`, the canonical matrix dagger coincides with the matrix transpose. -/
theorem real_dagger_eq_transpose {m n : MatObj ℝ} (A : m ⟶ n) : A† = (toMatrix A)ᵀ :=
  dagger_eq_transpose A

/-- Over `ℂ`, the entries of `A†` are the complex conjugates of the transposed entries. -/
theorem complex_dagger_apply {m n : MatObj ℂ} (A : m ⟶ n) (j : Fin n.dim) (i : Fin m.dim) :
    toMatrix (A†) j i = starRingEnd ℂ (toMatrix A i j) := rfl

/-- Over `ℂ`, the conjugate-transpose dagger is distinct from the bare matrix transpose (`I`). -/
theorem complex_dagger_ne_transpose :
    ∃ A : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩, A† ≠ (toMatrix A)ᵀ := by
  refine ⟨Matrix.of fun _ _ ↦ Complex.I, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.im (M 0 0)) h
  simp at h00
  norm_num at h00

/-- The `1 × 1` zero matrix as an endomorphism in `MatObj ℂ`. -/
def zeroEnd1 : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := (0 : Matrix (Fin 1) (Fin 1) ℂ)

/-- `zeroEnd1` is not an isomorphism in `MatObj ℂ`. -/
theorem not_isIso_zeroEnd1 : ¬ IsIso zeroEnd1 := fun ⟨⟨g, hg, _⟩⟩ ↦ by
  have hid := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hg
  change ((0 : Matrix (Fin 1) (Fin 1) ℂ) * toMatrix g) 0 0 =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 at hid
  simp at hid

/-- `MatObj ℂ` is not a groupoid. -/
theorem not_isGroupoid_complex : ¬ IsGroupoid (MatObj ℂ) := fun _ ↦
  not_isIso_zeroEnd1 inferInstance
end MatObj

/-! ### 5. Pivotal, compact closed, and `∗`-autonomous categories -/

section PivotalAndCompactClosed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid
variable [RightRigidCategory C]

variable (C) in
/-- Contravariant right-dual endofunctor `Cᵒᵖ ⥤ C` on a right rigid monoidal category, sending
`op X` to `Xᘁ` and `f.op` to its right adjoint mate `fᘁ`. -/
@[expose] noncomputable def rightDualContraFunctor : Cᵒᵖ ⥤ C :=
  { obj X := (X.unop)ᘁ
    map f := (f.unop)ᘁ
    map_id _ := rightAdjointMate_id
    map_comp _ _ := comp_rightAdjointMate }

@[simp, grind =] theorem rightDualContraFunctor_obj (X : Cᵒᵖ) :
    (rightDualContraFunctor C).obj X = (X.unop)ᘁ := rfl
@[simp, grind =] theorem rightDualContraFunctor_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (rightDualContraFunctor C).map f = (f.unop)ᘁ := rfl
end RightRigid

section Pivotal
variable [RigidCategory C] [TauCeti.PivotalCategory C]

variable (C) in
/-- Every pivotal rigid monoidal category carries a canonical `InvolutiveCategory` structure with
`dagger := rightDualContraFunctor C` and `involutor` given by `TauCeti.pivotalIsoApp`. -/
@[expose, instance_reducible]
noncomputable def pivotalToInvolutiveCategory : InvolutiveCategory C where
  dagger := rightDualContraFunctor C
  involutor :=
    { hom := { app X := (TauCeti.pivotalIsoApp X).hom
               naturality _ _ f := TauCeti.pivotalIsoApp_hom_naturality f }
      inv := { app X := (TauCeti.pivotalIsoApp X).inv
               naturality _ _ f := TauCeti.pivotalIsoApp_inv_naturality f }
      hom_inv_id := by
        ext X
        exact (TauCeti.pivotalIsoApp X).hom_inv_id
      inv_hom_id := by
        ext X
        exact (TauCeti.pivotalIsoApp X).inv_hom_id }
  triangle X := by
    change ((TauCeti.pivotalIsoApp X).inv)ᘁ ≫ (TauCeti.pivotalIsoApp Xᘁ).inv = 𝟙 Xᘁ
    rw [← TauCeti.pivotalIsoApp_rightDual X, Iso.hom_inv_id]

/-- Object-level action `X ↦ Xᘁ` of `pivotalToInvolutiveCategory`. -/
theorem pivotalToInvolutiveCategory_daggerObj (X : C) :
    @daggerObj C _ (pivotalToInvolutiveCategory C) X = Xᘁ := rfl

/-- Morphism-level action `f ↦ fᘁ` of `pivotalToInvolutiveCategory`. -/
theorem pivotalToInvolutiveCategory_daggerMap {X Y : C} (f : X ⟶ Y) :
    @daggerMap C _ (pivotalToInvolutiveCategory C) X Y f = fᘁ := rfl

/-- Componentwise agreement of `involutorIso` with `TauCeti.pivotalIsoApp`. -/
theorem pivotalToInvolutiveCategory_involutorIso (X : C) :
    @involutorIso C _ (pivotalToInvolutiveCategory C) X =
      TauCeti.pivotalIsoApp X := Iso.ext rfl
end Pivotal

variable (C) in
/-- Every compact closed category (symmetric rigid monoidal category) carries a canonical
`InvolutiveCategory` structure via `TauCeti.symmetricPivotalCategory`. -/
@[expose, instance_reducible]
noncomputable def compactClosedInvolutiveCategory [SymmetricCategory C] [RigidCategory C] :
    InvolutiveCategory C := pivotalToInvolutiveCategory C

/-- In a compact closed category, `involutorIso X` is the Drinfeld isomorphism `drinfeldIso X`. -/
theorem compactClosedInvolutiveCategory_involutorIso [SymmetricCategory C] [RigidCategory C]
    (X : C) : @involutorIso C _ (compactClosedInvolutiveCategory C) X = TauCeti.drinfeldIso X :=
  (pivotalToInvolutiveCategory_involutorIso X).trans
    (TauCeti.pivotalIsoApp_eq_drinfeldIso X)

/-- Finite-dimensional vector spaces `FGModuleCat K` form an involutive category via duality. -/
@[expose, instance_reducible]
noncomputable def FGModuleCat.involutiveCategory (K : Type u) [Field K] :
    InvolutiveCategory (FGModuleCat.{u} K) := compactClosedInvolutiveCategory (FGModuleCat.{u} K)

/-- On `FGModuleCat K`, `daggerObj V` is the algebraic dual vector space `FGModuleCatDual K V`. -/
theorem FGModuleCat.involutiveCategory_daggerObj {K : Type u} [Field K] (V : FGModuleCat.{u} K) :
    @daggerObj (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) V =
      _root_.FGModuleCat.FGModuleCatDual K V := rfl
end PivotalAndCompactClosed

section StarAutonomous
open BraidedCategory

section Closed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Contravariant internal-hom functor `X ↦ (X ⟶[C] D)` acting by precomposition. -/
@[expose] def ihomDualFunctor (D : C) : Cᵒᵖ ⥤ C :=
  { obj X := X.unop ⟶[C] D
    map f := (MonoidalClosed.pre f.unop).app D
    map_id _ := by simp
    map_comp _ _ := by simp }

@[simp, grind =] theorem ihomDualFunctor_obj (D : C) (X : Cᵒᵖ) :
    (ihomDualFunctor D).obj X = (X.unop ⟶[C] D) := rfl
@[simp, grind =] theorem ihomDualFunctor_map (D : C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (ihomDualFunctor D).map f = (MonoidalClosed.pre f.unop).app D := rfl

section Braided
variable [BraidedCategory C]

/-- Canonical double-dual morphism `Y ⟶ ((Y ⟶[C] D) ⟶[C] D)` in a braided closed category. -/
@[expose] def doubleDualMapAt (D Y : C) : Y ⟶ ((Y ⟶[C] D) ⟶[C] D) :=
  MonoidalClosed.curry ((β_ (Y ⟶[C] D) Y).hom ≫ (ihom.ev Y).app D)

lemma doubleDualMapAt_def (D Y : C) :
    doubleDualMapAt D Y = MonoidalClosed.curry ((β_ (Y ⟶[C] D) Y).hom ≫ (ihom.ev Y).app D) := rfl

@[reassoc (attr := simp)]
theorem whiskerLeft_doubleDualMapAt_comp_ev (D Y : C) :
    (Y ⟶[C] D) ◁ doubleDualMapAt D Y ≫ (ihom.ev (Y ⟶[C] D)).app D =
      (β_ (Y ⟶[C] D) Y).hom ≫ (ihom.ev Y).app D :=
  MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _

@[simp, grind =] theorem uncurry_doubleDualMapAt (D Y : C) :
    MonoidalClosed.uncurry (doubleDualMapAt D Y) = (β_ (Y ⟶[C] D) Y).hom ≫ (ihom.ev Y).app D :=
  MonoidalClosed.uncurry_curry _

/-- Naturality of `doubleDualMapAt D` in `Y` with respect to double precomposition into `D`. -/
@[reassoc]
theorem doubleDualMapAt_naturality (D : C) {Y Y' : C} (f : Y ⟶ Y') :
    f ≫ doubleDualMapAt D Y' =
      doubleDualMapAt D Y ≫ (MonoidalClosed.pre ((MonoidalClosed.pre f).app D)).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
    uncurry_doubleDualMapAt, uncurry_doubleDualMapAt, braiding_naturality_right_assoc,
    braiding_naturality_left_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev]

/-- At `D = 𝟙_ C`, `doubleDualMapAt` agrees with `TauCeti.doubleDualMap`. -/
theorem doubleDualMapAt_unit_eq (Y : C) : doubleDualMapAt (𝟙_ C) Y = TauCeti.doubleDualMap Y := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_doubleDualMapAt, TauCeti.uncurry_doubleDualMap]
end Braided

/-- In a symmetric monoidal closed category, double-dual evaluation satisfies the triangle law. -/
@[reassoc (attr := simp)]
theorem doubleDualMapAt_comp_pre_doubleDualMapAt [SymmetricCategory C] (D Y : C) :
    doubleDualMapAt D (Y ⟶[C] D) ≫ (MonoidalClosed.pre (doubleDualMapAt D Y)).app D =
      𝟙 (Y ⟶[C] D) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, uncurry_doubleDualMapAt, braiding_naturality_left_assoc,
    whiskerLeft_doubleDualMapAt_comp_ev, SymmetricCategory.symmetry_assoc,
    MonoidalClosed.uncurry_id_eq_ev]
end Closed

/-- A `∗`-autonomous category (in the sense of Barr) is a symmetric monoidal closed category
equipped with a dualizing object `dualizingObj` such that `doubleDualMapAt dualizingObj X` is an
isomorphism for every object `X`. -/
class StarAutonomousCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] where
  /-- The dualizing object `⊥` of the `∗`-autonomous category. -/
  dualizingObj : C
  /-- Canonical double-dual evaluation into `dualizingObj` is invertible at every object `X`. -/
  isIso_doubleDualMapAt (X : C) : IsIso (doubleDualMapAt dualizingObj X) := by infer_instance

section StarAutonomousAPI
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] [StarAutonomousCategory C]

/-- Canonical double-dual isomorphism `X ≅ ((X ⟶[C] dualizingObj) ⟶[C] dualizingObj)`. -/
@[expose] noncomputable def StarAutonomousCategory.doubleDualIso (X : C) :
    X ≅ ((X ⟶[C] dualizingObj) ⟶[C] dualizingObj) :=
  @asIso _ _ _ _ (doubleDualMapAt dualizingObj X) (isIso_doubleDualMapAt X)

@[simp, grind =] theorem StarAutonomousCategory.doubleDualIso_hom (X : C) :
    (doubleDualIso X).hom = doubleDualMapAt dualizingObj X := rfl

variable (C) in
/-- Natural isomorphism `𝟭 C ≅ (ihomDualFunctor dualizingObj).rightOp ⋙ ihomDualFunctor _`. -/
@[expose] noncomputable def StarAutonomousCategory.doubleDualNatIso :
    𝟭 C ≅ (ihomDualFunctor (dualizingObj (C := C))).rightOp ⋙ ihomDualFunctor dualizingObj :=
  NatIso.ofComponents doubleDualIso (fun f ↦ doubleDualMapAt_naturality dualizingObj f)

variable (C) in
/-- Every `∗`-autonomous category carries a canonical `InvolutiveCategory` structure sending `X`
to `X ⟶[C] dualizingObj` with forward involutor components `doubleDualMapAt dualizingObj X`. -/
@[expose, instance_reducible]
noncomputable def StarAutonomousCategory.toInvolutiveCategory : InvolutiveCategory C where
  dagger := ihomDualFunctor StarAutonomousCategory.dualizingObj
  involutor := StarAutonomousCategory.doubleDualNatIso C
  triangle X := by
    let D := StarAutonomousCategory.dualizingObj (C := C)
    let eX := StarAutonomousCategory.doubleDualIso (C := C) X
    let eDX := StarAutonomousCategory.doubleDualIso (C := C) (X ⟶[C] D)
    change (MonoidalClosed.pre eX.inv).app D ≫ eDX.inv = 𝟙 (X ⟶[C] D)
    have hfwd : eDX.hom ≫ (MonoidalClosed.pre eX.hom).app D = 𝟙 (X ⟶[C] D) :=
      doubleDualMapAt_comp_pre_doubleDualMapAt D X
    have hpre : (MonoidalClosed.pre eX.hom).app D ≫ (MonoidalClosed.pre eX.inv).app D =
        𝟙 (((X ⟶[C] D) ⟶[C] D) ⟶[C] D) := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, eX.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app]
    have hcancel : (eDX.hom ≫ (MonoidalClosed.pre eX.hom).app D) ≫
        ((MonoidalClosed.pre eX.inv).app D ≫ eDX.inv) = 𝟙 (X ⟶[C] D) := by
      rw [Category.assoc, ← Category.assoc ((MonoidalClosed.pre eX.hom).app D), hpre,
        Category.id_comp, eDX.hom_inv_id]
    rwa [hfwd, Category.id_comp] at hcancel

/-- Object-level formula `daggerObj X = (X ⟶[C] dualizingObj)` in a `∗`-autonomous category. -/
theorem StarAutonomousCategory.toInvolutiveCategory_daggerObj (X : C) :
    @daggerObj C _ (StarAutonomousCategory.toInvolutiveCategory C) X =
      (X ⟶[C] StarAutonomousCategory.dualizingObj) := rfl

/-- Forward involutor formula `(involutorIso X).hom = doubleDualMapAt dualizingObj X`. -/
theorem StarAutonomousCategory.toInvolutiveCategory_involutorIso_hom (X : C) :
    (@involutorIso C _ (StarAutonomousCategory.toInvolutiveCategory C) X).hom =
      doubleDualMapAt StarAutonomousCategory.dualizingObj X :=
  show (StarAutonomousCategory.doubleDualNatIso C).hom.app X =
      (StarAutonomousCategory.doubleDualIso X).hom from NatIso.ofComponents_hom_app _ _ X
end StarAutonomousAPI

/-- Every symmetric rigid monoidal closed category is `∗`-autonomous (`dualizingObj := 𝟙_ C`). -/
@[expose, instance_reducible]
def StarAutonomousCategory.ofRigid (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RigidCategory C] [MonoidalClosed C] : StarAutonomousCategory C where
  dualizingObj := 𝟙_ C
  isIso_doubleDualMapAt X := by
    rw [doubleDualMapAt_unit_eq]
    infer_instance

/-- Thin poset wrapper equipping any `BooleanAlgebra α` with its meet-monoidal closed and
`∗`-autonomous category structures (dualizing object `⊥`, where `a ⊸ ⊥ = aᶜ`). -/
@[ext]
structure BooleanPoset (α : Type u) : Type u where
  /-- Wrap an element of `α` as an object of `BooleanPoset α`. -/
  of ::
  /-- The underlying element of `α`. -/
  val : α

namespace BooleanPoset

/-- Partial order on `BooleanPoset α` inherited from `α`. -/
instance instPartialOrder (α : Type u) [PartialOrder α] : PartialOrder (BooleanPoset α) where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := BooleanPoset.ext (le_antisymm h₁ h₂)

@[simp, grind =] theorem of_le_of {α : Type u} [PartialOrder α] {a b : α} :
    (of a : BooleanPoset α) ≤ of b ↔ a ≤ b := Iff.rfl

section BooleanAlgebra
variable {α : Type u} [BooleanAlgebra α]

/-- Meet-monoidal category structure on `BooleanPoset α` with tensor `⊓` and unit `⊤`. -/
instance instMonoidalCategory : MonoidalCategory (BooleanPoset α) where
  tensorObj a b := of (a.val ⊓ b.val)
  tensorUnit := of ⊤
  whiskerLeft a _ _ f := homOfLE (inf_le_inf_left a.val f.le)
  whiskerRight f b := homOfLE (inf_le_inf_right b.val f.le)
  tensorHom f g := homOfLE (inf_le_inf f.le g.le)
  associator a b c := eqToIso (BooleanPoset.ext (inf_assoc a.val b.val c.val))
  leftUnitor a := eqToIso (BooleanPoset.ext (top_inf_eq a.val))
  rightUnitor a := eqToIso (BooleanPoset.ext (inf_top_eq a.val))

@[simp, grind =] theorem tensorObj_val (a b : BooleanPoset α) : (a ⊗ b).val = a.val ⊓ b.val := rfl
@[simp, grind =] theorem tensorUnit_val : (𝟙_ (BooleanPoset α)).val = ⊤ := rfl

/-- Symmetric braiding on `BooleanPoset α` induced by commutativity of `⊓`. -/
instance instSymmetricCategory : SymmetricCategory (BooleanPoset α) where
  braiding a b := eqToIso (BooleanPoset.ext (inf_comm a.val b.val))

/-- Monoidal closed structure on `BooleanPoset α` with internal hom `a ⊸ b := a ⇨ b`. -/
instance instMonoidalClosed : MonoidalClosed (BooleanPoset α) where
  closed a :=
    { rightAdj := { obj b := of (a.val ⇨ b.val), map f := homOfLE (himp_le_himp_left f.le) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv b _ :=
            { toFun f := homOfLE (le_himp_iff.mpr ((inf_comm b.val a.val).trans_le f.le))
              invFun g := homOfLE ((inf_comm a.val b.val).le.trans (le_himp_iff.mp g.le))
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ } } }

@[simp, grind =] theorem ihom_obj_val (a b : BooleanPoset α) :
    (a ⟶[BooleanPoset α] b).val = a.val ⇨ b.val := rfl

/-- Every `BooleanPoset α` is `∗`-autonomous with dualizing object `of ⊥` (`(aᶜ)ᶜ = a`). -/
instance instStarAutonomousCategory : StarAutonomousCategory (BooleanPoset α) :=
  ⟨of ⊥, fun _ ↦ by
    rw [PartialOrder.isIso_iff_eq]
    ext
    simp⟩

/-- Canonical `InvolutiveCategory` instance on `BooleanPoset α` induced by `∗`-autonomy. -/
noncomputable instance instInvolutiveCategory : InvolutiveCategory (BooleanPoset α) :=
  StarAutonomousCategory.toInvolutiveCategory (BooleanPoset α)

@[simp, grind =] theorem daggerObj_of (a : α) : daggerObj (of a : BooleanPoset α) = of (aᶜ) :=
  BooleanPoset.ext (himp_bot a)

/-- For any nontrivial Boolean algebra `α` (such as `Bool`), `BooleanPoset α` is not rigid (hence
not compact closed), because a right dual of `of ⊥` would force a coevaluation `⊤ ≤ ⊥`. -/
theorem not_nonempty_rigidCategory [Nontrivial α] :
    ¬ Nonempty (RigidCategory (BooleanPoset α)) := by
  rintro ⟨inst⟩
  let R := (inst.rightDual (of ⊥)).rightDual
  have hcoev : 𝟙_ (BooleanPoset α) ≤ (of ⊥) ⊗ R :=
    leOfHom (@ExactPairing.coevaluation _ _ _ (of ⊥) R (inst.rightDual (of ⊥)).exact)
  change (⊤ : α) ≤ ⊥ ⊓ R.val at hcoev
  rw [bot_inf_eq] at hcoev
  exact bot_ne_top (top_unique hcoev)

/-- For any nontrivial Boolean algebra `α`, `BooleanPoset α` is not strictly involutive. -/
theorem not_isStrictInvolutive [Nontrivial α] : ¬ IsStrictInvolutive (BooleanPoset α) := by
  intro _
  have hbot : daggerObj (of (⊥ : α)) = of ⊥ := IsStrictInvolutive.daggerObj_eq (of ⊥)
  rw [daggerObj_of, compl_bot] at hbot
  exact top_ne_bot (congrArg BooleanPoset.val hbot)
end BooleanAlgebra
end BooleanPoset
end StarAutonomous

/-! ### 6. Symmetric reflexive graphs (`SRGraph`) -/

/-- A symmetric reflexive graph consists of a carrier type equipped with a reflexive and symmetric
binary relation `SetRel Carrier Carrier`. -/
structure SRGraph : Type (u + 1) where
  /-- The underlying vertex type of the graph. -/
  Carrier : Type u
  /-- The symmetric reflexive edge relation on `Carrier`. -/
  rel : SetRel Carrier Carrier
  /-- Reflexivity of `rel`: every vertex is related to itself. -/
  isRefl : rel.IsRefl := by infer_instance
  /-- Symmetry of `rel`: `(x, y) ∈ rel` implies `(y, x) ∈ rel`. -/
  isSymm : rel.IsSymm := by infer_instance

namespace SRGraph

/-- Reflexivity instance on `X.rel` for `X : SRGraph`. -/
instance instIsReflRel (X : SRGraph.{u}) : X.rel.IsRefl := X.isRefl

/-- Symmetry instance on `X.rel` for `X : SRGraph`. -/
instance instIsSymmRel (X : SRGraph.{u}) : X.rel.IsSymm := X.isSymm

/-- Coerce a symmetric reflexive graph to its underlying vertex type. -/
instance instCoeSort : CoeSort SRGraph.{u} (Type u) := ⟨SRGraph.Carrier⟩

/-- Construct the discrete symmetric reflexive graph on `V` (only self-loops). -/
@[expose] def discrete (V : Type u) : SRGraph.{u} := ⟨V, SetRel.id, ⟨fun _ ↦ rfl⟩, inferInstance⟩

/-- Construct the complete symmetric reflexive graph on `V` (all pairs related). -/
@[expose] def complete (V : Type u) : SRGraph.{u} := ⟨V, Set.univ, inferInstance, inferInstance⟩

/-- Default one-vertex symmetric reflexive graph. -/
instance instInhabited : Inhabited SRGraph.{u} := ⟨discrete PUnit⟩

/-- A morphism `X ⟶ Y` in `SRGraph` is a relation-preserving bijection `X.Carrier ≃ Y.Carrier`. -/
@[ext]
structure Hom (X Y : SRGraph.{u}) : Type u where
  /-- The underlying bijection between vertex types. -/
  toEquiv : X.Carrier ≃ Y.Carrier
  /-- Forward preservation of the symmetric reflexive relation. -/
  map_rel {x x' : X.Carrier} : (x, x') ∈ X.rel → (toEquiv x, toEquiv x') ∈ Y.rel

/-- `SRGraph` forms a large category under `Equiv.refl` and `Equiv.trans`. -/
instance instLargeCategory : LargeCategory SRGraph.{u} where
  Hom := Hom
  id X := { toEquiv := Equiv.refl X.Carrier, map_rel := id }
  comp f g := { toEquiv := f.toEquiv.trans g.toEquiv, map_rel h := g.map_rel (f.map_rel h) }

@[simp, grind =] theorem id_toEquiv (X : SRGraph.{u}) :
    (𝟙 X : X ⟶ X).toEquiv = Equiv.refl X.Carrier := rfl
@[simp, grind =] theorem comp_toEquiv {X Y Z : SRGraph.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

/-- Complemented symmetric reflexive graph `X†`: `(x, x') ∉ X.rel` or `x = x'`. -/
@[expose] def dual (X : SRGraph.{u}) : SRGraph.{u} where
  Carrier := X.Carrier
  rel := {p | p ∉ X.rel ∨ p.1 = p.2}
  isRefl := ⟨fun _ ↦ Or.inr rfl⟩
  isSymm := ⟨fun _ _ h ↦ h.elim (fun hnot ↦ Or.inl fun hyx ↦ hnot (X.rel.symm hyx))
    (fun heq ↦ Or.inr heq.symm)⟩

@[simp, grind =] theorem dual_carrier (X : SRGraph.{u}) : X.dual.Carrier = X.Carrier := rfl
@[simp, grind =] theorem mem_dual_rel (X : SRGraph.{u}) (x x' : X.Carrier) :
    (x, x') ∈ X.dual.rel ↔ (x, x') ∉ X.rel ∨ x = x' := Iff.rfl

/-- Contravariant action of `SRGraph` duality on morphisms via `f.toEquiv.symm`. -/
@[expose] def Hom.dual {X Y : SRGraph.{u}} (f : X ⟶ Y) : Y.dual ⟶ X.dual where
  toEquiv := f.toEquiv.symm
  map_rel {y y'} hy := by
    rcases hy with hnot | heq
    · refine Or.inl fun hx ↦ hnot ?_
      let y₀ : Y.Carrier := y
      let y₀' : Y.Carrier := y'
      have hfx : (f.toEquiv (f.toEquiv.symm y₀), f.toEquiv (f.toEquiv.symm y₀')) ∈ Y.rel :=
        f.map_rel hx
      rwa [f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply] at hfx
    · dsimp at heq
      subst heq
      exact Or.inr rfl

@[simp, grind =] theorem Hom.dual_toEquiv {X Y : SRGraph.{u}} (f : X ⟶ Y) :
    f.dual.toEquiv = f.toEquiv.symm := rfl

@[simp, grind =] theorem dual_dual (X : SRGraph.{u}) : X.dual.dual = X := by
  cases X with
  | mk V R hR hS =>
    dsimp [dual]
    congr 1
    ext ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      exact iff_of_true (Or.inr rfl) (hR.refl x)
    · classical simp [hxy]

/-- Component `X ≅ X.dual.dual` of the involutor on `SRGraph` with `Equiv.refl X.Carrier`. -/
@[expose] def doubleDualIso (X : SRGraph.{u}) : X ≅ X.dual.dual where
  hom := { toEquiv := Equiv.refl X.Carrier
           map_rel {x x'} h := (Classical.em (x = x')).elim Or.inr
             fun hxx ↦ Or.inl fun hdual ↦ hdual.elim (fun hn ↦ hn h) hxx }
  inv := { toEquiv := Equiv.refl X.Carrier
           map_rel {x _} h := by
             classical rcases h with hnot | heq
             · by_contra hn
               exact hnot (Or.inl hn)
             · dsimp at heq
               subst heq
               exact X.isRefl.refl x }
  hom_inv_id := Hom.ext (Equiv.ext fun _ ↦ rfl)
  inv_hom_id := Hom.ext (Equiv.ext fun _ ↦ rfl)

/-- `SRGraph` is an involutive category via off-diagonal complementation and inverse bijections. -/
instance instInvolutiveCategory : InvolutiveCategory SRGraph.{u} where
  dagger := { obj X := X.unop.dual
              map f := f.unop.dual
              map_id _ := Hom.ext (Equiv.ext fun _ ↦ rfl)
              map_comp _ _ := Hom.ext (Equiv.ext fun _ ↦ rfl) }
  involutor :=
    { hom := { app X := (doubleDualIso X).hom
               naturality _ _ _ := Hom.ext (Equiv.ext fun _ ↦ rfl) }
      inv := { app X := (doubleDualIso X).inv
               naturality _ _ _ := Hom.ext (Equiv.ext fun _ ↦ rfl) }
      hom_inv_id := by
        ext : 2
        exact Hom.ext (Equiv.ext fun _ ↦ rfl)
      inv_hom_id := by
        ext : 2
        exact Hom.ext (Equiv.ext fun _ ↦ rfl) }
  triangle _ := Hom.ext (Equiv.ext fun _ ↦ rfl)

@[simp, grind =] theorem daggerObj_eq_dual (X : SRGraph.{u}) : daggerObj X = X.dual := rfl
@[simp, grind =] theorem daggerMap_toEquiv {X Y : SRGraph.{u}} (f : X ⟶ Y) :
    (daggerMap f).toEquiv = f.toEquiv.symm := rfl
@[simp, grind =] theorem involutorIso_hom_toEquiv (X : SRGraph.{u}) :
    (involutorIso X).hom.toEquiv = Equiv.refl X.Carrier := rfl
@[simp, grind =] theorem involutorIso_inv_toEquiv (X : SRGraph.{u}) :
    (involutorIso X).inv.toEquiv = Equiv.refl X.Carrier := rfl

/-- An object `X : SRGraph` satisfies `daggerObj X = X` iff `Subsingleton X.Carrier`. -/
theorem daggerObj_eq_self_iff_subsingleton (X : SRGraph.{u}) :
    daggerObj X = X ↔ Subsingleton X.Carrier := by
  cases X with
  | mk V R hR hS =>
    refine ⟨fun h ↦ Subsingleton.intro fun x y ↦ ?_, fun hsub ↦ ?_⟩
    · by_contra hxy
      have hrel : {p : V × V | p ∉ R ∨ p.1 = p.2} = R := eq_of_heq (SRGraph.mk.inj h).2
      have hmem := Set.ext_iff.mp hrel (x, y)
      change ((x, y) ∉ R ∨ x = y) ↔ (x, y) ∈ R at hmem
      simp only [hxy, or_false] at hmem
      exact not_iff_self hmem
    · change dual (mk V R hR hS) = mk V R hR hS
      dsimp only [dual]
      congr 1
      ext ⟨x, y⟩
      cases @Subsingleton.elim _ hsub x y
      exact iff_of_true (Or.inr rfl) (hR.refl x)

/-- `SRGraph` is not strictly involutive, witnessed by the two-vertex complete graph. -/
theorem not_isStrictInvolutive : ¬ IsStrictInvolutive SRGraph.{u} := fun _ ↦ by
  have hsub := (daggerObj_eq_self_iff_subsingleton (complete (ULift.{u} Bool))).mp
    (IsStrictInvolutive.daggerObj_eq _)
  cases @Subsingleton.elim _ hsub (ULift.up false) (ULift.up true)

/-- `SRGraph` is not a groupoid (discrete-to-complete identity bijection has no inverse). -/
theorem not_isGroupoid : ¬ IsGroupoid SRGraph.{u} := fun _ ↦ by
  let D := discrete (ULift.{u} Bool)
  let K := complete (ULift.{u} Bool)
  let f : D ⟶ K := { toEquiv := Equiv.refl (ULift.{u} Bool), map_rel _ := trivial }
  obtain ⟨⟨g, _, hgf⟩⟩ := IsGroupoid.all_isIso f
  have h0 : g.toEquiv (ULift.up false) = ULift.up false :=
    congrArg (fun k : K ⟶ K ↦ k.toEquiv (ULift.up false)) hgf
  have h1 : g.toEquiv (ULift.up true) = ULift.up true :=
    congrArg (fun k : K ⟶ K ↦ k.toEquiv (ULift.up true)) hgf
  have hrel := g.map_rel (x := ULift.up false) (x' := ULift.up true) trivial
  rw [h0, h1] at hrel
  cases hrel
end SRGraph

/-! ### 7. Ordered integers `(ℤ, ≤)` and finite ordinals `(Fin n, ≤)` -/

/-- Any preordered type `P` with an antitone involution forms an `InvolutiveCategory`. -/
@[expose, instance_reducible]
def Preorder.involutiveCategoryOfAntitone {P : Type u} [Preorder P]
    (f : P → P) (hf : Antitone f) (hinv : Function.Involutive f) : InvolutiveCategory P where
  dagger := { obj x := f x.unop, map g := homOfLE (hf g.unop.le) }
  involutor := NatIso.ofComponents (fun x ↦ eqToIso (hinv x).symm) (fun _ ↦ Subsingleton.elim _ _)
  triangle _ := Subsingleton.elim _ _

/-- The ordered integers `(ℤ, ≤)` form an involutive category under negation `n ↦ -n`. -/
@[expose, instance_reducible]
def Int.instInvolutiveCategory : InvolutiveCategory ℤ :=
  Preorder.involutiveCategoryOfAntitone Neg.neg (fun _ _ h ↦ neg_le_neg h) neg_neg

/-- Scoped `InvolutiveCategory ℤ` instance within `Papers.arxiv_2603_27614`. -/
scoped instance instIntInvolutiveCategory : InvolutiveCategory ℤ := Int.instInvolutiveCategory

@[simp, grind =] theorem Int.daggerObj_eq (n : ℤ) : daggerObj n = -n := rfl

/-- In `(ℤ, ≤)`, an integer equals its dagger dual if and only if it is `0`. -/
theorem Int.daggerObj_eq_self_iff (n : ℤ) : daggerObj n = n ↔ n = 0 := by
  rw [Int.daggerObj_eq]
  omega

/-- The involutive category `(ℤ, ≤)` is not strictly involutive (`daggerObj 1 = -1 ≠ 1`). -/
theorem Int.not_isStrictInvolutive : ¬ IsStrictInvolutive ℤ := fun _ ↦ by
  have h₁ : daggerObj (1 : ℤ) = 1 := IsStrictInvolutive.daggerObj_eq 1
  rw [Int.daggerObj_eq] at h₁
  omega

/-- Every finite ordinal `(Fin n, ≤)` forms an involutive category under `Fin.rev`. -/
@[expose, instance_reducible]
def Fin.instInvolutiveCategory (n : ℕ) : InvolutiveCategory (Fin n) :=
  Preorder.involutiveCategoryOfAntitone Fin.rev Fin.rev_anti Fin.rev_rev

/-- Scoped `InvolutiveCategory (Fin n)` instance within `Papers.arxiv_2603_27614`. -/
scoped instance instFinInvolutiveCategory (n : ℕ) : InvolutiveCategory (Fin n) :=
  Fin.instInvolutiveCategory n

@[simp, grind =] theorem Fin.daggerObj_eq {n : ℕ} (k : Fin n) : daggerObj k = Fin.rev k := rfl

/-- The order-reversing involutive structure on `Fin n` is strict if and only if `n ≤ 1`. -/
theorem Fin.isStrictInvolutive_iff (n : ℕ) : IsStrictInvolutive (Fin n) ↔ n ≤ 1 :=
  ⟨fun _ ↦ by
    by_contra hn
    have hval := congrArg Fin.val (IsStrictInvolutive.daggerObj_eq (⟨0, by omega⟩ : Fin n))
    simp only [Fin.daggerObj_eq, Fin.val_rev] at hval
    omega,
  fun hn ↦
    have hsub : Subsingleton (Fin n) := Subsingleton.intro fun _ _ ↦ Fin.ext (by omega)
    { daggerObj_eq _ := @Subsingleton.elim _ hsub _ _
      involutorIso_hom_eq _ := Subsingleton.elim _ _ }⟩

/-- For `1 ≤ n` (at least two elements), `Fin (n + 1)` is not strictly involutive. -/
theorem Fin.not_isStrictInvolutive {n : ℕ} (hn : 1 ≤ n) : ¬ IsStrictInvolutive (Fin (n + 1)) := by
  rw [Fin.isStrictInvolutive_iff]
  omega

/-! ### 8. Section 2.1 & Appendix A: Involutive functors, Remark 2.4(3), and Lemma 2.9 -/

/-- Natural transformation `γ_X := ∅` on `𝟭 RelCat` witnessing Remark 2.4(3). -/
def remark2_4_emptyPreservatorNatTrans :
    InvolutiveCategory.dagger (C := RelCat.{u}) ⋙ 𝟭 RelCat.{u} ⟶
      (𝟭 RelCat.{u}).op ⋙ InvolutiveCategory.dagger (C := RelCat.{u}) where
  app X := relCat_emptyEnd X.unop
  naturality {_ _} _ :=
    RelCat.Hom.ext _ _ (Set.ext fun ⟨_, _⟩ ↦
      ⟨fun ⟨_, _, h⟩ ↦ False.elim h, fun ⟨_, h, _⟩ ↦ False.elim h⟩)

/-- Remark 2.4(3) witness (`ACT2026-main.tex:249-250`): for contravariant involutions, the
involutor coherence square of Definition 2.3 does NOT force a candidate preservator natural
transformation `γ : dagger ⋙ F ⟶ F.op ⋙ dagger` to be a natural isomorphism. Specifically, for
`F = 𝟭 RelCat`, `remark2_4_emptyPreservatorNatTrans` (`γ_X = ∅`) makes the coherence square commute
at every object while failing to be invertible. -/
theorem remark2_4_nonIso_preservator_coherent :
    (∀ X : RelCat.{u},
      (𝟭 RelCat.{u}).map (involutorIso X).hom ≫
          remark2_4_emptyPreservatorNatTrans.app (op (daggerObj X)) =
        (involutorIso ((𝟭 RelCat.{u}).obj X)).hom ≫
          daggerMap (remark2_4_emptyPreservatorNatTrans.app (op X))) ∧
      ¬ IsIso (remark2_4_emptyPreservatorNatTrans.{u}) := by
  refine ⟨fun X ↦ ?_, fun hIso ↦ ?_⟩
  · ext ⟨_, _⟩
    simp [remark2_4_emptyPreservatorNatTrans, relCat_emptyEnd, SetRel.inv]
  · have hApp : IsIso (remark2_4_emptyPreservatorNatTrans.app (op (ULift.{u} Bool))) :=
      NatIso.isIso_app_of_isIso remark2_4_emptyPreservatorNatTrans (op (ULift.{u} Bool))
    exact relCat_not_isIso_emptyEnd (X := (ULift.{u} Bool : RelCat.{u})) hApp

/-- **Definition 2.5** (`ACT2026-main.tex:L254-L261`): a natural transformation
`α : F.toFunctor ⟶ G.toFunctor` between involutive functors satisfies the bottom and right
tethering squares of the Definition 2.5 cube if and only if it satisfies componentwise tethering
`α_{X†} ≫ γ'_X ≫ (α_X)‡ = γ_X` for all `X : C`. -/
theorem def2_5_achiralTrans_tether_cube {C D : Type u} [Category.{v} C] [InvolutiveCategory C]
    [Category.{v} D] [InvolutiveCategory D] {F G : InvolutiveFunctor C D}
    (α : F.toFunctor ⟶ G.toFunctor) :
    ((∀ X : C, α.app (daggerObj (daggerObj X)) ≫ G.preservator.hom.app (op (daggerObj X)) ≫
        daggerMap (α.app (daggerObj X)) = F.preservator.hom.app (op (daggerObj X))) ∧
      (∀ X : C, daggerMap (daggerMap (α.app X)) ≫ daggerMap (G.preservator.hom.app (op X)) ≫
        daggerMap (α.app (daggerObj X)) = daggerMap (F.preservator.hom.app (op X)))) ↔
      ∀ X : C, α.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
        daggerMap (α.app X) = F.preservator.hom.app (op X) :=
  achiralTrans_tether_iff α

/-- Remark 2.7(1) (`ACT2026-main.tex:280-281`): on strict dagger categories, an invertible achiral
transformation `α : F ⟹ G` between strict dagger functors is characterized by componentwise
unitarity `(α_X)⁻¹ = (α_X)†` (`DaggerCategory.IsUnitary (α_X)`). -/
theorem remark2_7_invertible_achiral_dagger_iff {C D : Type u} [DaggerCategory.{v} C]
    [DaggerCategory.{v} D] {F G : DaggerFunctor C D}
    (α : F.toFunctor ≅ G.toFunctor) :
    (∃ β : AchiralTrans F.toInvolutiveFunctor G.toInvolutiveFunctor, β.toNatTrans = α.hom) ↔
      ∀ X : C, DaggerCategory.IsUnitary (α.hom.app X) := by
  constructor
  · rintro ⟨β, hβ⟩ X
    have hisom : α.hom.app X ≫ (α.hom.app X)† = 𝟙 (F.toFunctor.obj X) := by
      rw [← hβ]
      exact achiralTrans_dagger_isometry β X
    have hinv : (α.hom.app X)† = (α.app X).inv := by
      apply (cancel_epi (α.hom.app X)).mp
      rw [hisom]
      exact ((α.app X).hom_inv_id).symm
    rw [DaggerCategory.isUnitary_iff]
    refine ⟨hisom, ?_⟩
    rw [hinv]
    exact (α.app X).inv_hom_id
  · intro hU
    exact ⟨AchiralTrans.ofDaggerIsometry α.hom
      (fun X ↦ ((DaggerCategory.isUnitary_iff (α.hom.app X)).mp (hU X)).1), rfl⟩

/-- Lemma 2.9 and Appendix A.1 (`ACT2026-main.tex:298-301, 820-834`): in any achiral involutive
category `C`, the involutor `ι : id C ⟹ doubleDaggerFunctor C` is an invertible achiral
transformation whose underlying natural transformation has components `(involutorIso X).hom`. -/
theorem lemma2_9_involutor_achiral_iso (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    (∀ X : C, (InvolutiveCategory.involutorTrans C).toNatTrans.app X = (involutorIso X).hom) ∧
      IsIso (C := InvolutiveFunctor C C) (InvolutiveCategory.involutorTrans C) :=
  ⟨fun _ ↦ rfl, InvolutiveCategory.isIso_involutorTrans C⟩

end Papers.arxiv_2603_27614
