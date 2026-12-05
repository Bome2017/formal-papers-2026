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

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.PlusConstruction
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Papers.arxiv_2609_06428.Normality

import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The Hypoabelianisation Example in the 2-Category `LAdjCat`

This module formalizes the group-theoretic hypoabelianisation example from Section 3 of
Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`,
`\label{Ex Hypoabelianisation}`), demonstrating that the two universal properties in the definition
of a short 2-exact sequence (`IsShortTwoExact`) are independent: a 2-epimorphism in a strict
2-category with a strong bizero object can admit a 2-kernel without being a 2-cokernel of that
2-kernel.

## Main declarations

- `CategoryTheory.LAdjCat`: the strict 2-category of pointed finitely cocomplete categories,
  left-adjoint functors, and natural transformations, equipped with `Bicategory`,
  `Bicategory.Strict`, `IsStrongBizero punitObj`, and `HasStrongBizero`.
- `CategoryTheory.LAdjCat.isTwoEpi_of_reflective`: every reflector onto a reflective subcategory
  gives a 2-epimorphism in `LAdjCat`.
- `CategoryTheory.LAdjCat.grpObj`, `CategoryTheory.LAdjCat.commGrpObj`,
  `CategoryTheory.LAdjCat.perfObj`, `CategoryTheory.LAdjCat.hypAbObj`,
  `CategoryTheory.LAdjCat.nilTwoObj`: the objects `Grp`, `Ab`, `Perf`, `HypAb`, and `Nil₂` of
  `LAdjCat`.
- `CategoryTheory.LAdjCat.abelianizeHom`, `CategoryTheory.LAdjCat.perfInclHom`,
  `CategoryTheory.LAdjCat.hypoabelianizeHom`, `CategoryTheory.LAdjCat.nilTwoHom`,
  `CategoryTheory.LAdjCat.hypAbToAbHom`: the 1-morphisms `ab : Grp ⟶ Ab`, `κ : Perf ⟶ Grp`,
  `h : Grp ⟶ HypAb`, `F : Grp ⟶ Nil₂`, and the comparison `HypAb ⟶ Ab` in `LAdjCat`.
- `CategoryTheory.LAdjCat.isTwoEpi_abelianizeHom`,
  `CategoryTheory.LAdjCat.isTwoKernel_perfInclHom_abelianizeHom`: `ab` is a 2-epimorphism and
  `κ : Perf ⟶ Grp` is its 2-kernel in `LAdjCat`.
- `CategoryTheory.LAdjCat.not_isTwoCokernel_perfInclHom_abelianizeHom`,
  `CategoryTheory.LAdjCat.not_isShortTwoExact_perfInclHom_abelianizeHom`: `ab` is *not* a
  2-cokernel of `κ` (witnessed via `F : Grp ⟶ Nil₂` separating the rank-two free group from
  `ℤ × ℤ`), so `(κ, ab)` is *not* a short 2-exact sequence.
- `CategoryTheory.LAdjCat.isShortTwoExact_perfInclHom_hypoabelianizeHom`: the hypoabelianisation
  `h : Grp ⟶ HypAb` is a 2-cokernel of `κ`, forming a genuine short 2-exact sequence
  `0 → Perf → Grp → HypAb → 0`, and `ab` factors through `h` via `hypAbToAbHom : HypAb ⟶ Ab`,
  which is not an internal equivalence (`not_isEquivalence_hypAbToAbHom`).

## Source correspondence

Compiled source: `snake.tex` (`arXiv:2609.06428v1`, Section 3,
`\label{Ex Hypoabelianisation}`).

- `\label{Ex Hypoabelianisation}`: `LAdjCat`, `LAdjCat.isStrongBizero_punitObj`,
  `LAdjCat.instHasStrongBizero`, `LAdjCat.isTwoEpi_of_reflective`,
  `LAdjCat.isTwoEpi_abelianizeHom`, `LAdjCat.isTwoKernel_perfInclHom_abelianizeHom`,
  `LAdjCat.not_isTwoCokernel_perfInclHom_abelianizeHom`,
  `LAdjCat.not_isShortTwoExact_perfInclHom_abelianizeHom`,
  `LAdjCat.isTwoCokernel_perfInclHom_hypoabelianizeHom`,
  `LAdjCat.isShortTwoExact_perfInclHom_hypoabelianizeHom`,
  `LAdjCat.abelianizeHomIsoCompHypAbToAbHom`, `LAdjCat.not_isEquivalence_hypAbToAbHom`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory CategoryTheory.Limits Subgroup
open scoped commutatorElement

universe v u

/-! ### 1. The Strict 2-Category `LAdjCat` of Pointed Finitely Cocomplete Categories -/

/-- Bundled pointed finitely cocomplete categories forming the objects of the strict 2-category
`LAdjCat.{v, u}` (`\LAdj` in the source paper), whose 1-morphisms are left-adjoint functors and
whose 2-morphisms are natural transformations. -/
structure LAdjCat.{v₁, u₁} where
  /-- Construct an object of `LAdjCat` from a pointed finitely cocomplete category. -/
  of ::
  /-- The underlying category carrier. -/
  carrier : Type u₁
  [instCategory : Category.{v₁} carrier]
  [instHasZeroObject : HasZeroObject carrier]
  [instHasFiniteColimits : HasFiniteColimits carrier]

attribute [scoped instance] LAdjCat.instCategory LAdjCat.instHasZeroObject
  LAdjCat.instHasFiniteColimits

namespace LAdjCat

instance : CoeSort LAdjCat.{v, u} (Type u) := ⟨LAdjCat.carrier⟩

@[simp]
theorem coe_of (C : Type u) [Category.{v} C] [HasZeroObject C] [HasFiniteColimits C] :
    ↥(LAdjCat.of C) = C := rfl

/-- A 1-morphism in `LAdjCat.{v, u}` is a functor equipped with `[Functor.IsLeftAdjoint]`. -/
structure Hom (A B : LAdjCat.{v, u}) where
  /-- Construct a 1-morphism in `LAdjCat` from a left-adjoint functor. -/
  ofFunctor ::
  /-- The underlying functor `A ⥤ B`. -/
  toFunctor : A ⥤ B
  [instIsLeftAdjoint : toFunctor.IsLeftAdjoint]

attribute [scoped instance] Hom.instIsLeftAdjoint

/-- Identity and composition of left-adjoint functors in `LAdjCat`. -/
instance instCategoryStruct : CategoryStruct.{max v u} LAdjCat.{v, u} where
  Hom := Hom
  id A := ⟨𝟭 A⟩
  comp f g :=
    have : (f.toFunctor ⋙ g.toFunctor).IsLeftAdjoint :=
      ((Adjunction.ofIsLeftAdjoint f.toFunctor).comp
        (Adjunction.ofIsLeftAdjoint g.toFunctor)).isLeftAdjoint
    ⟨f.toFunctor ⋙ g.toFunctor⟩

@[ext]
theorem Hom.ext {A B : LAdjCat.{v, u}} {f g : A ⟶ B} (h : f.toFunctor = g.toFunctor) : f = g := by
  cases f; cases g; cases h; rfl

@[simp]
theorem id_toFunctor (A : LAdjCat.{v, u}) : Hom.toFunctor (𝟙 A : A ⟶ A) = 𝟭 A := rfl

@[simp]
theorem comp_toFunctor {A B C : LAdjCat.{v, u}} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toFunctor (f ≫ g) = f.toFunctor ⋙ g.toFunctor := rfl

/-- A 2-morphism in `LAdjCat` is a natural transformation between the underlying functors. -/
structure Hom₂ {A B : LAdjCat.{v, u}} (f g : A ⟶ B) where
  /-- Construct a 2-morphism in `LAdjCat` from a natural transformation. -/
  ofNatTrans ::
  /-- The underlying natural transformation. -/
  toNatTrans : f.toFunctor ⟶ g.toFunctor

instance instHomCategory (A B : LAdjCat.{v, u}) : Category.{max v u} (A ⟶ B) where
  Hom := Hom₂
  id f := Hom₂.ofNatTrans (𝟙 f.toFunctor)
  comp η θ := Hom₂.ofNatTrans (η.toNatTrans ≫ θ.toNatTrans)
  id_comp η := by cases η; simp
  comp_id η := by cases η; simp
  assoc η θ ξ := by cases η; cases θ; cases ξ; simp

@[ext]
theorem Hom₂.ext {A B : LAdjCat.{v, u}} {f g : A ⟶ B} {η θ : f ⟶ g}
    (h : η.toNatTrans = θ.toNatTrans) : η = θ := by
  cases η; cases θ; cases h; rfl

@[simp]
theorem Hom₂.id_toNatTrans {A B : LAdjCat.{v, u}} (f : A ⟶ B) :
    Hom₂.toNatTrans (𝟙 f : f ⟶ f) = 𝟙 f.toFunctor := rfl

@[simp]
theorem Hom₂.comp_toNatTrans {A B : LAdjCat.{v, u}} {f g h : A ⟶ B} (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.toNatTrans (η ≫ θ) = η.toNatTrans ≫ θ.toNatTrans := rfl

/-- Convert a natural isomorphism `f.toFunctor ≅ g.toFunctor` into a 2-isomorphism `f ≅ g` in
`LAdjCat`. -/
@[simps]
def Hom.isoMk {A B : LAdjCat.{v, u}} {f g : A ⟶ B} (e : f.toFunctor ≅ g.toFunctor) : f ≅ g where
  hom := Hom₂.ofNatTrans e.hom
  inv := Hom₂.ofNatTrans e.inv
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- Extract the underlying natural isomorphism `f.toFunctor ≅ g.toFunctor` from a 2-isomorphism
`f ≅ g` in `LAdjCat`. -/
@[simps]
def Hom.toNatIso {A B : LAdjCat.{v, u}} {f g : A ⟶ B} (e : f ≅ g) :
    f.toFunctor ≅ g.toFunctor where
  hom := e.hom.toNatTrans
  inv := e.inv.toNatTrans
  hom_inv_id := congrArg Hom₂.toNatTrans e.hom_inv_id
  inv_hom_id := congrArg Hom₂.toNatTrans e.inv_hom_id

/-- Strict bicategory structure on `LAdjCat.{v, u}`. -/
instance instBicategory : Bicategory.{max v u, max v u} LAdjCat.{v, u} where
  homCategory := instHomCategory
  whiskerLeft f _ _ η := Hom₂.ofNatTrans (Functor.whiskerLeft f.toFunctor η.toNatTrans)
  whiskerRight η h := Hom₂.ofNatTrans (Functor.whiskerRight η.toNatTrans h.toFunctor)
  associator f g h := Hom.isoMk (Functor.associator f.toFunctor g.toFunctor h.toFunctor)
  leftUnitor f := Hom.isoMk (Functor.leftUnitor f.toFunctor)
  rightUnitor f := Hom.isoMk (Functor.rightUnitor f.toFunctor)
  whiskerLeft_id := by intros; apply Hom₂.ext; ext; simp
  whiskerLeft_comp := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerLeft := by intros; apply Hom₂.ext; ext; simp
  id_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_id := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_comp := by intros; apply Hom₂.ext; ext; simp
  whisker_assoc := by intros; apply Hom₂.ext; ext; simp
  whisker_exchange := by intros; apply Hom₂.ext; ext; simp
  pentagon := by intros; apply Hom₂.ext; ext; simp
  triangle := by intros; apply Hom₂.ext; ext; simp

@[simp]
theorem whiskerLeft_toNatTrans {A B C : LAdjCat.{v, u}} (f : A ⟶ B) {g h : B ⟶ C} (η : g ⟶ h) :
    Hom₂.toNatTrans (f ◁ η) = Functor.whiskerLeft f.toFunctor η.toNatTrans := rfl

@[simp]
theorem whiskerRight_toNatTrans {A B C : LAdjCat.{v, u}} {f g : A ⟶ B} (η : f ⟶ g) (h : B ⟶ C) :
    Hom₂.toNatTrans (η ▷ h) = Functor.whiskerRight η.toNatTrans h.toFunctor := rfl

/-- `LAdjCat.{v, u}` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict LAdjCat.{v, u} where
  id_comp f := Hom.ext (Functor.id_comp f.toFunctor)
  comp_id f := Hom.ext (Functor.comp_id f.toFunctor)
  assoc f g h := Hom.ext (Functor.assoc f.toFunctor g.toFunctor h.toFunctor)
  leftUnitor_eqToIso f := by cases f; ext; rfl
  rightUnitor_eqToIso f := by cases f; ext; rfl
  associator_eqToIso f g h := by cases f; cases g; cases h; ext; rfl

/-! ### 2. Strong Bizero Object and Essential Nullity in `LAdjCat` -/

section StrongBizero

/-- The one-object one-morphism category with objects in `Type u` and morphisms in `Type v`. -/
def PUnitCat.{u₁} : Type u₁ := PUnit.{u₁ + 1}

instance instCategoryPUnitCat : Category.{v, u} PUnitCat.{u} where
  Hom _ _ := ULift.{v} PUnit.{1}
  id _ := ⟨PUnit.unit⟩
  comp _ _ := ⟨PUnit.unit⟩

/-- The unique object of `PUnitCat`. -/
def punitPt : PUnitCat.{u} := PUnit.unit

instance instSubsingletonPUnitCat : Subsingleton PUnitCat.{u} :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

instance instSubsingletonPUnitCatHom (X Y : PUnitCat.{u}) : Subsingleton (X ⟶ Y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- `punitPt` is a zero object of `PUnitCat`. -/
theorem isZero_punitPt : @IsZero PUnitCat.{u} instCategoryPUnitCat.{v, u} punitPt.{u} where
  unique_to _ := ⟨{ default := ⟨PUnit.unit⟩, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩
  unique_from _ := ⟨{ default := ⟨PUnit.unit⟩, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩

instance instHasZeroObjectPUnitCat : @HasZeroObject PUnitCat.{u} instCategoryPUnitCat.{v, u} :=
  ⟨⟨punitPt.{u}, isZero_punitPt.{v, u}⟩⟩

instance instHasFiniteColimitsPUnitCat :
    @HasFiniteColimits PUnitCat.{u} instCategoryPUnitCat.{v, u} := by
  let _ : Category.{v, u} PUnitCat.{u} := instCategoryPUnitCat.{v, u}
  have : HasBinaryCoproducts PUnitCat.{u} := by
    have : ∀ {X Y : PUnitCat.{u}}, HasColimit (pair X Y) := fun {X Y} ↦
      ⟨⟨⟨BinaryCofan.mk (P := punitPt.{u}) ⟨PUnit.unit⟩ ⟨PUnit.unit⟩,
        BinaryCofan.IsColimit.mk _ (fun _ _ ↦ ⟨PUnit.unit⟩)
          (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩⟩
    exact hasBinaryCoproducts_of_hasColimit_pair _
  have : HasInitial PUnitCat.{u} := (isZero_punitPt.{v, u}).isInitial.hasInitial
  have : HasFiniteCoproducts PUnitCat.{u} := hasFiniteCoproducts_of_has_binary_and_initial
  have : HasCoequalizers PUnitCat.{u} := by
    have : ∀ {X Y : PUnitCat.{u}} {f g : X ⟶ Y}, HasColimit (parallelPair f g) :=
      fun {X Y f g} ↦ ⟨⟨⟨Cofork.ofπ (P := punitPt.{u}) ⟨PUnit.unit⟩ (Subsingleton.elim _ _),
        Cofork.IsColimit.mk _ (fun _ ↦ ⟨PUnit.unit⟩) (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ ↦ Subsingleton.elim _ _)⟩⟩⟩
    exact hasCoequalizers_of_hasColimit_parallelPair _
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- The trivial category `PUnitCat` as an object of `LAdjCat.{v, u}`. -/
@[reducible] def punitObj : LAdjCat.{v, u} :=
  @LAdjCat.of PUnitCat.{u} instCategoryPUnitCat.{v, u} instHasZeroObjectPUnitCat.{v, u}
    instHasFiniteColimitsPUnitCat.{v, u}

/-- The unique functor from `A` to `punitObj` is a left adjoint (its right adjoint is the constant
functor at a zero object of `A`). -/
noncomputable def toPUnitHom (A : LAdjCat.{v, u}) : A ⟶ punitObj.{v, u} := by
  let Z : A := Classical.choose (HasZeroObject.zero (C := A))
  have hZ : IsZero Z := Classical.choose_spec (HasZeroObject.zero (C := A))
  let L : A ⥤ punitObj.{v, u} := (Functor.const A).obj punitPt.{u}
  let R : punitObj.{v, u} ⥤ A := (Functor.const _).obj Z
  have hadj : CategoryTheory.Adjunction L R := Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦
        { toFun := fun _ ↦ hZ.from_ X
          invFun := fun _ ↦ ULift.up PUnit.unit
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ hZ.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ hZ.eq_of_tgt _ _ }
  have : L.IsLeftAdjoint := hadj.isLeftAdjoint
  exact Hom.ofFunctor L

/-- The constant functor from `punitObj` at a zero object of `A` is a left adjoint (its right
adjoint is the constant functor to `punitObj`). -/
noncomputable def fromPUnitHom (A : LAdjCat.{v, u}) : punitObj.{v, u} ⟶ A := by
  let Z : A := Classical.choose (HasZeroObject.zero (C := A))
  have hZ : IsZero Z := Classical.choose_spec (HasZeroObject.zero (C := A))
  let L : punitObj.{v, u} ⥤ A := (Functor.const _).obj Z
  let R : A ⥤ punitObj.{v, u} := (Functor.const A).obj punitPt.{u}
  have hadj : CategoryTheory.Adjunction L R := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun _ ↦ ULift.up PUnit.unit
          invFun := fun _ ↦ hZ.to_ Y
          left_inv := fun _ ↦ hZ.eq_of_src _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ hZ.eq_of_src _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }
  have : L.IsLeftAdjoint := hadj.isLeftAdjoint
  exact Hom.ofFunctor L

/-- Every left-adjoint functor preserves zero objects: if `Z` is a zero object in `A`, then
`f.toFunctor.obj Z` is a zero object in `B`. -/
theorem map_isZero {A B : LAdjCat.{v, u}} (f : A ⟶ B) {Z : A} (hZ : IsZero Z) :
    IsZero (f.toFunctor.obj Z) := by
  let rFun := f.toFunctor.rightAdjoint
  let adj := Adjunction.ofIsLeftAdjoint f.toFunctor
  have hinit : IsInitial (f.toFunctor.obj Z) :=
    IsInitial.ofUniqueHom (fun W ↦ (adj.homEquiv Z W).symm (hZ.to_ (rFun.obj W)))
      (fun W _ ↦ (adj.homEquiv Z W).injective (hZ.eq_of_src _ _))
  obtain ⟨ZB, hZB⟩ := HasZeroObject.zero (C := B)
  exact hZB.of_iso (hZB.isoIsInitial hinit).symm

/-- Any 1-morphism out of `punitObj` sends every object to a zero object. -/
theorem isZero_obj_punit {A : LAdjCat.{v, u}} (f : punitObj.{v, u} ⟶ A) (X : punitObj.{v, u}) :
    IsZero (f.toFunctor.obj X) := by
  have hX : X = punitPt.{u} := Subsingleton.elim _ _
  rw [hX]
  exact map_isZero f isZero_punitPt.{v, u}

/-- The trivial category `punitObj` is a strong bizero object of `LAdjCat.{v, u}`. -/
theorem isStrongBizero_punitObj : IsStrongBizero punitObj.{v, u} := by
  have hbiz : IsBizero punitObj.{v, u} := by
    rw [isBizero_iff_unique]
    intro A
    refine ⟨⟨⟨toPUnitHom A⟩, fun f g ↦ ?_⟩, ⟨⟨fromPUnitHom A⟩, fun f g ↦ ?_⟩⟩
    · refine ⟨{ default := Hom₂.ofNatTrans
                  { app := fun _ ↦ ULift.up PUnit.unit
                    naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
                uniq := fun _ ↦ Hom₂.ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)) }⟩
    · refine ⟨{ default := Hom₂.ofNatTrans
                  { app := fun X ↦ (isZero_obj_punit f X).to_ _
                    naturality := fun _ _ _ ↦ (isZero_obj_punit f _).eq_of_src _ _ }
                uniq := fun _ ↦ Hom₂.ext (NatTrans.ext (funext fun X ↦
                  (isZero_obj_punit f X).eq_of_src _ _)) }⟩
  refine ⟨hbiz, fun A C f g hf hg ↦ ?_⟩
  rcases hf with ⟨t₁, i₁, rfl⟩
  rcases hg with ⟨t₂, i₂, rfl⟩
  have hi₁ : ∀ X : A, IsZero ((t₁ ≫ i₁).toFunctor.obj X) :=
    fun X ↦ isZero_obj_punit i₁ (t₁.toFunctor.obj X)
  refine ⟨{ default := Hom₂.ofNatTrans
              { app := fun X ↦ (hi₁ X).to_ _
                naturality := fun _ _ _ ↦ (hi₁ _).eq_of_src _ _ }
            uniq := fun _ ↦ Hom₂.ext (NatTrans.ext (funext fun X ↦ (hi₁ X).eq_of_src _ _)) }⟩

/-- `LAdjCat.{v, u}` has a strong bizero object. -/
instance instHasStrongBizero : HasStrongBizero LAdjCat.{v, u} :=
  ⟨⟨punitObj.{v, u}, isStrongBizero_punitObj⟩⟩

/-- A 1-morphism `f : A ⟶ B` in `LAdjCat` is essentially null if and only if `f.toFunctor.obj X`
is a zero object of `B` for every `X : A`. -/
theorem isEssNull_iff_forall_isZero {A B : LAdjCat.{v, u}} (f : A ⟶ B) :
    IsEssNull f ↔ ∀ X : A, IsZero (f.toFunctor.obj X) := by
  rw [isEssNull_iff_exists_iso_factorsThrough isStrongBizero_punitObj.1]
  constructor
  · rintro ⟨n, ⟨t, i, rfl⟩, ⟨e⟩⟩ X
    exact (isZero_obj_punit i (t.toFunctor.obj X)).of_iso ((Hom.toNatIso e).app X)
  · intro hf
    let n : A ⟶ B := toPUnitHom A ≫ fromPUnitHom B
    have hn : ∀ X : A, IsZero (n.toFunctor.obj X) :=
      fun X ↦ isZero_obj_punit (fromPUnitHom B) ((toPUnitHom A).toFunctor.obj X)
    refine ⟨n, ⟨toPUnitHom A, fromPUnitHom B, rfl⟩, ⟨Hom.isoMk (NatIso.ofComponents
      (fun X ↦ (hf X).iso (hn X)) (fun _ ↦ (hn _).eq_of_tgt _ _))⟩⟩

end StrongBizero

/-! ### 3. Reflectors are 2-Epimorphisms in `LAdjCat` -/

section Reflectors

/-- Every reflector onto a reflective subcategory gives a 2-epimorphism in `LAdjCat`: if
`r : A ⟶ B` in `LAdjCat` is left adjoint to a fully faithful functor `i : B ⥤ A` via `adj : r ⊣ i`,
then `IsTwoEpi r`. -/
theorem isTwoEpi_of_reflective {A B : LAdjCat.{v, u}} (r : A ⟶ B) (i : B ⥤ A)
    [i.Full] [i.Faithful] (adj : CategoryTheory.Adjunction r.toFunctor i) : IsTwoEpi r := by
  have _ : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  intro Z u v lam
  let εIso : i ⋙ r.toFunctor ≅ 𝟭 B := asIso adj.counit
  let μNat : u.toFunctor ⟶ v.toFunctor :=
    { app := fun Y ↦ u.toFunctor.map (εIso.inv.app Y) ≫
        lam.toNatTrans.app (i.obj Y) ≫ v.toFunctor.map (εIso.hom.app Y)
      naturality := fun {Y₁ Y₂} g ↦ by
        simp only [Category.assoc]
        have h1 : g ≫ εIso.inv.app Y₂ = εIso.inv.app Y₁ ≫ r.toFunctor.map (i.map g) :=
          εIso.inv.naturality g
        have h2 : r.toFunctor.map (i.map g) ≫ εIso.hom.app Y₂ = εIso.hom.app Y₁ ≫ g :=
          εIso.hom.naturality g
        rw [← u.toFunctor.map_comp_assoc, h1, u.toFunctor.map_comp_assoc]
        have hlam := lam.toNatTrans.naturality (i.map g)
        change u.toFunctor.map (r.toFunctor.map (i.map g)) ≫ lam.toNatTrans.app (i.obj Y₂) =
          lam.toNatTrans.app (i.obj Y₁) ≫ v.toFunctor.map (r.toFunctor.map (i.map g)) at hlam
        rw [reassoc_of% hlam, ← v.toFunctor.map_comp, h2, v.toFunctor.map_comp] }
  refine ⟨Hom₂.ofNatTrans μNat, ?_, fun ν hν ↦ ?_⟩
  · refine Hom₂.ext (NatTrans.ext (funext fun X ↦ ?_))
    dsimp only [whiskerLeft_toNatTrans, Functor.whiskerLeft_app, μNat]
    have hεinv : εIso.inv.app (r.toFunctor.obj X) = r.toFunctor.map (adj.unit.app X) := by
      rw [← cancel_mono (εIso.hom.app (r.toFunctor.obj X)), Iso.inv_hom_id_app]
      exact (adj.left_triangle_components X).symm
    have hlam_nat := lam.toNatTrans.naturality (adj.unit.app X)
    change u.toFunctor.map (r.toFunctor.map (adj.unit.app X)) ≫
        lam.toNatTrans.app (i.obj (r.toFunctor.obj X)) =
      lam.toNatTrans.app X ≫ v.toFunctor.map (r.toFunctor.map (adj.unit.app X)) at hlam_nat
    rw [hεinv, reassoc_of% hlam_nat, ← v.toFunctor.map_comp]
    have htri : r.toFunctor.map (adj.unit.app X) ≫ εIso.hom.app (r.toFunctor.obj X) =
        𝟙 (r.toFunctor.obj X) :=
      adj.left_triangle_components X
    rw [htri]
    simp
  · refine Hom₂.ext (NatTrans.ext (funext fun Y ↦ ?_))
    have hν' := congrArg (fun ξ ↦ ξ.toNatTrans.app (i.obj Y)) hν
    dsimp only [whiskerLeft_toNatTrans, Functor.whiskerLeft_app] at hν'
    dsimp only [μNat]
    have hnat : u.toFunctor.map (εIso.inv.app Y) ≫
        ν.toNatTrans.app (r.toFunctor.obj (i.obj Y)) =
        ν.toNatTrans.app Y ≫ v.toFunctor.map (εIso.inv.app Y) :=
      ν.toNatTrans.naturality (εIso.inv.app Y)
    rw [← hν', reassoc_of% hnat, ← v.toFunctor.map_comp]
    have hinv_hom : εIso.inv.app Y ≫ εIso.hom.app Y = 𝟙 Y := Iso.inv_hom_id_app εIso Y
    rw [hinv_hom, v.toFunctor.map_id, Category.comp_id]

/-- General finite-colimit inheritance for any reflective full subcategory containing a zero object
of a finitely cocomplete category. -/
@[reducible]
noncomputable def ofReflectiveSubcategory {C : Type u} [Category.{v} C]
    [HasFiniteColimits C] (P : ObjectProperty C) [P.ContainsZero] [Reflective P.ι] :
    LAdjCat.{v, u} := by
  have : HasFiniteColimits P.FullSubcategory :=
    hasFiniteColimits_of_hasFiniteColimits_of_size.{v} P.FullSubcategory fun _ _ _ ↦
      hasColimitsOfShape_of_reflective P.ι
  exact LAdjCat.of P.FullSubcategory

/-- General finite-colimit inheritance for any coreflective full subcategory containing a zero
object of a finitely cocomplete category. -/
@[reducible]
noncomputable def ofCoreflectiveSubcategory {C : Type u} [Category.{v} C]
    [HasFiniteColimits C] (P : ObjectProperty C) [P.ContainsZero] [Coreflective P.ι] :
    LAdjCat.{v, u} := by
  have : HasFiniteColimits P.FullSubcategory :=
    hasFiniteColimits_of_hasFiniteColimits_of_size.{v} P.FullSubcategory fun _ _ _ ↦
      hasColimitsOfShape_of_coreflective P.ι
  exact LAdjCat.of P.FullSubcategory

end Reflectors

/-! ### 4. Concrete Group Categories and Adjunctions in `LAdjCat.{u, u + 1}` -/

noncomputable section GroupCategories

scoped instance instHasFiniteColimitsGrpCat : HasFiniteColimits GrpCat.{u} := by
  let _ := HasZeroObject.zero' GrpCat.{u}
  have : HasInitial GrpCat.{u} := (isZero_zero GrpCat.{u}).isInitial.hasInitial
  have : HasFiniteCoproducts GrpCat.{u} := hasFiniteCoproducts_of_has_binary_and_initial
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- The object `Grp` (`GrpCat.{u}`) in `LAdjCat.{u, u + 1}`. -/
@[reducible] def grpObj : LAdjCat.{u, u + 1} := LAdjCat.of GrpCat.{u}

/-- `CommGrpCat` is reflective in `GrpCat` via abelianisation `GrpCat.abelianize`. -/
scoped instance instReflectiveForgetCommGrp : Reflective (forget₂ CommGrpCat.{u} GrpCat.{u}) where
  L := GrpCat.abelianize
  adj := GrpCat.abelianizeAdj

scoped instance instHasFiniteColimitsCommGrpCat : HasFiniteColimits CommGrpCat.{u} :=
  hasFiniteColimits_of_hasFiniteColimits_of_size.{u} CommGrpCat.{u} fun _ _ _ ↦
    hasColimitsOfShape_of_reflective (forget₂ CommGrpCat.{u} GrpCat.{u})

/-- The object `Ab` (`CommGrpCat.{u}`) in `LAdjCat.{u, u + 1}`. -/
@[reducible] def commGrpObj : LAdjCat.{u, u + 1} := LAdjCat.of CommGrpCat.{u}

/-- The abelianisation 1-morphism `ab : Grp ⟶ Ab` in `LAdjCat.{u, u + 1}`. -/
def abelianizeHom : grpObj.{u} ⟶ commGrpObj.{u} :=
  have : GrpCat.abelianize.{u}.IsLeftAdjoint := GrpCat.abelianizeAdj.isLeftAdjoint
  Hom.ofFunctor GrpCat.abelianize.{u}

/-- `ab : Grp ⟶ Ab` is a 2-epimorphism in `LAdjCat.{u, u + 1}`. -/
theorem isTwoEpi_abelianizeHom : IsTwoEpi abelianizeHom.{u} :=
  isTwoEpi_of_reflective abelianizeHom.{u} (forget₂ CommGrpCat.{u} GrpCat.{u}) GrpCat.abelianizeAdj

/-! #### 4.1. Perfect Groups `Perf` and the Inclusion `κ : Perf ⟶ Grp` -/

/-- The object property on `GrpCat.{u}` singling out perfect groups (`G = [G, G]`). -/
def isPerfectProp : ObjectProperty GrpCat.{u} := fun G ↦ Group.IsPerfect G

instance : isPerfectProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {X _} e hX := by
    have : Group.IsPerfect X := hX
    exact Group.IsPerfect.ofSurjective (f := e.hom.hom)
      ((GrpCat.epi_iff_surjective e.hom).1 inferInstance)

instance : isPerfectProp.{u}.ContainsZero where
  exists_zero := ⟨GrpCat.of PUnit, GrpCat.isZero_of_subsingleton _,
    show Group.IsPerfect PUnit from inferInstance⟩

/-- The perfect radical functor `GrpCat.{u} ⥤ isPerfectProp.FullSubcategory`, sending `G` to
`Group.perfectRadical G`. -/
def perfectRadicalFunctor : GrpCat.{u} ⥤ isPerfectProp.{u}.FullSubcategory where
  obj G := ⟨GrpCat.of (Group.perfectRadical G), show Group.IsPerfect (Group.perfectRadical G) from
    inferInstance⟩
  map {G H} f := ObjectProperty.homMk (GrpCat.ofHom
    ((f.hom.comp (Group.perfectRadical G).subtype).codRestrict (Group.perfectRadical H)
      fun x ↦ Group.apply_mem_perfectRadical f.hom x.2))
  map_id _ := isPerfectProp.{u}.hom_ext (GrpCat.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := isPerfectProp.{u}.hom_ext (GrpCat.ext fun _ ↦ Subtype.ext rfl)

/-- The inclusion `isPerfectProp.ι : Perf ⥤ Grp` is left adjoint to the perfect radical functor
`G ↦ pG`. -/
def perfInclAdj : CategoryTheory.Adjunction isPerfectProp.{u}.ι perfectRadicalFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P G ↦
        { toFun := fun f ↦
            have _ : Group.IsPerfect (isPerfectProp.{u}.ι.obj P) := P.property
            have _ : Group.IsPerfect f.hom.range :=
              Group.IsPerfect.ofSurjective (f := f.hom.rangeRestrict) f.hom.rangeRestrict_surjective
            ObjectProperty.homMk (GrpCat.ofHom
              (f.hom.codRestrict (Group.perfectRadical G) fun x ↦
                Group.le_perfectRadical_of_isPerfect f.hom.range ⟨x, rfl⟩))
          invFun := fun g ↦ g.hom ≫ GrpCat.ofHom (Group.perfectRadical G).subtype
          left_inv := fun _ ↦ GrpCat.ext fun _ ↦ rfl
          right_inv := fun _ ↦ isPerfectProp.{u}.hom_ext (GrpCat.ext fun _ ↦ Subtype.ext rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦ GrpCat.ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦
        isPerfectProp.{u}.hom_ext (GrpCat.ext fun _ ↦ Subtype.ext rfl) }

instance : Coreflective isPerfectProp.{u}.ι where
  R := perfectRadicalFunctor.{u}
  adj := perfInclAdj.{u}

/-- The object `Perf` of perfect groups in `LAdjCat.{u, u + 1}`. -/
@[reducible] def perfObj : LAdjCat.{u, u + 1} := ofCoreflectiveSubcategory isPerfectProp.{u}

/-- The coreflective inclusion `κ : Perf ⟶ Grp` in `LAdjCat.{u, u + 1}`. -/
def perfInclHom : perfObj.{u} ⟶ grpObj.{u} :=
  have : isPerfectProp.{u}.ι.IsLeftAdjoint := perfInclAdj.{u}.isLeftAdjoint
  Hom.ofFunctor isPerfectProp.{u}.ι

/-- `κ : Perf ⟶ Grp` is a 2-monomorphism in `LAdjCat.{u, u + 1}`, being fully faithful on objects
and morphisms. -/
theorem isTwoMono_perfInclHom : IsTwoMono perfInclHom.{u} := by
  rw [isTwoMono_iff_forall_full_faithful]
  intro Z
  refine ⟨⟨fun {u v} lam ↦ ?_⟩, ⟨fun {u v μ₁ μ₂} h ↦ ?_⟩⟩
  · refine ⟨Hom₂.ofNatTrans
      { app := fun X ↦ ObjectProperty.homMk (lam.toNatTrans.app X)
        naturality := fun {_ _} m ↦ isPerfectProp.{u}.hom_ext (lam.toNatTrans.naturality m) }, ?_⟩
    exact Hom₂.ext (NatTrans.ext (funext fun _ ↦ rfl))
  · refine Hom₂.ext (NatTrans.ext (funext fun X ↦ isPerfectProp.{u}.hom_ext ?_))
    exact congrArg (fun ξ ↦ ξ.toNatTrans.app X) h

/-- A group `G` has trivial abelianisation if and only if `G` is perfect. -/
theorem isZero_abelianize_iff_isPerfect (G : GrpCat.{u}) :
    IsZero (GrpCat.abelianize.obj G) ↔ Group.IsPerfect G := by
  change IsZero (CommGrpCat.of (Group.Abelianization G)) ↔ Group.IsPerfect G
  rw [CommGrpCat.isZero_of_iff_subsingleton, Group.isPerfect_def]
  constructor
  · intro hsub
    rw [eq_top_iff]
    intro x _
    have h1 : Group.Abelianization.of x = (1 : Group.Abelianization G) := Subsingleton.elim _ _
    rwa [← MonoidHom.mem_ker, Group.Abelianization.ker_of] at h1
  · intro htop
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨ga, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) a
    obtain ⟨gb, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) b
    change Group.Abelianization.of ga = Group.Abelianization.of gb
    have hga : Group.Abelianization.of ga = 1 := by
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, htop]; trivial
    have hgb : Group.Abelianization.of gb = 1 := by
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, htop]; trivial
    rw [hga, hgb]

/-- `κ : Perf ⟶ Grp` is a 2-kernel of `ab : Grp ⟶ Ab` in `LAdjCat.{u, u + 1}`. -/
theorem isTwoKernel_perfInclHom_abelianizeHom :
    IsTwoKernel perfInclHom.{u} abelianizeHom.{u} := by
  rw [isTwoKernel_iff]
  refine ⟨?_, fun Z z hz ↦ ?_, isTwoMono_perfInclHom.{u}⟩
  · rw [isEssNull_iff_forall_isZero]
    intro P
    exact (isZero_abelianize_iff_isPerfect P.obj).2 P.property
  · have hz0 : ∀ X : Z, Group.IsPerfect (z.toFunctor.obj X) := fun X ↦
      (isZero_abelianize_iff_isPerfect _).1 ((isEssNull_iff_forall_isZero _).1 hz X)
    let wFun : Z ⥤ isPerfectProp.{u}.FullSubcategory := isPerfectProp.lift z.toFunctor hz0
    have : z.toFunctor.IsLeftAdjoint := Hom.instIsLeftAdjoint z
    let rz := Adjunction.ofIsLeftAdjoint z.toFunctor
    have hwAdj : CategoryTheory.Adjunction wFun (isPerfectProp.{u}.ι ⋙ z.toFunctor.rightAdjoint) :=
      Adjunction.mkOfHomEquiv
        { homEquiv := fun X P ↦
            { toFun := fun f ↦ (rz.homEquiv X P.obj) f.hom
              invFun := fun g ↦ ObjectProperty.homMk (X := wFun.obj X) (Y := P)
                ((rz.homEquiv X P.obj).symm g)
              left_inv := fun f ↦ isPerfectProp.{u}.hom_ext
                ((rz.homEquiv X P.obj).symm_apply_apply f.hom)
              right_inv := fun g ↦ (rz.homEquiv X P.obj).apply_symm_apply g }
          homEquiv_naturality_left_symm := fun f g ↦
            isPerfectProp.{u}.hom_ext (rz.homEquiv_naturality_left_symm f g)
          homEquiv_naturality_right := fun f g ↦
            rz.homEquiv_naturality_right f.hom g.hom }
    have : wFun.IsLeftAdjoint := hwAdj.isLeftAdjoint
    let w : Z ⟶ perfObj.{u} := Hom.ofFunctor wFun
    exact ⟨w, ⟨Hom.isoMk (isPerfectProp.liftCompιIso z.toFunctor hz0).symm⟩⟩

/-! #### 4.2. Nilpotent Groups of Class at Most Two (`Nil₂`) and Failure of `IsTwoCokernel` -/

/-- A group `G` has nilpotency class at most two if its third lower central series term
`γ₃(G) = (⊤ : Subgroup G).lowerCentralSeries 2` is trivial. -/
def isNilTwoProp : ObjectProperty GrpCat.{u} :=
  fun G ↦ (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥

instance : isNilTwoProp.{u}.ContainsZero where
  exists_zero := ⟨GrpCat.of PUnit, GrpCat.isZero_of_subsingleton _, Subsingleton.elim _ _⟩

/-- Every group homomorphism into a group of nilpotency class at most two kills `γ₃(G)`. -/
theorem map_lowerCentralSeries_two_eq_bot_of_isNilTwo {G H : GrpCat.{u}} (f : G ⟶ H)
    (hH : isNilTwoProp H) : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ f.hom.ker := by
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries]
  exact eq_bot_iff.2 ((Subgroup.lowerCentralSeries_mono 2 le_top).trans_eq hH)

/-- The reflector `F : GrpCat.{u} ⥤ Nil₂` sending `G` to `G / γ₃(G)`. -/
def nilTwoReflector : GrpCat.{u} ⥤ isNilTwoProp.{u}.FullSubcategory where
  obj G :=
    ⟨GrpCat.of (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 2), by
      change (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 2)).lowerCentralSeries 2 = ⊥
      have hsurj := QuotientGroup.mk'_surjective ((⊤ : Subgroup G).lowerCentralSeries 2)
      have htop : (⊤ : Subgroup G).map
          (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)) = ⊤ := by
        rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top_of_surjective _ hsurj]
      rw [← htop, ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']⟩
  map {G H} f := ObjectProperty.homMk (GrpCat.ofHom
    (QuotientGroup.lift ((⊤ : Subgroup G).lowerCentralSeries 2)
      ((QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries 2)).comp f.hom)
      (by
        rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← Subgroup.map_le_iff_le_comap,
          Subgroup.map_lowerCentralSeries]
        exact Subgroup.lowerCentralSeries_mono 2 le_top)))
  map_id _ := isNilTwoProp.{u}.hom_ext
    (GrpCat.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)
  map_comp _ _ := isNilTwoProp.{u}.hom_ext
    (GrpCat.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)

/-- The reflector adjunction `nilTwoReflector ⊣ isNilTwoProp.ι`. -/
def nilTwoAdj : CategoryTheory.Adjunction nilTwoReflector.{u} isNilTwoProp.{u}.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G N ↦
        { toFun := fun f ↦ GrpCat.ofHom (QuotientGroup.mk' _) ≫ f.hom
          invFun := fun g ↦ ObjectProperty.homMk (X := nilTwoReflector.obj G) (Y := N)
            (GrpCat.ofHom (QuotientGroup.lift ((⊤ : Subgroup G).lowerCentralSeries 2) g.hom
              (map_lowerCentralSeries_two_eq_bot_of_isNilTwo g N.property)))
          left_inv := fun _ ↦ isNilTwoProp.{u}.hom_ext
            (GrpCat.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)
          right_inv := fun _ ↦ GrpCat.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        isNilTwoProp.{u}.hom_ext (GrpCat.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ GrpCat.ext fun _ ↦ rfl }

instance : Reflective isNilTwoProp.{u}.ι where
  L := nilTwoReflector.{u}
  adj := nilTwoAdj.{u}

/-- The object `Nil₂` of groups of nilpotency class at most two in `LAdjCat.{u, u + 1}`. -/
@[reducible] def nilTwoObj : LAdjCat.{u, u + 1} := ofReflectiveSubcategory isNilTwoProp.{u}

/-- The reflector 1-morphism `F : Grp ⟶ Nil₂` (`G ↦ G / γ₃(G)`) in `LAdjCat.{u, u + 1}`. -/
def nilTwoHom : grpObj.{u} ⟶ nilTwoObj.{u} :=
  have : nilTwoReflector.{u}.IsLeftAdjoint := nilTwoAdj.{u}.isLeftAdjoint
  Hom.ofFunctor nilTwoReflector.{u}

/-- Every perfect group coincides with every term of its lower central series, so `κ ≫ F` is
essentially null in `LAdjCat.{u, u + 1}`. -/
theorem isEssNull_perfInclHom_comp_nilTwoHom :
    IsEssNull (perfInclHom.{u} ≫ nilTwoHom.{u}) := by
  rw [isEssNull_iff_forall_isZero]
  intro P
  have : Group.IsPerfect P.obj := P.property
  have hγ : (⊤ : Subgroup P.obj).lowerCentralSeries 2 = ⊤ :=
    Group.IsPerfect.lowerCentralSeries_eq_top (⊤ : Subgroup P.obj) 2
  have hsub : Subsingleton (P.obj ⧸ (⊤ : Subgroup P.obj).lowerCentralSeries 2) := by
    rw [hγ]; exact QuotientGroup.subsingleton_quotient_top
  exact IsZero.of_full_of_faithful_of_isZero isNilTwoProp.ι _
    (@GrpCat.isZero_of_subsingleton _ hsub)

/-- The free group of rank two (`FreeGroup (ULift Bool)`) and its abelianisation
`Abelianization (FreeGroup (ULift Bool))` (`≅ ℤ × ℤ`) have isomorphic abelianisations in
`CommGrpCat.{u}`. -/
noncomputable def abelianizeFreeTwoIsoAbelianization :
    GrpCat.abelianize.obj (GrpCat.of (FreeGroup (ULift.{u} Bool))) ≅
      GrpCat.abelianize.obj (GrpCat.of (Group.Abelianization (FreeGroup (ULift.{u} Bool)))) := by
  let A := Group.Abelianization (FreeGroup (ULift.{u} Bool))
  let π : Group.Abelianization A →* A := Group.Abelianization.lift (MonoidHom.id A)
  let ι : A →* Group.Abelianization A := Group.Abelianization.of
  let eqv : Group.Abelianization A ≃* A :=
    MonoidHom.toMulEquiv π ι (Group.Abelianization.hom_ext _ _ rfl) rfl
  exact MulEquiv.toCommGrpIso eqv.symm

/-- The free nilpotent group of class two and rank two `(FreeGroup (ULift Bool)) / γ₃` is not
commutative (detected by mapping onto the dihedral group `DihedralGroup 4` of order 8, which has
nilpotency class two and is non-abelian). -/
theorem not_isMulCommutative_nilTwo_freeTwo :
    ¬ IsMulCommutative (FreeGroup (ULift.{u} Bool) ⧸
      (⊤ : Subgroup (FreeGroup (ULift.{u} Bool))).lowerCentralSeries 2) := by
  intro hcomm
  let D := DihedralGroup 4
  have htwo_zmod4 : ∀ k : ZMod 4, DihedralGroup.r (2 * k) ∈
      Subgroup.closure ({DihedralGroup.r (2 : ZMod 4)} : Set D) := by
    intro k
    fin_cases k
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure rfl
    · change DihedralGroup.r 0 ∈ _; exact Subgroup.one_mem _
    · change DihedralGroup.r 2 ∈ _; exact Subgroup.subset_closure rfl
  have hD_nil2 : (⊤ : Subgroup D).lowerCentralSeries 2 = ⊥ := by
    have hcomm_le : (⊤ : Subgroup D).lowerCentralSeries 1 ≤
        Subgroup.closure ({DihedralGroup.r (2 : ZMod 4)} : Set D) := by
      rw [Subgroup.top_lowerCentralSeries_one, commutator_def, Subgroup.commutator_le]
      rintro g - h -
      rcases g with i | i <;> rcases h with j | j
      · have heq : ⁅DihedralGroup.r i, DihedralGroup.r j⁆ = 1 := by
          simp [commutatorElement_def]
        rw [heq]; exact Subgroup.one_mem _
      · have heq : ⁅DihedralGroup.r i, DihedralGroup.sr j⁆ = DihedralGroup.r (2 * i) := by
          simp [commutatorElement_def]; ring_nf
        rw [heq]; exact htwo_zmod4 i
      · have heq : ⁅DihedralGroup.sr i, DihedralGroup.r j⁆ = DihedralGroup.r (2 * (-j)) := by
          simp [commutatorElement_def]; ring_nf
        rw [heq]; exact htwo_zmod4 (-j)
      · have heq : ⁅DihedralGroup.sr i, DihedralGroup.sr j⁆ = DihedralGroup.r (2 * (j - i)) := by
          simp [commutatorElement_def]; ring_nf
        rw [heq]; exact htwo_zmod4 (j - i)
    rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono hcomm_le le_rfl).trans ?_
    rw [Subgroup.commutator_le]
    intro x hx y _
    have hx' : x = 1 ∨ x = DihedralGroup.r 2 := by
      refine Subgroup.closure_induction (p := fun z _ ↦ z = 1 ∨ z = DihedralGroup.r 2) ?_
        (Or.inl rfl) (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx
      · intro z hz; exact Or.inr hz
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · left
          change DihedralGroup.r (2 + 2) = DihedralGroup.r 0
          exact congrArg DihedralGroup.r (by decide : (2 + 2 : ZMod 4) = 0)
      · rcases ha with rfl | rfl
        · exact Or.inl inv_one
        · right
          change DihedralGroup.r (-2) = DihedralGroup.r 2
          exact congrArg DihedralGroup.r (by decide : (-2 : ZMod 4) = 2)
    rcases hx' with rfl | rfl
    · simp [commutatorElement_def]
    · rcases y with j | j
      · have heq : ⁅DihedralGroup.r (2 : ZMod 4), DihedralGroup.r j⁆ = 1 := by
          simp [commutatorElement_def]
        rw [heq]; exact Subgroup.one_mem _
      · have heq : ⁅DihedralGroup.r (2 : ZMod 4), DihedralGroup.sr j⁆ = DihedralGroup.r 0 := by
          fin_cases j <;> decide
        rw [heq]; exact Subgroup.one_mem _
  let π : FreeGroup (ULift.{u} Bool) →* D :=
    FreeGroup.lift fun b ↦ if b.down then DihedralGroup.r 1 else DihedralGroup.sr 0
  have hker : (⊤ : Subgroup (FreeGroup (ULift.{u} Bool))).lowerCentralSeries 2 ≤ π.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries]
    exact eq_bot_iff.2 ((Subgroup.lowerCentralSeries_mono 2 le_top).trans_eq hD_nil2)
  let πbar := QuotientGroup.lift _ π hker
  let g₁ : FreeGroup (ULift.{u} Bool) ⧸
      (⊤ : Subgroup (FreeGroup (ULift.{u} Bool))).lowerCentralSeries 2 :=
    QuotientGroup.mk (FreeGroup.of ⟨true⟩)
  let g₂ : FreeGroup (ULift.{u} Bool) ⧸
      (⊤ : Subgroup (FreeGroup (ULift.{u} Bool))).lowerCentralSeries 2 :=
    QuotientGroup.mk (FreeGroup.of ⟨false⟩)
  have hmul : g₁ * g₂ = g₂ * g₁ := hcomm.is_comm.comm g₁ g₂
  have hcomm_bar : πbar (g₁ * g₂) = πbar (g₂ * g₁) := congrArg πbar hmul
  have hlhs : πbar (g₁ * g₂) = DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 := by
    rw [map_mul]; rfl
  have hrhs : πbar (g₂ * g₁) = DihedralGroup.sr 0 * DihedralGroup.r (1 : ZMod 4) := by
    rw [map_mul]; rfl
  rw [hlhs, hrhs] at hcomm_bar
  have hne : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r (1 : ZMod 4) := by decide
  exact hne hcomm_bar

/-- The abelianisation `ab : Grp ⟶ Ab` is *not* a 2-cokernel of its 2-kernel `κ : Perf ⟶ Grp` in
`LAdjCat.{u, u + 1}`. -/
theorem not_isTwoCokernel_perfInclHom_abelianizeHom :
    ¬ IsTwoCokernel perfInclHom.{u} abelianizeHom.{u} := by
  intro hcok
  obtain ⟨U, ⟨e⟩⟩ := hcok.exists_factor nilTwoHom.{u} isEssNull_perfInclHom_comp_nilTwoHom.{u}
  let F2 : GrpCat.{u} := GrpCat.of (FreeGroup (ULift.{u} Bool))
  let Z2 : GrpCat.{u} := GrpCat.of (Group.Abelianization (FreeGroup (ULift.{u} Bool)))
  let isoNil : (nilTwoReflector.{u}.obj F2).obj ≅ (nilTwoReflector.{u}.obj Z2).obj :=
    isNilTwoProp.ι.mapIso (((Hom.toNatIso e).app F2) ≪≫
      U.toFunctor.mapIso abelianizeFreeTwoIsoAbelianization.{u} ≪≫
      ((Hom.toNatIso e).app Z2).symm)
  let mulEqv : (F2 ⧸ (⊤ : Subgroup F2).lowerCentralSeries 2) ≃*
      (Z2 ⧸ (⊤ : Subgroup Z2).lowerCentralSeries 2) := isoNil.groupIsoToMulEquiv
  have hZ2_comm : IsMulCommutative (Z2 ⧸ (⊤ : Subgroup Z2).lowerCentralSeries 2) := inferInstance
  have hcomm_F2 : IsMulCommutative (F2 ⧸ (⊤ : Subgroup F2).lowerCentralSeries 2) :=
    ⟨⟨fun a b ↦ mulEqv.injective (by
      rw [map_mul, map_mul]
      exact hZ2_comm.is_comm.comm _ _)⟩⟩
  exact not_isMulCommutative_nilTwo_freeTwo.{u} hcomm_F2

/-- Consequently, `(κ, ab)` is *not* a short 2-exact sequence in `LAdjCat.{u, u + 1}`, even though
`κ` is a 2-kernel of `ab` and `ab` is a 2-epimorphism. -/
theorem not_isShortTwoExact_perfInclHom_abelianizeHom :
    ¬ IsShortTwoExact perfInclHom.{u} abelianizeHom.{u} :=
  fun h ↦ not_isTwoCokernel_perfInclHom_abelianizeHom.{u} h.2

/-! #### 4.3. Hypoabelianisation `h : Grp ⟶ HypAb` and the Genuine Short 2-Exact Sequence -/

/-- The object property on `GrpCat.{u}` singling out hypoabelian groups (`Group.IsHypoabelian G`,
i.e., `Group.perfectRadical G = ⊥`). -/
def isHypoabelianProp : ObjectProperty GrpCat.{u} := fun G ↦ Group.IsHypoabelian G

instance : isHypoabelianProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hX := (MulEquiv.isHypoabelian_iff e.groupIsoToMulEquiv).1 hX

instance : isHypoabelianProp.{u}.ContainsZero where
  exists_zero := ⟨GrpCat.of PUnit, GrpCat.isZero_of_subsingleton _,
    show Group.IsHypoabelian PUnit from inferInstance⟩

/-- The hypoabelianisation reflector `GrpCat.{u} ⥤ isHypoabelianProp.FullSubcategory`, sending `G`
to `Group.Hypoabelianization G = G / pG`. -/
def hypoabelianizeFunctor : GrpCat.{u} ⥤ isHypoabelianProp.{u}.FullSubcategory where
  obj G := ⟨GrpCat.of (Group.Hypoabelianization G),
    show Group.IsHypoabelian (Group.Hypoabelianization G) from inferInstance⟩
  map f := ObjectProperty.homMk (GrpCat.ofHom (Group.Hypoabelianization.map f.hom))
  map_id G := isHypoabelianProp.{u}.hom_ext (GrpCat.hom_ext (Group.Hypoabelianization.map_id G))
  map_comp f g := isHypoabelianProp.{u}.hom_ext
    (GrpCat.hom_ext (Group.Hypoabelianization.map_comp f.hom g.hom))

/-- The reflector adjunction `hypoabelianizeFunctor ⊣ isHypoabelianProp.ι`. -/
def hypoabelianizeAdj :
    CategoryTheory.Adjunction hypoabelianizeFunctor.{u} isHypoabelianProp.{u}.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G Q ↦
        { toFun := fun f ↦ GrpCat.ofHom (Group.toHypoabelianization G) ≫ f.hom
          invFun := fun g ↦
            let hQ : Group.IsHypoabelian (isHypoabelianProp.{u}.ι.obj Q) := Q.property
            ObjectProperty.homMk (X := hypoabelianizeFunctor.obj G) (Y := Q)
              (GrpCat.ofHom (@Group.Hypoabelianization.lift _ _ _ _ hQ g.hom))
          left_inv := fun f ↦ by
            let hQ : Group.IsHypoabelian (isHypoabelianProp.{u}.ι.obj Q) := Q.property
            refine isHypoabelianProp.{u}.hom_ext (GrpCat.ext fun q ↦ ?_)
            obtain ⟨x, rfl⟩ := Group.toHypoabelianization_surjective G q
            exact @Group.Hypoabelianization.lift_mk _ _ _ _ hQ
              (GrpCat.ofHom (Group.toHypoabelianization G) ≫ f.hom).hom x
          right_inv := fun g ↦ by
            have : Group.IsHypoabelian (isHypoabelianProp.{u}.ι.obj Q) := Q.property
            exact GrpCat.hom_ext (Group.Hypoabelianization.lift_comp_toHypoabelianization g.hom) }
      homEquiv_naturality_left_symm := fun {_ _ Q} f g ↦ by
        have : Group.IsHypoabelian (isHypoabelianProp.{u}.ι.obj Q) := Q.property
        refine isHypoabelianProp.{u}.hom_ext (GrpCat.hom_ext (Group.Hypoabelianization.hom_ext ?_))
        ext x
        change Group.Hypoabelianization.lift (g.hom.comp f.hom) (Group.toHypoabelianization _ x) =
          Group.Hypoabelianization.lift g.hom
            (Group.Hypoabelianization.map f.hom (Group.toHypoabelianization _ x))
        rw [Group.Hypoabelianization.lift_mk, Group.Hypoabelianization.map_mk,
          Group.Hypoabelianization.lift_mk, MonoidHom.comp_apply]
      homEquiv_naturality_right := fun _ _ ↦ GrpCat.ext fun _ ↦ rfl }

noncomputable instance : Reflective isHypoabelianProp.{u}.ι where
  L := hypoabelianizeFunctor.{u}
  adj := hypoabelianizeAdj.{u}

/-- The object `HypAb` of hypoabelian groups in `LAdjCat.{u, u + 1}`. -/
@[reducible] noncomputable def hypAbObj : LAdjCat.{u, u + 1} :=
  ofReflectiveSubcategory isHypoabelianProp.{u}

/-- The hypoabelianisation 1-morphism `h : Grp ⟶ HypAb` in `LAdjCat.{u, u + 1}`. -/
noncomputable def hypoabelianizeHom : grpObj.{u} ⟶ hypAbObj.{u} :=
  have : hypoabelianizeFunctor.{u}.IsLeftAdjoint := hypoabelianizeAdj.{u}.isLeftAdjoint
  Hom.ofFunctor hypoabelianizeFunctor.{u}

/-- `h : Grp ⟶ HypAb` is a 2-epimorphism in `LAdjCat.{u, u + 1}`. -/
theorem isTwoEpi_hypoabelianizeHom : IsTwoEpi hypoabelianizeHom.{u} :=
  isTwoEpi_of_reflective hypoabelianizeHom.{u} isHypoabelianProp.{u}.ι hypoabelianizeAdj.{u}

/-- In `GrpCat.{u}`, the quotient projection `G → G / pG` is a categorical cokernel of the
perfect-radical inclusion `pG → G`. -/
def isColimitHypoabelianizationCofork (G : GrpCat.{u}) :
    IsColimit (CokernelCofork.ofπ (Z := GrpCat.of (Group.Hypoabelianization G))
      (GrpCat.ofHom (Group.toHypoabelianization G))
      (by
        ext ⟨x, hx⟩
        change Group.toHypoabelianization G x = 1
        exact Group.toHypoabelianization_eq_one_iff.2 hx :
        GrpCat.ofHom (Group.perfectRadical G).subtype ≫
          GrpCat.ofHom (Group.toHypoabelianization G) = 0)) := by
  let hker : ∀ s : Cofork (GrpCat.ofHom (Group.perfectRadical G).subtype)
      (0 : GrpCat.of (Group.perfectRadical G) ⟶ G),
      Group.perfectRadical G ≤ s.π.hom.ker := fun s x hx ↦ by
    have hcond := ConcreteCategory.congr_hom s.condition ⟨x, hx⟩
    have h0 : (0 ≫ s.π : GrpCat.of (Group.perfectRadical G) ⟶ s.pt) ⟨x, hx⟩ = 1 := by
      rw [zero_comp]; rfl
    exact MonoidHom.mem_ker.2 (hcond.trans h0)
  exact Cofork.IsColimit.mk _
    (fun s ↦ GrpCat.ofHom ((QuotientGroup.lift (Group.perfectRadical G) s.π.hom (hker s)).comp
      (Group.Hypoabelianization.quotientMulEquiv G).toMonoidHom))
    (fun s ↦ GrpCat.ext fun g ↦ by
      change (QuotientGroup.lift (Group.perfectRadical G) s.π.hom (hker s))
        (Group.Hypoabelianization.quotientMulEquiv G (Group.toHypoabelianization G g)) = s.π g
      rw [Group.Hypoabelianization.quotientMulEquiv_apply]
      rfl)
    (fun s m hm ↦ GrpCat.ext fun q ↦ by
      obtain ⟨g, rfl⟩ := Group.toHypoabelianization_surjective G q
      refine (ConcreteCategory.congr_hom hm g).trans ?_
      change s.π g = (QuotientGroup.lift (Group.perfectRadical G) s.π.hom (hker s))
        (Group.Hypoabelianization.quotientMulEquiv G (Group.toHypoabelianization G g))
      rw [Group.Hypoabelianization.quotientMulEquiv_apply]
      rfl)

/-- `h : Grp ⟶ HypAb` is a 2-cokernel of `κ : Perf ⟶ Grp` in `LAdjCat.{u, u + 1}`. -/
theorem isTwoCokernel_perfInclHom_hypoabelianizeHom :
    IsTwoCokernel perfInclHom.{u} hypoabelianizeHom.{u} := by
  rw [isTwoCokernel_iff]
  refine ⟨?_, fun Z g hg ↦ ?_, isTwoEpi_hypoabelianizeHom.{u}⟩
  · rw [isEssNull_iff_forall_isZero]
    intro P
    have : Group.IsPerfect P.obj := P.property
    have hsub : Subsingleton (Group.Hypoabelianization P.obj) := by
      have eqv := Group.Hypoabelianization.quotientMulEquiv P.obj
      have hqsub : Subsingleton (P.obj ⧸ Group.perfectRadical P.obj) := by
        rw [Group.perfectRadical_eq_top P.obj]
        exact QuotientGroup.subsingleton_quotient_top
      exact eqv.toEquiv.subsingleton
    exact IsZero.of_full_of_faithful_of_isZero isHypoabelianProp.ι _
      (@GrpCat.isZero_of_subsingleton _ hsub)
  · have hg0 : ∀ P : isPerfectProp.{u}.FullSubcategory, IsZero (g.toFunctor.obj P.obj) :=
      (isEssNull_iff_forall_isZero _).1 hg
    have : g.toFunctor.IsLeftAdjoint := Hom.instIsLeftAdjoint g
    let rFun := g.toFunctor.rightAdjoint
    let rg := Adjunction.ofIsLeftAdjoint g.toFunctor
    have hrg_hyp : ∀ W : Z, isHypoabelianProp.{u} (rFun.obj W) := fun W ↦ by
      change Group.IsHypoabelian (rFun.obj W)
      rw [Group.isHypoabelian_iff_forall_isPerfect_eq_bot]
      intro H hH
      have : Group.IsPerfect H := hH
      let PH : isPerfectProp.{u}.FullSubcategory := ⟨GrpCat.of H, hH⟩
      let iH : PH.obj ⟶ rFun.obj W := GrpCat.ofHom H.subtype
      let zeroH : PH.obj ⟶ rFun.obj W := GrpCat.ofHom 1
      have heq_adj : (rg.homEquiv PH.obj W).symm iH = (rg.homEquiv PH.obj W).symm zeroH :=
        (hg0 PH).eq_of_src _ _
      have heq : iH = zeroH := (rg.homEquiv PH.obj W).symm.injective heq_adj
      rw [eq_bot_iff]
      intro x hx
      have hx_congr := ConcreteCategory.congr_hom heq ⟨x, hx⟩
      have hx1 : x = (1 : rFun.obj W) := hx_congr
      exact Subgroup.mem_bot.2 hx1
    let uFun : isHypoabelianProp.{u}.FullSubcategory ⥤ Z := isHypoabelianProp.{u}.ι ⋙ g.toFunctor
    let uRight : Z ⥤ isHypoabelianProp.{u}.FullSubcategory :=
      isHypoabelianProp.{u}.lift rFun hrg_hyp
    have huAdj : CategoryTheory.Adjunction uFun uRight := Adjunction.mkOfHomEquiv
      { homEquiv := fun Q W ↦
          { toFun := fun f ↦ ObjectProperty.homMk (X := Q) (Y := uRight.obj W)
              ((rg.homEquiv Q.obj W) f)
            invFun := fun m ↦ (rg.homEquiv Q.obj W).symm m.hom
            left_inv := fun f ↦ (rg.homEquiv Q.obj W).symm_apply_apply f
            right_inv := fun m ↦ isHypoabelianProp.{u}.hom_ext
              ((rg.homEquiv Q.obj W).apply_symm_apply m.hom) }
        homEquiv_naturality_left_symm := fun f m ↦
          rg.homEquiv_naturality_left_symm f.hom m.hom
        homEquiv_naturality_right := fun f m ↦
          isHypoabelianProp.{u}.hom_ext (rg.homEquiv_naturality_right f m) }
    have : uFun.IsLeftAdjoint := huAdj.isLeftAdjoint
    let u : hypAbObj.{u} ⟶ Z := Hom.ofFunctor uFun
    have _ : PreservesColimitsOfSize.{0, 0} g.toFunctor := rg.leftAdjoint_preservesColimits
    have hunit_iso : ∀ G : GrpCat.{u},
        IsIso (g.toFunctor.map (GrpCat.ofHom (Group.toHypoabelianization G))) := fun G ↦ by
      let subG : GrpCat.{u} := GrpCat.of (Group.perfectRadical G)
      let f_inc : subG ⟶ G := GrpCat.ofHom (Group.perfectRadical G).subtype
      let zero_inc : subG ⟶ G := 0
      let πG : G ⟶ GrpCat.of (Group.Hypoabelianization G) :=
        GrpCat.ofHom (Group.toHypoabelianization G)
      let hc := isColimitHypoabelianizationCofork G
      have hsubG0 : IsZero (g.toFunctor.obj subG) :=
        hg0 ⟨subG, Group.instIsPerfectPerfectRadical G⟩
      have hmap_eq : g.toFunctor.map f_inc = g.toFunctor.map zero_inc :=
        hsubG0.eq_of_src _ _
      let idCofork : Cofork (g.toFunctor.map f_inc) (g.toFunctor.map zero_inc) :=
        Cofork.ofπ (𝟙 (g.toFunctor.obj G)) (by rw [hmap_eq])
      let hc_pair := isColimitCoforkMapOfIsColimit g.toFunctor _ hc
      let invMap : g.toFunctor.obj (GrpCat.of (Group.Hypoabelianization G)) ⟶ g.toFunctor.obj G :=
        hc_pair.desc idCofork
      have h1 : g.toFunctor.map πG ≫ invMap = 𝟙 _ :=
        hc_pair.fac idCofork WalkingParallelPair.one
      have h2 : invMap ≫ g.toFunctor.map πG = 𝟙 _ := by
        apply Cofork.IsColimit.hom_ext hc_pair
        change g.toFunctor.map πG ≫ (invMap ≫ g.toFunctor.map πG) =
          g.toFunctor.map πG ≫ 𝟙 _
        rw [← Category.assoc, h1, Category.id_comp, Category.comp_id]
      exact ⟨⟨invMap, h1, h2⟩⟩
    let natIso : g.toFunctor ≅ hypoabelianizeFunctor.{u} ⋙ uFun :=
      NatIso.ofComponents
        (fun G ↦ @asIso _ _ _ _ (g.toFunctor.map (GrpCat.ofHom (Group.toHypoabelianization G)))
          (hunit_iso G))
        (fun {G H} m ↦ by
          dsimp [uFun, hypoabelianizeFunctor]
          rw [← g.toFunctor.map_comp, ← g.toFunctor.map_comp]
          congr 1
          ext x
          exact (Group.Hypoabelianization.map_mk m.hom x).symm)
    exact ⟨u, ⟨Hom.isoMk natIso⟩⟩

/-- `κ : Perf ⟶ Grp` is also a 2-kernel of the hypoabelianisation `h : Grp ⟶ HypAb`. -/
theorem isTwoKernel_perfInclHom_hypoabelianizeHom :
    IsTwoKernel perfInclHom.{u} hypoabelianizeHom.{u} := by
  rw [isTwoKernel_iff]
  refine ⟨isTwoCokernel_perfInclHom_hypoabelianizeHom.{u}.comp_isEssNull,
    fun Z z hz ↦ ?_, isTwoMono_perfInclHom.{u}⟩
  have hz0 : ∀ X : Z, Group.IsPerfect (z.toFunctor.obj X) := fun X ↦ by
    have hzX : IsZero (hypoabelianizeFunctor.{u}.obj (z.toFunctor.obj X)) :=
      (isEssNull_iff_forall_isZero _).1 hz X
    let ZQ : isHypoabelianProp.{u}.FullSubcategory :=
      ⟨GrpCat.of PUnit, show Group.IsHypoabelian PUnit from inferInstance⟩
    have hZQ_sub : Subsingleton (isHypoabelianProp.{u}.ι.obj ZQ) :=
      show Subsingleton PUnit from inferInstance
    have hZQ : IsZero ZQ :=
      IsZero.of_full_of_faithful_of_isZero isHypoabelianProp.{u}.ι ZQ
        (@GrpCat.isZero_of_subsingleton _ hZQ_sub)
    let eQ : hypoabelianizeFunctor.{u}.obj (z.toFunctor.obj X) ≅ ZQ := hzX.iso hZQ
    let eqvG := (isHypoabelianProp.{u}.ι.mapIso eQ).groupIsoToMulEquiv
    have hsub : Subsingleton (Group.Hypoabelianization (z.toFunctor.obj X)) :=
      @Equiv.subsingleton _ _ eqvG.toEquiv hZQ_sub
    rw [Group.isPerfect_iff_perfectRadical_eq_top, eq_top_iff]
    intro g _
    rw [← Group.toHypoabelianization_eq_one_iff]
    exact Subsingleton.elim _ _
  let wFun : Z ⥤ isPerfectProp.{u}.FullSubcategory := isPerfectProp.lift z.toFunctor hz0
  have : z.toFunctor.IsLeftAdjoint := Hom.instIsLeftAdjoint z
  let rz := Adjunction.ofIsLeftAdjoint z.toFunctor
  have hwAdj : CategoryTheory.Adjunction wFun (isPerfectProp.{u}.ι ⋙ z.toFunctor.rightAdjoint) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X P ↦
          { toFun := fun f ↦ (rz.homEquiv X P.obj) f.hom
            invFun := fun g ↦ ObjectProperty.homMk (X := wFun.obj X) (Y := P)
              ((rz.homEquiv X P.obj).symm g)
            left_inv := fun f ↦ isPerfectProp.{u}.hom_ext
              ((rz.homEquiv X P.obj).symm_apply_apply f.hom)
            right_inv := fun g ↦ (rz.homEquiv X P.obj).apply_symm_apply g }
        homEquiv_naturality_left_symm := fun f g ↦
          isPerfectProp.{u}.hom_ext (rz.homEquiv_naturality_left_symm f g)
        homEquiv_naturality_right := fun f g ↦
          rz.homEquiv_naturality_right f.hom g.hom }
  have : wFun.IsLeftAdjoint := hwAdj.isLeftAdjoint
  exact ⟨Hom.ofFunctor wFun, ⟨Hom.isoMk (isPerfectProp.liftCompιIso z.toFunctor hz0).symm⟩⟩

/-- `0 → Perf → Grp → HypAb → 0` is a genuine short 2-exact sequence in `LAdjCat.{u, u + 1}`. -/
theorem isShortTwoExact_perfInclHom_hypoabelianizeHom :
    IsShortTwoExact perfInclHom.{u} hypoabelianizeHom.{u} :=
  ⟨isTwoKernel_perfInclHom_hypoabelianizeHom.{u},
   isTwoCokernel_perfInclHom_hypoabelianizeHom.{u}⟩

/-- Every abelian group is hypoabelian, giving a full subcategory inclusion `Ab ⥤ HypAb`. -/
def commGrpToHypAbRight : CommGrpCat.{u} ⥤ isHypoabelianProp.{u}.FullSubcategory :=
  isHypoabelianProp.{u}.lift (forget₂ CommGrpCat.{u} GrpCat.{u}) fun A ↦ by
    change Group.IsHypoabelian A
    infer_instance

/-- Left adjoint `HypAb ⥤ Ab` sending a hypoabelian group to its abelianisation. -/
noncomputable def hypAbToAbFunctor : isHypoabelianProp.{u}.FullSubcategory ⥤ CommGrpCat.{u} :=
  isHypoabelianProp.{u}.ι ⋙ GrpCat.abelianize.{u}

/-- Adjunction `hypAbToAbFunctor ⊣ commGrpToHypAbRight`. -/
noncomputable def hypAbToAbAdj :
    CategoryTheory.Adjunction hypAbToAbFunctor.{u} commGrpToHypAbRight.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Q A ↦
        { toFun := fun f ↦ ObjectProperty.homMk (X := Q) (Y := commGrpToHypAbRight.obj A)
            ((GrpCat.abelianizeAdj.{u}.homEquiv Q.obj A) f)
          invFun := fun g ↦ (GrpCat.abelianizeAdj.{u}.homEquiv Q.obj A).symm g.hom
          left_inv := fun f ↦ (GrpCat.abelianizeAdj.{u}.homEquiv Q.obj A).symm_apply_apply f
          right_inv := fun g ↦ isHypoabelianProp.{u}.hom_ext
            ((GrpCat.abelianizeAdj.{u}.homEquiv Q.obj A).apply_symm_apply g.hom) }
      homEquiv_naturality_left_symm := fun f g ↦
        GrpCat.abelianizeAdj.{u}.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun f g ↦
        isHypoabelianProp.{u}.hom_ext (GrpCat.abelianizeAdj.{u}.homEquiv_naturality_right f g) }

/-- The comparison 1-morphism `HypAb ⟶ Ab` in `LAdjCat.{u, u + 1}`. -/
noncomputable def hypAbToAbHom : hypAbObj.{u} ⟶ commGrpObj.{u} :=
  have : hypAbToAbFunctor.{u}.IsLeftAdjoint := hypAbToAbAdj.{u}.isLeftAdjoint
  Hom.ofFunctor hypAbToAbFunctor.{u}

/-- Since `pG ≤ [G, G]`, the abelianisation `ab : Grp ⟶ Ab` factors up to a canonical
2-isomorphism through the hypoabelianisation `h : Grp ⟶ HypAb` via `hypAbToAbHom : HypAb ⟶ Ab`. -/
noncomputable def abelianizeHomIsoCompHypAbToAbHom :
    abelianizeHom.{u} ≅ hypoabelianizeHom.{u} ≫ hypAbToAbHom.{u} :=
  Hom.isoMk <| NatIso.ofComponents
    (fun (G : GrpCat.{u}) ↦
      (MulEquiv.toCommGrpIso (Group.Hypoabelianization.abelianizationMulEquiv G)).symm)
    (fun {G H : GrpCat.{u}} (f : G ⟶ H) ↦ CommGrpCat.ext fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) x
      change (Group.Hypoabelianization.abelianizationMulEquiv H).symm
          (Group.Abelianization.map f.hom (Group.Abelianization.of g)) =
        Group.Abelianization.map (Group.Hypoabelianization.map f.hom)
          ((Group.Hypoabelianization.abelianizationMulEquiv G).symm (Group.Abelianization.of g))
      rw [Group.Abelianization.map_of, Group.Hypoabelianization.abelianizationMulEquiv_symm_apply,
        Group.Hypoabelianization.abelianizationMulEquiv_symm_apply,
        Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of,
        Group.Hypoabelianization.map_mk])

/-- The comparison 1-morphism `hypAbToAbHom : HypAb ⟶ Ab` is *not* an internal equivalence in
`LAdjCat.{u, u + 1}`. -/
theorem not_isEquivalence_hypAbToAbHom : ¬ IsEquivalence hypAbToAbHom.{u} := by
  intro _
  let ew := IsEquivalence.asEquivalence hypAbToAbHom.{u}
  have hcok_comp : IsTwoCokernel perfInclHom.{u} (hypoabelianizeHom.{u} ≫ hypAbToAbHom.{u}) := by
    rw [isTwoCokernel_iff]
    refine ⟨?_, fun Z z hz ↦ ?_, isTwoEpi_hypoabelianizeHom.{u}.comp
      (IsEquivalence.isTwoEpi hypAbToAbHom.{u})⟩
    · exact (isTwoCokernel_perfInclHom_hypoabelianizeHom.{u}.comp_isEssNull.comp_right
        hypAbToAbHom.{u}).of_iso (α_ perfInclHom.{u} hypoabelianizeHom.{u} hypAbToAbHom.{u}).symm
    · obtain ⟨u, ⟨α⟩⟩ := isTwoCokernel_perfInclHom_hypoabelianizeHom.{u}.exists_factor z hz
      refine ⟨ew.inv ≫ u, ⟨?_⟩⟩
      exact α ≪≫ whiskerRightIso ((ρ_ hypoabelianizeHom.{u}).symm ≪≫
        whiskerLeftIso hypoabelianizeHom.{u} ew.unit ≪≫
        (α_ hypoabelianizeHom.{u} hypAbToAbHom.{u} ew.inv).symm) u ≪≫
        α_ (hypoabelianizeHom.{u} ≫ hypAbToAbHom.{u}) ew.inv u
  exact not_isTwoCokernel_perfInclHom_abelianizeHom.{u}
    (hcok_comp.of_iso_coker abelianizeHomIsoCompHypAbToAbHom.{u}.symm)

end GroupCategories

end LAdjCat

end Papers.arxiv_2609_06428
