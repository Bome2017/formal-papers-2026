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

public import PaperLib.CategoryTheory.Abelian.NoetherianObject
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

import PaperLib.RingTheory.Support.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Serre Quotients, Saturation, and Subobject Detection in Abelian Categories

Develops the 1-categorical abelian-category theory underlying Sections 8.1–8.5 and 9.6 of
Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`): abelian
structure on `SmallModel`, Serre lattices, full subcategory and Gabriel correspondences,
`S`-saturation and subquotient full faithfulness, saturated abelian categories
(`IsSaturatedAbelian`), the two-step saturation criterion, condition `(AS)`
(`IsSerreDetectedBySubobjects`), and verification on `FGModuleCat R` for commutative Noetherian
rings `R`.

## Main declarations

- `instAbelianSmallModel`, `isNoetherianObject_of_fullyFaithful`
- `serreClosure`, `serreSup`, `serreFullSubcategoryOrderIso`
- `SerreQuotient`, `serreQuotientDesc`, `gabrielSerreQuotientOrderIso`, `serreQuotientIteratedEquiv`
- `serreSaturation`, `mem_serreSaturation_iff_exists_span`,
  `isSerreClass_serreSaturation_iff_eq_serreSup`
- `serreSubquotientInclusion`, `fullyFaithfulSerreSubquotientInclusion`
- `IsSaturatedAbelian`, `IsSerreDetectedBySubobjects`, `isSerreClass_serreSaturation_of_twoStep`,
  `isSaturatedAbelian_of_isNoetherianObject_of_isSerreDetectedBySubobjects`
- `instIsNoetherianObjectFGModuleCat`, `instIsSerreDetectedBySubobjectsFGModuleCat`,
  `instIsSaturatedAbelianFGModuleCat`, `instIsSaturatedAbelianSmallModelFGModuleCat`

## Source correspondence (`snake.tex`, `arXiv:2609.06428v1`)

- §8 preamble: `SerreQuotient`, `serreQuotientDesc`, `gabrielSerreQuotientOrderIso`.
- `\label{D:Saturation}`, `\label{P:Saturation}`: `serreSaturation`, `mem_serreSaturation_iff`,
  `mem_serreSaturation_iff_exists_span`, `le_serreSaturation_left`, `le_serreSaturation_right`,
  `instIsClosedUnderSubobjectsSerreSaturation`, `instIsClosedUnderQuotientsSerreSaturation`,
  `serreSaturation_le_of_le`, `isSerreClass_serreSaturation_iff_eq_serreSup`.
- `\label{L:FullyFaithful}`: `serreSubquotientInclusion`, `instFaithfulSerreSubquotientInclusion`,
  `instFullSerreSubquotientInclusion`, `fullyFaithfulSerreSubquotientInclusion`.
- `\label{D:SAT}`, `\label{P:SATclosed}`, `\label{P:TwoStep}`: `IsSaturatedAbelian`,
  `instIsSaturatedAbelianFullSubcategory`, `instIsSaturatedAbelianSerreQuotient`,
  `isSerreClass_serreSaturation_of_twoStep`.
- `\label{D:AS}`, `\label{P:ASimplies}`: `IsSerreDetectedBySubobjects`,
  `isSerreDetectedBySubobjects_iff_mono`,
  `isSaturatedAbelian_of_isNoetherianObject_of_isSerreDetectedBySubobjects`.
- `\label{P:ModAS}`, `\label{C:Populated}`: `instIsNoetherianObjectFGModuleCat`,
  `instIsSerreDetectedBySubobjectsFGModuleCat`, `instIsSaturatedAbelianFGModuleCat`,
  `instIsSaturatedAbelianSmallModelFGModuleCat`.
- `\label{P:AbCatComposition}`, `\label{P:AbCatHSD}`: `isSerreClass_map_ι`,
  `serreFullSubcategoryOrderIso`, `serreQuotientIteratedEquiv`, `serreSaturation_eq_left_of_le`,
  `isSerreClass_serreSaturation_of_le`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
  _root_.FGModuleCat

/-! ### 1. Abelian Structure on `SmallModel` and Subobject Well-Foundedness -/

section SmallModel

section Preadditive

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Preadditive structure on `SmallModel C` transported along `equivSmallModel C`. -/
noncomputable scoped instance instPreadditiveSmallModel : Preadditive (SmallModel.{w} C) :=
  .ofFullyFaithful (equivSmallModel.{w} C).fullyFaithfulInverse

/-- `(equivSmallModel C).inverse` is additive. -/
scoped instance instAdditiveSmallModelInverse : (equivSmallModel.{w} C).inverse.Additive :=
  (equivSmallModel.{w} C).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

/-- `(equivSmallModel C).functor` is additive. -/
scoped instance instAdditiveSmallModelFunctor : (equivSmallModel.{w} C).functor.Additive :=
  (equivSmallModel.{w} C).symm.additive_inverse_of_FullyFaithful

/-- `SmallModel C` inherits limits of shape `J` from `C`. -/
scoped instance instHasLimitsOfShapeSmallModel (J : Type*) [Category* J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (SmallModel.{w} C) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equivSmallModel.{w} C).inverse

/-- `SmallModel C` inherits finite limits from `C`. -/
scoped instance instHasFiniteLimitsSmallModel [HasFiniteLimits C] :
    HasFiniteLimits (SmallModel.{w} C) :=
  ⟨fun _ ↦ inferInstance⟩

end Preadditive

/-- Abelian structure on `SmallModel C` transported from an essentially small abelian category. -/
noncomputable scoped instance instAbelianSmallModel (C : Type u) [Category.{v} C] [Abelian C]
    [EssentiallySmall.{w} C] : Abelian (SmallModel.{w} C) :=
  abelianOfEquivalence (equivSmallModel.{w} C).inverse

/-- Fully faithful functors preserving monomorphisms reflect `IsNoetherianObject`. -/
theorem isNoetherianObject_of_fullyFaithful {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesMonomorphisms] {X : C}
    [IsNoetherianObject (F.obj X)] : IsNoetherianObject X := by
  rw [isNoetherianObject_iff_monotone_chain_condition]; intro c
  let mapSub : Subobject X →o Subobject (F.obj X) :=
    ⟨fun U ↦ Subobject.mk (F.map U.arrow), fun U V h ↦
      Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE U V h))
        (by rw [← F.map_comp, Subobject.ofLE_arrow])⟩
  obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject (X := F.obj X) (mapSub.comp c)
  refine ⟨n, fun m hm ↦ le_antisymm (c.monotone hm) ?_⟩
  have hle : Subobject.mk (F.map (c m).arrow) ≤ Subobject.mk (F.map (c n).arrow) :=
    (hn m hm).symm.le
  exact Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ hle)) (F.map_injective (by simp))

end SmallModel

/-! ### 2. Lattice of Serre Classes, Full Subcategories, and Gabriel's Correspondence -/

section SerreLattice

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Binary intersection of two Serre classes is a Serre class. -/
scoped instance instIsSerreClassInf (K S : ObjectProperty A)
    [K.IsSerreClass] [S.IsSerreClass] : (K ⊓ S).IsSerreClass where
  exists_zero := ⟨0, isZero_zero A, K.prop_of_isZero (isZero_zero A),
    S.prop_of_isZero (isZero_zero A)⟩
  prop_of_mono f _ h := ⟨K.prop_of_mono f h.1, S.prop_of_mono f h.2⟩
  prop_of_epi f _ h := ⟨K.prop_of_epi f h.1, S.prop_of_epi f h.2⟩
  prop_X₂_of_shortExact hC h₁ h₃ :=
    ⟨K.prop_X₂_of_shortExact hC h₁.1 h₃.1, S.prop_X₂_of_shortExact hC h₁.2 h₃.2⟩

/-- Arbitrary indexed intersection of Serre classes is a Serre class. -/
scoped instance instIsSerreClassIInf {ι : Sort*} (P : ι → ObjectProperty A)
    [∀ i, (P i).IsSerreClass] : (⨅ i, P i).IsSerreClass where
  exists_zero := ⟨0, isZero_zero A, by
    simp only [iInf_apply, iInf_Prop_eq]; exact fun i ↦ (P i).prop_of_isZero (isZero_zero A)⟩
  prop_of_mono f _ h := by
    simp only [iInf_apply, iInf_Prop_eq] at h ⊢; exact fun i ↦ (P i).prop_of_mono f (h i)
  prop_of_epi f _ h := by
    simp only [iInf_apply, iInf_Prop_eq] at h ⊢; exact fun i ↦ (P i).prop_of_epi f (h i)
  prop_X₂_of_shortExact hC h₁ h₃ := by
    simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ (P i).prop_X₂_of_shortExact hC (h₁ i) (h₃ i)

/-- The smallest Serre class in an abelian category `A` containing `P : ObjectProperty A`. -/
def serreClosure (P : ObjectProperty A) : ObjectProperty A :=
  sInf {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass}

theorem serreClosure_def (P : ObjectProperty A) :
    serreClosure P = sInf {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass} := rfl

/-- `serreClosure P` is a Serre class. -/
instance instIsSerreClassSerreClosure (P : ObjectProperty A) : (serreClosure P).IsSerreClass := by
  rw [serreClosure_def, sInf_eq_iInf']
  have : ∀ Q : {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass}, Q.1.IsSerreClass := fun Q ↦ Q.2.2
  infer_instance

theorem le_serreClosure (P : ObjectProperty A) : P ≤ serreClosure P := le_sInf fun _ hQ ↦ hQ.1

theorem serreClosure_le {P Q : ObjectProperty A} [hQ : Q.IsSerreClass] (h : P ≤ Q) :
    serreClosure P ≤ Q := sInf_le ⟨h, hQ⟩

@[simp, grind =]
theorem serreClosure_le_iff {P Q : ObjectProperty A} [Q.IsSerreClass] :
    serreClosure P ≤ Q ↔ P ≤ Q := ⟨(le_serreClosure P).trans, serreClosure_le⟩

theorem serreClosure_mono : Monotone (serreClosure (A := A)) :=
  fun _ Q h ↦ serreClosure_le (h.trans (le_serreClosure Q))

@[simp, grind =]
theorem serreClosure_eq_self (P : ObjectProperty A) [P.IsSerreClass] :
    serreClosure P = P := le_antisymm (serreClosure_le le_rfl) (le_serreClosure P)

@[grind =]
theorem serreClosure_idem (P : ObjectProperty A) :
    serreClosure (serreClosure P) = serreClosure P := serreClosure_eq_self (serreClosure P)

/-- The join `K ∨ S` of two object properties in the lattice of Serre classes of `A`. -/
def serreSup (K S : ObjectProperty A) : ObjectProperty A := serreClosure (K ⊔ S)

theorem serreSup_def (K S : ObjectProperty A) : serreSup K S = serreClosure (K ⊔ S) := rfl

/-- `serreSup K S` is a Serre class. -/
instance instIsSerreClassSerreSup (K S : ObjectProperty A) : (serreSup K S).IsSerreClass :=
  inferInstanceAs (serreClosure (K ⊔ S)).IsSerreClass

theorem le_serreSup_left (K S : ObjectProperty A) : K ≤ serreSup K S :=
  le_sup_left.trans (le_serreClosure (K ⊔ S))

theorem le_serreSup_right (K S : ObjectProperty A) : S ≤ serreSup K S :=
  le_sup_right.trans (le_serreClosure (K ⊔ S))

theorem serreSup_le {K S T : ObjectProperty A} [T.IsSerreClass] (hK : K ≤ T) (hS : S ≤ T) :
    serreSup K S ≤ T := serreClosure_le (sup_le hK hS)

@[simp, grind =]
theorem serreSup_le_iff {K S T : ObjectProperty A} [T.IsSerreClass] :
    serreSup K S ≤ T ↔ K ≤ T ∧ S ≤ T :=
  ⟨fun h ↦ ⟨(le_serreSup_left K S).trans h, (le_serreSup_right K S).trans h⟩,
    fun h ↦ serreSup_le h.1 h.2⟩

theorem serreSup_comm (K S : ObjectProperty A) : serreSup K S = serreSup S K := by
  rw [serreSup_def, serreSup_def, sup_comm]

theorem serreSup_eq_right_of_le {K S : ObjectProperty A} [S.IsSerreClass] (h : K ≤ S) :
    serreSup K S = S := le_antisymm (serreSup_le h le_rfl) (le_serreSup_right K S)

theorem serreSup_eq_left_of_le {K S : ObjectProperty A} [K.IsSerreClass] (h : S ≤ K) :
    serreSup K S = K := le_antisymm (serreSup_le le_rfl h) (le_serreSup_left K S)

end SerreLattice

/-! ### 2B. Full Subcategories of Serre Classes and Subcategory Correspondence -/

section SerreFullSubcategory

variable {A : Type u} [Category.{v} A]

@[scoped simp, scoped grind =]
theorem inverseImage_ι_map_ι {K : ObjectProperty A}
    (T' : ObjectProperty K.FullSubcategory) [T'.IsClosedUnderIsomorphisms] :
    (T'.map K.ι).inverseImage K.ι = T' := by
  ext X
  exact ⟨fun ⟨Y, hY, ⟨e⟩⟩ ↦ T'.prop_of_iso (K.fullyFaithfulι.preimageIso e) hY,
    fun hX ↦ ⟨X, hX, ⟨Iso.refl _⟩⟩⟩

theorem map_ι_inverseImage_ι_of_le {K T : ObjectProperty A} [T.IsClosedUnderIsomorphisms]
    (hTK : T ≤ K) : (T.inverseImage K.ι).map K.ι = T := by
  ext X
  exact ⟨fun ⟨Y, hY, ⟨e⟩⟩ ↦ T.prop_of_iso e hY, fun hX ↦ ⟨⟨X, hTK X hX⟩, hX, ⟨Iso.refl _⟩⟩⟩

theorem map_ι_le {K : ObjectProperty A} [K.IsClosedUnderIsomorphisms]
    (T' : ObjectProperty K.FullSubcategory) : T'.map K.ι ≤ K :=
  fun _ ⟨Y, _, ⟨e⟩⟩ ↦ K.prop_of_iso e Y.property

variable [Abelian A]

/-- Inclusion of a Serre full subcategory preserves finite limits. -/
scoped instance instPreservesFiniteLimitsι (K : ObjectProperty A)
    [K.IsSerreClass] : PreservesFiniteLimits K.ι := by
  rw [((Functor.preservesFiniteLimits_tfae K.ι).out 4 3 :)]
  exact fun _ _ f ↦ K.preservesKernels_ι f

/-- Inclusion of a Serre full subcategory preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsι (K : ObjectProperty A)
    [K.IsSerreClass] : PreservesFiniteColimits K.ι := by
  rw [((Functor.preservesFiniteColimits_tfae K.ι).out 4 3 :)]
  exact fun _ _ f ↦ K.preservesCokernels_ι f

/-- If `K` is a Serre class of `A` and `T'` is a Serre class of `K.FullSubcategory`, then
`T'.map K.ι` is a Serre class of `A`. -/
theorem isSerreClass_map_ι {K : ObjectProperty A} [K.IsSerreClass]
    (T' : ObjectProperty K.FullSubcategory) [T'.IsSerreClass] : (T'.map K.ι).IsSerreClass where
  exists_zero := ⟨K.ι.obj 0, K.ι.map_isZero (isZero_zero _),
    T'.prop_map_obj K.ι (T'.prop_of_isZero (isZero_zero _))⟩
  prop_of_mono {X Y} f _ hY := by
    have hKY := map_ι_le T' Y hY
    let f' : (⟨X, K.prop_of_mono f hKY⟩ : K.FullSubcategory) ⟶ ⟨Y, hKY⟩ := K.homMk f
    have : Mono f' := K.ι.mono_of_mono_map (show Mono f from inferInstance)
    exact T'.prop_map_obj K.ι
      (T'.prop_of_mono f' (by rwa [← inverseImage_ι_map_ι T']))
  prop_of_epi {X Y} f _ hX := by
    have hKX := map_ι_le T' X hX
    let f' : (⟨X, hKX⟩ : K.FullSubcategory) ⟶ ⟨Y, K.prop_of_epi f hKX⟩ := K.homMk f
    have : Epi f' := K.ι.epi_of_epi_map (show Epi f from inferInstance)
    exact T'.prop_map_obj K.ι
      (T'.prop_of_epi f' (by rwa [← inverseImage_ι_map_ι T']))
  prop_X₂_of_shortExact {C} hC h₁ h₃ := by
    have hK₁ := map_ι_le T' C.X₁ h₁; have hK₃ := map_ι_le T' C.X₃ h₃
    let C' := ShortComplex.mk (X₁ := (⟨C.X₁, hK₁⟩ : K.FullSubcategory))
      (X₂ := ⟨C.X₂, K.prop_X₂_of_shortExact hC hK₁ hK₃⟩) (X₃ := ⟨C.X₃, hK₃⟩)
      (K.homMk C.f) (K.homMk C.g) (K.hom_ext C.zero)
    have : Mono C'.f := K.ι.mono_of_mono_map hC.mono_f
    have : Epi C'.g := K.ι.epi_of_epi_map hC.epi_g
    exact T'.prop_map_obj K.ι (T'.prop_X₂_of_shortExact
      (.mk ((ShortComplex.exact_map_iff_of_faithful C' K.ι).mp hC.exact))
      (by rwa [← inverseImage_ι_map_ι T'])
      (by rwa [← inverseImage_ι_map_ι T']))

/-- Order isomorphism between Serre classes of `K.FullSubcategory` and Serre classes below `K`. -/
def serreFullSubcategoryOrderIso (K : ObjectProperty A) [K.IsSerreClass] :
    {T' : ObjectProperty K.FullSubcategory // T'.IsSerreClass} ≃o
      {T : ObjectProperty A // T.IsSerreClass ∧ T ≤ K} where
  toFun T' := ⟨T'.1.map K.ι, have := T'.2; isSerreClass_map_ι T'.1, map_ι_le T'.1⟩
  invFun T := ⟨T.1.inverseImage K.ι, have := T.2.1; inferInstance⟩
  left_inv T' := Subtype.ext (by have := T'.2; exact inverseImage_ι_map_ι T'.1)
  right_inv T := Subtype.ext (by have := T.2.1; exact map_ι_inverseImage_ι_of_le T.2.2)
  map_rel_iff' {T₁' T₂'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ map_monotone h K.ι⟩
    have := T₁'.2; have := T₂'.2; change T₁'.1 ≤ T₂'.1
    rw [← inverseImage_ι_map_ι T₁'.1, ← inverseImage_ι_map_ι T₂'.1]
    exact fun X hX ↦ h X.obj hX

@[simp, grind =]
theorem serreFullSubcategoryOrderIso_apply_coe (K : ObjectProperty A)
    [K.IsSerreClass] (T' : {T' : ObjectProperty K.FullSubcategory // T'.IsSerreClass}) :
    (serreFullSubcategoryOrderIso K T').1 = T'.1.map K.ι := rfl

@[simp, grind =]
theorem serreFullSubcategoryOrderIso_symm_apply_coe (K : ObjectProperty A)
    [K.IsSerreClass] (T : {T : ObjectProperty A // T.IsSerreClass ∧ T ≤ K}) :
    ((serreFullSubcategoryOrderIso K).symm T).1 = T.1.inverseImage K.ι := rfl

end SerreFullSubcategory

/-! ### 2C. Serre Quotients, Exact Descent, and Gabriel's Correspondence -/

section SerreQuotientAndGabriel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The Serre quotient category `A / S` of an abelian category `A` by a Serre class `S`. -/
abbrev SerreQuotient (S : ObjectProperty A) [S.IsSerreClass] : Type u :=
  S.isoModSerre.Localization

/-- Abelian category structure on the Serre quotient `SerreQuotient S`. -/
noncomputable scoped instance instAbelianSerreQuotient (S : ObjectProperty A)
    [S.IsSerreClass] : Abelian (SerreQuotient S) :=
  SerreClassLocalization.abelian S.isoModSerre.Q S

/-- The canonical Serre quotient functor `S.isoModSerre.Q` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsIsoModSerreQ (S : ObjectProperty A)
    [S.IsSerreClass] : PreservesFiniteLimits S.isoModSerre.Q :=
  SerreClassLocalization.preservesFiniteLimits S.isoModSerre.Q S

/-- The canonical Serre quotient functor `S.isoModSerre.Q` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsIsoModSerreQ (S : ObjectProperty A)
    [S.IsSerreClass] : PreservesFiniteColimits S.isoModSerre.Q :=
  SerreClassLocalization.preservesFiniteColimits S.isoModSerre.Q S

/-- Descent of an exact functor `F : A ⥤ E` annihilating `S` to `SerreQuotient S ⥤ E`. -/
noncomputable def serreQuotientDesc {E : Type u'} [Category.{v'} E] [Abelian E]
    (S : ObjectProperty A) [S.IsSerreClass] (F : A ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hS : ∀ X, S X → IsZero (F.obj X)) : SerreQuotient S ⥤ E :=
  Localization.lift F ((S.isoModSerre_isInvertedBy_iff F).mpr hS) S.isoModSerre.Q

/-- Natural isomorphism `S.isoModSerre.Q ⋙ serreQuotientDesc S F hS ≅ F`. -/
noncomputable def serreQuotientDescCompIso {E : Type u'} [Category.{v'} E] [Abelian E]
    (S : ObjectProperty A) [S.IsSerreClass] (F : A ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hS : ∀ X, S X → IsZero (F.obj X)) :
    S.isoModSerre.Q ⋙ serreQuotientDesc S F hS ≅ F :=
  Localization.fac F ((S.isoModSerre_isInvertedBy_iff F).mpr hS) S.isoModSerre.Q

/-- `serreQuotientDesc` preserves finite limits. -/
instance instPreservesFiniteLimitsSerreQuotientDesc {E : Type u'} [Category.{v'} E] [Abelian E]
    (S : ObjectProperty A) [S.IsSerreClass] (F : A ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hS : ∀ X, S X → IsZero (F.obj X)) :
    PreservesFiniteLimits (serreQuotientDesc S F hS) :=
  (SerreClassLocalization.preservesFiniteLimits_comp_iff S.isoModSerre.Q S _).mp
    (preservesFiniteLimits_of_natIso (serreQuotientDescCompIso S F hS).symm)

/-- `serreQuotientDesc` preserves finite colimits. -/
instance instPreservesFiniteColimitsSerreQuotientDesc {E : Type u'} [Category.{v'} E] [Abelian E]
    (S : ObjectProperty A) [S.IsSerreClass] (F : A ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hS : ∀ X, S X → IsZero (F.obj X)) :
    PreservesFiniteColimits (serreQuotientDesc S F hS) :=
  (SerreClassLocalization.preservesFiniteColimits_comp_iff S.isoModSerre.Q S _).mp
    (preservesFiniteColimits_of_natIso (serreQuotientDescCompIso S F hS).symm)

/-- `serreQuotientDesc` is additive. -/
instance instAdditiveSerreQuotientDesc {E : Type u'} [Category.{v'} E] [Abelian E]
    (S : ObjectProperty A) [S.IsSerreClass] (F : A ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hS : ∀ X, S X → IsZero (F.obj X)) :
    (serreQuotientDesc S F hS).Additive := Functor.additive_of_preserves_binary_products _

/-- Preimage of a zero-containing isomorphism-closed property on `SerreQuotient S` contains `S`. -/
theorem le_inverseImage_isoModSerre_Q (S : ObjectProperty A) [S.IsSerreClass]
    (T' : ObjectProperty (SerreQuotient S)) [T'.ContainsZero] [T'.IsClosedUnderIsomorphisms] :
    S ≤ T'.inverseImage S.isoModSerre.Q :=
  fun X hX ↦ T'.prop_of_isZero ((SerreClassLocalization.isZero_obj_iff S.isoModSerre.Q S X).mpr hX)

@[scoped simp, scoped grind =]
theorem map_isoModSerre_Q_inverseImage (S : ObjectProperty A) [S.IsSerreClass]
    (T' : ObjectProperty (SerreQuotient S)) [T'.IsClosedUnderIsomorphisms] :
    (T'.inverseImage S.isoModSerre.Q).map S.isoModSerre.Q = T' := by
  have := Localization.essSurj S.isoModSerre.Q S.isoModSerre; ext Y
  exact ⟨fun ⟨X, hX, ⟨e⟩⟩ ↦ T'.prop_of_iso e hX, fun hY ↦
    ⟨S.isoModSerre.Q.objPreimage Y, T'.prop_of_iso (S.isoModSerre.Q.objObjPreimageIso Y).symm hY,
      ⟨S.isoModSerre.Q.objObjPreimageIso Y⟩⟩⟩

/-- Induced exact projection `SerreQuotient S ⥤ SerreQuotient T` for Serre classes `S ≤ T`. -/
noncomputable def serreQuotientMapOfLE {S T : ObjectProperty A} [S.IsSerreClass] [T.IsSerreClass]
    (hST : S ≤ T) : SerreQuotient S ⥤ SerreQuotient T :=
  serreQuotientDesc S T.isoModSerre.Q fun X hX ↦
    (SerreClassLocalization.isZero_obj_iff T.isoModSerre.Q T X).mpr (hST X hX)

/-- Natural isomorphism `S.isoModSerre.Q ⋙ serreQuotientMapOfLE hST ≅ T.isoModSerre.Q`. -/
noncomputable def serreQuotientMapOfLECompIso {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) :
    S.isoModSerre.Q ⋙ serreQuotientMapOfLE hST ≅ T.isoModSerre.Q :=
  serreQuotientDescCompIso S T.isoModSerre.Q _

/-- `serreQuotientMapOfLE` preserves finite limits. -/
instance instPreservesFiniteLimitsSerreQuotientMapOfLE {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) : PreservesFiniteLimits (serreQuotientMapOfLE hST) :=
  inferInstanceAs (PreservesFiniteLimits (serreQuotientDesc S T.isoModSerre.Q _))

/-- `serreQuotientMapOfLE` preserves finite colimits. -/
instance instPreservesFiniteColimitsSerreQuotientMapOfLE {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) : PreservesFiniteColimits (serreQuotientMapOfLE hST) :=
  inferInstanceAs (PreservesFiniteColimits (serreQuotientDesc S T.isoModSerre.Q _))

/-- `T.map S.isoModSerre.Q` equals the kernel of `serreQuotientMapOfLE hST`. -/
theorem map_isoModSerre_Q_eq_inverseImage_isZero {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) :
    T.map S.isoModSerre.Q =
      ObjectProperty.inverseImage (IsZero (C := SerreQuotient T)) (serreQuotientMapOfLE hST) := by
  have := Localization.essSurj S.isoModSerre.Q S.isoModSerre
  let e := serreQuotientMapOfLECompIso hST; ext Y; simp only [prop_map_iff]
  change (∃ X, T X ∧ Nonempty (S.isoModSerre.Q.obj X ≅ Y)) ↔
    IsZero ((serreQuotientMapOfLE hST).obj Y)
  refine ⟨fun ⟨X, hTX, ⟨i⟩⟩ ↦ ?_, fun hZero ↦ ?_⟩
  · exact ((SerreClassLocalization.isZero_obj_iff T.isoModSerre.Q T X).mpr hTX).of_iso
      ((serreQuotientMapOfLE hST).mapIso i.symm ≪≫ e.app X)
  · let i := S.isoModSerre.Q.objObjPreimageIso Y
    exact ⟨S.isoModSerre.Q.objPreimage Y,
      (SerreClassLocalization.isZero_obj_iff T.isoModSerre.Q T _).mp
        (hZero.of_iso ((e.app _).symm ≪≫ (serreQuotientMapOfLE hST).mapIso i)), ⟨i⟩⟩

/-- **Gabriel's correspondence (forward closure)**: for Serre classes `S ≤ T` of `A`,
`T.map S.isoModSerre.Q` is a Serre class of `SerreQuotient S`. -/
theorem isSerreClass_map_isoModSerre_Q {S T : ObjectProperty A} [S.IsSerreClass] [T.IsSerreClass]
    (hST : S ≤ T) : (T.map S.isoModSerre.Q).IsSerreClass := by
  rw [map_isoModSerre_Q_eq_inverseImage_isZero hST]; infer_instance

/-- **Gabriel's correspondence (left inverse)**: `(T.map S.isoModSerre.Q).inverseImage Q = T`. -/
theorem inverseImage_isoModSerre_Q_map {S T : ObjectProperty A} [S.IsSerreClass] [T.IsSerreClass]
    (hST : S ≤ T) : (T.map S.isoModSerre.Q).inverseImage S.isoModSerre.Q = T := by
  rw [map_isoModSerre_Q_eq_inverseImage_isZero hST]; ext X
  exact ((serreQuotientMapOfLECompIso hST).app X).isZero_iff.trans
    (SerreClassLocalization.isZero_obj_iff T.isoModSerre.Q T X)

/-- **Gabriel's correspondence**: order isomorphism between Serre classes of `SerreQuotient S` and
Serre classes of `A` containing `S`. -/
def gabrielSerreQuotientOrderIso (S : ObjectProperty A) [S.IsSerreClass] :
    {T' : ObjectProperty (SerreQuotient S) // T'.IsSerreClass} ≃o
      {T : ObjectProperty A // T.IsSerreClass ∧ S ≤ T} where
  toFun T' := ⟨T'.1.inverseImage S.isoModSerre.Q,
    have := T'.2; inferInstance, have := T'.2; le_inverseImage_isoModSerre_Q S T'.1⟩
  invFun T := ⟨T.1.map S.isoModSerre.Q, have := T.2.1; isSerreClass_map_isoModSerre_Q T.2.2⟩
  left_inv T' := Subtype.ext
    (by have := T'.2; exact map_isoModSerre_Q_inverseImage S T'.1)
  right_inv T := Subtype.ext (by have := T.2.1; exact inverseImage_isoModSerre_Q_map T.2.2)
  map_rel_iff' {T₁' T₂'} := by
    refine ⟨fun h ↦ ?_, fun h X hX ↦ h (S.isoModSerre.Q.obj X) hX⟩
    have := T₁'.2; have := T₂'.2; change T₁'.1 ≤ T₂'.1
    rw [← map_isoModSerre_Q_inverseImage S T₁'.1,
      ← map_isoModSerre_Q_inverseImage S T₂'.1]
    exact map_monotone h S.isoModSerre.Q

@[simp, grind =]
theorem gabrielSerreQuotientOrderIso_apply_coe (S : ObjectProperty A)
    [S.IsSerreClass] (T' : {T' : ObjectProperty (SerreQuotient S) // T'.IsSerreClass}) :
    (gabrielSerreQuotientOrderIso S T').1 = T'.1.inverseImage S.isoModSerre.Q := rfl

@[simp, grind =]
theorem gabrielSerreQuotientOrderIso_symm_apply_coe (S : ObjectProperty A)
    [S.IsSerreClass] (T : {T : ObjectProperty A // T.IsSerreClass ∧ S ≤ T}) :
    ((gabrielSerreQuotientOrderIso S).symm T).1 = T.1.map S.isoModSerre.Q := rfl

theorem isZero_serreQuotientMapOfLE {S T : ObjectProperty A} [S.IsSerreClass] [T.IsSerreClass]
    (hST : S ≤ T) (Y : SerreQuotient S) (hY : T.map S.isoModSerre.Q Y) :
    IsZero ((serreQuotientMapOfLE hST).obj Y) := by
  rwa [map_isoModSerre_Q_eq_inverseImage_isZero hST] at hY

/-- **Iterated Serre quotient equivalence**: `(A / S) / (T.map q_S) ≌ A / T` for `S ≤ T`. -/
noncomputable def serreQuotientIteratedEquiv {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) [hSerre : (T.map S.isoModSerre.Q).IsSerreClass] :
    SerreQuotient (T.map S.isoModSerre.Q) ≌ SerreQuotient T :=
  let qS := S.isoModSerre.Q; let qT := T.isoModSerre.Q
  let TS := T.map qS; let qTS := TS.isoModSerre.Q
  let Φ := serreQuotientDesc TS (serreQuotientMapOfLE hST) (isZero_serreQuotientMapOfLE hST)
  let eΦ := serreQuotientDescCompIso TS (serreQuotientMapOfLE hST) (isZero_serreQuotientMapOfLE hST)
  let hZ : ∀ X, T X → IsZero ((qS ⋙ qTS).obj X) := fun X hX ↦
    (SerreClassLocalization.isZero_obj_iff qTS TS (qS.obj X)).mpr (T.prop_map_obj qS hX)
  let Ψ := serreQuotientDesc T (qS ⋙ qTS) hZ; let eΨ := serreQuotientDescCompIso T (qS ⋙ qTS) hZ
  CategoryTheory.Equivalence.mk Φ Ψ
    ((Localization.fullyFaithfulWhiskeringLeft qTS TS.isoModSerre _).preimageIso
      ((Localization.fullyFaithfulWhiskeringLeft qS S.isoModSerre _).preimageIso
        (Functor.isoWhiskerLeft qS (Functor.associator qTS Φ Ψ).symm ≪≫
          Functor.isoWhiskerLeft qS (Functor.isoWhiskerRight eΦ Ψ) ≪≫
          (Functor.associator qS (serreQuotientMapOfLE hST) Ψ).symm ≪≫
          Functor.isoWhiskerRight (serreQuotientMapOfLECompIso hST) Ψ ≪≫
          eΨ ≪≫ Functor.isoWhiskerLeft qS (Functor.rightUnitor qTS).symm))).symm
    ((Localization.fullyFaithfulWhiskeringLeft qT T.isoModSerre _).preimageIso
      ((Functor.associator qT Ψ Φ).symm ≪≫ Functor.isoWhiskerRight eΨ Φ ≪≫
        Functor.associator qS qTS Φ ≪≫ Functor.isoWhiskerLeft qS eΦ ≪≫
        serreQuotientMapOfLECompIso hST ≪≫ (Functor.rightUnitor qT).symm))

/-- Commutation of the iterated Serre quotient projections with `T.isoModSerre.Q`. -/
noncomputable def serreQuotientIteratedEquivCompIso {S T : ObjectProperty A} [S.IsSerreClass]
    [T.IsSerreClass] (hST : S ≤ T) [hSerre : (T.map S.isoModSerre.Q).IsSerreClass] :
    S.isoModSerre.Q ⋙ (T.map S.isoModSerre.Q).isoModSerre.Q ⋙
      (serreQuotientIteratedEquiv hST).functor ≅ T.isoModSerre.Q :=
  Functor.isoWhiskerLeft S.isoModSerre.Q
    (serreQuotientDescCompIso (T.map S.isoModSerre.Q) (serreQuotientMapOfLE hST)
      (isZero_serreQuotientMapOfLE hST)) ≪≫ serreQuotientMapOfLECompIso hST

end SerreQuotientAndGabriel

/-! ### 3. Saturation and Induced Subquotient Full Faithfulness -/

section Saturation

variable {A : Type u} [Category.{v} A] [Abelian A]

private noncomputable def kernelCokernelπIsoOfMono {X Y : A} (f : X ⟶ Y) [Mono f] :
    kernel (cokernel.π f) ≅ X :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _)
    (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _))

private lemma shortExact_cokernel_of_mono {X Y : A} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _))) inferInstance inferInstance

/-- The `S`-saturation `K^S` of `K : ObjectProperty A` with respect to a Serre class `S`. -/
def serreSaturation (K S : ObjectProperty A) [S.IsSerreClass] : ObjectProperty A :=
  (K.map S.isoModSerre.Q).inverseImage S.isoModSerre.Q

theorem serreSaturation_def (K S : ObjectProperty A) [S.IsSerreClass] :
    serreSaturation K S = (K.map S.isoModSerre.Q).inverseImage S.isoModSerre.Q := rfl

@[simp, grind =]
theorem mem_serreSaturation_iff {K S : ObjectProperty A} [S.IsSerreClass] {X : A} :
    serreSaturation K S X ↔
      ∃ Y : A, K Y ∧ Nonempty (S.isoModSerre.Q.obj Y ≅ S.isoModSerre.Q.obj X) := Iff.rfl

/-- **Span characterization of `S`-saturation**: `X ∈ serreSaturation K S` iff `X` is joined to an
object `Y` of `K` by a span `X ←^g D →^f Y` with legs in `S.isoModSerre`. -/
theorem mem_serreSaturation_iff_exists_span {K S : ObjectProperty A} [S.IsSerreClass] {X : A} :
    serreSaturation K S X ↔
      ∃ (Y D : A) (g : D ⟶ X) (f : D ⟶ Y), K Y ∧ S.isoModSerre g ∧ S.isoModSerre f := by
  let q := S.isoModSerre.Q
  refine ⟨fun ⟨Y, hKY, ⟨e⟩⟩ ↦ ?_, fun ⟨Y, D, g, f, hKY, hg, hf⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction q S.isoModSerre e.inv
    have hmap : q.map φ.s ≫ e.inv = q.map φ.f := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have := Localization.inverts q S.isoModSerre φ.s φ.hs
    have : IsIso (q.map φ.f) := by rw [← hmap]; infer_instance
    exact ⟨Y, φ.X', φ.s, φ.f, hKY, φ.hs, (SerreClassLocalization.isIso_map_iff q S φ.f).mp this⟩
  · have := Localization.inverts q S.isoModSerre g hg
    have := Localization.inverts q S.isoModSerre f hf
    exact ⟨Y, hKY, ⟨(asIso (q.map f)).symm ≪≫ asIso (q.map g)⟩⟩

/-- `serreSaturation K S` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsSerreSaturation (K S : ObjectProperty A) [S.IsSerreClass] :
    (serreSaturation K S).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((K.map S.isoModSerre.Q).inverseImage S.isoModSerre.Q).IsClosedUnderIsomorphisms

theorem le_serreSaturation_left (K S : ObjectProperty A) [S.IsSerreClass] :
    K ≤ serreSaturation K S := fun X hX ↦ ⟨X, hX, ⟨Iso.refl _⟩⟩

theorem le_serreSaturation_right (K S : ObjectProperty A) [K.ContainsZero]
    [K.IsClosedUnderIsomorphisms] [S.IsSerreClass] : S ≤ serreSaturation K S := fun X hSX ↦
  ⟨0, K.prop_of_isZero (isZero_zero A),
    ⟨(S.isoModSerre.Q.map_isZero (isZero_zero A)).iso
      ((SerreClassLocalization.isZero_obj_iff S.isoModSerre.Q S X).mpr hSX)⟩⟩

/-- `serreSaturation K S` contains zero objects when `K` does. -/
instance instContainsZeroSerreSaturation (K S : ObjectProperty A) [K.ContainsZero]
    [S.IsSerreClass] : (serreSaturation K S).ContainsZero where
  exists_zero :=
    let ⟨Z, hZ, hKZ⟩ := ContainsZero.exists_zero (P := K)
    ⟨Z, hZ, le_serreSaturation_left K S Z hKZ⟩

/-- `serreSaturation K S` is closed under subobjects when `K` is. -/
instance instIsClosedUnderSubobjectsSerreSaturation (K S : ObjectProperty A)
    [K.IsClosedUnderSubobjects] [S.IsSerreClass] :
    (serreSaturation K S).IsClosedUnderSubobjects where
  prop_of_mono {X' X} m _ hX := by
    let q := S.isoModSerre.Q; have := SerreClassLocalization.preservesMonomorphisms q S
    obtain ⟨Y, hKY, ⟨e⟩⟩ := hX; have : Mono (q.map m ≫ e.inv) := mono_comp _ _
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction q S.isoModSerre (q.map m ≫ e.inv)
    have hmap : q.map φ.s ≫ (q.map m ≫ e.inv) = q.map φ.f := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have : IsIso (q.map φ.s) := Localization.inverts q S.isoModSerre φ.s φ.hs
    have : Mono (q.map φ.f) := by rw [← hmap]; exact mono_comp _ _
    have hf := (SerreClassLocalization.mono_map_iff q S φ.f).mp this
    have : IsIso (q.map (Abelian.factorThruImage φ.f)) :=
      Localization.inverts q S.isoModSerre _ hf.isoModSerre_factorThruImage
    exact ⟨Abelian.image φ.f, K.prop_of_mono (Abelian.image.ι φ.f) hKY,
      ⟨(asIso (q.map (Abelian.factorThruImage φ.f))).symm ≪≫ asIso (q.map φ.s)⟩⟩

/-- `serreSaturation K S` is closed under quotients when `K` is. -/
instance instIsClosedUnderQuotientsSerreSaturation (K S : ObjectProperty A)
    [K.IsClosedUnderQuotients] [S.IsSerreClass] :
    (serreSaturation K S).IsClosedUnderQuotients where
  prop_of_epi {X X''} p _ hX := by
    let q := S.isoModSerre.Q; have := SerreClassLocalization.preservesEpimorphisms q S
    obtain ⟨Y, hKY, ⟨e⟩⟩ := hX; have : Epi (e.hom ≫ q.map p) := epi_comp _ _
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction q S.isoModSerre (e.hom ≫ q.map p)
    have hmap : (e.hom ≫ q.map p) ≫ q.map φ.s = q.map φ.f := by
      rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]
    have : IsIso (q.map φ.s) := Localization.inverts q S.isoModSerre φ.s φ.hs
    have : Epi (q.map φ.f) := by rw [← hmap]; exact epi_comp _ _
    have hf := (SerreClassLocalization.epi_map_iff q S φ.f).mp this
    have : IsIso (q.map (Abelian.image.ι φ.f)) :=
      Localization.inverts q S.isoModSerre _ hf.isoModSerre_image_ι
    exact ⟨Abelian.image φ.f, K.prop_of_epi (Abelian.factorThruImage φ.f) hKY,
      ⟨asIso (q.map (Abelian.image.ι φ.f)) ≪≫ (asIso (q.map φ.s)).symm⟩⟩

/-- `serreSaturation K S` is contained in every Serre class `T` containing both `K` and `S`. -/
theorem serreSaturation_le_of_le {K S T : ObjectProperty A} [S.IsSerreClass] [T.IsSerreClass]
    (hKT : K ≤ T) (hST : S ≤ T) : serreSaturation K S ≤ T := fun X hX ↦
  (inverseImage_isoModSerre_Q_map hST).le X (map_monotone hKT S.isoModSerre.Q _ hX)

theorem serreSaturation_le_serreSup (K S : ObjectProperty A) [S.IsSerreClass] :
    serreSaturation K S ≤ serreSup K S :=
  serreSaturation_le_of_le (le_serreSup_left K S) (le_serreSup_right K S)

/-- For Serre classes `K` and `S`, `serreSaturation K S` is Serre iff it equals `serreSup K S`. -/
theorem isSerreClass_serreSaturation_iff_eq_serreSup (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] :
    (serreSaturation K S).IsSerreClass ↔ serreSaturation K S = serreSup K S :=
  ⟨fun _ ↦ le_antisymm (serreSaturation_le_serreSup K S)
    (serreSup_le (le_serreSaturation_left K S) (le_serreSaturation_right K S)),
   fun h ↦ h ▸ inferInstance⟩

theorem isSerreClass_serreSaturation_iff_isClosedUnderExtensions (K S : ObjectProperty A)
    [K.IsSerreClass] [S.IsSerreClass] :
    (serreSaturation K S).IsSerreClass ↔ (serreSaturation K S).IsClosedUnderExtensions :=
  ⟨fun h ↦ h.toIsClosedUnderExtensions, fun h ↦ { toIsClosedUnderExtensions := h }⟩

theorem serreSaturation_eq_left_of_le {K S : ObjectProperty A} [K.IsSerreClass] [S.IsSerreClass]
    (hSK : S ≤ K) : serreSaturation K S = K :=
  le_antisymm (serreSaturation_le_of_le le_rfl hSK) (le_serreSaturation_left K S)

theorem isSerreClass_serreSaturation_of_le {K S : ObjectProperty A} [K.IsSerreClass]
    [S.IsSerreClass] (hKS : K ≤ S) : (serreSaturation S K).IsSerreClass := by
  rw [serreSaturation_eq_left_of_le hKS]; infer_instance

/-! ### 3B. Full Faithfulness of `K / (K ∩ S) ⥤ A / S` -/

/-- Exact functor `K / (K ∩ S) ⥤ A / S` induced by `K.ι : K.FullSubcategory ⥤ A`. -/
noncomputable def serreSubquotientInclusion (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] : SerreQuotient (S.inverseImage K.ι) ⥤ SerreQuotient S :=
  serreQuotientDesc (S.inverseImage K.ι) (K.ι ⋙ S.isoModSerre.Q) fun X hX ↦
    (SerreClassLocalization.isZero_obj_iff S.isoModSerre.Q S X.obj).mpr hX

/-- Commutation natural isomorphism for `serreSubquotientInclusion K S`. -/
noncomputable def serreSubquotientInclusionCompIso (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] :
    (S.inverseImage K.ι).isoModSerre.Q ⋙ serreSubquotientInclusion K S ≅
      K.ι ⋙ S.isoModSerre.Q :=
  serreQuotientDescCompIso (S.inverseImage K.ι) (K.ι ⋙ S.isoModSerre.Q) _

/-- `serreSubquotientInclusion K S` preserves finite limits. -/
instance instPreservesFiniteLimitsSerreSubquotientInclusion (K S : ObjectProperty A)
    [K.IsSerreClass] [S.IsSerreClass] : PreservesFiniteLimits (serreSubquotientInclusion K S) :=
  inferInstanceAs (PreservesFiniteLimits (serreQuotientDesc (S.inverseImage K.ι) _ _))

/-- `serreSubquotientInclusion K S` preserves finite colimits. -/
instance instPreservesFiniteColimitsSerreSubquotientInclusion (K S : ObjectProperty A)
    [K.IsSerreClass] [S.IsSerreClass] : PreservesFiniteColimits (serreSubquotientInclusion K S) :=
  inferInstanceAs (PreservesFiniteColimits (serreQuotientDesc (S.inverseImage K.ι) _ _))

/-- `serreSubquotientInclusion K S` is additive. -/
instance instAdditiveSerreSubquotientInclusion (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] : (serreSubquotientInclusion K S).Additive :=
  inferInstanceAs (serreQuotientDesc (S.inverseImage K.ι) _ _).Additive

private lemma isoModSerre_inverseImage_ι_iff {K S : ObjectProperty A} [K.IsSerreClass]
    [S.IsSerreClass] {X Y : K.FullSubcategory} (u : X ⟶ Y) :
    (S.inverseImage K.ι).isoModSerre u ↔ S.isoModSerre (K.ι.map u) :=
  and_congr (S.prop_iff_of_iso (PreservesKernel.iso K.ι u))
    (S.prop_iff_of_iso (PreservesCokernel.iso K.ι u))

/-- `serreSubquotientInclusion K S : K / (K ∩ S) ⥤ A / S` is faithful. -/
instance instFaithfulSerreSubquotientInclusion (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] : (serreSubquotientInclusion K S).Faithful := by
  let e := serreSubquotientInclusionCompIso K S
  refine Functor.faithful_of_comp_cancel_zero_of_hasLeftCalculusOfFractions
    (S.inverseImage K.ι).isoModSerre.Q (S.inverseImage K.ι).isoModSerre
    (serreSubquotientInclusion K S) fun X₁ X₂ f hf ↦ ?_
  have hzero : S.isoModSerre.Q.map (K.ι.map f) = 0 := by
    have hnat := e.inv.naturality f; dsimp only [Functor.comp_map] at hnat
    rw [hf, comp_zero] at hnat; exact (cancel_mono (e.inv.app X₂)).mp (by simpa using hnat)
  rw [SerreClassLocalization.map_eq_zero_iff S.isoModSerre.Q S] at hzero
  rw [SerreClassLocalization.map_eq_zero_iff (S.inverseImage K.ι).isoModSerre.Q
    (S.inverseImage K.ι)]
  exact S.prop_of_iso (Abelian.PreservesImage.iso K.ι f).symm hzero

/-- `serreSubquotientInclusion K S : K / (K ∩ S) ⥤ A / S` is full. -/
instance instFullSerreSubquotientInclusion (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] : (serreSubquotientInclusion K S).Full := by
  let K_S := S.inverseImage K.ι; let q₀ := K_S.isoModSerre.Q; let q := S.isoModSerre.Q
  let F := serreSubquotientInclusion K S; let e := serreSubquotientInclusionCompIso K S
  have := Localization.essSurj q₀ K_S.isoModSerre
  suffices hObj : ∀ (X Y : K.FullSubcategory) (φ : q.obj X.obj ⟶ q.obj Y.obj),
      ∃ α : q₀.obj X ⟶ q₀.obj Y, e.inv.app X ≫ F.map α ≫ e.hom.app Y = φ by
    refine ⟨fun {U V} g ↦ ?_⟩
    let X := q₀.objPreimage U; let Y := q₀.objPreimage V
    let iU := q₀.objObjPreimageIso U; let iV := q₀.objObjPreimageIso V
    obtain ⟨α, hα⟩ := hObj X Y (e.inv.app X ≫ F.map iU.hom ≫ g ≫ F.map iV.inv ≫ e.hom.app Y)
    have hα' : F.map α = F.map iU.hom ≫ g ≫ F.map iV.inv :=
      (cancel_epi (e.inv.app X)).mp ((cancel_mono (e.hom.app Y)).mp
        (by simpa only [Category.assoc] using hα))
    exact ⟨iU.inv ≫ α ≫ iV.hom, by simp [F, hα']⟩
  intro X Y φ; obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction q S.isoModSerre φ
  have hrf_eq : q.map rf.s ≫ φ = q.map rf.f := by
    rw [hrf, MorphismProperty.RightFraction.map_s_comp_map]
  let k : kernel rf.s ⟶ Y.obj := kernel.ι rf.s ≫ rf.f
  let pI := Abelian.factorThruImage k; let ιI := Abelian.image.ι k
  let b' := cokernel ιI; let πb := cokernel.π ιI
  have hSπb : S.isoModSerre πb := (S.isoModSerre_iff_of_epi πb).mpr
    (S.prop_of_iso (kernelCokernelπIsoOfMono ιI).symm (S.prop_of_epi pI rf.hs.1))
  have hker_zero : kernel.ι rf.s ≫ (rf.f ≫ πb) = 0 := by
    calc kernel.ι rf.s ≫ rf.f ≫ πb = k ≫ cokernel.π ιI := (Category.assoc _ _ _).symm
      _ = (pI ≫ ιI) ≫ cokernel.π ιI := by rw [Abelian.image.fac k]
      _ = pI ≫ (ιI ≫ cokernel.π ιI) := Category.assoc _ _ _
      _ = 0 := by rw [cokernel.condition, comp_zero]
  let g₀ := cokernel.desc (kernel.ι rf.s) (rf.f ≫ πb) hker_zero
  let pa := Abelian.factorThruImage rf.s; let ιa := Abelian.image.ι rf.s
  let g := (Abelian.coimageIsoImage rf.s).inv ≫ g₀
  have hpa_g : pa ≫ g = rf.f ≫ πb := by
    have hfac : Abelian.coimage.π rf.s ≫ (Abelian.coimageIsoImage rf.s).hom = pa := by
      rw [← cancel_mono ιa]; simp [pa, ιa]
    calc pa ≫ g = Abelian.coimage.π rf.s ≫ (Abelian.coimageIsoImage rf.s).hom ≫
          (Abelian.coimageIsoImage rf.s).inv ≫ g₀ := by rw [← hfac, Category.assoc]
      _ = rf.f ≫ πb := by simp [g₀, cokernel.π_desc]
  have hSιa := rf.hs.2.isoModSerre_image_ι
  let X' : K.FullSubcategory := ⟨Abelian.image rf.s, K.prop_of_mono ιa X.property⟩
  let Y' : K.FullSubcategory := ⟨b', K.prop_of_epi πb Y.property⟩
  let ιa' : X' ⟶ X := K.homMk ιa; let g' : X' ⟶ Y' := K.homMk g; let πb' : Y ⟶ Y' := K.homMk πb
  have := Localization.inverts q₀ K_S.isoModSerre ιa'
    ((isoModSerre_inverseImage_ι_iff ιa').mpr hSιa)
  have := Localization.inverts q₀ K_S.isoModSerre πb'
    ((isoModSerre_inverseImage_ι_iff πb').mpr hSπb)
  have hIso_ιa := Localization.inverts q S.isoModSerre ιa hSιa
  have := Localization.inverts q S.isoModSerre pa rf.hs.1.isoModSerre_factorThruImage
  have := Localization.inverts q S.isoModSerre rf.s rf.hs
  have hIso_πb := Localization.inverts q S.isoModSerre πb hSπb
  refine ⟨inv (q₀.map ιa') ≫ q₀.map g' ≫ inv (q₀.map πb'), ?_⟩
  have hnat : ∀ {U V : K.FullSubcategory} (u : U ⟶ V),
      e.inv.app U ≫ F.map (q₀.map u) ≫ e.hom.app V = q.map (K.ι.map u) := fun u ↦ by
    have h := e.hom.naturality u
    change F.map (q₀.map u) ≫ e.hom.app _ = e.hom.app _ ≫ q.map (K.ι.map u) at h
    rw [h, Iso.inv_hom_id_app_assoc]
  have hinv : ∀ {U V : K.FullSubcategory} (u : U ⟶ V)
      [IsIso (q₀.map u)] [IsIso (q.map (K.ι.map u))],
      e.inv.app V ≫ F.map (inv (q₀.map u)) ≫ e.hom.app U = inv (q.map (K.ι.map u)) := fun u _ _ ↦
    IsIso.eq_inv_of_hom_inv_id <| by rw [← hnat u]; dsimp [q₀, F]; simp
  have : IsIso (q.map (K.ι.map ιa')) := hIso_ιa; have : IsIso (q.map (K.ι.map πb')) := hIso_πb
  have hcalc : e.inv.app X ≫ F.map (inv (q₀.map ιa') ≫ q₀.map g' ≫ inv (q₀.map πb')) ≫
      e.hom.app Y = inv (q.map ιa) ≫ q.map g ≫ inv (q.map πb) := by
    calc e.inv.app X ≫ F.map (inv (q₀.map ιa') ≫ q₀.map g' ≫ inv (q₀.map πb')) ≫ e.hom.app Y
        = (e.inv.app X ≫ F.map (inv (q₀.map ιa')) ≫ e.hom.app X') ≫
            (e.inv.app X' ≫ F.map (q₀.map g') ≫ e.hom.app Y') ≫
            (e.inv.app Y' ≫ F.map (inv (q₀.map πb')) ≫ e.hom.app Y) := by dsimp [q₀, F]; simp
      _ = inv (q.map ιa) ≫ q.map g ≫ inv (q.map πb) := by rw [hinv ιa', hnat g', hinv πb']; rfl
  rw [hcalc, ← cancel_epi (q.map rf.s), hrf_eq]
  calc q.map rf.s ≫ inv (q.map ιa) ≫ q.map g ≫ inv (q.map πb)
      = q.map pa ≫ (q.map ιa ≫ inv (q.map ιa)) ≫ q.map g ≫ inv (q.map πb) := by
          rw [show q.map rf.s = q.map pa ≫ q.map ιa from by rw [← q.map_comp, Abelian.image.fac]]
          simp only [Category.assoc]
    _ = (q.map rf.f ≫ q.map πb) ≫ inv (q.map πb) := by
          rw [IsIso.hom_inv_id, Category.id_comp, ← Category.assoc, ← q.map_comp, hpa_g, q.map_comp]
    _ = q.map rf.f := by simp

/-- Bundled `FullyFaithful` witness for `serreSubquotientInclusion K S`. -/
noncomputable def fullyFaithfulSerreSubquotientInclusion (K S : ObjectProperty A) [K.IsSerreClass]
    [S.IsSerreClass] : (serreSubquotientInclusion K S).FullyFaithful := .ofFullyFaithful _

end Saturation

/-! ### 4. Saturated Abelian Categories, Permanence, Two-Step Criterion, and Condition `(AS)` -/

section SaturatedAbelian

/-- An abelian category `A` is *saturated* when `serreSaturation K S` is a Serre class for all
Serre classes `K` and `S` of `A`. -/
class IsSaturatedAbelian (A : Type u) [Category.{v} A] [Abelian A] : Prop where
  /-- Every `S`-saturation of a Serre class `K` is a Serre class. -/
  isSerreClass_serreSaturation (K S : ObjectProperty A) [K.IsSerreClass] [S.IsSerreClass] :
    (serreSaturation K S).IsSerreClass

attribute [scoped instance] IsSaturatedAbelian.isSerreClass_serreSaturation

theorem serreSaturation_eq_serreSup {A : Type u} [Category.{v} A] [Abelian A]
    [IsSaturatedAbelian A] (K S : ObjectProperty A) [K.IsSerreClass] [S.IsSerreClass] :
    serreSaturation K S = serreSup K S :=
  (isSerreClass_serreSaturation_iff_eq_serreSup K S).mp inferInstance

/-- Exact functors map `S`-saturations into `(S')`-saturations under `inverseImage`. -/
theorem serreSaturation_le_inverseImage_of_exact {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {K S : ObjectProperty A} {K' S' : ObjectProperty B}
    [S.IsSerreClass] [S'.IsSerreClass] (hK : K ≤ K'.inverseImage F)
    (hS : S ≤ S'.inverseImage F) :
    serreSaturation K S ≤ (serreSaturation K' S').inverseImage F := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  intro X hX; obtain ⟨Y, D, g, f, hKY, hg, hf⟩ := mem_serreSaturation_iff_exists_span.mp hX
  have map_isoMod : ∀ {U V : A} (u : U ⟶ V), S.isoModSerre u → S'.isoModSerre (F.map u) :=
    fun u ⟨hu₁, hu₂⟩ ↦ ⟨S'.prop_of_iso (PreservesKernel.iso F u) (hS _ hu₁),
      S'.prop_of_iso (PreservesCokernel.iso F u) (hS _ hu₂)⟩
  exact mem_serreSaturation_iff_exists_span.mpr
    ⟨F.obj Y, F.obj D, F.map g, F.map f, hK Y hKY, map_isoMod g hg, map_isoMod f hf⟩

/-- An equivalence of abelian categories commutes with `serreSaturation` via `inverseImage`. -/
theorem Equivalence.inverseImage_serreSaturation {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (e : A ≌ B) (K' S' : ObjectProperty B)
    [K'.IsClosedUnderIsomorphisms] [S'.IsSerreClass] :
    (serreSaturation K' S').inverseImage e.functor =
      serreSaturation (K'.inverseImage e.functor) (S'.inverseImage e.functor) := by
  refine le_antisymm ?_ (serreSaturation_le_inverseImage_of_exact e.functor le_rfl le_rfl)
  intro X hX
  have h1 := serreSaturation_le_inverseImage_of_exact e.inverse (K := K') (S := S')
    (K' := K'.inverseImage e.functor) (S' := S'.inverseImage e.functor)
    (fun Y hY ↦ K'.prop_of_iso (e.counitIso.app Y).symm hY)
    (fun Y hY ↦ S'.prop_of_iso (e.counitIso.app Y).symm hY) (e.functor.obj X) hX
  exact (serreSaturation (K'.inverseImage e.functor) (S'.inverseImage e.functor)).prop_of_iso
    (e.unitIso.app X).symm h1

/-- Along `e : A ≌ B`, `serreSaturation K' S'` is Serre iff the pulled-back saturation is Serre. -/
theorem Equivalence.isSerreClass_serreSaturation_iff {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (e : A ≌ B) (K' S' : ObjectProperty B)
    [K'.IsSerreClass] [S'.IsSerreClass] :
    (serreSaturation K' S').IsSerreClass ↔
      (serreSaturation (K'.inverseImage e.functor) (S'.inverseImage e.functor)).IsSerreClass := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← Equivalence.inverseImage_serreSaturation e K' S']; infer_instance
  · have hEq : serreSaturation K' S' =
        (serreSaturation (K'.inverseImage e.functor)
          (S'.inverseImage e.functor)).inverseImage e.inverse := by
      ext Y; rw [← Equivalence.inverseImage_serreSaturation e K' S']
      exact (serreSaturation K' S').prop_iff_of_iso (e.counitIso.app Y).symm
    rw [hEq]; infer_instance

theorem IsSaturatedAbelian.of_equivalence {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] [IsSaturatedAbelian A] (e : A ≌ B) :
    IsSaturatedAbelian B where
  isSerreClass_serreSaturation K' S' :=
    (Equivalence.isSerreClass_serreSaturation_iff e K' S').mpr inferInstance

theorem Equivalence.isSaturatedAbelian_iff {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (e : A ≌ B) :
    IsSaturatedAbelian A ↔ IsSaturatedAbelian B :=
  ⟨fun _ ↦ .of_equivalence e, fun _ ↦ .of_equivalence e.symm⟩

private lemma exists_iso_inverseImage_ι_of_iso {A : Type u} [Category.{v} A] [Abelian A]
    (B S : ObjectProperty A) [B.IsSerreClass] [S.IsSerreClass]
    {S' : ObjectProperty B.FullSubcategory} [S'.IsSerreClass] (hS : S.inverseImage B.ι = S')
    {Y X : B.FullSubcategory} (i : S.isoModSerre.Q.obj Y.obj ≅ S.isoModSerre.Q.obj X.obj) :
    Nonempty (S'.isoModSerre.Q.obj Y ≅ S'.isoModSerre.Q.obj X) := by
  let cIso := serreSubquotientInclusionCompIso B S
  obtain ⟨j⟩ := (⟨(fullyFaithfulSerreSubquotientInclusion B S).preimageIso
    (cIso.app Y ≪≫ i ≪≫ (cIso.app X).symm)⟩ : Nonempty _)
  exact ⟨by subst hS; exact j⟩

/-- Saturation is inherited by Serre subcategories (`B.FullSubcategory`). -/
instance instIsSaturatedAbelianFullSubcategory {A : Type u} [Category.{v} A] [Abelian A]
    [IsSaturatedAbelian A] (B : ObjectProperty A) [B.IsSerreClass] :
    IsSaturatedAbelian B.FullSubcategory where
  isSerreClass_serreSaturation := by
    intro K' S' _ _; let K := K'.map B.ι; let S := S'.map B.ι
    have := isSerreClass_map_ι K'; have := isSerreClass_map_ι S'
    have hS' : S.inverseImage B.ι = S' := inverseImage_ι_map_ι S'
    have hK' : K.inverseImage B.ι = K' := inverseImage_ι_map_ι K'
    have hEq : serreSaturation K' S' = (serreSaturation K S).inverseImage B.ι := by
      ext X; refine ⟨fun hX ↦ serreSaturation_le_inverseImage_of_exact B.ι (by rw [hK'])
        (by rw [hS']) X hX, fun ⟨Z, hKZ, ⟨iZ⟩⟩ ↦ ?_⟩
      let Y : B.FullSubcategory := ⟨Z, map_ι_le K' Z hKZ⟩; have hKY : K.inverseImage B.ι Y := hKZ
      exact ⟨Y, hK' ▸ hKY, exists_iso_inverseImage_ι_of_iso B S hS' iZ⟩
    rw [hEq]; infer_instance

/-- Saturation is inherited by Serre quotients (`SerreQuotient S`). -/
instance instIsSaturatedAbelianSerreQuotient {A : Type u} [Category.{v} A] [Abelian A]
    [IsSaturatedAbelian A] (S : ObjectProperty A) [S.IsSerreClass] :
    IsSaturatedAbelian (SerreQuotient S) where
  isSerreClass_serreSaturation := by
    intro K' T' _ _
    let q := S.isoModSerre.Q; let K := K'.inverseImage q; let T := T'.inverseImage q
    have : ((serreSaturation K T).map q).IsSerreClass :=
      isSerreClass_map_isoModSerre_Q
        ((le_inverseImage_isoModSerre_Q S T').trans (le_serreSaturation_right K T))
    rw [isSerreClass_serreSaturation_iff_eq_serreSup]
    refine le_antisymm (serreSaturation_le_serreSup K' T')
      ((serreSup_le ((map_isoModSerre_Q_inverseImage S K').symm.trans_le
          (map_monotone (le_serreSaturation_left K T) q))
        ((map_isoModSerre_Q_inverseImage S T').symm.trans_le
          (map_monotone (le_serreSaturation_right K T) q))).trans
        ((map_monotone (serreSaturation_le_inverseImage_of_exact q le_rfl le_rfl) q).trans_eq
          (map_isoModSerre_Q_inverseImage S (serreSaturation K' T'))))

/-! ### 4B. Two-Step Criterion, Condition `(AS)`, and `Noetherian + (AS) ⟹ Saturated` -/

/-- **Two-step saturation criterion**: if every `M` in `serreSup K S` has a subobject `U` either in
`S` with quotient in `K` or in `K` with quotient in `S`, then `serreSaturation K S` is Serre. -/
theorem isSerreClass_serreSaturation_of_twoStep {A : Type u} [Category.{v} A] [Abelian A]
    {K S : ObjectProperty A} [K.IsSerreClass] [S.IsSerreClass]
    (hTwo : ∀ M : A, serreSup K S M →
      ∃ U : Subobject M,
        (S (U : A) ∧ K (cokernel U.arrow)) ∨ (K (U : A) ∧ S (cokernel U.arrow))) :
    (serreSaturation K S).IsSerreClass := by
  rw [isSerreClass_serreSaturation_iff_eq_serreSup]
  refine le_antisymm (serreSaturation_le_serreSup K S) fun M hM ↦ ?_
  let q := S.isoModSerre.Q; obtain ⟨U, ⟨hSU, hKQ⟩ | ⟨hKU, hSQ⟩⟩ := hTwo M hM
  · have hπ : S.isoModSerre (cokernel.π U.arrow) := (S.isoModSerre_iff_of_epi _).mpr
      (S.prop_of_iso (kernelCokernelπIsoOfMono U.arrow).symm hSU)
    have : IsIso (q.map (cokernel.π U.arrow)) := Localization.inverts q S.isoModSerre _ hπ
    exact ⟨cokernel U.arrow, hKQ, ⟨(asIso (q.map (cokernel.π U.arrow))).symm⟩⟩
  · have : IsIso (q.map U.arrow) :=
      Localization.inverts q S.isoModSerre U.arrow (S.isoModSerre_of_mono U.arrow hSQ)
    exact ⟨(U : A), hKU, ⟨asIso (q.map U.arrow)⟩⟩

private lemma subobject_eq_bot_iff_isZero {A : Type u} [Category.{v} A] [Abelian A] {X : A}
    (U : Subobject X) : U = ⊥ ↔ IsZero (U : A) :=
  ⟨fun h ↦ h ▸ (isZero_zero A).of_iso Subobject.botCoeIsoZero,
   fun hZ ↦ le_bot_iff.mp (Subobject.le_of_comm 0 (hZ.eq_of_src _ _))⟩

/-- **Condition `(AS)` (`IsSerreDetectedBySubobjects`)**: membership in any Serre class of `A` is
detected by nonzero subobjects. -/
class IsSerreDetectedBySubobjects (A : Type u) [Category.{v} A] [Abelian A] : Prop where
  /-- If every nonzero subobject of `X` contains a nonzero subobject in `T`, then `T X`. -/
  prop_of_subobjects (T : ObjectProperty A) [T.IsSerreClass] (X : A) :
    (∀ U : Subobject X, U ≠ ⊥ → ∃ V : Subobject X, V ≠ ⊥ ∧ V ≤ U ∧ T (V : A)) → T X

/-- Monomorphism formulation of condition `(AS)` (`IsSerreDetectedBySubobjects`). -/
theorem isSerreDetectedBySubobjects_iff_mono (A : Type u) [Category.{v} A] [Abelian A] :
    IsSerreDetectedBySubobjects A ↔
      ∀ (T : ObjectProperty A) [T.IsSerreClass] (X : A),
        (∀ ⦃U : A⦄ (i : U ⟶ X) [Mono i], ¬ IsZero U →
          ∃ (V : A) (j : V ⟶ U) (_ : Mono j), ¬ IsZero V ∧ T V) → T X := by
  refine ⟨fun h T _ X hMono ↦ h.prop_of_subobjects T X fun U hU ↦ ?_, fun h ↦ ⟨fun T _ X hSub ↦ ?_⟩⟩
  · obtain ⟨V, j, _, hVZ, hTV⟩ := hMono U.arrow (mt (subobject_eq_bot_iff_isZero U).mpr hU)
    exact ⟨Subobject.mk (j ≫ U.arrow), mt (subobject_eq_bot_iff_isZero _).mp
        (fun hZ ↦ hVZ (hZ.of_iso (Subobject.underlyingIso (j ≫ U.arrow)).symm)),
      Subobject.mk_le_of_comm j rfl,
      T.prop_of_iso (Subobject.underlyingIso (j ≫ U.arrow)).symm hTV⟩
  · refine h T X fun U i _ hUZ ↦ ?_
    let Usub := Subobject.mk i
    have hUsub : Usub ≠ ⊥ := mt (subobject_eq_bot_iff_isZero Usub).mp
      (fun hZ ↦ hUZ (hZ.of_iso (Subobject.underlyingIso i).symm))
    obtain ⟨V, hVbot, hVU, hTV⟩ := hSub Usub hUsub
    exact ⟨(V : A), Subobject.ofLE V Usub hVU ≫ (Subobject.underlyingIso i).hom,
      mono_comp _ _, mt (subobject_eq_bot_iff_isZero V).mpr hVbot, hTV⟩

theorem IsSerreDetectedBySubobjects.of_equivalence {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] [IsSerreDetectedBySubobjects A] (e : A ≌ B) :
    IsSerreDetectedBySubobjects B := by
  rw [isSerreDetectedBySubobjects_iff_mono]; intro T _ X hMono
  refine T.prop_of_iso (e.counitIso.app X) ((isSerreDetectedBySubobjects_iff_mono A).mp
    inferInstance (T.inverseImage e.functor) (e.inverse.obj X) fun U i _ hUZ ↦ ?_)
  obtain ⟨V, j, _, hVZ, hTV⟩ := hMono (e.functor.map i ≫ e.counitIso.hom.app X)
    (fun hZ ↦ hUZ ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app U)))
  exact ⟨e.inverse.obj V, e.inverse.map j ≫ e.unitIso.inv.app U, mono_comp _ _,
    fun hZ ↦ hVZ ((e.functor.map_isZero hZ).of_iso (e.counitIso.app V).symm),
    T.prop_of_iso (e.counitIso.app V).symm hTV⟩

theorem Equivalence.isSerreDetectedBySubobjects_iff {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (e : A ≌ B) :
    IsSerreDetectedBySubobjects A ↔ IsSerreDetectedBySubobjects B :=
  ⟨fun _ ↦ .of_equivalence e, fun _ ↦ .of_equivalence e.symm⟩

private inductive serreFiltration {A : Type u} [Category.{v} A] [Abelian A]
    (K S : ObjectProperty A) : ObjectProperty A
  | of_isZero {X : A} : IsZero X → serreFiltration K S X
  | of_iso {X Y : A} : (X ≅ Y) → serreFiltration K S X → serreFiltration K S Y
  | of_left {X : A} : K X → serreFiltration K S X
  | of_right {X : A} : S X → serreFiltration K S X
  | of_shortExact {C : ShortComplex A} :
      C.ShortExact → serreFiltration K S C.X₁ → serreFiltration K S C.X₃ →
        serreFiltration K S C.X₂

private lemma serreFiltration_of_mono {A : Type u} [Category.{v} A] [Abelian A]
    {K S : ObjectProperty A} [K.IsSerreClass] [S.IsSerreClass] {Y : A}
    (hY : serreFiltration K S Y) :
    ∀ {X : A} (m : X ⟶ Y) [Mono m], serreFiltration K S X := by
  induction hY with
  | of_isZero hZ => exact fun m _ ↦ .of_isZero (IsZero.of_mono m hZ)
  | of_iso e _ ih => exact fun m _ ↦ ih (m ≫ e.inv)
  | of_left hK => exact fun m _ ↦ .of_left (K.prop_of_mono m hK)
  | of_right hS => exact fun m _ ↦ .of_right (S.prop_of_mono m hS)
  | @of_shortExact C hC _ _ ih₁ ih₃ =>
    intro X m _; let T := Subobject.mk m
    let P₁ := (Subobject.pullback C.f).obj T; let P₃ := imageSubobject (T.arrow ≫ C.g)
    exact .of_iso (Subobject.underlyingIso m) (.of_shortExact (hC.subobject T)
      (@ih₁ _ P₁.arrow (Subobject.arrow_mono P₁)) (@ih₃ _ P₃.arrow (Subobject.arrow_mono P₃)))

private lemma serreFiltration_of_epi {A : Type u} [Category.{v} A] [Abelian A]
    {K S : ObjectProperty A} [K.IsSerreClass] [S.IsSerreClass] {X : A}
    (hX : serreFiltration K S X) :
    ∀ {Y : A} (p : X ⟶ Y) [Epi p], serreFiltration K S Y := by
  induction hX with
  | of_isZero hZ => exact fun p _ ↦ .of_isZero (IsZero.of_epi p hZ)
  | of_iso e _ ih => exact fun p _ ↦ ih (e.hom ≫ p)
  | of_left hK => exact fun p _ ↦ .of_left (K.prop_of_epi p hK)
  | of_right hS => exact fun p _ ↦ .of_right (S.prop_of_epi p hS)
  | @of_shortExact C hC _ _ ih₁ ih₃ =>
    intro Y p _
    let u := C.f ≫ p; let pI := Abelian.factorThruImage u; let ιI := Abelian.image.ι u
    have hf_zero : C.f ≫ (p ≫ cokernel.π ιI) = 0 := by
      calc C.f ≫ p ≫ cokernel.π ιI = u ≫ cokernel.π ιI := (Category.assoc _ _ _).symm
        _ = (pI ≫ ιI) ≫ cokernel.π ιI := by rw [Abelian.image.fac u]
        _ = pI ≫ (ιI ≫ cokernel.π ιI) := Category.assoc _ _ _
        _ = 0 := by rw [cokernel.condition, comp_zero]
    obtain ⟨q₃, hq₃⟩ := CokernelCofork.IsColimit.desc' hC.gIsCokernel (p ≫ cokernel.π ιI) hf_zero
    have : Epi (C.g ≫ q₃) := by rw [show C.g ≫ q₃ = p ≫ cokernel.π ιI from hq₃]; exact epi_comp _ _
    have := epi_of_epi C.g q₃
    exact .of_shortExact (shortExact_cokernel_of_mono ιI) (ih₁ pI) (ih₃ q₃)

private lemma serreFiltration_eq_serreSup {A : Type u} [Category.{v} A] [Abelian A]
    (K S : ObjectProperty A) [K.IsSerreClass] [S.IsSerreClass] :
    serreFiltration K S = serreSup K S := by
  have : (serreFiltration K S).IsSerreClass :=
    { exists_zero := ⟨0, isZero_zero A, .of_isZero (isZero_zero A)⟩
      prop_of_mono := fun m _ hY ↦ serreFiltration_of_mono hY m
      prop_of_epi := fun p _ hX ↦ serreFiltration_of_epi hX p
      prop_X₂_of_shortExact := fun hC h₁ h₃ ↦ .of_shortExact hC h₁ h₃ }
  refine le_antisymm (fun X hX ↦ ?_) (serreSup_le (fun _ ↦ .of_left) (fun _ ↦ .of_right))
  induction hX with
  | of_isZero hZ => exact (serreSup K S).prop_of_isZero hZ
  | of_iso e _ ih => exact (serreSup K S).prop_of_iso e ih
  | of_left hK => exact le_serreSup_left K S _ hK
  | of_right hS => exact le_serreSup_right K S _ hS
  | of_shortExact hC _ _ ih₁ ih₃ => exact (serreSup K S).prop_X₂_of_shortExact hC ih₁ ih₃

private lemma exists_mono_of_serreFiltration {A : Type u} [Category.{v} A] [Abelian A]
    {K S : ObjectProperty A} {W : A} (hW : serreFiltration K S W) (hWZ : ¬ IsZero W) :
    ∃ (V : A) (j : V ⟶ W) (_ : Mono j), ¬ IsZero V ∧ (K V ∨ S V) := by
  induction hW with
  | of_isZero hZ => exact False.elim (hWZ hZ)
  | of_iso e _ ih =>
    obtain ⟨V, j, _, hVZ, hKS⟩ := ih (fun hZ ↦ hWZ (hZ.of_iso e.symm))
    exact ⟨V, j ≫ e.hom, mono_comp _ _, hVZ, hKS⟩
  | of_left hK => exact ⟨_, 𝟙 _, inferInstance, hWZ, Or.inl hK⟩
  | of_right hS => exact ⟨_, 𝟙 _, inferInstance, hWZ, Or.inr hS⟩
  | @of_shortExact C hC _ _ ih₁ ih₃ =>
    by_cases hZ₁ : IsZero C.X₁
    · have : Mono C.g := hC.exact.mono_g (hZ₁.eq_of_src C.f 0)
      have := hC.epi_g; have : IsIso C.g := isIso_of_mono_of_epi C.g
      obtain ⟨V, j, _, hVZ, hKS⟩ := ih₃ (fun hZ₃ ↦ hWZ (hZ₃.of_iso (asIso C.g)))
      exact ⟨V, j ≫ inv C.g, mono_comp _ _, hVZ, hKS⟩
    · have := hC.mono_f
      obtain ⟨V, j, _, hVZ, hKS⟩ := ih₁ hZ₁; exact ⟨V, j ≫ C.f, mono_comp _ _, hVZ, hKS⟩

/-- **Noetherian abelian categories satisfying `(AS)` are saturated**: if every object of `A` is
Noetherian (`IsNoetherianObject`) and `A` satisfies `IsSerreDetectedBySubobjects`, then
`IsSaturatedAbelian A` holds. -/
theorem isSaturatedAbelian_of_isNoetherianObject_of_isSerreDetectedBySubobjects
    (A : Type u) [Category.{v} A] [Abelian A] [∀ X : A, IsNoetherianObject X]
    [IsSerreDetectedBySubobjects A] : IsSaturatedAbelian A where
  isSerreClass_serreSaturation K S := by
    refine isSerreClass_serreSaturation_of_twoStep fun M hM ↦ ?_
    obtain ⟨M₁, hM₁max⟩ := exists_maximal_of_wellFoundedGT (fun U : Subobject M ↦ S (U : A))
      ⟨⊥, S.prop_of_isZero ((isZero_zero A).of_iso Subobject.botCoeIsoZero)⟩
    let N := cokernel M₁.arrow; let π := cokernel.π M₁.arrow
    have hNoS : ∀ W : Subobject N, S (W : A) → W = ⊥ := fun W hSW ↦ by
      let U := (Subobject.pullback π).obj W
      have hM₁_le_U : M₁ ≤ U := (Subobject.arrow_factors_iff_le M₁ U).mp ((U.factors_iff _).mpr
        ⟨(Subobject.isPullback π W).lift 0 M₁.arrow (by simp [π]),
          (Subobject.isPullback π W).lift_snd _ _ _⟩)
      have hPullTop : (Subobject.pullback M₁.arrow).obj U = ⊤ := eq_top_iff.mpr (by
        rw [← Subobject.pullback_self M₁.arrow, Subobject.mk_arrow]
        exact leOfHom ((Subobject.pullback M₁.arrow).map (homOfLE hM₁_le_U)))
      have hSX₁ := S.prop_of_iso (Subobject.isoOfEq _ ⊤ hPullTop ≪≫
        asIso (⊤ : Subobject (M₁ : A)).arrow).symm hM₁max.1
      have hSX₃ : S (imageSubobject (U.arrow ≫ π) : A) := by
        rw [Subobject.imageSubobject_pullback_arrow_comp_of_epi π W]; exact hSW
      have hUM₁ := hM₁max.eq_of_ge (S.prop_X₂_of_shortExact
        ((shortExact_cokernel_of_mono M₁.arrow).subobject U) hSX₁ hSX₃) hM₁_le_U
      calc W = imageSubobject (U.arrow ≫ π) :=
              (Subobject.imageSubobject_pullback_arrow_comp_of_epi π W).symm
        _ = imageSubobject (M₁.arrow ≫ π) := Subobject.imageSubobject_arrow_comp_congr hUM₁ π
        _ = ⊥ := by rw [cokernel.condition, imageSubobject_zero]
    have hKN : K N := (isSerreDetectedBySubobjects_iff_mono A).mp inferInstance K N fun W i _ hWZ ↦
      by
      have hW_filt : serreFiltration K S W := by
        rw [serreFiltration_eq_serreSup]; exact (serreSup K S).prop_of_mono i
          ((serreSup K S).prop_of_epi π hM)
      obtain ⟨V, j, _, hVZ, hKV | hSV⟩ := exists_mono_of_serreFiltration hW_filt hWZ
      · exact ⟨V, j, inferInstance, hVZ, hKV⟩
      · exfalso; let Vsub := Subobject.mk (j ≫ i)
        exact hVZ (((subobject_eq_bot_iff_isZero Vsub).mp (hNoS Vsub
          (S.prop_of_iso (Subobject.underlyingIso (j ≫ i)).symm hSV))).of_iso
            (Subobject.underlyingIso (j ≫ i)).symm)
    exact ⟨M₁, Or.inl ⟨hM₁max.1, hKN⟩⟩

end SaturatedAbelian

/-! ### 5. Finitely Generated Modules over Left and Commutative Noetherian Rings -/

section FGModuleHelpers

variable {R : Type u} [Ring R]

/-- Underlying injectivity implies categorical `Mono` in `FGModuleCat R`. -/
theorem mono_of_injective_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N)
    (hf : Function.Injective f.hom.hom) : Mono f :=
  (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr hf)

/-- Underlying surjectivity implies categorical `Epi` in `FGModuleCat R`. -/
theorem epi_of_surjective_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N)
    (hf : Function.Surjective f.hom.hom) : Epi f :=
  (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).mpr hf)

/-- Over a left Noetherian ring, categorical `Mono` in `FGModuleCat R` implies injectivity. -/
theorem injective_of_mono_fg [IsNoetherianRing R] {M N : FGModuleCat.{v} R} (f : M ⟶ N)
    [Mono f] : Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)))

/-- Categorical `Epi` in `FGModuleCat R` implies surjectivity. -/
theorem surjective_of_epi_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N) [Epi f] :
    Function.Surjective f.hom.hom :=
  (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)))

/-- Set-theoretic short exactness produces a categorical `ShortExact` complex in `FGModuleCat R`. -/
theorem shortExact_of_exact_fg [IsNoetherianRing R] {M N P : FGModuleCat.{v} R}
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    (ShortComplex.mk (FGModuleCat.ofHom f) (FGModuleCat.ofHom g) (by
      ext x; exact (hfg (f x)).mpr ⟨x, rfl⟩)).ShortExact := by
  have : Mono (FGModuleCat.ofHom (R := R) f) := mono_of_injective_fg _ hf
  have : Epi (FGModuleCat.ofHom (R := R) g) := epi_of_surjective_fg _ hg
  exact ShortComplex.ShortExact.mk
    ((ShortComplex.exact_map_iff_of_faithful _ (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).mp
      <| by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext y; exact (hfg y).symm)

/-- Categorical exactness in `FGModuleCat R` over a left Noetherian ring implies
`Function.Exact`. -/
theorem exact_of_exact_fg [IsNoetherianRing R] {S : ShortComplex (FGModuleCat.{v} R)}
    (hS : S.Exact) : Function.Exact S.f.hom.hom S.g.hom.hom := by
  have hMod : (S.map (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).Exact :=
    (ShortComplex.exact_map_iff_of_faithful S
      (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).mpr hS
  rwa [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hMod

/-- Every finitely generated module over a left Noetherian ring is a Noetherian object in
`FGModuleCat R`. -/
scoped instance instIsNoetherianObjectFGModuleCat [IsNoetherianRing R] (M : FGModuleCat.{v} R) :
    IsNoetherianObject M := by
  have : IsNoetherian R M := inferInstance
  have : IsNoetherianObject ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj M) :=
    (ModuleCat.isNoetherianObject_iff M.obj).mpr this
  exact isNoetherianObject_of_fullyFaithful (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))

end FGModuleHelpers

section CommNoetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- For a commutative Noetherian ring `R`, `FGModuleCat R` satisfies condition `(AS)`. -/
instance instIsSerreDetectedBySubobjectsFGModuleCat :
    IsSerreDetectedBySubobjects (FGModuleCat.{v} R) := by
  rw [isSerreDetectedBySubobjects_iff_mono]; intro T _ M hMono
  have spanQuot : ∀ {N : Type v} [AddCommGroup N] [Module R N] (z : N) {q : Ideal R},
      (∀ r : R, r • z = 0 ↔ r ∈ q) → Nonempty (Submodule.span R {z} ≃ₗ[R] R ⧸ q) := fun z q hz ↦
    ⟨((Submodule.quotEquivOfEq _ _ (by ext r; exact (hz r).symm)).trans
      ((LinearMap.toSpanSingleton R _ z).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := R) z)))).symm⟩
  have hAss : ∀ {q : Ideal R}, q ∈ associatedPrimes R M →
      ∃ W : FGModuleCat.{v} R, T W ∧ Nonempty (W ≃ₗ[R] R ⧸ q) := by
    intro q hq; obtain ⟨hqPrime, y, hy⟩ := isAssociatedPrime_iff.mp hq
    have := Module.Finite.span_singleton R y
    let Q := FGModuleCat.of R (Submodule.span R {y})
    let sub : Q ⟶ M := FGModuleCat.ofHom (Submodule.span R {y}).subtype
    have : Mono sub := mono_of_injective_fg sub (Submodule.span R {y}).injective_subtype
    obtain ⟨eQ⟩ := spanQuot (q := q) y fun r ↦ by
      rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot]
    have : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hqPrime.ne_top
    have : Nontrivial Q := eQ.toEquiv.nontrivial
    have hQ_nz : ¬ IsZero Q := by
      rw [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]; infer_instance
    obtain ⟨V, j, _, hV_nz, hTV⟩ := hMono sub hQ_nz
    have : Nontrivial V := by
      rwa [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hV_nz
    obtain ⟨v, hv0⟩ := exists_ne (0 : V); have := Module.Finite.span_singleton R v
    let W := FGModuleCat.of R (Submodule.span R {v})
    let wSub : W ⟶ V := FGModuleCat.ofHom (Submodule.span R {v}).subtype
    have : Mono wSub := mono_of_injective_fg wSub (Submodule.span R {v}).injective_subtype
    have hj_inj := injective_of_mono_fg j
    have hejv0 : eQ (j.hom.hom v) ≠ 0 :=
      fun h0 ↦ hv0 (hj_inj (eQ.injective (by simpa using h0)))
    obtain ⟨eW⟩ := spanQuot (q := q) v fun r ↦ by
      have hinj : r • v = 0 ↔ eQ (j.hom.hom (r • v)) = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ hj_inj (eQ.injective (by simpa using h))⟩
      rw [hinj, map_smul, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        mul_eq_zero, or_iff_left hejv0, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨W, T.prop_of_mono wSub hTV, ⟨eW⟩⟩
  have hSupp : ∀ {p : PrimeSpectrum R}, p ∈ Module.support R M →
      ∀ (N : FGModuleCat.{v} R), Nonempty (N ≃ₗ[R] R ⧸ p.asIdeal) → T N := by
    intro p hp N ⟨eN⟩
    obtain ⟨q, hqM, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hp
    obtain ⟨W, hTW, ⟨eW⟩⟩ := hAss hqM
    let fHom : W ⟶ N := FGModuleCat.ofHom
      (eN.symm.toLinearMap.comp ((Submodule.factor hqp).comp eW.toLinearMap))
    have : Epi fHom := epi_of_surjective_fg fHom
      (eN.symm.surjective.comp ((Submodule.factor_surjective hqp).comp eW.surjective))
    exact T.prop_of_epi fHom hTW
  suffices ∀ (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Module.support R N ⊆ Module.support R M → T (FGModuleCat.of R N) from this M subset_rfl
  intro N _ _ hfin
  induction hfin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    exact fun _ ↦ T.prop_of_isZero (FGModuleCat.isZero_iff_subsingleton.mpr inferInstance)
  | quotient N p e =>
    exact fun hNsupp ↦ hSupp (hNsupp (by
      rw [e.support_eq, Module.support_quotient_ideal, PrimeSpectrum.mem_zeroLocus]))
      (FGModuleCat.of R N) ⟨e⟩
  | exact N₁ N₂ N₃ f g hf hg hfg ih₁ ih₃ =>
    exact fun hNsupp ↦ T.prop_X₂_of_shortExact (shortExact_of_exact_fg (M := FGModuleCat.of R N₁)
      (N := FGModuleCat.of R N₂) (P := FGModuleCat.of R N₃) f g hf hg hfg)
      (ih₁ ((Module.support_subset_of_injective f hf).trans hNsupp))
      (ih₃ ((Module.support_subset_of_surjective g hg).trans hNsupp))

/-- For any commutative Noetherian ring `R`, `FGModuleCat R` is a saturated abelian category. -/
instance instIsSaturatedAbelianFGModuleCat : IsSaturatedAbelian (FGModuleCat.{v} R) :=
  isSaturatedAbelian_of_isNoetherianObject_of_isSerreDetectedBySubobjects (FGModuleCat.{v} R)

/-- For any commutative Noetherian ring `R`, `SmallModel (FGModuleCat R)` is saturated. -/
instance instIsSaturatedAbelianSmallModelFGModuleCat :
    IsSaturatedAbelian (SmallModel.{u} (FGModuleCat.{v} R)) :=
  .of_equivalence (equivSmallModel.{u} (FGModuleCat.{v} R))

end CommNoetherian

end Papers.arxiv_2609_06428
