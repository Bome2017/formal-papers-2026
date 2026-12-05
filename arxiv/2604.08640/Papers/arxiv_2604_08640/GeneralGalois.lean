module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii,
"Galois theory for finite fields", arXiv:2604.08640 (v1),
https://arxiv.org/abs/2604.08640. Original paper copyright (c) 2026 Askold
Khovanskii, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2604_08640/README.md. -/

public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.GroupTheory.IndexNormal
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Fixed-Field Normal Extensions, Primitive Elements, and Galois Correspondence

This module formalizes the fixed-field definition of normal (Galois) field extensions and the
general Galois theory for arbitrary fields presented in Askold Khovanskii, *Galois theory for
finite fields* (`arXiv:2604.08640v1`).

In Khovanskii's terminology, a finite field extension `K ⊂ F` is called *normal* if there exists a
finite subgroup `G ≤ (F ≃+* F)` of field automorphisms of `F` whose fixed set in `F` coincides with
`Set.range (algebraMap K F)`. Modeling this predicate directly on `Subgroup (F ≃+* F)` via
`Algebra.IsFixedFieldNormal` makes both its equivalence with `IsGalois` (and with separable
splitting fields) and the uniqueness of the Galois automorphism subgroup genuine theorems rather
than definitional tautologies.

## Main declarations

- Fixed-field normal extensions and canonical automorphism subgroup:
  - `Algebra.IsFixedFieldNormal`, `Algebra.isFixedFieldNormal_def`,
    `Algebra.isFixedFieldNormal_iff`
  - `Algebra.fixedAutSubgroup`, `Algebra.fixedAutSubgroup_def`, `Algebra.mem_fixedAutSubgroup`
  - `Algebra.fixedAutSubgroupMulEquivGal`, `Algebra.fixedAutSubgroupMulEquivGal_def`,
    `Algebra.fixedAutSubgroupMulEquivGal_apply_coe`, `Algebra.fixedAutSubgroupMulEquivGal_apply`,
    `Algebra.fixedAutSubgroupMulEquivGal_symm_apply_coe`
- Primitive elements and the Primitive Element Theorem:
  - `IntermediateField.IsPrimitiveElement`, `IntermediateField.isPrimitiveElement_def`,
    `IntermediateField.isPrimitiveElement_iff`
  - `IntermediateField.exists_isPrimitiveElement`
- Criterion for fixed-field normality and uniqueness of the Galois subgroup:
  - `Algebra.isFixedFieldNormal_iff_isGalois`
  - `Algebra.isFixedFieldNormal_iff_isSeparable_and_exists_isSplittingField`
  - `Algebra.subgroup_fixed_eq_range_iff_eq_fixedAutSubgroup`
  - `Algebra.existsUnique_subgroup_fixed_eq_range`
  - `Algebra.IsFixedFieldNormal.card_fixedAutSubgroup_eq_finrank`
- General Galois correspondence and quotient Galois groups:
  - `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup_def`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup_apply`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup_symm_apply`
  - `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_def`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_apply`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_symm_apply`,
    `Algebra.IsFixedFieldNormal.mem_ofDual_intermediateFieldEquivSubgroupFixedAut_iff`,
    `Algebra.IsFixedFieldNormal.mem_intermediateFieldEquivSubgroupFixedAut_symm_iff`
  - `Algebra.IsFixedFieldNormal.isFixedFieldNormal_intermediateField_iff_normal`
  - `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal`,
    `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_def`,
    `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_mk_coe_apply`,
    `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_algebraMap`,
    `Algebra.IsFixedFieldNormal.forall_quotientFixingSubgroupMulEquivGal_eq_iff`
  - `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup`,
    `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_def`,
    `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_mk_coe_apply`,
    `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_algebraMap`,
    `Algebra.IsFixedFieldNormal.forall_quotientMulEquivFixedAutSubgroup_eq_iff`
- Characteristic-`0` non-abelian degree-`6` sanity checks (`ℚ ⊂ SplittingField (X ^ 3 - 2)`):
  - `Algebra.isFixedFieldNormal_splittingField_X_pow_three_sub_two`
  - `Algebra.exists_nonnormal_and_normal_intermediateField_X_pow_three_sub_two`

## Source correspondence

Formalized from `Galois_theory_for_finite_fields.tex`
(`arXiv:2604.08640v1`):

- Section 9, Definition 9.1 (line 351):
  `Algebra.IsFixedFieldNormal`, `Algebra.fixedAutSubgroup`, `Algebra.fixedAutSubgroupMulEquivGal`.
- Section 11 (lines 408–438):
  - Definition 11.1 (line 411): `IntermediateField.IsPrimitiveElement`.
  - Theorem 11.2 (line 414): `IntermediateField.exists_isPrimitiveElement`.
  - Theorem 11.3 (line 422):
    `Algebra.isFixedFieldNormal_iff_isGalois`,
    `Algebra.isFixedFieldNormal_iff_isSeparable_and_exists_isSplittingField`,
    `Algebra.subgroup_fixed_eq_range_iff_eq_fixedAutSubgroup`,
    `Algebra.existsUnique_subgroup_fixed_eq_range`.
  - Degree-order and subfield non-uniqueness remarks (lines 425–429):
    `Algebra.IsFixedFieldNormal.card_fixedAutSubgroup_eq_finrank`,
    `Algebra.isFixedFieldNormal_splittingField_X_pow_three_sub_two`,
    `Algebra.exists_nonnormal_and_normal_intermediateField_X_pow_three_sub_two`.
  - Theorem 11.4 (lines 432–437):
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`,
    `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`,
    `Algebra.IsFixedFieldNormal.isFixedFieldNormal_intermediateField_iff_normal`,
    `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal`,
    `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup`.
-/

@[expose] public section

open scoped Polynomial IntermediateField

namespace Papers.arxiv_2604_08640

/-! ### 1. Fixed-Field Normal Extensions and Canonical Automorphism Subgroup -/

namespace Algebra

section Defs

/-- A field extension `F / K` is fixed-field normal if there exists a finite subgroup
`G ≤ (F ≃+* F)` of field automorphisms of `F` whose fixed set in `F` equals
`Set.range (algebraMap K F)`. -/
def IsFixedFieldNormal (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ G : Subgroup (F ≃+* F),
    Finite G ∧ ∀ a : F, (∀ g ∈ G, g a = a) ↔ a ∈ Set.range (algebraMap K F)

/-- Definitional unfolding of `Algebra.IsFixedFieldNormal`. -/
theorem isFixedFieldNormal_def (K F : Type*) [Field K] [Field F] [Algebra K F] :
    IsFixedFieldNormal K F =
      ∃ G : Subgroup (F ≃+* F),
        Finite G ∧ ∀ a : F, (∀ g ∈ G, g a = a) ↔ a ∈ Set.range (algebraMap K F) :=
  rfl

/-- Equivalence unfolding of `Algebra.IsFixedFieldNormal`. -/
@[simp, grind =]
theorem isFixedFieldNormal_iff {K F : Type*} [Field K] [Field F] [Algebra K F] :
    IsFixedFieldNormal K F ↔
      ∃ G : Subgroup (F ≃+* F),
        Finite G ∧ ∀ a : F, (∀ g ∈ G, g a = a) ↔ a ∈ Set.range (algebraMap K F) :=
  Iff.rfl

/-- The subgroup of all field automorphisms `g : F ≃+* F` fixing `algebraMap K F` pointwise. -/
def fixedAutSubgroup (K F : Type*) [Field K] [Field F] [Algebra K F] : Subgroup (F ≃+* F) where
  carrier := {g : F ≃+* F | ∀ x : K, g (algebraMap K F x) = algebraMap K F x}
  one_mem' _ := rfl
  mul_mem' hg₁ hg₂ x := by rw [RingAut.mul_apply, hg₂ x, hg₁ x]
  inv_mem' hg x := (RingEquiv.symm_apply_eq _).mpr (hg x).symm

/-- Carrier characterization of `Algebra.fixedAutSubgroup`. -/
theorem fixedAutSubgroup_def (K F : Type*) [Field K] [Field F] [Algebra K F] :
    (fixedAutSubgroup K F : Set (F ≃+* F)) =
      {g : F ≃+* F | ∀ x : K, g (algebraMap K F x) = algebraMap K F x} :=
  rfl

/-- Membership characterization for `Algebra.fixedAutSubgroup`. -/
@[simp, grind =]
theorem mem_fixedAutSubgroup {K F : Type*} [Field K] [Field F] [Algebra K F] {g : F ≃+* F} :
    g ∈ fixedAutSubgroup K F ↔ ∀ x : K, g (algebraMap K F x) = algebraMap K F x :=
  Iff.rfl

/-- Canonical multiplicative equivalence between `Algebra.fixedAutSubgroup K F` and `Gal(F/K)`. -/
def fixedAutSubgroupMulEquivGal (K F : Type*) [Field K] [Field F] [Algebra K F] :
    fixedAutSubgroup K F ≃* Gal(F/K) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.1) g.2
  invFun σ := ⟨σ.toRingEquiv, σ.commutes⟩
  left_inv g := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Definitional unfolding of `Algebra.fixedAutSubgroupMulEquivGal`. -/
theorem fixedAutSubgroupMulEquivGal_def (K F : Type*) [Field K] [Field F] [Algebra K F]
    (g : fixedAutSubgroup K F) :
    fixedAutSubgroupMulEquivGal K F g = AlgEquiv.ofRingEquiv (f := g.1) g.2 :=
  rfl

/-- Coercion to `F ≃+* F` of `Algebra.fixedAutSubgroupMulEquivGal K F g`. -/
@[simp, grind =]
theorem fixedAutSubgroupMulEquivGal_apply_coe {K F : Type*} [Field K] [Field F] [Algebra K F]
    (g : fixedAutSubgroup K F) :
    (fixedAutSubgroupMulEquivGal K F g : F ≃+* F) = (g : F ≃+* F) :=
  rfl

/-- Pointwise evaluation of `Algebra.fixedAutSubgroupMulEquivGal K F g`. -/
@[simp, grind =]
theorem fixedAutSubgroupMulEquivGal_apply {K F : Type*} [Field K] [Field F] [Algebra K F]
    (g : fixedAutSubgroup K F) (x : F) :
    fixedAutSubgroupMulEquivGal K F g x = (g : F ≃+* F) x :=
  rfl

/-- Coercion to `F ≃+* F` of `(Algebra.fixedAutSubgroupMulEquivGal K F).symm σ`. -/
@[simp, grind =]
theorem fixedAutSubgroupMulEquivGal_symm_apply_coe {K F : Type*} [Field K] [Field F] [Algebra K F]
    (σ : Gal(F/K)) :
    ((fixedAutSubgroupMulEquivGal K F).symm σ : F ≃+* F) = (σ : F ≃+* F) :=
  rfl

end Defs

end Algebra

/-! ### 2. Primitive Elements and the Primitive Element Theorem -/

namespace IntermediateField

section PrimitiveElement

/-- An element `a : E` is a primitive element of a field extension `E / K` if adjoining `a` to `K`
generates the entire extension (`K⟮a⟯ = ⊤`). -/
def IsPrimitiveElement (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (a : E) : Prop :=
  K⟮a⟯ = ⊤

/-- Definitional unfolding of `IntermediateField.IsPrimitiveElement`. -/
theorem isPrimitiveElement_def (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (a : E) :
    IsPrimitiveElement K a = (K⟮a⟯ = ⊤) :=
  rfl

/-- Equivalence unfolding of `IntermediateField.IsPrimitiveElement`. -/
@[simp, grind =]
theorem isPrimitiveElement_iff {K E : Type*} [Field K] [Field E] [Algebra K E] {a : E} :
    IsPrimitiveElement K a ↔ K⟮a⟯ = ⊤ :=
  Iff.rfl

/-- Every finite separable field extension `E / K` admits a primitive element `a : E`. -/
theorem exists_isPrimitiveElement (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ a : E, IsPrimitiveElement K a :=
  Field.exists_primitive_element K E

end PrimitiveElement

end IntermediateField

/-! ### 3. Criterion for Fixed-Field Normality and Uniqueness of the Galois Subgroup -/

namespace Algebra

section CriterionAndUniqueness

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private lemma isGalois_of_isFixedFieldNormal (h : IsFixedFieldNormal K F) : IsGalois K F := by
  obtain ⟨G, hG_fin, hG_fix⟩ := h
  have : IsGalois ↥(FixedPoints.subfield G F) F := IsGalois.of_fixed_field F G
  have hmem_range (x : K) : algebraMap K F x ∈ FixedPoints.subfield G F := by
    intro g
    exact (hG_fix (algebraMap K F x)).mpr ⟨x, rfl⟩ g.1 g.2
  let φ : K →+* ↥(FixedPoints.subfield G F) :=
    (algebraMap K F).codRestrict (FixedPoints.subfield G F).toSubring hmem_range
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ (algebraMap K F).injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := (hG_fix a).mp fun g hg ↦ ha ⟨g, hg⟩
    exact ⟨x, rfl⟩
  let e : K ≃+* ↥(FixedPoints.subfield G F) := RingEquiv.ofBijective φ hbij
  have he (x : K) : (e x : F) = algebraMap K F x := rfl
  have hcomp :
      (algebraMap K F).comp e.symm.toRingHom =
        (RingEquiv.refl F).toRingHom.comp (algebraMap ↥(FixedPoints.subfield G F) F) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply, RingEquiv.refl_apply, FixedPoints.coe_algebraMap,
      Subfield.coe_subtype]
    exact (he x).symm
  exact IsGalois.of_equiv_equiv (F := ↥(FixedPoints.subfield G F)) (E := F)
    (M := K) (N := F) (f := e.symm) (g := RingEquiv.refl F) hcomp

private lemma forall_fixedAutSubgroup_iff_mem_range [FiniteDimensional K F] [IsGalois K F]
    (a : F) :
    (∀ g ∈ fixedAutSubgroup K F, g a = a) ↔ a ∈ Set.range (algebraMap K F) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro ha σ
    exact ha (σ : F ≃+* F) σ.commutes
  · intro ha g hg
    exact ha (fixedAutSubgroupMulEquivGal K F ⟨g, hg⟩)

/-- For a finite-dimensional field extension `F / K`, `Algebra.IsFixedFieldNormal K F` holds if and
only if `F / K` is Galois (`IsGalois K F`). -/
theorem isFixedFieldNormal_iff_isGalois [FiniteDimensional K F] :
    IsFixedFieldNormal K F ↔ IsGalois K F := by
  refine ⟨isGalois_of_isFixedFieldNormal, fun _ ↦ ?_⟩
  have hFin : Finite (fixedAutSubgroup K F) :=
    Finite.of_equiv Gal(F/K) (fixedAutSubgroupMulEquivGal K F).symm.toEquiv
  exact ⟨fixedAutSubgroup K F, hFin, forall_fixedAutSubgroup_iff_mem_range⟩

/-- A finite-dimensional field extension `F / K` is fixed-field normal if and only if `F / K` is
separable and `F` is a splitting field of some polynomial over `K`. -/
theorem isFixedFieldNormal_iff_isSeparable_and_exists_isSplittingField [FiniteDimensional K F] :
    IsFixedFieldNormal K F ↔
      Algebra.IsSeparable K F ∧ ∃ P : Polynomial K, Polynomial.IsSplittingField K F P := by
  rw [isFixedFieldNormal_iff_isGalois, isGalois_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ Normal.exists_isSplittingField K F, ?_⟩
  rintro ⟨P, hP⟩
  exact Normal.of_isSplittingField P (hFEp := hP)

/-- For a finite-dimensional fixed-field-normal extension `F / K`, a subgroup `G ≤ (F ≃+* F)` of
field automorphisms has fixed set `Set.range (algebraMap K F)` if and only if
`G = Algebra.fixedAutSubgroup K F`. -/
theorem subgroup_fixed_eq_range_iff_eq_fixedAutSubgroup [FiniteDimensional K F]
    (h : IsFixedFieldNormal K F) (G : Subgroup (F ≃+* F)) :
    (∀ a : F, (∀ g ∈ G, g a = a) ↔ a ∈ Set.range (algebraMap K F)) ↔
      G = fixedAutSubgroup K F := by
  have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
  refine ⟨fun hG ↦ ?_, ?_⟩
  · have hGle : G ≤ fixedAutSubgroup K F := fun g hg x ↦
      (hG (algebraMap K F x)).mpr ⟨x, rfl⟩ g hg
    let ι : Gal(F/K) →* (F ≃+* F) :=
      (fixedAutSubgroup K F).subtype.comp (fixedAutSubgroupMulEquivGal K F).symm.toMonoidHom
    let H : Subgroup Gal(F/K) := G.comap ι
    have hH_fixed : IntermediateField.fixedField H = (⊥ : IntermediateField K F) := by
      ext a
      rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_bot, ← hG a]
      constructor
      · intro ha g hg
        exact ha (fixedAutSubgroupMulEquivGal K F ⟨g, hGle hg⟩) hg
      · intro ha σ hσ
        exact ha (σ : F ≃+* F) hσ
    have hH_top : H = ⊤ := by
      rw [← IntermediateField.fixingSubgroup_fixedField H, hH_fixed,
        IntermediateField.fixingSubgroup_bot]
    refine le_antisymm hGle fun g hg ↦ ?_
    have hmem : fixedAutSubgroupMulEquivGal K F ⟨g, hg⟩ ∈ H := by
      rw [hH_top]
      exact Subgroup.mem_top _
    exact hmem
  · rintro rfl
    exact forall_fixedAutSubgroup_iff_mem_range

/-- For a finite-dimensional fixed-field-normal extension `F / K`, there exists a unique subgroup
`G ≤ (F ≃+* F)` whose fixed set in `F` is `Set.range (algebraMap K F)`. -/
theorem existsUnique_subgroup_fixed_eq_range [FiniteDimensional K F]
    (h : IsFixedFieldNormal K F) :
    ∃! G : Subgroup (F ≃+* F),
      ∀ a : F, (∀ g ∈ G, g a = a) ↔ a ∈ Set.range (algebraMap K F) :=
  ⟨fixedAutSubgroup K F, (subgroup_fixed_eq_range_iff_eq_fixedAutSubgroup h _).mpr rfl,
    fun G hG ↦ (subgroup_fixed_eq_range_iff_eq_fixedAutSubgroup h G).mp hG⟩

/-- The cardinality of the canonical Galois subgroup `Algebra.fixedAutSubgroup K F` of a
finite-dimensional fixed-field-normal extension `F / K` equals the extension degree
`Module.finrank K F`. -/
theorem IsFixedFieldNormal.card_fixedAutSubgroup_eq_finrank [FiniteDimensional K F]
    (h : IsFixedFieldNormal K F) :
    Nat.card (fixedAutSubgroup K F) = Module.finrank K F := by
  have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
  rw [Nat.card_congr (fixedAutSubgroupMulEquivGal K F).toEquiv, IsGalois.card_aut_eq_finrank]

end CriterionAndUniqueness

/-! ### 4. Galois Correspondence and Quotient Galois Groups -/

section GaloisCorrespondence

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]

/-- The Galois correspondence order isomorphism `IntermediateField K F ≃o (Subgroup Gal(F/K))ᵒᵈ`
for a finite-dimensional fixed-field-normal extension `F / K`. -/
def IsFixedFieldNormal.intermediateFieldEquivSubgroup (h : IsFixedFieldNormal K F) :
    IntermediateField K F ≃o (Subgroup Gal(F/K))ᵒᵈ :=
  have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
  IsGalois.intermediateFieldEquivSubgroup

/-- Definitional unfolding of `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`. -/
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroup_def (h : IsFixedFieldNormal K F) :
    h.intermediateFieldEquivSubgroup =
      (have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
      IsGalois.intermediateFieldEquivSubgroup) :=
  rfl

/-- Forward evaluation of `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroup_apply (h : IsFixedFieldNormal K F)
    (B : IntermediateField K F) :
    h.intermediateFieldEquivSubgroup B = OrderDual.toDual B.fixingSubgroup :=
  rfl

/-- Inverse evaluation of `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroup_symm_apply (h : IsFixedFieldNormal K F)
    (H : (Subgroup Gal(F/K))ᵒᵈ) :
    h.intermediateFieldEquivSubgroup.symm H = IntermediateField.fixedField H.ofDual :=
  rfl

/-- Companion Galois correspondence order isomorphism between `IntermediateField K F` and
`(Subgroup (Algebra.fixedAutSubgroup K F))ᵒᵈ`. -/
def IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut (h : IsFixedFieldNormal K F) :
    IntermediateField K F ≃o (Subgroup (fixedAutSubgroup K F))ᵒᵈ :=
  h.intermediateFieldEquivSubgroup.trans (fixedAutSubgroupMulEquivGal K F).comapSubgroup.dual

/-- Definitional unfolding of
`Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`. -/
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_def
    (h : IsFixedFieldNormal K F) :
    h.intermediateFieldEquivSubgroupFixedAut =
      h.intermediateFieldEquivSubgroup.trans
        (fixedAutSubgroupMulEquivGal K F).comapSubgroup.dual :=
  rfl

/-- Forward evaluation of `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_apply
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) :
    h.intermediateFieldEquivSubgroupFixedAut B =
      OrderDual.toDual ((fixedAutSubgroupMulEquivGal K F).comapSubgroup B.fixingSubgroup) :=
  rfl

/-- Inverse evaluation of `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut_symm_apply
    (h : IsFixedFieldNormal K F) (H : (Subgroup (fixedAutSubgroup K F))ᵒᵈ) :
    h.intermediateFieldEquivSubgroupFixedAut.symm H =
      IntermediateField.fixedField
        ((fixedAutSubgroupMulEquivGal K F).symm.comapSubgroup H.ofDual) :=
  rfl

/-- Membership in the subgroup of `Algebra.fixedAutSubgroup K F` corresponding to an intermediate
field `B` under `Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`. -/
theorem IsFixedFieldNormal.mem_ofDual_intermediateFieldEquivSubgroupFixedAut_iff
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) (g : fixedAutSubgroup K F) :
    g ∈ (h.intermediateFieldEquivSubgroupFixedAut B).ofDual ↔
      ∀ x ∈ B, (g : F ≃+* F) x = x := by
  simp only [intermediateFieldEquivSubgroupFixedAut_apply, OrderDual.ofDual_toDual,
    MulEquiv.coe_comapSubgroup, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    IntermediateField.mem_fixingSubgroup_iff, fixedAutSubgroupMulEquivGal_apply]

/-- Membership in the intermediate field corresponding to a subgroup of
`Algebra.fixedAutSubgroup K F` under
`Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroupFixedAut`. -/
theorem IsFixedFieldNormal.mem_intermediateFieldEquivSubgroupFixedAut_symm_iff
    (h : IsFixedFieldNormal K F) (H : Subgroup (fixedAutSubgroup K F)) (a : F) :
    a ∈ h.intermediateFieldEquivSubgroupFixedAut.symm (OrderDual.toDual H) ↔
      ∀ g ∈ H, (g : F ≃+* F) a = a := by
  rw [intermediateFieldEquivSubgroupFixedAut_symm_apply, IntermediateField.mem_fixedField_iff]
  constructor
  · intro ha g hg
    refine ha (fixedAutSubgroupMulEquivGal K F g) ?_
    change (fixedAutSubgroupMulEquivGal K F).symm (fixedAutSubgroupMulEquivGal K F g) ∈ H
    rwa [MulEquiv.symm_apply_apply]
  · intro ha σ hσ
    have hmem : (fixedAutSubgroupMulEquivGal K F).symm σ ∈ H := hσ
    exact ha _ hmem

/-- In a finite-dimensional fixed-field-normal extension `F / K`, an intermediate field `B` is
fixed-field normal over `K` if and only if its fixing subgroup `B.fixingSubgroup` is normal in
`Gal(F/K)`. -/
theorem IsFixedFieldNormal.isFixedFieldNormal_intermediateField_iff_normal
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) :
    IsFixedFieldNormal K B ↔ B.fixingSubgroup.Normal := by
  have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
  rw [isFixedFieldNormal_iff_isGalois]
  refine ⟨fun _ ↦ IsGalois.fixingSubgroup_normal_of_isGalois B, fun _ ↦ ?_⟩
  exact IsGalois.of_algEquiv (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup B))

/-- For an intermediate field `B` of a finite-dimensional fixed-field-normal extension `F / K`
whose fixing subgroup `B.fixingSubgroup` is normal in `Gal(F/K)`, restriction of automorphisms
induces a canonical group isomorphism `(Gal(F/K) ⧸ B.fixingSubgroup) ≃* Gal(B/K)`. -/
noncomputable def IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal] :
    (Gal(F/K) ⧸ B.fixingSubgroup) ≃* Gal(B/K) :=
  have : IsGalois K F := isFixedFieldNormal_iff_isGalois.mp h
  have : IsGalois K B :=
    isFixedFieldNormal_iff_isGalois.mp
      ((h.isFixedFieldNormal_intermediateField_iff_normal B).mpr inferInstance)
  QuotientGroup.liftEquiv B.fixingSubgroup (AlgEquiv.restrictNormalHom_surjective F)
    B.restrictNormalHom_ker.symm

/-- Definitional unfolding of `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal` on a
coset representative `σ : Gal(F/K)`. -/
theorem IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_def
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal]
    (σ : Gal(F/K)) :
    h.quotientFixingSubgroupMulEquivGal B (QuotientGroup.mk σ) =
      (have : IsGalois K B :=
        isFixedFieldNormal_iff_isGalois.mp
          ((h.isFixedFieldNormal_intermediateField_iff_normal B).mpr inferInstance)
      AlgEquiv.restrictNormalHom B σ) :=
  rfl

/-- Evaluating `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal` on a coset
`QuotientGroup.mk σ` restricts `σ` to `B`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_mk_coe_apply
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal]
    (σ : Gal(F/K)) (b : B) :
    (h.quotientFixingSubgroupMulEquivGal B (QuotientGroup.mk σ) b : F) = σ b := by
  have : IsGalois K B :=
    isFixedFieldNormal_iff_isGalois.mp
      ((h.isFixedFieldNormal_intermediateField_iff_normal B).mpr inferInstance)
  rw [quotientFixingSubgroupMulEquivGal_def]
  exact AlgEquiv.restrictNormalHom_apply B σ b

/-- The induced action of `Gal(F/K) ⧸ B.fixingSubgroup` on `B` fixes every element of `K`
pointwise. -/
theorem IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal_algebraMap
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal]
    (q : Gal(F/K) ⧸ B.fixingSubgroup) (x : K) :
    h.quotientFixingSubgroupMulEquivGal B q (algebraMap K B x) = algebraMap K B x :=
  (h.quotientFixingSubgroupMulEquivGal B q).commutes x

/-- The set of elements of `B` fixed by every coset in `Gal(F/K) ⧸ B.fixingSubgroup` under
`Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal` is `Set.range (algebraMap K B)`. -/
theorem IsFixedFieldNormal.forall_quotientFixingSubgroupMulEquivGal_eq_iff
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal] (b : B) :
    (∀ q : Gal(F/K) ⧸ B.fixingSubgroup, h.quotientFixingSubgroupMulEquivGal B q b = b) ↔
      b ∈ Set.range (algebraMap K B) := by
  have : IsGalois K B :=
    isFixedFieldNormal_iff_isGalois.mp
      ((h.isFixedFieldNormal_intermediateField_iff_normal B).mpr inferInstance)
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun hq f ↦ ?_, fun hf q ↦ hf _⟩
  obtain ⟨q, rfl⟩ := (h.quotientFixingSubgroupMulEquivGal B).surjective f
  exact hq q

/-- Companion group isomorphism `(Gal(F/K) ⧸ B.fixingSubgroup) ≃* Algebra.fixedAutSubgroup K B`
between the quotient Galois group and the canonical automorphism subgroup of `B / K`. -/
noncomputable def IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal] :
    (Gal(F/K) ⧸ B.fixingSubgroup) ≃* fixedAutSubgroup K B :=
  (h.quotientFixingSubgroupMulEquivGal B).trans (fixedAutSubgroupMulEquivGal K B).symm

/-- Definitional unfolding of `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup`. -/
theorem IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_def
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal] :
    h.quotientMulEquivFixedAutSubgroup B =
      (h.quotientFixingSubgroupMulEquivGal B).trans (fixedAutSubgroupMulEquivGal K B).symm :=
  rfl

/-- Evaluating `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup` on a coset
`QuotientGroup.mk σ` restricts `σ` to `B`. -/
@[simp, grind =]
theorem IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_mk_coe_apply
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal]
    (σ : Gal(F/K)) (b : B) :
    ((h.quotientMulEquivFixedAutSubgroup B (QuotientGroup.mk σ) : B ≃+* B) b : F) = σ b := by
  rw [quotientMulEquivFixedAutSubgroup_def, MulEquiv.trans_apply,
    fixedAutSubgroupMulEquivGal_symm_apply_coe]
  exact h.quotientFixingSubgroupMulEquivGal_mk_coe_apply B σ b

/-- Every element in the image of `Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup`
fixes `algebraMap K B` pointwise. -/
theorem IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup_algebraMap
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal]
    (q : Gal(F/K) ⧸ B.fixingSubgroup) (x : K) :
    (h.quotientMulEquivFixedAutSubgroup B q : B ≃+* B) (algebraMap K B x) = algebraMap K B x :=
  (h.quotientMulEquivFixedAutSubgroup B q).2 x

/-- The fixed set in `B` of `Gal(F/K) ⧸ B.fixingSubgroup` acting via
`Algebra.IsFixedFieldNormal.quotientMulEquivFixedAutSubgroup` is `Set.range (algebraMap K B)`. -/
theorem IsFixedFieldNormal.forall_quotientMulEquivFixedAutSubgroup_eq_iff
    (h : IsFixedFieldNormal K F) (B : IntermediateField K F) [B.fixingSubgroup.Normal] (b : B) :
    (∀ q : Gal(F/K) ⧸ B.fixingSubgroup,
        (h.quotientMulEquivFixedAutSubgroup B q : B ≃+* B) b = b) ↔
      b ∈ Set.range (algebraMap K B) := by
  rw [← h.forall_quotientFixingSubgroupMulEquivGal_eq_iff B b]
  rfl

end GaloisCorrespondence

/-! ### 5. Characteristic-`0` Non-Abelian Degree-`6` Sanity Checks -/

section SanityChecks

/-- In characteristic `0`, the splitting field `L` of `X ^ 3 - 2` over `ℚ` is a non-degenerate
fixed-field-normal extension of degree `6` whose canonical Galois subgroup
`Algebra.fixedAutSubgroup ℚ L` has cardinality `6` and is non-commutative. -/
theorem isFixedFieldNormal_splittingField_X_pow_three_sub_two :
    IsFixedFieldNormal ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField ∧
      Module.finrank ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField = 6 ∧
      Nat.card
        (fixedAutSubgroup ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField) = 6 ∧
      ∃ g₁ g₂ : fixedAutSubgroup ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField,
        g₁ * g₂ ≠ g₂ * g₁ := by
  let P : Polynomial ℚ := Polynomial.X ^ 3 - 2
  let L := P.SplittingField
  have hIrr : Irreducible P := TauCeti.irreducible_X_pow_three_sub_two
  have hGal : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := P) hIrr.separable
  have hNorm : IsFixedFieldNormal ℚ L := isFixedFieldNormal_iff_isGalois.mpr hGal
  have hCardGal : Nat.card Gal(L/ℚ) = 6 := TauCeti.natCard_gal_X_pow_three_sub_two
  have hFinrank : Module.finrank ℚ L = 6 := by
    rw [← IsGalois.card_aut_eq_finrank, hCardGal]
  have hCardAut : Nat.card (fixedAutSubgroup ℚ L) = 6 := by
    rw [hNorm.card_fixedAutSubgroup_eq_finrank, hFinrank]
  have hDeg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hMonic : P.Monic := by
    dsimp [P]
    monicity!
  have hRootNonempty : (P.rootSet L).Nonempty := by
    classical
    have hcard : Fintype.card (P.rootSet L) = 3 := by
      rw [Polynomial.card_rootSet_eq_natDegree hIrr.separable
        (Polynomial.SplittingField.splits P), hDeg]
    have hne : Nonempty (P.rootSet L) := Fintype.card_pos_iff.mp (by omega)
    exact Set.nonempty_coe_sort.mp hne
  obtain ⟨α, hα⟩ := hRootNonempty
  have haeval : Polynomial.aeval α P = 0 := (Polynomial.mem_rootSet.mp hα).2
  have hmin : minpoly ℚ α = P := (minpoly.eq_of_irreducible_of_monic hIrr haeval hMonic).symm
  have hfinα : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin, hDeg]
  have hNotNormal : ¬ (ℚ⟮α⟯ : IntermediateField ℚ L).fixingSubgroup.Normal := by
    rw [← hNorm.isFixedFieldNormal_intermediateField_iff_normal, isFixedFieldNormal_iff_isGalois,
      isGalois_iff]
    rintro ⟨-, hN⟩
    let α₀ : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
    have hmin₀ : minpoly ℚ α₀ = P := by
      rw [← minpoly.algHom_eq ℚ⟮α⟯.val ℚ⟮α⟯.val.injective]
      exact hmin
    have hsplits₀ : (P.map (algebraMap ℚ ℚ⟮α⟯)).Splits := by
      have hsp := hN.splits α₀
      rwa [hmin₀] at hsp
    have himg : ℚ⟮α⟯.val '' (P.rootSet ℚ⟮α⟯) = P.rootSet L := hsplits₀.image_rootSet ℚ⟮α⟯.val
    have hsub : P.rootSet L ⊆ (ℚ⟮α⟯ : Set L) := by
      rw [← himg]
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hadj : Algebra.adjoin ℚ (P.rootSet L) ≤ ℚ⟮α⟯.toSubalgebra :=
      Algebra.adjoin_le hsub
    rw [Polynomial.SplittingField.adjoin_rootSet] at hadj
    have htop_sub : ℚ⟮α⟯.toSubalgebra = ⊤ := top_unique hadj
    have htop : (ℚ⟮α⟯ : IntermediateField ℚ L) = ⊤ :=
      IntermediateField.toSubalgebra_injective htop_sub
    have hfinTop : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = Module.finrank ℚ L :=
      (IntermediateField.topEquiv (F := ℚ) (E := L)).toLinearEquiv.finrank_eq
    rw [htop, hfinTop, hFinrank] at hfinα
    omega
  have hNonComm : ∃ g₁ g₂ : fixedAutSubgroup ℚ L, g₁ * g₂ ≠ g₂ * g₁ := by
    by_contra hComm
    push Not at hComm
    have hGalComm : ∀ σ τ : Gal(L/ℚ), σ * τ = τ * σ := by
      intro σ τ
      apply (fixedAutSubgroupMulEquivGal ℚ L).symm.injective
      rw [map_mul, map_mul, hComm]
    refine hNotNormal ⟨fun n hn g ↦ ?_⟩
    rw [hGalComm g n, mul_inv_cancel_right]
    exact hn
  exact ⟨hNorm, hFinrank, hCardAut, hNonComm⟩

/-- Joint non-vacuity and sharpness witness in `L = SplittingField (X ^ 3 - 2)` over `ℚ`:
1. there exist two distinct degree-`3` intermediate fields `B₁ ≠ B₁'` over `ℚ`, neither of which
   is fixed-field normal over `ℚ` (and whose fixing subgroups are not normal in `Gal(L/ℚ)`);
2. there exists a proper intermediate field `B₂` (`⊥ < B₂` and `B₂ < ⊤`) of degree `2` over `ℚ`
   whose fixing subgroup is normal in `Gal(L/ℚ)`, making `B₂ / ℚ` fixed-field normal with
   quotient Galois group of cardinality `2`. -/
theorem exists_nonnormal_and_normal_intermediateField_X_pow_three_sub_two :
    (∃ B₁ B₁' : IntermediateField ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField,
      B₁ ≠ B₁' ∧
        Module.finrank ℚ B₁ = 3 ∧ Module.finrank ℚ B₁' = 3 ∧
        ¬ IsFixedFieldNormal ℚ B₁ ∧ ¬ B₁.fixingSubgroup.Normal) ∧
    (∃ B₂ : IntermediateField ℚ (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField,
      ⊥ < B₂ ∧ B₂ < ⊤ ∧ Module.finrank ℚ B₂ = 2 ∧
        B₂.fixingSubgroup.Normal ∧ IsFixedFieldNormal ℚ B₂ ∧
        Nat.card
          (Gal((Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField/ℚ) ⧸ B₂.fixingSubgroup) =
          2) := by
  let P : Polynomial ℚ := Polynomial.X ^ 3 - 2
  let L := P.SplittingField
  obtain ⟨hNorm, hFinrank, -, -⟩ := isFixedFieldNormal_splittingField_X_pow_three_sub_two
  have : IsGalois ℚ L := isFixedFieldNormal_iff_isGalois.mp hNorm
  have hIrr : Irreducible P := TauCeti.irreducible_X_pow_three_sub_two
  have hDeg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hMonic : P.Monic := by
    dsimp [P]
    monicity!
  have hPair : ∃ α β : L, α ∈ P.rootSet L ∧ β ∈ P.rootSet L ∧ α ≠ β := by
    classical
    have hCardRoots : Fintype.card (P.rootSet L) = 3 := by
      rw [Polynomial.card_rootSet_eq_natDegree hIrr.separable
        (Polynomial.SplittingField.splits P), hDeg]
    have hNontrivRoots : Nontrivial (P.rootSet L) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, hne⟩ := exists_pair_ne (P.rootSet L)
    exact ⟨α, β, hα, hβ, fun h ↦ hne (Subtype.ext h)⟩
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hPair
  have hmin (x : L) (hx : x ∈ P.rootSet L) : minpoly ℚ x = P :=
    (minpoly.eq_of_irreducible_of_monic hIrr (Polynomial.mem_rootSet.mp hx).2 hMonic).symm
  have hfin (x : L) (hx : x ∈ P.rootSet L) : Module.finrank ℚ ℚ⟮x⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), hmin x hx, hDeg]
  have hNotSplits (x : L) (hx : x ∈ P.rootSet L) : ¬ (P.map (algebraMap ℚ ℚ⟮x⟯)).Splits := by
    intro hsp
    have himg : ℚ⟮x⟯.val '' (P.rootSet ℚ⟮x⟯) = P.rootSet L := hsp.image_rootSet ℚ⟮x⟯.val
    have hsub : P.rootSet L ⊆ (ℚ⟮x⟯ : Set L) := by
      rw [← himg]
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hadj : Algebra.adjoin ℚ (P.rootSet L) ≤ ℚ⟮x⟯.toSubalgebra := Algebra.adjoin_le hsub
    rw [Polynomial.SplittingField.adjoin_rootSet] at hadj
    have htop : (ℚ⟮x⟯ : IntermediateField ℚ L) = ⊤ :=
      IntermediateField.toSubalgebra_injective (top_unique hadj)
    have hfinTop : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = Module.finrank ℚ L :=
      (IntermediateField.topEquiv (F := ℚ) (E := L)).toLinearEquiv.finrank_eq
    have hf := hfin x hx
    rw [htop, hfinTop, hFinrank] at hf
    omega
  have hNeField : (ℚ⟮α⟯ : IntermediateField ℚ L) ≠ ℚ⟮β⟯ := by
    intro heq
    apply hNotSplits α hα
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    let β₀ : ℚ⟮α⟯ := ⟨β, heq ▸ IntermediateField.mem_adjoin_simple_self ℚ β⟩
    have hne₀ : α₀ ≠ β₀ := fun h ↦ hαβ (congrArg Subtype.val h)
    let Q : Polynomial ℚ⟮α⟯ := P.map (algebraMap ℚ ℚ⟮α⟯)
    have hRootα : Q.IsRoot α₀ := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact Subtype.ext ((Polynomial.aeval_algHom_apply ℚ⟮α⟯.val α₀ P).symm.trans
        (Polynomial.mem_rootSet.mp hα).2)
    have hRootβ : Q.IsRoot β₀ := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact Subtype.ext ((Polynomial.aeval_algHom_apply ℚ⟮α⟯.val β₀ P).symm.trans
        (Polynomial.mem_rootSet.mp hβ).2)
    have hdvdα : Polynomial.X - Polynomial.C α₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hRootα
    have hdvdβ : Polynomial.X - Polynomial.C β₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hRootβ
    have hcop : IsCoprime (Polynomial.X - Polynomial.C α₀) (Polynomial.X - Polynomial.C β₀) := by
      refine ⟨Polynomial.C (β₀ - α₀)⁻¹, -Polynomial.C (β₀ - α₀)⁻¹, ?_⟩
      have hsub_ne : β₀ - α₀ ≠ 0 := sub_ne_zero.mpr hne₀.symm
      calc
        Polynomial.C (β₀ - α₀)⁻¹ * (Polynomial.X - Polynomial.C α₀) +
            -Polynomial.C (β₀ - α₀)⁻¹ * (Polynomial.X - Polynomial.C β₀)
          = Polynomial.C (β₀ - α₀)⁻¹ * (Polynomial.C β₀ - Polynomial.C α₀) := by ring
        _ = Polynomial.C ((β₀ - α₀)⁻¹ * (β₀ - α₀)) := by rw [← map_sub, ← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
    obtain ⟨R, hQR⟩ := hcop.mul_dvd hdvdα hdvdβ
    have hQmonic : Q.Monic := hMonic.map (algebraMap ℚ ℚ⟮α⟯)
    have hABmonic : ((Polynomial.X - Polynomial.C α₀) * (Polynomial.X - Polynomial.C β₀)).Monic :=
      (Polynomial.monic_X_sub_C α₀).mul (Polynomial.monic_X_sub_C β₀)
    have hRne : R ≠ 0 := by
      rintro rfl
      exact hQmonic.ne_zero (by simpa using hQR)
    have hQdeg : Q.natDegree = 3 := by rw [hMonic.natDegree_map, hDeg]
    have hABdeg :
        ((Polynomial.X - Polynomial.C α₀) * (Polynomial.X - Polynomial.C β₀)).natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C α₀).natDegree_mul (Polynomial.monic_X_sub_C β₀),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hRdeg : R.natDegree ≤ 1 := by
      have hsum := Polynomial.natDegree_mul hABmonic.ne_zero hRne
      rw [← hQR, hQdeg, hABdeg] at hsum
      omega
    change Q.Splits
    rw [hQR]
    exact ((Polynomial.Splits.X_sub_C α₀).mul (Polynomial.Splits.X_sub_C β₀)).mul
      (Polynomial.Splits.of_natDegree_le_one hRdeg)
  have hNotNormα : ¬ IsFixedFieldNormal ℚ ℚ⟮α⟯ := by
    rw [isFixedFieldNormal_iff_isGalois, isGalois_iff]
    rintro ⟨-, hN⟩
    apply hNotSplits α hα
    let α₀ : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
    have hmin₀ : minpoly ℚ α₀ = P := by
      rw [← minpoly.algHom_eq ℚ⟮α⟯.val ℚ⟮α⟯.val.injective]
      exact hmin α hα
    have hsp := hN.splits α₀
    rwa [hmin₀] at hsp
  have hNotSubNormα : ¬ (ℚ⟮α⟯ : IntermediateField ℚ L).fixingSubgroup.Normal :=
    mt (hNorm.isFixedFieldNormal_intermediateField_iff_normal ℚ⟮α⟯).mpr hNotNormα
  have hCardGal : Nat.card Gal(L/ℚ) = 6 := TauCeti.natCard_gal_X_pow_three_sub_two
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := Gal(L/ℚ)) 3 (by rw [hCardGal]; decide)
  let N : Subgroup Gal(L/ℚ) := Subgroup.zpowers σ
  have hCardN : Nat.card N = 3 := by rw [Nat.card_zpowers, hσ]
  have hIdxN : N.index = 2 := by
    have hmul := N.index_mul_card
    rw [hCardN, hCardGal] at hmul
    omega
  let B₂ : IntermediateField ℚ L := IntermediateField.fixedField N
  have hFixB₂ : B₂.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hNormB₂Sub : B₂.fixingSubgroup.Normal := by
    rw [hFixB₂]
    exact Subgroup.normal_of_index_eq_two hIdxN
  have hNormB₂ : IsFixedFieldNormal ℚ B₂ :=
    (hNorm.isFixedFieldNormal_intermediateField_iff_normal B₂).mpr hNormB₂Sub
  have hFinB₂ : Module.finrank ℚ B₂ = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hFixB₂, hIdxN]
  have hBotLtB₂ : ⊥ < B₂ := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hfinBot : Module.finrank ℚ (⊥ : IntermediateField ℚ L) = 1 := by
      rw [(IntermediateField.botEquiv ℚ L).toLinearEquiv.finrank_eq, Module.finrank_self]
    rw [hbot, hfinBot] at hFinB₂
    omega
  have hB₂LtTop : B₂ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfinTop : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = Module.finrank ℚ L :=
      (IntermediateField.topEquiv (F := ℚ) (E := L)).toLinearEquiv.finrank_eq
    rw [htop, hfinTop, hFinrank] at hFinB₂
    omega
  have hCardQuot : Nat.card (Gal(L/ℚ) ⧸ B₂.fixingSubgroup) = 2 := by
    rw [← Subgroup.index_eq_card, hFixB₂, hIdxN]
  exact ⟨⟨ℚ⟮α⟯, ℚ⟮β⟯, hNeField, hfin α hα, hfin β hβ, hNotNormα, hNotSubNormα⟩,
    ⟨B₂, hBotLtB₂, hB₂LtTop, hFinB₂, hNormB₂Sub, hNormB₂, hCardQuot⟩⟩

end SanityChecks

end Algebra

end Papers.arxiv_2604_08640
