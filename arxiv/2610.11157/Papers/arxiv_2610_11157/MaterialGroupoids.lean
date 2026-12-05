module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, Mohammadjavad Javadi,
   "Uniformity theory of weighted composites", arXiv:2610.11157 (v1),
   https://arxiv.org/abs/2610.11157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.CategoryTheory.Category.QuiverTotal
import PaperLib.CategoryTheory.Groupoid.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Material Groupoids, Weighted Uniformity, and Composite Symmetry

This module formalizes Section 2 (*Material groupoids*) and Section 3.1 (*Composites and weighted
uniformity*) of Marcelo Epstein and Mohammadjavad Javadi, *"Uniformity theory of weighted
composites"*, `arXiv:2610.11157v1`, under standard Lean axioms.

## Source correspondence (`weighted_4.tex`)

- Section 2.1 (`\label{sec:materialgroupoids}`, lines 106–186):
  - Eq. (1) (`\label{eq1}`, lines 109–112): `ElasticConstitutiveLaw`.
  - Eq. (2) (lines 113–116): `IsMaterialIso`, `materialIsoSet`, `IsMaterialSymmetry`.
  - Lines 135–155: `IsMaterialIso.one`, `materialIsoSet_self_nonempty`, `IsMaterialIso.inv`,
    `IsMaterialIso.comp`, `SameMaterial`, `equivalence_sameMaterial`, and `MaterialPoint`
    (`instGroupoidMaterialPoint`).
  - Definitions 2.1–2.2 and Example 2.1 (lines 159–179): `surjective_total_source`,
    `surjective_total_target`, `IsTransitiveGroupoid`, `isTransitiveGroupoid_iff_isPreconnected`,
    `IsUniformBody`, and `isUniformBody_iff_isTransitiveGroupoid`.
  - Vertex groups and Eq. (5) (lines 181–185): `materialSymmetryGroup`,
    `endMaterialPointMulEquiv`, `vertexGroupMaterialPointMulEquiv`,
    `materialSymmetryGroup_eq_map_conj`, and `coe_materialSymmetryGroup_eq_image_conj`.
  - Section 3.3, Footnote 3 (line 460): trivial gauge / 1-jet groupoid `GaugePoint`
    (`instGroupoidGaugePoint`), wide material subgroupoid `materialSubgroupoid`,
    `isWide_materialSubgroupoid`, and faithful inclusion `materialPointToGaugeFunctor`.
- Section 3.1 (`\label{sec:weighted}`, lines 190–230):
  - Definition 3.1, Eqs. (6)–(8) (lines 194–211): `WeightedComposite`,
    `WeightedComposite.pos_arity`, and `WeightedComposite.totalLaw`.
  - Definition 3.2, Eq. (9) (`\label{def:weightedunif}`, lines 217–223):
    `WeightedComposite.IsWeightedUniform`.
  - Remark 3.1 (lines 225–227): `WeightedComposite.isUniformBody_totalLaw_of_const_weight`.

## Source discrepancies (`arXiv:2610.11157v1`, Section 3.1, line 229)

In Section 3.1 (line 229), after correctly observing that weighted uniformity does not imply
ordinary uniformity, the text asserts that under weighted uniformity *"the symmetry groups of the
composite constitutive function turn out to be mutually conjugate"* (unisymmetry). While the joint
constituent symmetry groups `WeightedComposite.jointSymmetryGroup` are unconditionally mutually
conjugate under weighted uniformity (`WeightedComposite.jointSymmetryGroup_eq_map_conj`), the
symmetry group of the composite total constitutive law can jump strictly above the intersection at
special volume-fraction ratios where constituent anisotropies cancel. We formalize both:

1. The sharp repaired theorem `WeightedComposite.isUnisymmetric_totalLaw_of_eq_jointSymmetryGroup`
   (unisymmetry holds whenever no accidental cancellation enlarges the total symmetry group beyond
   `jointSymmetryGroup`), and
2. A smooth 3D binary counterexample `gradedOrthotropicComposite` on `EuclideanSpace ℝ (Fin 3)`
   with infinitely differentiable positive weights summing to `1` and uniform frame-indifferent
   constituents satisfying `IsWeightedUniform`, whose total symmetry group at `0` contains an
   element of order `3` while every symmetry at `(log 3, 0, 0)` has order dividing `2`, proving
   `¬ IsUnisymmetric gradedOrthotropicComposite.totalLaw` and
   `¬ IsUniformBody gradedOrthotropicComposite.totalLaw`.
-/

public section

namespace Papers.arxiv_2610_11157

open CategoryTheory
open scoped Matrix BigOperators

universe u v

/-! ### 1. Elastic Constitutive Laws, Material Isomorphisms, and the Material Groupoid -/

/-- Mechanical constitutive response of an elastic solid body `B` in a reference configuration,
assigning a symmetric Cauchy stress matrix in `M₃(ℝ)` to each invertible deformation gradient
`F ∈ GL(3, ℝ)` and material point `X ∈ B`. -/
@[ext]
structure ElasticConstitutiveLaw (B : Type u) where
  /-- Cauchy stress tensor as a function of the deformation gradient and material point. -/
  stress : Matrix.GeneralLinearGroup (Fin 3) ℝ → B → Matrix (Fin 3) (Fin 3) ℝ
  /-- Symmetry of the Cauchy stress tensor for every deformation gradient and material point. -/
  isSymm_stress : ∀ (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) (X : B), (stress F X).IsSymm

section Constitutive

variable {B : Type u}

/-- An invertible linear map `P ∈ GL(3, ℝ)` is a material isomorphism from `X₁` to `X₂` with
respect to `f` if `f(F, X₂) = f(F P, X₁)` for all `F ∈ GL(3, ℝ)`. -/
def IsMaterialIso (f : ElasticConstitutiveLaw B) (X₁ X₂ : B)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Prop :=
  ∀ F : Matrix.GeneralLinearGroup (Fin 3) ℝ, f.stress F X₂ = f.stress (F * P) X₁

theorem isMaterialIso_def (f : ElasticConstitutiveLaw B) (X₁ X₂ : B) :
    IsMaterialIso f X₁ X₂ =
      fun P ↦ ∀ F : Matrix.GeneralLinearGroup (Fin 3) ℝ, f.stress F X₂ = f.stress (F * P) X₁ := by
  rfl

@[simp]
theorem isMaterialIso_iff {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    {P : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    IsMaterialIso f X₁ X₂ P ↔
      ∀ F : Matrix.GeneralLinearGroup (Fin 3) ℝ, f.stress F X₂ = f.stress (F * P) X₁ := by rfl

/-- Set of all material isomorphisms in `GL(3, ℝ)` from `X₁` to `X₂` for `f`. -/
def materialIsoSet (f : ElasticConstitutiveLaw B) (X₁ X₂ : B) :
    Set (Matrix.GeneralLinearGroup (Fin 3) ℝ) :=
  {P | IsMaterialIso f X₁ X₂ P}

theorem materialIsoSet_def (f : ElasticConstitutiveLaw B) (X₁ X₂ : B) :
    materialIsoSet f X₁ X₂ = {P | IsMaterialIso f X₁ X₂ P} := by rfl

@[simp]
theorem mem_materialIsoSet_iff {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    {P : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    P ∈ materialIsoSet f X₁ X₂ ↔ IsMaterialIso f X₁ X₂ P := by rfl

/-- A material symmetry at a point `X ∈ B` is a material automorphism from `X` to `X`. -/
def IsMaterialSymmetry (f : ElasticConstitutiveLaw B) (X : B)
    (G : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Prop :=
  IsMaterialIso f X X G

theorem isMaterialSymmetry_def (f : ElasticConstitutiveLaw B) (X : B) :
    IsMaterialSymmetry f X = IsMaterialIso f X X := by rfl

@[simp]
theorem isMaterialSymmetry_iff {f : ElasticConstitutiveLaw B} {X : B}
    {G : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    IsMaterialSymmetry f X G ↔ IsMaterialIso f X X G := by rfl

/-- The identity matrix in `GL(3, ℝ)` is a material isomorphism from any point `X` to itself. -/
theorem IsMaterialIso.one (f : ElasticConstitutiveLaw B) (X : B) : IsMaterialIso f X X 1 :=
  fun F ↦ by simp

/-- The set of material automorphisms at any point `X` is nonempty. -/
theorem materialIsoSet_self_nonempty (f : ElasticConstitutiveLaw B) (X : B) :
    (materialIsoSet f X X).Nonempty :=
  ⟨1, IsMaterialIso.one f X⟩

/-- The inverse of a material isomorphism from `X₁` to `X₂` is a material isomorphism from `X₂`
to `X₁`. -/
theorem IsMaterialIso.inv {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    {P : Matrix.GeneralLinearGroup (Fin 3) ℝ} (h : IsMaterialIso f X₁ X₂ P) :
    IsMaterialIso f X₂ X₁ P⁻¹ :=
  fun F ↦ by simpa [mul_assoc] using (h (F * P⁻¹)).symm

/-- Tip-to-tail composition of material isomorphisms: `P₂₃ * P₁₂` maps `X₁` to `X₃`. -/
theorem IsMaterialIso.comp {f : ElasticConstitutiveLaw B} {X₁ X₂ X₃ : B}
    {P₁₂ P₂₃ : Matrix.GeneralLinearGroup (Fin 3) ℝ} (h₁₂ : IsMaterialIso f X₁ X₂ P₁₂)
    (h₂₃ : IsMaterialIso f X₂ X₃ P₂₃) :
    IsMaterialIso f X₁ X₃ (P₂₃ * P₁₂) :=
  fun F ↦ by rw [h₂₃ F, h₁₂ (F * P₂₃), mul_assoc]

/-- Two points `X₁, X₂ ∈ B` are made of the same material under `f` if `materialIsoSet f X₁ X₂`
is nonempty. -/
def SameMaterial (f : ElasticConstitutiveLaw B) (X₁ X₂ : B) : Prop :=
  (materialIsoSet f X₁ X₂).Nonempty

theorem sameMaterial_def (f : ElasticConstitutiveLaw B) (X₁ X₂ : B) :
    SameMaterial f X₁ X₂ = (materialIsoSet f X₁ X₂).Nonempty := by rfl

@[simp]
theorem sameMaterial_iff {f : ElasticConstitutiveLaw B} {X₁ X₂ : B} :
    SameMaterial f X₁ X₂ ↔
      ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ, IsMaterialIso f X₁ X₂ P := by rfl

theorem SameMaterial.refl (f : ElasticConstitutiveLaw B) (X : B) : SameMaterial f X X :=
  ⟨1, IsMaterialIso.one f X⟩

theorem SameMaterial.symm {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    (h : SameMaterial f X₁ X₂) : SameMaterial f X₂ X₁ :=
  let ⟨P, hP⟩ := h; ⟨P⁻¹, hP.inv⟩

theorem SameMaterial.trans {f : ElasticConstitutiveLaw B} {X₁ X₂ X₃ : B}
    (h₁₂ : SameMaterial f X₁ X₂) (h₂₃ : SameMaterial f X₂ X₃) : SameMaterial f X₁ X₃ :=
  let ⟨P₁₂, hP₁₂⟩ := h₁₂; let ⟨P₂₃, hP₂₃⟩ := h₂₃; ⟨P₂₃ * P₁₂, hP₁₂.comp hP₂₃⟩

/-- Being made of the same material under `f` is an equivalence relation on `B`. -/
theorem equivalence_sameMaterial (f : ElasticConstitutiveLaw B) : Equivalence (SameMaterial f) :=
  ⟨SameMaterial.refl f, SameMaterial.symm, SameMaterial.trans⟩

/-- Object wrapper equipping `B` with the material groupoid induced by `f`. -/
@[ext]
structure MaterialPoint (f : ElasticConstitutiveLaw B) : Type u where
  /-- Wrap a point of the body as an object of the material groupoid of `f`. -/
  mk ::
  /-- Underlying point of the body. -/
  pt : B

/-- Canonical bijection between objects of `MaterialPoint f` and points of `B`. -/
def MaterialPoint.equiv (f : ElasticConstitutiveLaw B) : MaterialPoint f ≃ B :=
  ⟨MaterialPoint.pt, MaterialPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem MaterialPoint.equiv_apply (f : ElasticConstitutiveLaw B) (x : MaterialPoint f) :
    MaterialPoint.equiv f x = x.pt := by rfl

@[simp]
theorem MaterialPoint.equiv_symm_apply (f : ElasticConstitutiveLaw B) (X : B) :
    (MaterialPoint.equiv f).symm X = ⟨X⟩ := by rfl

/-- Material groupoid on `MaterialPoint f`, whose arrows `x ⟶ y` are material isomorphisms
`P ∈ GL(3, ℝ)` from `x.pt` to `y.pt` composed in tip-to-tail matrix order `u ≫ v = v * u`. -/
instance instGroupoidMaterialPoint (f : ElasticConstitutiveLaw B) :
    Groupoid.{0} (MaterialPoint f) where
  Hom x y := {P : Matrix.GeneralLinearGroup (Fin 3) ℝ // IsMaterialIso f x.pt y.pt P}
  id x := ⟨1, IsMaterialIso.one f x.pt⟩
  comp u v := ⟨v.1 * u.1, u.2.comp v.2⟩
  id_comp u := Subtype.ext (mul_one u.1)
  comp_id u := Subtype.ext (one_mul u.1)
  assoc u v w := Subtype.ext (mul_assoc w.1 v.1 u.1).symm
  inv u := ⟨u.1⁻¹, u.2.inv⟩
  inv_comp u := Subtype.ext (mul_inv_cancel u.1)
  comp_inv u := Subtype.ext (inv_mul_cancel u.1)

@[simp]
theorem MaterialPoint.id_val {f : ElasticConstitutiveLaw B} (x : MaterialPoint f) :
    (𝟙 x : x ⟶ x).1 = 1 := by rfl

@[simp]
theorem MaterialPoint.comp_val {f : ElasticConstitutiveLaw B} {x y z : MaterialPoint f}
    (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).1 = v.1 * u.1 := by rfl

theorem MaterialPoint.groupoid_inv_val {f : ElasticConstitutiveLaw B} {x y : MaterialPoint f}
    (u : x ⟶ y) : (Groupoid.inv u).1 = u.1⁻¹ := by rfl

@[simp]
theorem MaterialPoint.inv_val {f : ElasticConstitutiveLaw B} {x y : MaterialPoint f}
    (u : x ⟶ y) : (CategoryTheory.inv u).1 = u.1⁻¹ := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- On any nonempty body, the total arrow space of the material groupoid is nonempty. -/
theorem nonempty_total_materialPoint [Nonempty B] (f : ElasticConstitutiveLaw B) :
    Nonempty (Quiver.Total (MaterialPoint f)) :=
  let ⟨X⟩ := ‹Nonempty B›; let x : MaterialPoint f := ⟨X⟩; ⟨⟨x, x, 𝟙 x⟩⟩

end Constitutive

/-! ### 2. Groupoid Projections, Transitivity, Uniformity, and Vertex Group Conjugation -/

/-- In any groupoid `Z`, the source projection `Quiver.Total.left : Quiver.Total Z → Z` is
surjective, witnessed by identity arrows. -/
theorem surjective_total_source (Z : Type u) [Groupoid.{v} Z] :
    Function.Surjective (Quiver.Total.left (V := Z)) :=
  fun z ↦ ⟨⟨z, z, 𝟙 z⟩, rfl⟩

/-- In any groupoid `Z`, the target projection `Quiver.Total.right : Quiver.Total Z → Z` is
surjective, witnessed by identity arrows. -/
theorem surjective_total_target (Z : Type u) [Groupoid.{v} Z] :
    Function.Surjective (Quiver.Total.right (V := Z)) :=
  fun z ↦ ⟨⟨z, z, 𝟙 z⟩, rfl⟩

/-- A groupoid `Z` is transitive if every hom-type `x ⟶ y` is nonempty. -/
def IsTransitiveGroupoid (Z : Type u) [Groupoid.{v} Z] : Prop :=
  ∀ x y : Z, Nonempty (x ⟶ y)

theorem isTransitiveGroupoid_def (Z : Type u) [Groupoid.{v} Z] :
    IsTransitiveGroupoid Z = ∀ x y : Z, Nonempty (x ⟶ y) := by rfl

@[simp]
theorem isTransitiveGroupoid_iff {Z : Type u} [Groupoid.{v} Z] :
    IsTransitiveGroupoid Z ↔ ∀ x y : Z, Nonempty (x ⟶ y) := by rfl

/-- A groupoid is transitive if and only if it is preconnected as a category. -/
theorem isTransitiveGroupoid_iff_isPreconnected (Z : Type u) [Groupoid.{v} Z] :
    IsTransitiveGroupoid Z ↔ IsPreconnected Z :=
  (CategoryTheory.Groupoid.isPreconnected_iff_forall_nonempty_hom Z).symm

section UniformityAndSymmetry

variable {B : Type u}

/-- An elastic body `B` governed by `f` is materially uniform if all pairs of points in `B` are
made of the same material. -/
def IsUniformBody (f : ElasticConstitutiveLaw B) : Prop :=
  ∀ X₁ X₂ : B, SameMaterial f X₁ X₂

theorem isUniformBody_def (f : ElasticConstitutiveLaw B) :
    IsUniformBody f = ∀ X₁ X₂ : B, SameMaterial f X₁ X₂ := by rfl

@[simp]
theorem isUniformBody_iff {f : ElasticConstitutiveLaw B} :
    IsUniformBody f ↔
      ∀ X₁ X₂ : B, ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ, IsMaterialIso f X₁ X₂ P := by rfl

/-- An elastic body is materially uniform if and only if its material groupoid is transitive. -/
theorem isUniformBody_iff_isTransitiveGroupoid (f : ElasticConstitutiveLaw B) :
    IsUniformBody f ↔ IsTransitiveGroupoid (MaterialPoint f) :=
  ⟨fun h x y ↦ let ⟨P, hP⟩ := h x.pt y.pt; ⟨⟨P, hP⟩⟩,
   fun h X₁ X₂ ↦ let ⟨u⟩ := h ⟨X₁⟩ ⟨X₂⟩; ⟨u.1, u.2⟩⟩

/-- Material symmetry subgroup of `GL(3, ℝ)` at a point `X ∈ B` for constitutive law `f`. -/
def materialSymmetryGroup (f : ElasticConstitutiveLaw B) (X : B) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) where
  carrier := {G | IsMaterialSymmetry f X G}
  one_mem' := IsMaterialIso.one f X
  mul_mem' h₁ h₂ := h₂.comp h₁
  inv_mem' h := h.inv

@[simp]
theorem mem_materialSymmetryGroup_iff {f : ElasticConstitutiveLaw B} {X : B}
    {G : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    G ∈ materialSymmetryGroup f X ↔ IsMaterialIso f X X G := by rfl

/-- Direct multiplicative isomorphism between `End ⟨X⟩` in the material groupoid (where
`u * v = v ≫ u` matches matrix multiplication) and `materialSymmetryGroup f X`. -/
def endMaterialPointMulEquiv (f : ElasticConstitutiveLaw B) (X : B) :
    End (MaterialPoint.mk (f := f) X) ≃* materialSymmetryGroup f X where
  toFun u := ⟨u.asHom.1, u.asHom.2⟩
  invFun G := End.of ⟨G.1, G.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem endMaterialPointMulEquiv_apply_coe (f : ElasticConstitutiveLaw B) (X : B)
    (u : End (MaterialPoint.mk (f := f) X)) :
    ((endMaterialPointMulEquiv f X u : materialSymmetryGroup f X) :
      Matrix.GeneralLinearGroup (Fin 3) ℝ) = u.asHom.1 := by rfl

/-- Multiplicative isomorphism between the categorical vertex group `⟨X⟩ ⟶ ⟨X⟩` (where
`u * v = u ≫ v` has underlying matrix `v.1 * u.1`) and `materialSymmetryGroup f X`, given by
inversion `u ↦ u.1⁻¹`. -/
def vertexGroupMaterialPointMulEquiv (f : ElasticConstitutiveLaw B) (X : B) :
    (MaterialPoint.mk (f := f) X ⟶ MaterialPoint.mk X) ≃* materialSymmetryGroup f X where
  toFun u := ⟨u.1⁻¹, u.2.inv⟩
  invFun G := ⟨G.1⁻¹, G.2.inv⟩
  left_inv u := Subtype.ext (inv_inv u.1)
  right_inv G := Subtype.ext (inv_inv G.1)
  map_mul' u v := Subtype.ext (mul_inv_rev v.1 u.1)

@[simp]
theorem vertexGroupMaterialPointMulEquiv_apply_coe (f : ElasticConstitutiveLaw B) (X : B)
    (u : MaterialPoint.mk (f := f) X ⟶ MaterialPoint.mk X) :
    ((vertexGroupMaterialPointMulEquiv f X u : materialSymmetryGroup f X) :
      Matrix.GeneralLinearGroup (Fin 3) ℝ) = u.1⁻¹ := by rfl

/-- If `P` is a material isomorphism from `X₁` to `X₂`, then the material symmetry group at `X₂`
is conjugate to the material symmetry group at `X₁` via `G ↦ P * G * P⁻¹`. -/
theorem materialSymmetryGroup_eq_map_conj {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    {P : Matrix.GeneralLinearGroup (Fin 3) ℝ} (hP : IsMaterialIso f X₁ X₂ P) :
    materialSymmetryGroup f X₂ =
      Subgroup.map (MulAut.conj P).toMonoidHom (materialSymmetryGroup f X₁) := by
  ext G₂
  simp only [mem_materialSymmetryGroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  refine ⟨fun hG₂ ↦ ⟨P⁻¹ * G₂ * P, ?_, by group⟩, ?_⟩
  · simpa [mul_assoc] using (hP.comp hG₂).comp hP.inv
  · rintro ⟨G₁, hG₁, rfl⟩
    simpa [mul_assoc] using (hP.inv.comp hG₁).comp hP

/-- Set-level conjugation identity `𝒢(X₂) = P 𝒢(X₁) P⁻¹` for any material isomorphism `P` from
`X₁` to `X₂`. -/
theorem coe_materialSymmetryGroup_eq_image_conj {f : ElasticConstitutiveLaw B} {X₁ X₂ : B}
    {P : Matrix.GeneralLinearGroup (Fin 3) ℝ} (hP : IsMaterialIso f X₁ X₂ P) :
    (materialSymmetryGroup f X₂ : Set (Matrix.GeneralLinearGroup (Fin 3) ℝ)) =
      (fun G ↦ P * G * P⁻¹) ''
        (materialSymmetryGroup f X₁ : Set (Matrix.GeneralLinearGroup (Fin 3) ℝ)) := by
  rw [materialSymmetryGroup_eq_map_conj hP, Subgroup.coe_map]; rfl

end UniformityAndSymmetry

/-! ### 3. Trivial 1-Jet Gauge Groupoid and Wide Material Subgroupoid -/

/-- Object wrapper for the trivial `GL(3, ℝ)` gauge (frame / 1-jet) groupoid over `B`. -/
@[ext]
structure GaugePoint (B : Type u) : Type u where
  /-- Wrap a point of `B` as an object of the ambient gauge groupoid. -/
  mk ::
  /-- Underlying point of `B`. -/
  pt : B

/-- Trivial `GL(3, ℝ)` gauge groupoid on `GaugePoint B`, whose arrows between any two points are
all invertible matrices `P ∈ GL(3, ℝ)` composed in tip-to-tail order `u ≫ v = v * u`. -/
instance instGroupoidGaugePoint (B : Type u) : Groupoid.{0} (GaugePoint B) where
  Hom _ _ := Matrix.GeneralLinearGroup (Fin 3) ℝ
  id _ := 1
  comp u v := v * u
  id_comp := mul_one
  comp_id := one_mul
  assoc u v w := (mul_assoc w v u).symm
  inv u := u⁻¹
  inv_comp := mul_inv_cancel
  comp_inv := inv_mul_cancel

section Gauge

variable {B : Type u}

/-- Underlying invertible matrix in `GL(3, ℝ)` of an arrow in `GaugePoint B`. -/
def GaugePoint.toGL {x y : GaugePoint B} (u : x ⟶ y) : Matrix.GeneralLinearGroup (Fin 3) ℝ := u

/-- View an invertible matrix `P ∈ GL(3, ℝ)` as an arrow from `x` to `y` in `GaugePoint B`. -/
def GaugePoint.ofGL (x y : GaugePoint B) (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) : x ⟶ y := P

@[simp]
theorem GaugePoint.toGL_ofGL (x y : GaugePoint B) (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    GaugePoint.toGL (GaugePoint.ofGL x y P) = P := by rfl

@[simp]
theorem GaugePoint.ofGL_toGL {x y : GaugePoint B} (u : x ⟶ y) :
    GaugePoint.ofGL x y (GaugePoint.toGL u) = u := by rfl

@[simp]
theorem GaugePoint.toGL_id (x : GaugePoint B) : GaugePoint.toGL (𝟙 x) = 1 := by rfl

@[simp]
theorem GaugePoint.toGL_comp {x y z : GaugePoint B} (u : x ⟶ y) (v : y ⟶ z) :
    GaugePoint.toGL (u ≫ v) = GaugePoint.toGL v * GaugePoint.toGL u := by rfl

theorem GaugePoint.toGL_groupoid_inv {x y : GaugePoint B} (u : x ⟶ y) :
    GaugePoint.toGL (Groupoid.inv u) = (GaugePoint.toGL u)⁻¹ := by rfl

@[simp]
theorem GaugePoint.toGL_inv {x y : GaugePoint B} (u : x ⟶ y) :
    GaugePoint.toGL (CategoryTheory.inv u) = (GaugePoint.toGL u)⁻¹ := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- Material subgroupoid of `GaugePoint B` cut out by the material isomorphisms of `f`. -/
def materialSubgroupoid (f : ElasticConstitutiveLaw B) : Subgroupoid (GaugePoint B) where
  arrows x y := materialIsoSet f x.pt y.pt
  inv {_ _} _ hp := hp.inv
  mul {_ _ _} _ hp _ hq := hp.comp hq

@[simp]
theorem materialSubgroupoid_arrows (f : ElasticConstitutiveLaw B) (x y : GaugePoint B) :
    (materialSubgroupoid f).arrows x y = materialIsoSet f x.pt y.pt := by rfl

/-- Every material subgroupoid is wide in `GaugePoint B`. -/
theorem isWide_materialSubgroupoid (f : ElasticConstitutiveLaw B) :
    (materialSubgroupoid f).IsWide :=
  ⟨fun x ↦ IsMaterialIso.one f x.pt⟩

/-- Canonical faithful functor embedding `MaterialPoint f` into `GaugePoint B`. -/
def materialPointToGaugeFunctor (f : ElasticConstitutiveLaw B) :
    MaterialPoint f ⥤ GaugePoint B where
  obj x := ⟨x.pt⟩
  map u := u.1

@[simp]
theorem materialPointToGaugeFunctor_obj (f : ElasticConstitutiveLaw B) (x : MaterialPoint f) :
    (materialPointToGaugeFunctor f).obj x = ⟨x.pt⟩ := by rfl

@[simp]
theorem materialPointToGaugeFunctor_map (f : ElasticConstitutiveLaw B) {x y : MaterialPoint f}
    (u : x ⟶ y) : (materialPointToGaugeFunctor f).map u = u.1 := by rfl

instance instFaithfulMaterialPointToGaugeFunctor (f : ElasticConstitutiveLaw B) :
    (materialPointToGaugeFunctor f).Faithful where
  map_injective h := Subtype.ext h

end Gauge

/-! ### 4. Weighted Composites, Weighted Uniformity, and Unisymmetry -/

/-- A weighted `n`-ary elastic composite on a body `B`, consisting of `n` materially uniform
constituents together with strictly positive spatial volume-fraction functions summing to `1`. -/
@[ext]
structure WeightedComposite (B : Type u) (n : ℕ) where
  /-- Spatial volume-fraction scalar functions `k_α(X)` of the `n` constituents. -/
  weight : Fin n → B → ℝ
  /-- Elastic constitutive laws `f_α` of the `n` constituents. -/
  constituent : Fin n → ElasticConstitutiveLaw B
  /-- Strict positivity of every constituent volume fraction at every point of `B`. -/
  weight_pos : ∀ (α : Fin n) (X : B), 0 < weight α X
  /-- Partition-of-unity normalization `∑ α, k_α(X) = 1` at every point of `B`. -/
  sum_weight : ∀ X : B, ∑ α : Fin n, weight α X = 1
  /-- Material uniformity of each individual constituent across `B`. -/
  uniform_constituent : ∀ α : Fin n, IsUniformBody (constituent α)

section Weighted

variable {B : Type u} {n : ℕ}

/-- On a nonempty body `B`, any weighted `n`-ary composite has strictly positive arity `0 < n`. -/
theorem WeightedComposite.pos_arity [Nonempty B] (C : WeightedComposite B n) : 0 < n := by
  obtain ⟨X⟩ := ‹Nonempty B›
  refine Nat.pos_of_ne_zero fun hn ↦ ?_
  subst hn; simpa using C.sum_weight X

/-- Total Cauchy stress constitutive law `T(F, X) = ∑ α, k_α(X) • f_α(F, X)` of `C`. -/
def WeightedComposite.totalLaw (C : WeightedComposite B n) : ElasticConstitutiveLaw B where
  stress F X := ∑ α : Fin n, C.weight α X • (C.constituent α).stress F X
  isSymm_stress F X := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Matrix.transpose_smul, ((C.constituent α).isSymm_stress F X).eq]

@[simp]
theorem WeightedComposite.totalLaw_stress (C : WeightedComposite B n)
    (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) (X : B) :
    C.totalLaw.stress F X = ∑ α : Fin n, C.weight α X • (C.constituent α).stress F X := by rfl

/-- A weighted composite `C` enjoys weighted uniformity if for every pair of points `X₁, X₂ ∈ B`,
the intersection across all constituents of `materialIsoSet (C.constituent α) X₁ X₂` is
nonempty. -/
def WeightedComposite.IsWeightedUniform (C : WeightedComposite B n) : Prop :=
  ∀ X₁ X₂ : B, (⋂ α : Fin n, materialIsoSet (C.constituent α) X₁ X₂).Nonempty

theorem WeightedComposite.isWeightedUniform_def (C : WeightedComposite B n) :
    C.IsWeightedUniform =
      ∀ X₁ X₂ : B, (⋂ α : Fin n, materialIsoSet (C.constituent α) X₁ X₂).Nonempty := by rfl

@[simp]
theorem WeightedComposite.isWeightedUniform_iff {C : WeightedComposite B n} :
    C.IsWeightedUniform ↔
      ∀ X₁ X₂ : B, ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ,
        ∀ α : Fin n, IsMaterialIso (C.constituent α) X₁ X₂ P := by
  simp [WeightedComposite.IsWeightedUniform, Set.Nonempty, Set.mem_iInter]

/-- If every constituent volume fraction is spatially constant, then weighted uniformity implies
ordinary material uniformity of the total composite law. -/
theorem WeightedComposite.isUniformBody_totalLaw_of_const_weight (C : WeightedComposite B n)
    (hconst : ∀ (α : Fin n) (X₁ X₂ : B), C.weight α X₁ = C.weight α X₂)
    (hw : C.IsWeightedUniform) : IsUniformBody C.totalLaw := by
  intro X₁ X₂
  obtain ⟨P, hP⟩ := WeightedComposite.isWeightedUniform_iff.mp hw X₁ X₂
  exact ⟨P, fun F ↦ by
    simp only [WeightedComposite.totalLaw_stress]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hconst α X₂ X₁, hP α F]⟩

/-- An elastic constitutive law `f` on `B` is unisymmetric if for all `X₁, X₂ ∈ B`, the material
symmetry groups at `X₁` and `X₂` are conjugate in `GL(3, ℝ)`. -/
def IsUnisymmetric (f : ElasticConstitutiveLaw B) : Prop :=
  ∀ X₁ X₂ : B, ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ,
    materialSymmetryGroup f X₂ =
      Subgroup.map (MulAut.conj P).toMonoidHom (materialSymmetryGroup f X₁)

theorem isUnisymmetric_def (f : ElasticConstitutiveLaw B) :
    IsUnisymmetric f = ∀ X₁ X₂ : B, ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      materialSymmetryGroup f X₂ =
        Subgroup.map (MulAut.conj P).toMonoidHom (materialSymmetryGroup f X₁) := by rfl

/-- Every materially uniform body is unisymmetric. -/
theorem IsUniformBody.isUnisymmetric {f : ElasticConstitutiveLaw B} (hf : IsUniformBody f) :
    IsUnisymmetric f :=
  fun X₁ X₂ ↦ let ⟨P, hP⟩ := hf X₁ X₂; ⟨P, materialSymmetryGroup_eq_map_conj hP⟩

/-- In any unisymmetric body, the material symmetry groups at any two points are isomorphic. -/
theorem IsUnisymmetric.nonempty_mulEquiv_materialSymmetryGroup {f : ElasticConstitutiveLaw B}
    (hf : IsUnisymmetric f) (X₁ X₂ : B) :
    Nonempty (materialSymmetryGroup f X₁ ≃* materialSymmetryGroup f X₂) :=
  let ⟨P, hP⟩ := hf X₁ X₂
  ⟨((MulAut.conj P).subgroupMap (materialSymmetryGroup f X₁)).trans
    (MulEquiv.subgroupCongr hP.symm)⟩

/-- Joint constituent symmetry subgroup `⋂ α, 𝒢_α(X)` of a weighted composite `C` at `X`. -/
def WeightedComposite.jointSymmetryGroup (C : WeightedComposite B n) (X : B) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) :=
  ⨅ α : Fin n, materialSymmetryGroup (C.constituent α) X

@[simp]
theorem WeightedComposite.mem_jointSymmetryGroup_iff {C : WeightedComposite B n} {X : B}
    {G : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    G ∈ C.jointSymmetryGroup X ↔ ∀ α : Fin n, IsMaterialIso (C.constituent α) X X G := by
  simp [WeightedComposite.jointSymmetryGroup, Subgroup.mem_iInf]

/-- Every joint constituent symmetry at `X` is a material symmetry of `C.totalLaw` at `X`. -/
theorem WeightedComposite.jointSymmetryGroup_le_totalLaw (C : WeightedComposite B n) (X : B) :
    C.jointSymmetryGroup X ≤ materialSymmetryGroup C.totalLaw X := by
  intro G hG F
  rw [WeightedComposite.mem_jointSymmetryGroup_iff] at hG
  simp only [WeightedComposite.totalLaw_stress]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hG α F]

/-- Under weighted uniformity, a common constituent material isomorphism from `X₁` to `X₂`
conjugates `C.jointSymmetryGroup X₁` onto `C.jointSymmetryGroup X₂`. -/
theorem WeightedComposite.jointSymmetryGroup_eq_map_conj (C : WeightedComposite B n)
    (hw : C.IsWeightedUniform) (X₁ X₂ : B) :
    ∃ P ∈ ⋂ α : Fin n, materialIsoSet (C.constituent α) X₁ X₂,
      C.jointSymmetryGroup X₂ =
        Subgroup.map (MulAut.conj P).toMonoidHom (C.jointSymmetryGroup X₁) := by
  obtain ⟨P, hP⟩ := hw X₁ X₂
  refine ⟨P, hP, ?_⟩
  have hP' : ∀ α : Fin n, IsMaterialIso (C.constituent α) X₁ X₂ P := by
    simpa [Set.mem_iInter] using hP
  change (⨅ α : Fin n, materialSymmetryGroup (C.constituent α) X₂) =
    (MulAut.conj P).mapSubgroup (⨅ α : Fin n, materialSymmetryGroup (C.constituent α) X₁)
  rw [OrderIso.map_iInf]
  exact iInf_congr fun α ↦ materialSymmetryGroup_eq_map_conj (hP' α)

/-- Sharp repaired composite unisymmetry theorem: if `C` is weighted-uniform and the total
symmetry group equals `jointSymmetryGroup` at every point, then `C.totalLaw` is unisymmetric. -/
theorem WeightedComposite.isUnisymmetric_totalLaw_of_eq_jointSymmetryGroup
    (C : WeightedComposite B n) (hw : C.IsWeightedUniform)
    (heq : ∀ X : B, materialSymmetryGroup C.totalLaw X = C.jointSymmetryGroup X) :
    IsUnisymmetric C.totalLaw := fun X₁ X₂ ↦
  let ⟨P, _, hconj⟩ := C.jointSymmetryGroup_eq_map_conj hw X₁ X₂
  ⟨P, by rw [heq X₂, heq X₁, hconj]⟩

end Weighted

/-! ### 5. Smooth 3D Counterexample to Unconditional Composite Unisymmetry -/

private def homogeneousAnisotropicLaw (d : Fin 3 → ℝ) :
    ElasticConstitutiveLaw (EuclideanSpace ℝ (Fin 3)) where
  stress F _ := (Matrix.det F.1) ^ 2 • (F.1 * F.1ᵀ) + F.1 * Matrix.diagonal d * F.1ᵀ
  isSymm_stress F _ := by
    have h₁ : (F.1 * F.1ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h₂ : (F.1 * Matrix.diagonal d * F.1ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    exact (h₁.smul _).add h₂

private lemma isMaterialIso_one_homogeneousAnisotropicLaw (d : Fin 3 → ℝ)
    (X₁ X₂ : EuclideanSpace ℝ (Fin 3)) :
    IsMaterialIso (homogeneousAnisotropicLaw d) X₁ X₂ 1 := fun F ↦ by
  simp [homogeneousAnisotropicLaw]

/-- Smooth 3D binary weighted composite on `EuclideanSpace ℝ (Fin 3)` with logistic volume
fractions `k₀(X) = exp(X₀)/(1 + exp(X₀))` and `k₁(X) = 1/(1 + exp(X₀))` and complementary
orthotropic constituents `diag(1, 2, 3)` and `diag(5, 4, 3)`. -/
noncomputable def gradedOrthotropicComposite :
    WeightedComposite (EuclideanSpace ℝ (Fin 3)) 2 where
  weight α X := ![Real.exp (X 0) / (1 + Real.exp (X 0)), 1 / (1 + Real.exp (X 0))] α
  constituent α :=
    ![homogeneousAnisotropicLaw ![1, 2, 3], homogeneousAnisotropicLaw ![5, 4, 3]] α
  weight_pos α X := by
    have hexp : 0 < Real.exp (X 0) := Real.exp_pos (X 0)
    fin_cases α <;> dsimp <;> positivity
  sum_weight X := by
    have hexp : 0 < Real.exp (X 0) := Real.exp_pos (X 0)
    rw [Fin.sum_univ_two]; dsimp; field_simp; ring
  uniform_constituent α X₁ X₂ := by
    fin_cases α <;> exact ⟨1, isMaterialIso_one_homogeneousAnisotropicLaw _ X₁ X₂⟩

/-- Both constituent volume-fraction functions of `gradedOrthotropicComposite` are smooth (`C^∞`)
on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_weight_gradedOrthotropicComposite (α : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (gradedOrthotropicComposite.weight α) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun X : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (X 0)) :=
    Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun X : EuclideanSpace ℝ (Fin 3) ↦ 1 + Real.exp (X 0)) :=
    contDiff_const.add hexp
  have hne : ∀ X : EuclideanSpace ℝ (Fin 3), 1 + Real.exp (X 0) ≠ 0 :=
    fun X ↦ by linarith [Real.exp_pos (X 0)]
  fin_cases α
  · exact hexp.div hden hne
  · exact contDiff_const.div hden hne

/-- The binary composite `gradedOrthotropicComposite` satisfies weighted uniformity. -/
theorem isWeightedUniform_gradedOrthotropicComposite :
    gradedOrthotropicComposite.IsWeightedUniform := by
  rw [WeightedComposite.isWeightedUniform_iff]
  intro X₁ X₂
  refine ⟨1, fun α ↦ ?_⟩
  fin_cases α <;> exact isMaterialIso_one_homogeneousAnisotropicLaw _ X₁ X₂

private def cycle3Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

private lemma cycle3Matrix_mul_transpose : cycle3Matrix * cycle3Matrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycle3Matrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma cycle3Matrix_transpose_mul : cycle3Matrixᵀ * cycle3Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycle3Matrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Cyclic coordinate permutation matrix in `GL(3, ℝ)` of order `3`. -/
def cycle3GL : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨cycle3Matrix, cycle3Matrixᵀ, cycle3Matrix_mul_transpose, cycle3Matrix_transpose_mul⟩

/-- The 3-cycle element `cycle3GL` does not have order dividing `2`. -/
theorem cycle3GL_sq_ne_one : cycle3GL ^ 2 ≠ 1 := by
  intro h
  have hval : cycle3Matrix * cycle3Matrix = 1 := by
    simpa [cycle3GL, sq] using congr_arg Units.val h
  have h01 := congr_fun (congr_fun hval 0) 1
  simp [cycle3Matrix, Matrix.mul_apply, Fin.sum_univ_three] at h01

private lemma totalLaw_stress_eq (F : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    gradedOrthotropicComposite.totalLaw.stress F X =
      (Matrix.det F.1) ^ 2 • (F.1 * F.1ᵀ) +
        F.1 * (gradedOrthotropicComposite.weight 0 X • Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) +
          gradedOrthotropicComposite.weight 1 X • Matrix.diagonal (![5, 4, 3] : Fin 3 → ℝ)) *
        F.1ᵀ := by
  have hsum : gradedOrthotropicComposite.weight 0 X + gradedOrthotropicComposite.weight 1 X = 1 :=
    by simpa [Fin.sum_univ_two] using gradedOrthotropicComposite.sum_weight X
  rw [WeightedComposite.totalLaw_stress, Fin.sum_univ_two]
  dsimp [gradedOrthotropicComposite, homogeneousAnisotropicLaw] at hsum ⊢
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
  linear_combination (Matrix.det F.1) ^ 2 * (F.1 * F.1ᵀ) i j * hsum

private lemma totalLaw_stress_at_zero (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gradedOrthotropicComposite.totalLaw.stress F 0 =
      ((Matrix.det F.1) ^ 2 + 3) • (F.1 * F.1ᵀ) := by
  rw [totalLaw_stress_eq]
  have hd :
      gradedOrthotropicComposite.weight 0 0 • Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) +
        gradedOrthotropicComposite.weight 1 0 • Matrix.diagonal (![5, 4, 3] : Fin 3 → ℝ) =
      (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradedOrthotropicComposite, Matrix.diagonal] <;> norm_num
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_smul]

/-- At `0`, where both constituent volume fractions equal `1 / 2`, the anisotropic deviators
cancel to `3 I₃`, so `cycle3GL` belongs to the total material symmetry group. -/
theorem cycle3GL_mem_materialSymmetryGroup_zero :
    cycle3GL ∈ materialSymmetryGroup gradedOrthotropicComposite.totalLaw 0 := by
  have hdetC : (Matrix.det cycle3GL.1) ^ 2 = 1 := by
    have hdet := congr_arg Matrix.det cycle3Matrix_mul_transpose
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    simpa [cycle3GL, sq] using hdet
  intro F
  rw [totalLaw_stress_at_zero, totalLaw_stress_at_zero]
  have hdet : (Matrix.det (F * cycle3GL).1) ^ 2 = (Matrix.det F.1) ^ 2 := by
    change (Matrix.det (F.1 * cycle3GL.1)) ^ 2 = (Matrix.det F.1) ^ 2
    rw [Matrix.det_mul, mul_pow, hdetC, mul_one]
  have hgram : (F * cycle3GL).1 * (F * cycle3GL).1ᵀ = F.1 * F.1ᵀ := by
    change (F.1 * cycle3Matrix) * (F.1 * cycle3Matrix)ᵀ = F.1 * F.1ᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc cycle3Matrix,
      cycle3Matrix_mul_transpose, Matrix.one_mul]
  rw [hdet, hgram]

/-- Point `(log 3, 0, 0) ∈ EuclideanSpace ℝ (Fin 3)` where the volume fractions equal `3 / 4` and
`1 / 4`. -/
noncomputable def gradedLogThreePoint : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (Real.log 3)

private lemma totalLaw_stress_at_logThree (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gradedOrthotropicComposite.totalLaw.stress F gradedLogThreePoint =
      (Matrix.det F.1) ^ 2 • (F.1 * F.1ᵀ) +
        F.1 * Matrix.diagonal (![2, (5 / 2 : ℝ), 3] : Fin 3 → ℝ) * F.1ᵀ := by
  rw [totalLaw_stress_eq]
  have hd :
      gradedOrthotropicComposite.weight 0 gradedLogThreePoint •
          Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) +
        gradedOrthotropicComposite.weight 1 gradedLogThreePoint •
          Matrix.diagonal (![5, 4, 3] : Fin 3 → ℝ) =
      Matrix.diagonal (![2, (5 / 2 : ℝ), 3] : Fin 3 → ℝ) := by
    have hx0 : gradedLogThreePoint 0 = Real.log 3 := by simp [gradedLogThreePoint]
    have hexp : Real.exp (Real.log 3) = 3 := Real.exp_log (by positivity)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradedOrthotropicComposite, hx0, hexp, Matrix.diagonal] <;> norm_num
  rw [hd]

private noncomputable def scale2GL : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨(2 : ℝ) • 1, (2⁻¹ : ℝ) • 1,
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- At `gradedLogThreePoint`, all three principal weights `(2, 5/2, 3)` are distinct, forcing
every material symmetry `G` of the composite total law to satisfy `G ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_materialSymmetryGroup_logThree
    {G : Matrix.GeneralLinearGroup (Fin 3) ℝ}
    (hG : G ∈ materialSymmetryGroup gradedOrthotropicComposite.totalLaw gradedLogThreePoint) :
    G ^ 2 = 1 := by
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (![2, (5 / 2 : ℝ), 3] : Fin 3 → ℝ)
  have h1 := hG 1
  rw [one_mul, totalLaw_stress_at_logThree, totalLaw_stress_at_logThree] at h1
  simp only [Units.val_one, Matrix.det_one, one_pow, one_smul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.one_mul] at h1
  have h2 := hG scale2GL
  rw [totalLaw_stress_at_logThree, totalLaw_stress_at_logThree] at h2
  have hdet2 : Matrix.det scale2GL.1 = 8 := by
    change Matrix.det ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 8
    rw [Matrix.det_smul, Matrix.det_one]; norm_num
  have hval2 : (scale2GL * G).1 = (2 : ℝ) • G.1 := by
    change ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * G.1 = (2 : ℝ) • G.1
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hdet2G : (Matrix.det (scale2GL * G).1) ^ 2 = 64 * (Matrix.det G.1) ^ 2 := by
    change (Matrix.det (scale2GL.1 * G.1)) ^ 2 = 64 * (Matrix.det G.1) ^ 2
    rw [Matrix.det_mul, hdet2]; ring
  have hgram_eq : (Matrix.det G.1) ^ 2 • (G.1 * G.1ᵀ) = 1 := by
    ext i j
    have hij1 := congr_fun (congr_fun h1 i) j
    have hij2 := congr_fun (congr_fun h2 i) j
    rw [hdet2, hdet2G, hval2] at hij2
    change ((8 : ℝ) ^ 2 • (((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ) +
      ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * D *
        ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ) i j = _ at hij2
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hij1 hij2
    change (Matrix.det G.1) ^ 2 * (G.1 * G.1ᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    linarith
  have hD_eq : G.1 * D * G.1ᵀ = D := add_left_cancel (hgram_eq ▸ h1.symm)
  have hdet_sq : (Matrix.det G.1) ^ 2 = 1 := by
    have hd := congr_arg Matrix.det hgram_eq
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    set c : ℝ := (Matrix.det G.1) ^ 2
    have hc_nonneg : 0 ≤ c := sq_nonneg (Matrix.det G.1)
    have hc4 : c ^ 4 = 1 := by
      have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      rw [hcard] at hd; nlinarith
    have hfac : (c - 1) * ((c + 1) * (c ^ 2 + 1)) = 0 := by
      linarith [hc4, show (c - 1) * ((c + 1) * (c ^ 2 + 1)) = c ^ 4 - 1 by ring]
    have hpos : 0 < (c + 1) * (c ^ 2 + 1) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have horth : G.1 * G.1ᵀ = 1 := by simpa [hdet_sq] using hgram_eq
  have hinv_eq : G.1ᵀ = G.inv := by
    calc G.1ᵀ = (G.inv * G.1) * G.1ᵀ := by rw [G.inv_val, Matrix.one_mul]
      _ = G.inv * (G.1 * G.1ᵀ) := by rw [Matrix.mul_assoc]
      _ = G.inv := by rw [horth, Matrix.mul_one]
  have horth' : G.1ᵀ * G.1 = 1 := hinv_eq ▸ G.inv_val
  have hcomm : G.1 * D = D * G.1 := by
    calc G.1 * D = G.1 * D * (G.1ᵀ * G.1) := by rw [horth', Matrix.mul_one]
      _ = (G.1 * D * G.1ᵀ) * G.1 := by simp [Matrix.mul_assoc]
      _ = D * G.1 := by rw [hD_eq]
  have hoff : ∀ i j : Fin 3, i ≠ j → G.1 i j = 0 := fun i j hij ↦ by
    have heij := congr_fun (congr_fun hcomm i) j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at heij
    fin_cases i <;> fin_cases j <;> simp at hij heij ⊢ <;> linarith
  have hsymmG : G.1ᵀ = G.1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.transpose_apply, hoff j i (Ne.symm hij), hoff i j hij]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
  simpa [hsymmG] using horth

/-- The total material symmetry groups of `gradedOrthotropicComposite` at `0` and
`gradedLogThreePoint` are not isomorphic as groups. -/
theorem isEmpty_mulEquiv_materialSymmetryGroup_gradedOrthotropic :
    IsEmpty (materialSymmetryGroup gradedOrthotropicComposite.totalLaw 0 ≃*
      materialSymmetryGroup gradedOrthotropicComposite.totalLaw gradedLogThreePoint) := by
  refine ⟨fun e ↦ ?_⟩
  let g₀ : materialSymmetryGroup gradedOrthotropicComposite.totalLaw 0 :=
    ⟨cycle3GL, cycle3GL_mem_materialSymmetryGroup_zero⟩
  have hsub : (e g₀) ^ 2 = 1 :=
    Subtype.ext (sq_eq_one_of_mem_materialSymmetryGroup_logThree (e g₀).2)
  rw [← map_pow] at hsub
  have hg₀ : g₀ ^ 2 = 1 := e.injective (hsub.trans (map_one e).symm)
  exact cycle3GL_sq_ne_one (congr_arg Subtype.val hg₀)

/-- Counterexample to unconditional composite unisymmetry: although `gradedOrthotropicComposite`
has smooth positive weights summing to `1` and satisfies `IsWeightedUniform`, its total
constitutive law is not unisymmetric. -/
theorem not_isUnisymmetric_gradedOrthotropicComposite :
    ¬ IsUnisymmetric gradedOrthotropicComposite.totalLaw := fun huni ↦
  let ⟨e⟩ := huni.nonempty_mulEquiv_materialSymmetryGroup 0 gradedLogThreePoint
  isEmpty_mulEquiv_materialSymmetryGroup_gradedOrthotropic.false e

/-- Weighted uniformity does not imply ordinary material uniformity of the composite total law. -/
theorem not_isUniformBody_gradedOrthotropicComposite :
    ¬ IsUniformBody gradedOrthotropicComposite.totalLaw :=
  fun hunif ↦ not_isUnisymmetric_gradedOrthotropicComposite hunif.isUnisymmetric

end Papers.arxiv_2610_11157
