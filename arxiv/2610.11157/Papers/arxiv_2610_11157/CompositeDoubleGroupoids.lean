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

public import PaperLib.CategoryTheory.Groupoid.Basic
public import PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoid
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.FiberBundle.Constructions
public import Papers.arxiv_2610_11157.MaterialGroupoids
public import TauCeti.Combinatorics.Quiver.Prefunctor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Composite Material Double Groupoids, Volume Fractions, and Evolution

This module formalizes Sections 3.2, 3.3, 4.1, 4.2, and 4.4 of Marcelo Epstein and Mohammadjavad
Javadi, *"Uniformity theory of weighted composites"*, `arXiv:2610.11157v1`, under standard Lean
axioms.

## Source correspondence (`weighted_4.tex`)

- Sections 3.2–3.3 (`\label{sec:double}`, lines 231–473):
  - Remark 3.2 and Example 3.1 (lines 400–407): `hasFillingCondition_constituentCoarseDouble`,
    `hasFillingCondition_ambientGaugeCoarseDouble`, `isSlim_materialDoubleGroupoid`, and
    `materialDoubleToAmbientCoarse`.
  - Section 3.3, Eq. (14) (lines 458–464): `MaterialDoubleGroupoid` and
    `nonempty_sq_materialDoubleGroupoid_iff` (`tv * s = t * sv`).
  - Proposition 3.1 and Definition 3.2 (`\label{def:core}`, lines 410–415, 468–472):
    `materialCoreHom_ver_eq_hor`, `materialCoreHomEquiv`, and
    `isWeightedUniform_iff_isTransitiveGroupoid_core`.
- Section 4.1 (`\label{sec:volumefractions}`, lines 477–488):
  - Eq. (15) and logarithmic structural measure (lines 479–484): `one_sub_weight_zero`,
    `weight_zero_lt_one`, `structuralRatio`, `volumeFractionToRatioEquiv`, `logStructuralRatio`,
    `volumeFractionToLogRatioEquiv`, `swapBinaryComposite`, and `logisticBinaryComposite`.
  - Bundle of volume fractions and cross-sections (lines 485–488): `VolumeFractionBundle`,
    `volumeFractionSection`, and `continuous_volumeFractionSection`.
- Section 4.2 (lines 490–541):
  - Weighted groupoid over a bundle projection (lines 492–536, Figure 4): `WeightedGroupoid`,
    `weightedGroupoidTotalEquiv`, `weightedGroupoidTotalEquiv_unit`,
    `weightedGroupoidTotalEquiv_comp`, `weightedGroupoidProdFiberEquiv`,
    `weightedGroupoidBundleFiberEquiv`, `weightedGroupoidBundleFiberHomeomorph`, and
    `weightedGroupoidFiberBundleArrowEquiv`.
  - Remark 4.1 (lines 539–541): `weightedGroupoidTrivialEquivalence`,
    `weightedGroupoidTrivialGrpdIso`, and `weightedGroupoidEquivProdCodiscrete`.
- Section 4.4 (`\label{sec:evolution}`, lines 576–585):
  - Right-action remodelling and coupled volume-fraction evolution: `remodelLaw`,
    `isMaterialIso_remodelLaw_iff`, `materialSymmetryGroup_remodelLaw`,
    `isUniformBody_remodelLaw_iff`, `evolveBinaryComposite`, and smooth non-harmonized
    misalignment witness `nonHarmonizedEvolution`
    (`isWeightedUniform_nonHarmonizedEvolution_zero`,
    `not_isWeightedUniform_nonHarmonizedEvolution_one`).

## Formalization notes

None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2610_11157

open CategoryTheory StrictDoubleCategory
open scoped Matrix BigOperators

universe w v u u'

/-! ### 1. Material Double Groupoid of a Binary Composite and Core Transitivity -/

section CompositeDouble

variable {B : Type u}

/-- Material double groupoid `𝒬 ⇉ B` of a binary weighted composite `C`, realized as the slim
commuting-subgroupoid double groupoid inside `GaugePoint B` whose horizontal proarrows are
constituent-`0` material isomorphisms and whose vertical morphisms are constituent-`1` material
isomorphisms. -/
abbrev MaterialDoubleGroupoid (C : WeightedComposite B 2) : Type u :=
  CommutingSubdouble
    (materialSubgroupoid (C.constituent 0))
    (materialSubgroupoid (C.constituent 1))
    (isWide_materialSubgroupoid (C.constituent 0))
    (isWide_materialSubgroupoid (C.constituent 1))

private lemma toGL_injective {x y : GaugePoint B} :
    Function.Injective (@GaugePoint.toGL B x y) := by
  intro u v h
  calc
    u = GaugePoint.ofGL x y (GaugePoint.toGL u) := (GaugePoint.ofGL_toGL u).symm
    _ = GaugePoint.ofGL x y (GaugePoint.toGL v) := by rw [h]
    _ = v := GaugePoint.ofGL_toGL v

/-- Commutation characterization of squares in `MaterialDoubleGroupoid C`: a boundary quadruple of
constituent-`0` horizontal arrows `s, t` and constituent-`1` vertical arrows `sv, tv` bounds a
square if and only if their underlying `GL(3, ℝ)` matrices satisfy `tv * s = t * sv`. -/
theorem nonempty_sq_materialDoubleGroupoid_iff (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C} (s : Pro a b) (sv : a ⟶ a') (tv : b ⟶ b')
    (t : Pro a' b') :
    Nonempty (Sq (D := MaterialDoubleGroupoid C) s sv tv t) ↔
      GaugePoint.toGL tv.1 * GaugePoint.toGL s.1 =
        GaugePoint.toGL t.1 * GaugePoint.toGL sv.1 := by
  constructor
  · rintro ⟨⟨h⟩⟩
    have hGL := congrArg GaugePoint.toGL h
    simp only [GaugePoint.toGL_comp] at hGL
    exact hGL.symm
  · intro h
    refine ⟨⟨toGL_injective ?_⟩⟩
    simp only [GaugePoint.toGL_comp, h]

/-- The material double groupoid of any binary weighted composite is slim. -/
theorem isSlim_materialDoubleGroupoid (C : WeightedComposite B 2) :
    DoubleGroupoid.IsSlim (MaterialDoubleGroupoid C) :=
  CommutingSubdouble.isSlim

/-- The coarse double groupoid formed by the vertical (`constituent 1`) and horizontal
(`constituent 0`) material groupoids of `C` satisfies the corner filling condition because each
constituent is materially uniform. -/
theorem hasFillingCondition_constituentCoarseDouble (C : WeightedComposite B 2) :
    DoubleGroupoid.HasFillingCondition
      (CoarseDouble (MaterialPoint (C.constituent 1)) (MaterialPoint (C.constituent 0))
        fun x ↦ ⟨x.pt⟩) :=
  CoarseDouble.hasFillingCondition_of_ver_nonempty <|
    isTransitiveGroupoid_iff.mp
      ((isUniformBody_iff_isTransitiveGroupoid (C.constituent 1)).mp (C.uniform_constituent 1))

/-- The ambient coarse double groupoid `CoarseDouble (GaugePoint B) (GaugePoint B) id` satisfies
the corner filling condition unconditionally. -/
theorem hasFillingCondition_ambientGaugeCoarseDouble :
    DoubleGroupoid.HasFillingCondition (CoarseDouble (GaugePoint B) (GaugePoint B) id) :=
  CoarseDouble.hasFillingCondition_of_functor (𝟭 (GaugePoint B))

/-- Faithful strict double functor embedding `MaterialDoubleGroupoid C` into the ambient coarse
double groupoid over `GaugePoint B`. -/
def materialDoubleToAmbientCoarse (C : WeightedComposite B 2) :
    StrictDoubleFunctor (MaterialDoubleGroupoid C)
      (CoarseDouble (GaugePoint B) (GaugePoint B) id) :=
  CommutingSubdouble.toAmbientCoarse
    (materialSubgroupoid (C.constituent 0))
    (materialSubgroupoid (C.constituent 1))
    (isWide_materialSubgroupoid (C.constituent 0))
    (isWide_materialSubgroupoid (C.constituent 1))

/-- Injectivity of `materialDoubleToAmbientCoarse C` on vertical morphisms, horizontal proarrows,
and squares. -/
theorem materialDoubleToAmbientCoarse_faithful (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C} (s : Pro a b) (sv : a ⟶ a') (tv : b ⟶ b')
    (t : Pro a' b') :
    Function.Injective (fun u : a ⟶ a' ↦ (materialDoubleToAmbientCoarse C).map u) ∧
      Function.Injective (fun m : Pro a b ↦ (materialDoubleToAmbientCoarse C).mapPro m) ∧
      Function.Injective
        (fun α : Sq s sv tv t ↦ (materialDoubleToAmbientCoarse C).mapSq α) :=
  ⟨CommutingSubdouble.toAmbientCoarse_map_injective,
   CommutingSubdouble.toAmbientCoarse_mapPro_injective,
   CommutingSubdouble.toAmbientCoarse_mapSq_injective⟩

/-- Every arrow `α` in the Brown–Mackenzie core groupoid of `MaterialDoubleGroupoid C` has equal
vertical and horizontal underlying `GL(3, ℝ)` matrices. -/
theorem materialCoreHom_ver_eq_hor (C : WeightedComposite B 2)
    {x y : CoreGroupoid (MaterialDoubleGroupoid C)} (α : x ⟶ y) :
    GaugePoint.toGL α.ver.1 = GaugePoint.toGL α.hor.1 :=
  congrArg GaugePoint.toGL <|
    CommutingSubdouble.coreHom_ver_val_eq_hor_val
      (materialSubgroupoid (C.constituent 0))
      (materialSubgroupoid (C.constituent 1))
      (isWide_materialSubgroupoid (C.constituent 0))
      (isWide_materialSubgroupoid (C.constituent 1)) α

/-- Canonical bijection between core morphisms from `X₁` to `X₂` in `MaterialDoubleGroupoid C` and
common material isomorphisms in `materialIsoSet (C.constituent 0) X₁ X₂ ∩
materialIsoSet (C.constituent 1) X₁ X₂`. -/
def materialCoreHomEquiv (C : WeightedComposite B 2) (X₁ X₂ : B) :
    (CoreGroupoid.mk (⟨⟨X₁⟩⟩ : MaterialDoubleGroupoid C) ⟶ CoreGroupoid.mk ⟨⟨X₂⟩⟩) ≃
      ↥(materialIsoSet (C.constituent 0) X₁ X₂ ∩ materialIsoSet (C.constituent 1) X₁ X₂) :=
  (CommutingSubdouble.coreHomEquiv
      (materialSubgroupoid (C.constituent 0))
      (materialSubgroupoid (C.constituent 1))
      (isWide_materialSubgroupoid (C.constituent 0))
      (isWide_materialSubgroupoid (C.constituent 1)) ⟨X₁⟩ ⟨X₂⟩).trans
    { toFun := fun f ↦
        ⟨f.1, by simpa only [materialSubgroupoid_arrows, Set.mem_inter_iff] using f.2⟩
      invFun := fun P ↦
        ⟨P.1, by simpa only [materialSubgroupoid_arrows, Set.mem_inter_iff] using P.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem materialCoreHomEquiv_apply_coe (C : WeightedComposite B 2) (X₁ X₂ : B)
    (α : CoreGroupoid.mk (⟨⟨X₁⟩⟩ : MaterialDoubleGroupoid C) ⟶ CoreGroupoid.mk ⟨⟨X₂⟩⟩) :
    ((materialCoreHomEquiv C X₁ X₂ α :
        ↥(materialIsoSet (C.constituent 0) X₁ X₂ ∩ materialIsoSet (C.constituent 1) X₁ X₂)) :
      Matrix.GeneralLinearGroup (Fin 3) ℝ) = α.ver.1 := by
  simp [materialCoreHomEquiv]

/-- A binary weighted composite satisfies weighted uniformity if and only if the core groupoid of
its material double groupoid is transitive. -/
theorem isWeightedUniform_iff_isTransitiveGroupoid_core (C : WeightedComposite B 2) :
    C.IsWeightedUniform ↔ IsTransitiveGroupoid (CoreGroupoid (MaterialDoubleGroupoid C)) := by
  rw [WeightedComposite.isWeightedUniform_iff, isTransitiveGroupoid_iff]
  constructor
  · intro hw x y
    obtain ⟨P, hP⟩ := hw x.as.as.pt y.as.as.pt
    have hmem : P ∈ materialIsoSet (C.constituent 0) x.as.as.pt y.as.as.pt ∩
        materialIsoSet (C.constituent 1) x.as.as.pt y.as.as.pt :=
      ⟨mem_materialIsoSet_iff.mpr (hP 0), mem_materialIsoSet_iff.mpr (hP 1)⟩
    exact ⟨(materialCoreHomEquiv C x.as.as.pt y.as.as.pt).symm ⟨P, hmem⟩⟩
  · intro htr X₁ X₂
    obtain ⟨α⟩ := htr (CoreGroupoid.mk ⟨⟨X₁⟩⟩) (CoreGroupoid.mk ⟨⟨X₂⟩⟩)
    let P := materialCoreHomEquiv C X₁ X₂ α
    refine ⟨P.1, fun i ↦ ?_⟩
    fin_cases i
    · exact mem_materialIsoSet_iff.mp P.2.1
    · exact mem_materialIsoSet_iff.mp P.2.2

end CompositeDouble

/-! ### 2. Bundle of Volume Fractions, Structural Ratio, and Logarithmic Measure -/

section VolumeFractions

variable {B : Type u}

/-- In a binary weighted composite, `1 - k₀(X)` equals the second volume fraction `k₁(X)`. -/
theorem one_sub_weight_zero (C : WeightedComposite B 2) (X : B) :
    1 - C.weight 0 X = C.weight 1 X := by
  have hsum := C.sum_weight X
  rw [Fin.sum_univ_two] at hsum
  linarith

/-- Every constituent volume fraction in a binary weighted composite is strictly less than `1`. -/
theorem weight_zero_lt_one (C : WeightedComposite B 2) (X : B) : C.weight 0 X < 1 := by
  linarith [one_sub_weight_zero C X, C.weight_pos 1 X]

/-- The first volume fraction `k₀(X)` lies in the open unit interval `(0, 1)`. -/
theorem weight_zero_mem_Ioo (C : WeightedComposite B 2) (X : B) :
    C.weight 0 X ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨C.weight_pos 0 X, weight_zero_lt_one C X⟩

/-- Structural volume-fraction ratio `r(X) = k₀(X) / (1 - k₀(X))` of a binary composite `C`. -/
noncomputable def structuralRatio (C : WeightedComposite B 2) (X : B) : ℝ :=
  C.weight 0 X / (1 - C.weight 0 X)

theorem structuralRatio_def (C : WeightedComposite B 2) :
    structuralRatio C = fun X ↦ C.weight 0 X / (1 - C.weight 0 X) := by rfl

@[simp]
theorem structuralRatio_apply (C : WeightedComposite B 2) (X : B) :
    structuralRatio C X = C.weight 0 X / (1 - C.weight 0 X) := by rfl

/-- Ratio characterization `r(X) = k₀(X) / k₁(X)` in terms of both constituent volume
fractions. -/
theorem structuralRatio_eq_div (C : WeightedComposite B 2) (X : B) :
    structuralRatio C X = C.weight 0 X / C.weight 1 X := by
  rw [structuralRatio_apply, one_sub_weight_zero]

/-- The structural ratio `r(X)` is strictly positive at every point `X ∈ B`. -/
theorem structuralRatio_pos (C : WeightedComposite B 2) (X : B) : 0 < structuralRatio C X := by
  rw [structuralRatio_eq_div]
  exact div_pos (C.weight_pos 0 X) (C.weight_pos 1 X)

/-- Bijection `k ↦ k / (1 - k)` from the open unit interval `(0, 1)` of volume fractions onto the
open half-line `(0, ∞)` of structural ratios, with inverse `r ↦ r / (1 + r)`. -/
noncomputable def volumeFractionToRatioEquiv : Set.Ioo (0 : ℝ) 1 ≃ Set.Ioi (0 : ℝ) where
  toFun k := ⟨k.1 / (1 - k.1), div_pos k.2.1 (sub_pos.mpr k.2.2)⟩
  invFun r := ⟨r.1 / (1 + r.1),
    ⟨div_pos r.2 (by linarith [r.2.out]), (div_lt_one (by linarith [r.2.out])).mpr (by linarith)⟩⟩
  left_inv k := by
    apply Subtype.ext
    have hk : 1 - k.1 ≠ 0 := sub_ne_zero.mpr k.2.2.ne'
    dsimp; field_simp; ring
  right_inv r := by
    apply Subtype.ext
    have hr : 1 + r.1 ≠ 0 := by linarith [r.2.out]
    dsimp; field_simp; ring

@[simp]
theorem volumeFractionToRatioEquiv_apply_coe (k : Set.Ioo (0 : ℝ) 1) :
    (volumeFractionToRatioEquiv k : ℝ) = k.1 / (1 - k.1) := by rfl

@[simp]
theorem volumeFractionToRatioEquiv_symm_apply_coe (r : Set.Ioi (0 : ℝ)) :
    (volumeFractionToRatioEquiv.symm r : ℝ) = r.1 / (1 + r.1) := by rfl

/-- Logarithmic structural ratio `s(X) = log r(X)` of a binary weighted composite `C`. -/
noncomputable def logStructuralRatio (C : WeightedComposite B 2) (X : B) : ℝ :=
  Real.log (structuralRatio C X)

theorem logStructuralRatio_def (C : WeightedComposite B 2) :
    logStructuralRatio C = fun X ↦ Real.log (structuralRatio C X) := by rfl

@[simp]
theorem logStructuralRatio_apply (C : WeightedComposite B 2) (X : B) :
    logStructuralRatio C X = Real.log (structuralRatio C X) := by rfl

/-- Exponentiating `logStructuralRatio C X` recovers `structuralRatio C X`. -/
theorem exp_logStructuralRatio (C : WeightedComposite B 2) (X : B) :
    Real.exp (logStructuralRatio C X) = structuralRatio C X :=
  Real.exp_log (structuralRatio_pos C X)

/-- Log-odds (logit) bijection `k ↦ log (k / (1 - k))` between `(0, 1)` and the entire real line
`ℝ`, with logistic inverse `s ↦ exp s / (1 + exp s)`. -/
noncomputable def volumeFractionToLogRatioEquiv : Set.Ioo (0 : ℝ) 1 ≃ ℝ where
  toFun k := Real.log (k.1 / (1 - k.1))
  invFun s := ⟨Real.exp s / (1 + Real.exp s),
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos s])⟩⟩
  left_inv k := by
    apply Subtype.ext
    have hk1 : 0 < 1 - k.1 := sub_pos.mpr k.2.2
    have hr : 0 < k.1 / (1 - k.1) := div_pos k.2.1 hk1
    dsimp
    rw [Real.exp_log hr]
    field_simp [hk1.ne']
    ring
  right_inv s := by
    have he : 0 < Real.exp s := Real.exp_pos s
    have hden : 1 + Real.exp s ≠ 0 := by positivity
    dsimp
    have hdiv : Real.exp s / (1 + Real.exp s) / (1 - Real.exp s / (1 + Real.exp s)) =
        Real.exp s := by
      field_simp [hden]; ring
    rw [hdiv, Real.log_exp]

@[simp]
theorem volumeFractionToLogRatioEquiv_apply (k : Set.Ioo (0 : ℝ) 1) :
    volumeFractionToLogRatioEquiv k = Real.log (k.1 / (1 - k.1)) := by rfl

@[simp]
theorem volumeFractionToLogRatioEquiv_symm_apply_coe (s : ℝ) :
    (volumeFractionToLogRatioEquiv.symm s : ℝ) = Real.exp s / (1 + Real.exp s) := by rfl

/-- The logarithmic structural measure covers the entire real line `ℝ`. -/
theorem surjective_volumeFractionToLogRatioEquiv :
    Function.Surjective volumeFractionToLogRatioEquiv :=
  volumeFractionToLogRatioEquiv.surjective

/-- Binary composite obtained by interchanging the two constituents and their volume fractions. -/
def swapBinaryComposite (C : WeightedComposite B 2) : WeightedComposite B 2 where
  weight α X := ![C.weight 1 X, C.weight 0 X] α
  constituent α := ![C.constituent 1, C.constituent 0] α
  weight_pos α X := by fin_cases α <;> exact C.weight_pos _ X
  sum_weight X := by
    have hsum := C.sum_weight X
    rw [Fin.sum_univ_two] at hsum ⊢
    dsimp; linarith
  uniform_constituent α := by fin_cases α <;> exact C.uniform_constituent _

/-- Interchanging the two constituents inverts `structuralRatio`. -/
theorem structuralRatio_swapBinaryComposite (C : WeightedComposite B 2) (X : B) :
    structuralRatio (swapBinaryComposite C) X = (structuralRatio C X)⁻¹ := by
  rw [structuralRatio_eq_div, structuralRatio_eq_div, inv_div]
  rfl

/-- Interchanging the two constituents negates `logStructuralRatio`. -/
theorem logStructuralRatio_swapBinaryComposite (C : WeightedComposite B 2) (X : B) :
    logStructuralRatio (swapBinaryComposite C) X = -logStructuralRatio C X := by
  rw [logStructuralRatio_apply, logStructuralRatio_apply, structuralRatio_swapBinaryComposite,
    Real.log_inv]

/-- Re-weighting of a binary composite `C₀` by an arbitrary prescribed logarithmic structural
ratio profile `s : B → ℝ` via logistic volume fractions. -/
noncomputable def logisticBinaryComposite (C₀ : WeightedComposite B 2) (s : B → ℝ) :
    WeightedComposite B 2 where
  weight α X := ![Real.exp (s X) / (1 + Real.exp (s X)), 1 / (1 + Real.exp (s X))] α
  constituent := C₀.constituent
  weight_pos α X := by
    have hexp : 0 < Real.exp (s X) := Real.exp_pos (s X)
    fin_cases α <;> dsimp <;> positivity
  sum_weight X := by
    have hexp : 0 < Real.exp (s X) := Real.exp_pos (s X)
    rw [Fin.sum_univ_two]; dsimp; field_simp; ring
  uniform_constituent := C₀.uniform_constituent

@[simp]
theorem logisticBinaryComposite_constituent (C₀ : WeightedComposite B 2) (s : B → ℝ) :
    (logisticBinaryComposite C₀ s).constituent = C₀.constituent := by rfl

/-- The logarithmic structural ratio of `logisticBinaryComposite C₀ s` equals `s` identically. -/
theorem logStructuralRatio_logisticBinaryComposite (C₀ : WeightedComposite B 2) (s : B → ℝ)
    (X : B) : logStructuralRatio (logisticBinaryComposite C₀ s) X = s X := by
  change volumeFractionToLogRatioEquiv (volumeFractionToLogRatioEquiv.symm (s X)) = s X
  exact volumeFractionToLogRatioEquiv.apply_symm_apply (s X)

/-- Concrete realization on `EuclideanSpace ℝ (Fin 3)` whose logarithmic structural ratio equals
`X 0` and therefore surjects onto `ℝ`. -/
theorem surjective_logStructuralRatio_euclidean :
    Function.Surjective
      (logStructuralRatio
        (logisticBinaryComposite gradedOrthotropicComposite fun X ↦ X 0)) := by
  intro r
  refine ⟨EuclideanSpace.single 0 r, ?_⟩
  rw [logStructuralRatio_logisticBinaryComposite]
  simp

/-- Bundle of volume fractions `𝒞 = B × ℝ → B` over an elastic body `B`, represented as the
trivial `ℝ`-fibre bundle `Bundle.Trivial B ℝ`. -/
abbrev VolumeFractionBundle (B : Type u) : B → Type :=
  Bundle.Trivial B ℝ

/-- Canonical cross-section `X ↦ (X, log r(X))` of the bundle of volume fractions induced by a
binary weighted composite `C`. -/
noncomputable def volumeFractionSection (C : WeightedComposite B 2) (X : B) :
    Bundle.TotalSpace ℝ (VolumeFractionBundle B) :=
  ⟨X, logStructuralRatio C X⟩

@[simp]
theorem volumeFractionSection_proj (C : WeightedComposite B 2) (X : B) :
    (volumeFractionSection C X).proj = X := by rfl

@[simp]
theorem volumeFractionSection_snd (C : WeightedComposite B 2) (X : B) :
    (volumeFractionSection C X).2 = logStructuralRatio C X := by rfl

/-- When `B` is a topological space and `C.weight 0` is continuous, `volumeFractionSection C` is a
continuous section of the trivial fibre bundle `Bundle.TotalSpace ℝ (VolumeFractionBundle B)`. -/
theorem continuous_volumeFractionSection [TopologicalSpace B] (C : WeightedComposite B 2)
    (hcont : Continuous (C.weight 0)) : Continuous (volumeFractionSection C) := by
  have hden : Continuous fun X : B ↦ 1 - C.weight 0 X := continuous_const.sub hcont
  have hne : ∀ X : B, 1 - C.weight 0 X ≠ 0 := fun X ↦ by
    rw [one_sub_weight_zero]; exact (C.weight_pos 1 X).ne'
  have hratio : Continuous (structuralRatio C) := hcont.div hden hne
  have hlog : Continuous (logStructuralRatio C) :=
    hratio.log fun X ↦ (structuralRatio_pos C X).ne'
  exact (Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp (continuous_id.prodMk hlog)

end VolumeFractions

/-! ### 3. Weighted Groupoids over Bundle Projections and Product Equivalence -/

section WeightedGroupoids

/-- Weighted (pullback) groupoid `𝒢_C ⇉ C` obtained by pulling back a groupoid `G` along a bundle
projection `π : C → G`, whose arrows from `c₁` to `c₂` are base arrows `π c₁ ⟶ π c₂`. -/
abbrev WeightedGroupoid (G : Type u) {C : Type u'} (π : C → G) : Type u' :=
  InducedCategory G π

/-- Explicit triple presentation of the total arrow space of `WeightedGroupoid G π` as triples
`(u, c₁, c₂)` with `α(u) = π(c₁)` and `β(u) = π(c₂)`. -/
def weightedGroupoidTotalEquiv (G : Type u) [Groupoid.{v} G] {C : Type u'} (π : C → G) :
    Quiver.Total (WeightedGroupoid G π) ≃
      {t : Quiver.Total G × C × C // t.1.left = π t.2.1 ∧ t.1.right = π t.2.2} where
  toFun a := ⟨(⟨π a.left, π a.right, a.hom.hom⟩, a.left, a.right), rfl, rfl⟩
  invFun t :=
    ⟨t.1.2.1, t.1.2.2, InducedCategory.homMk (eqToHom t.2.1.symm ≫ t.1.1.hom ≫ eqToHom t.2.2)⟩
  left_inv a := by
    rcases a with ⟨c₁, c₂, ⟨f⟩⟩
    refine Quiver.Total.ext rfl rfl ?_
    simpa using InducedCategory.hom_ext (by simp)
  right_inv := by
    rintro ⟨⟨⟨b₁, b₂, f⟩, c₁, c₂⟩, h₁, h₂⟩
    dsimp at h₁ h₂
    subst h₁ h₂
    simp

@[simp]
theorem weightedGroupoidTotalEquiv_base (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (a : Quiver.Total (WeightedGroupoid G π)) :
    (weightedGroupoidTotalEquiv G π a).1.1 = ⟨π a.left, π a.right, a.hom.hom⟩ := by rfl

@[simp]
theorem weightedGroupoidTotalEquiv_source (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (a : Quiver.Total (WeightedGroupoid G π)) :
    (weightedGroupoidTotalEquiv G π a).1.2.1 = a.left := by rfl

@[simp]
theorem weightedGroupoidTotalEquiv_target (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (a : Quiver.Total (WeightedGroupoid G π)) :
    (weightedGroupoidTotalEquiv G π a).1.2.2 = a.right := by rfl

/-- The identity arrow `ε_C(c)` in `WeightedGroupoid G π` corresponds to the triple
`(ε(π(c)), c, c)`. -/
@[simp]
theorem weightedGroupoidTotalEquiv_unit (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (c : WeightedGroupoid G π) :
    (weightedGroupoidTotalEquiv G π ⟨c, c, 𝟙 c⟩).1 = (⟨π c, π c, 𝟙 (π c)⟩, c, c) := by rfl

/-- Tip-to-tail composition of triples in `WeightedGroupoid G π` composes the base arrows in `G`
and concatenates endpoints `(c₁, c₂)` with `(c₂, c₃)`. -/
theorem weightedGroupoidTotalEquiv_comp (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (a₁ a₂ : Quiver.Total (WeightedGroupoid G π)) (h : a₁.right = a₂.left) :
    (weightedGroupoidTotalEquiv G π (a₁.comp a₂ h)).1 =
      ((⟨π a₁.left, π a₁.right, a₁.hom.hom⟩ : Quiver.Total G).comp
          ⟨π a₂.left, π a₂.right, a₂.hom.hom⟩ (congrArg π h),
        a₁.left, a₂.right) := by
  rcases a₁ with ⟨c₁, c₂, ⟨f₁⟩⟩
  rcases a₂ with ⟨c₂', c₃, ⟨f₂⟩⟩
  dsimp at h
  subst h
  simp [Quiver.Total.comp_def, weightedGroupoidTotalEquiv]

/-- Over any fixed base arrow `u : b₁ ⟶ b₂` in `G`, the lifted arrows in the product weighted
groupoid `WeightedGroupoid G (Prod.fst : G × F → G)` are in bijection with `F × F`. -/
def weightedGroupoidProdFiberEquiv (G : Type u) [Groupoid.{v} G] (F : Type u')
    {b₁ b₂ : G} (u : b₁ ⟶ b₂) :
    {a : Quiver.Total (WeightedGroupoid G (Prod.fst : G × F → G)) //
        (inducedFunctor (Prod.fst : G × F → G)).toPrefunctor.mapTotal a = ⟨b₁, b₂, u⟩} ≃
      F × F where
  toFun a := ((a.1.left : G × F).2, (a.1.right : G × F).2)
  invFun p :=
    ⟨⟨((b₁, p.1) : G × F), ((b₂, p.2) : G × F), InducedCategory.homMk u⟩,
      Prefunctor.mapTotal_mk _ _⟩
  left_inv := by
    rintro ⟨⟨⟨x₁, f₁⟩, ⟨x₂, f₂⟩, ⟨v⟩⟩, ha⟩
    rw [Prefunctor.mapTotal_mk] at ha
    have hx₁ : x₁ = b₁ := congrArg Quiver.Total.left ha
    have hx₂ : x₂ = b₂ := congrArg Quiver.Total.right ha
    subst hx₁ hx₂
    have hv : v = u := by simpa using ha
    subst hv
    rfl
  right_inv _ := rfl

/-- Over any fixed base arrow `u : b₁ ⟶ b₂` in `G`, the lifted arrows in the bundle weighted
groupoid over `Bundle.TotalSpace.proj : Bundle.TotalSpace F E → G` are in bijection with the
product of endpoint fibres `E b₁ × E b₂`. -/
def weightedGroupoidBundleFiberEquiv (G : Type u) [Groupoid.{v} G] (F : Type w)
    (E : G → Type u') {b₁ b₂ : G} (u : b₁ ⟶ b₂) :
    {a : Quiver.Total (WeightedGroupoid G (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → G)) //
        (inducedFunctor
            (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → G)).toPrefunctor.mapTotal a =
          ⟨b₁, b₂, u⟩} ≃
      E b₁ × E b₂ where
  toFun a :=
    let hx₁ : (a.1.left : Bundle.TotalSpace F E).proj = b₁ :=
      (Prefunctor.mapTotal_left _ a.1).symm.trans (congrArg Quiver.Total.left a.2)
    let hx₂ : (a.1.right : Bundle.TotalSpace F E).proj = b₂ :=
      (Prefunctor.mapTotal_right _ a.1).symm.trans (congrArg Quiver.Total.right a.2)
    (hx₁ ▸ (a.1.left : Bundle.TotalSpace F E).2, hx₂ ▸ (a.1.right : Bundle.TotalSpace F E).2)
  invFun p :=
    ⟨⟨(⟨b₁, p.1⟩ : Bundle.TotalSpace F E), (⟨b₂, p.2⟩ : Bundle.TotalSpace F E),
        InducedCategory.homMk u⟩,
      Prefunctor.mapTotal_mk _ _⟩
  left_inv := by
    rintro ⟨⟨⟨x₁, e₁⟩, ⟨x₂, e₂⟩, ⟨v⟩⟩, ha⟩
    rw [Prefunctor.mapTotal_mk] at ha
    have hx₁ : x₁ = b₁ := congrArg Quiver.Total.left ha
    have hx₂ : x₂ = b₂ := congrArg Quiver.Total.right ha
    subst hx₁ hx₂
    have hv : v = u := by simpa using ha
    subst hv
    rfl
  right_inv _ := rfl

/-- For any topological fibre bundle `E : G → Type*` with typical fibre `F`, the product of
endpoint fibres `E b₁ × E b₂` over `b₁, b₂ : G` is homeomorphic to `F × F`. -/
noncomputable def weightedGroupoidBundleFiberHomeomorph (G : Type u) [TopologicalSpace G]
    (F : Type w) [TopologicalSpace F] (E : G → Type u')
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] (b₁ b₂ : G) :
    (E b₁ × E b₂) ≃ₜ (F × F) :=
  (FiberBundle.homeomorphAt F E b₁).prodCongr (FiberBundle.homeomorphAt F E b₂)

/-- Over any fixed base arrow `u : b₁ ⟶ b₂` of a topological base `G`, the lifted arrows in the
weighted groupoid of a fibre bundle `E` with typical fibre `F` are in one-to-one correspondence
with `F × F`. -/
noncomputable def weightedGroupoidFiberBundleArrowEquiv (G : Type u) [Groupoid.{v} G]
    [TopologicalSpace G] (F : Type w) [TopologicalSpace F] (E : G → Type u')
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] {b₁ b₂ : G} (u : b₁ ⟶ b₂) :
    {a : Quiver.Total (WeightedGroupoid G (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → G)) //
        (inducedFunctor
            (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → G)).toPrefunctor.mapTotal a =
          ⟨b₁, b₂, u⟩} ≃
      F × F :=
  (weightedGroupoidBundleFiberEquiv G F E u).trans
    (weightedGroupoidBundleFiberHomeomorph G F E b₁ b₂).toEquiv

/-- Functor from the trivial-bundle weighted groupoid `WeightedGroupoid G (Prod.fst : G × F → G)`
to the product of `G` with the pair groupoid `Codiscrete F`. -/
def weightedGroupoidToProdCodiscrete (G : Type u) [Groupoid.{v} G] (F : Type u') :
    WeightedGroupoid G (Prod.fst : G × F → G) ⥤ G × Codiscrete F where
  obj x := (x.1, Codiscrete.mk x.2)
  map f := (f.hom, ())

/-- Inverse functor from `G × Codiscrete F` to `WeightedGroupoid G (Prod.fst : G × F → G)`. -/
def prodCodiscreteToWeightedGroupoid (G : Type u) [Groupoid.{v} G] (F : Type u') :
    G × Codiscrete F ⥤ WeightedGroupoid G (Prod.fst : G × F → G) where
  obj y := (y.1, y.2.as)
  map g := InducedCategory.homMk g.1

/-- Equivalence between the weighted groupoid over a trivial product bundle `G × F → G` and the
Cartesian product `G × Codiscrete F` with the pair groupoid on `F`. -/
def weightedGroupoidTrivialEquivalence (G : Type u) [Groupoid.{v} G] (F : Type u') :
    WeightedGroupoid G (Prod.fst : G × F → G) ≌ G × Codiscrete F :=
  CategoryTheory.Equivalence.mk
    (weightedGroupoidToProdCodiscrete G F)
    (prodCodiscreteToWeightedGroupoid G F)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun f ↦ InducedCategory.hom_ext
        (by dsimp [weightedGroupoidToProdCodiscrete, prodCodiscreteToWeightedGroupoid]; simp)))
    (NatIso.ofComponents (fun ⟨_, ⟨_⟩⟩ ↦ Iso.refl _)
      (fun g ↦ Prod.ext
        (by dsimp [weightedGroupoidToProdCodiscrete, prodCodiscreteToWeightedGroupoid]; simp)
        rfl))

/-- Strict isomorphism in `Grpd` between `WeightedGroupoid G (Prod.fst : G × F → G)` and
`G × Codiscrete F` whenever `G` has `Type 0` morphisms (including `MaterialPoint f` and
`GaugePoint B`). -/
def weightedGroupoidTrivialGrpdIso (G : Type u) [Groupoid.{0} G] (F : Type u) :
    Grpd.of (WeightedGroupoid G (Prod.fst : G × F → G)) ≅ Grpd.of (G × Codiscrete F) where
  hom := weightedGroupoidToProdCodiscrete G F
  inv := prodCodiscreteToWeightedGroupoid G F
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- For any surjective bundle projection `π : C → G` and nonempty typical fibre `F`, the weighted
groupoid `WeightedGroupoid G π` is equivalent as a groupoid to `G × Codiscrete F`. -/
noncomputable def weightedGroupoidEquivProdCodiscrete (G : Type u) [Groupoid.{v} G] {C : Type u'}
    (π : C → G) (F : Type w) [Nonempty F] (hπ : Function.Surjective π) :
    WeightedGroupoid G π ≌ G × Codiscrete F :=
  let f₀ : F := Classical.arbitrary F
  let sec : G → C := fun b ↦ (hπ b).choose
  let hsec : ∀ b : G, π (sec b) = b := fun b ↦ (hπ b).choose_spec
  let Φ : WeightedGroupoid G π ⥤ G × Codiscrete F :=
    { obj := fun c ↦ (π c, Codiscrete.mk f₀)
      map := fun u ↦ (u.hom, ()) }
  let Ψ : G × Codiscrete F ⥤ WeightedGroupoid G π :=
    { obj := fun y ↦ sec y.1
      map := fun {y₁ y₂} g ↦
        InducedCategory.homMk (eqToHom (hsec y₁.1) ≫ g.1 ≫ eqToHom (hsec y₂.1).symm)
      map_id := fun y ↦ InducedCategory.hom_ext (by simp)
      map_comp := fun {y₁ y₂ y₃} g₁ g₂ ↦ InducedCategory.hom_ext (by simp) }
  CategoryTheory.Equivalence.mk Φ Ψ
    (NatIso.ofComponents
      (fun c ↦ InducedCategory.isoMk (eqToIso (hsec (π c)).symm))
      (fun {c₁ c₂} u ↦ InducedCategory.hom_ext (by dsimp [Φ, Ψ]; simp)))
    (NatIso.ofComponents
      (fun y ↦
        { hom := (eqToHom (hsec y.1), ())
          inv := (eqToHom (hsec y.1).symm, ()) })
      (fun {y₁ y₂} g ↦ Prod.ext (by dsimp [Φ, Ψ]; simp) rfl))

end WeightedGroupoids

/-! ### 4. Material Evolution, Remodelling, and Non-Harmonized Misalignment -/

section MaterialEvolution

variable {B : Type u} {Time : Type*}

/-- Time-dependent remodelling of an elastic constitutive law `f₀` by the right action of an
evolving `GL(3, ℝ)` field `P : Time → B → GL(3, ℝ)`. -/
def remodelLaw (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) :
    ElasticConstitutiveLaw B where
  stress F X := f₀.stress (F * P t X) X
  isSymm_stress F X := f₀.isSymm_stress (F * P t X) X

theorem remodelLaw_def (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) :
    (remodelLaw f₀ P t).stress = fun F X ↦ f₀.stress (F * P t X) X := by rfl

@[simp]
theorem remodelLaw_stress (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time)
    (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) (X : B) :
    (remodelLaw f₀ P t).stress F X = f₀.stress (F * P t X) X := by rfl

/-- Exact evolution of material isomorphisms under right-action remodelling: `Q` is a material
isomorphism from `X₁` to `X₂` for `remodelLaw f₀ P t` if and only if `(P t X₂)⁻¹ * Q * P t X₁` is
a material isomorphism from `X₁` to `X₂` for `f₀`. -/
theorem isMaterialIso_remodelLaw_iff (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) (X₁ X₂ : B)
    (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    IsMaterialIso (remodelLaw f₀ P t) X₁ X₂ Q ↔
      IsMaterialIso f₀ X₁ X₂ ((P t X₂)⁻¹ * Q * P t X₁) := by
  simp only [isMaterialIso_iff, remodelLaw_stress]
  constructor
  · intro h F'
    simpa [mul_assoc] using h (F' * (P t X₂)⁻¹)
  · intro h F
    simpa [mul_assoc] using h (F * P t X₂)

/-- Transport form of material-isomorphism evolution: `P t X₂ * Q₀ * (P t X₁)⁻¹` is a material
isomorphism for `remodelLaw f₀ P t` if and only if `Q₀` is one for `f₀`. -/
theorem isMaterialIso_remodelLaw_conj_iff (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) (X₁ X₂ : B)
    (Q₀ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    IsMaterialIso (remodelLaw f₀ P t) X₁ X₂ (P t X₂ * Q₀ * (P t X₁)⁻¹) ↔
      IsMaterialIso f₀ X₁ X₂ Q₀ := by
  rw [isMaterialIso_remodelLaw_iff]
  have hcancel : (P t X₂)⁻¹ * (P t X₂ * Q₀ * (P t X₁)⁻¹) * P t X₁ = Q₀ := by group
  rw [hcancel]

/-- Remodelling conjugates the material symmetry group at each point `X` by `P t X`. -/
theorem materialSymmetryGroup_remodelLaw (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) (X : B) :
    materialSymmetryGroup (remodelLaw f₀ P t) X =
      Subgroup.map (MulAut.conj (P t X)).toMonoidHom (materialSymmetryGroup f₀ X) := by
  ext G
  simp only [mem_materialSymmetryGroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hG
    refine ⟨(P t X)⁻¹ * G * P t X, ?_, by group⟩
    exact (isMaterialIso_remodelLaw_iff f₀ P t X X G).mp hG
  · rintro ⟨G₀, hG₀, rfl⟩
    exact (isMaterialIso_remodelLaw_conj_iff f₀ P t X X G₀).mpr hG₀

/-- Right-action remodelling preserves material uniformity at every instant `t`. -/
theorem isUniformBody_remodelLaw_iff (f₀ : ElasticConstitutiveLaw B)
    (P : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (t : Time) :
    IsUniformBody (remodelLaw f₀ P t) ↔ IsUniformBody f₀ := by
  simp only [isUniformBody_iff]
  constructor
  · intro h X₁ X₂
    obtain ⟨Q, hQ⟩ := h X₁ X₂
    exact ⟨(P t X₂)⁻¹ * Q * P t X₁, (isMaterialIso_remodelLaw_iff f₀ P t X₁ X₂ Q).mp hQ⟩
  · intro h X₁ X₂
    obtain ⟨Q₀, hQ₀⟩ := h X₁ X₂
    exact ⟨P t X₂ * Q₀ * (P t X₁)⁻¹, (isMaterialIso_remodelLaw_conj_iff f₀ P t X₁ X₂ Q₀).mpr hQ₀⟩

/-- Coupled time evolution of a binary weighted composite `C₀` combining constituent remodelling
paths `P₀, P₁ : Time → B → GL(3, ℝ)` with an evolving logarithmic volume-fraction section
`s : Time → B → ℝ`. -/
noncomputable def evolveBinaryComposite (C₀ : WeightedComposite B 2)
    (P₀ P₁ : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (s : Time → B → ℝ) (t : Time) :
    WeightedComposite B 2 :=
  logisticBinaryComposite
    { weight := C₀.weight
      constituent := ![remodelLaw (C₀.constituent 0) P₀ t, remodelLaw (C₀.constituent 1) P₁ t]
      weight_pos := C₀.weight_pos
      sum_weight := C₀.sum_weight
      uniform_constituent := fun α ↦ by
        fin_cases α <;>
          exact (isUniformBody_remodelLaw_iff _ _ t).mpr (C₀.uniform_constituent _) }
    (s t)

@[simp]
theorem evolveBinaryComposite_constituent_zero (C₀ : WeightedComposite B 2)
    (P₀ P₁ : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (s : Time → B → ℝ) (t : Time) :
    (evolveBinaryComposite C₀ P₀ P₁ s t).constituent 0 = remodelLaw (C₀.constituent 0) P₀ t := by
  rfl

@[simp]
theorem evolveBinaryComposite_constituent_one (C₀ : WeightedComposite B 2)
    (P₀ P₁ : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (s : Time → B → ℝ) (t : Time) :
    (evolveBinaryComposite C₀ P₀ P₁ s t).constituent 1 = remodelLaw (C₀.constituent 1) P₁ t := by
  rfl

/-- At every instant `t`, the logarithmic structural ratio of `evolveBinaryComposite C₀ P₀ P₁ s t`
equals the prescribed evolving section `s t`. -/
theorem logStructuralRatio_evolveBinaryComposite (C₀ : WeightedComposite B 2)
    (P₀ P₁ : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ) (s : Time → B → ℝ) (t : Time)
    (X : B) : logStructuralRatio (evolveBinaryComposite C₀ P₀ P₁ s t) X = s t X :=
  logStructuralRatio_logisticBinaryComposite _ (s t) X

end MaterialEvolution

/-! ### 5. Smooth 3D Non-Harmonized Remodelling Witness -/

private def neoHookeanLaw : ElasticConstitutiveLaw (EuclideanSpace ℝ (Fin 3)) where
  stress F _ := F.1 * F.1ᵀ
  isSymm_stress F _ := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma det_sq_eq_one_of_isMaterialIso_neoHookean {X₁ X₂ : EuclideanSpace ℝ (Fin 3)}
    {Q : Matrix.GeneralLinearGroup (Fin 3) ℝ} (hQ : IsMaterialIso neoHookeanLaw X₁ X₂ Q) :
    (Matrix.det Q.1) ^ 2 = 1 := by
  have h1 := isMaterialIso_iff.mp hQ 1
  simp only [neoHookeanLaw, one_mul, Units.val_one, Matrix.transpose_one] at h1
  have hd := congrArg Matrix.det h1.symm
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  simpa [sq] using hd

private noncomputable def expUniaxialGL (r : ℝ) : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal ![Real.exp r, 1, 1], Matrix.diagonal ![Real.exp (-r), 1, 1],
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ← Real.exp_add],
    by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ← Real.exp_add]⟩

private noncomputable def initialIsotropicComposite :
    WeightedComposite (EuclideanSpace ℝ (Fin 3)) 2 :=
  logisticBinaryComposite
    { weight := fun _ _ ↦ 1 / 2
      constituent := fun _ ↦ neoHookeanLaw
      weight_pos := fun _ _ ↦ by norm_num
      sum_weight := fun _ ↦ by rw [Fin.sum_univ_two]; norm_num
      uniform_constituent := fun _ ↦
        isUniformBody_iff.mpr fun _ _ ↦
          ⟨1, isMaterialIso_iff.mpr fun F ↦ by simp [neoHookeanLaw]⟩ }
    (fun X ↦ X 0)

/-- Smooth 3D binary composite evolution on `EuclideanSpace ℝ (Fin 3)` in which constituent `0`
remains stationary (`P₀ = 1`) while constituent `1` undergoes smooth uniaxial remodelling
`diag(exp(t X₀), 1, 1)` alongside an evolving log-ratio section `s(t, X) = t + X₀`. -/
noncomputable def nonHarmonizedEvolution (t : ℝ) :
    WeightedComposite (EuclideanSpace ℝ (Fin 3)) 2 :=
  evolveBinaryComposite initialIsotropicComposite
    (fun _ _ ↦ 1)
    (fun τ X ↦ expUniaxialGL (τ * X 0))
    (fun τ X ↦ τ + X 0)
    t

/-- Smoothness (`C^∞` on `ℝ × EuclideanSpace ℝ (Fin 3)`) of the evolving logarithmic structural
ratio section of `nonHarmonizedEvolution`. -/
theorem contDiff_logStructuralRatio_nonHarmonizedEvolution :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        logStructuralRatio (nonHarmonizedEvolution p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      logStructuralRatio (nonHarmonizedEvolution p.1) p.2) =
      fun p ↦ p.1 + p.2 0 := by
    funext p
    exact logStructuralRatio_evolveBinaryComposite _ _ _ _ p.1 p.2
  rw [heq]
  exact contDiff_fst.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd)

/-- At `t = 0`, `nonHarmonizedEvolution 0` satisfies weighted uniformity (no misalignment). -/
theorem isWeightedUniform_nonHarmonizedEvolution_zero :
    (nonHarmonizedEvolution 0).IsWeightedUniform := by
  rw [WeightedComposite.isWeightedUniform_iff]
  intro X₁ X₂
  refine ⟨1, fun α ↦ ?_⟩
  fin_cases α <;> simp [nonHarmonizedEvolution, initialIsotropicComposite, neoHookeanLaw]

/-- At `t = 1`, non-harmonized remodelling destroys weighted uniformity: constituent `0` preserves
volume (`(det Q)^2 = 1`) while constituent `1` requires volume ratio `exp 1` between `0` and
`single 0 1`, creating genuine misalignment defects. -/
theorem not_isWeightedUniform_nonHarmonizedEvolution_one :
    ¬ (nonHarmonizedEvolution 1).IsWeightedUniform := by
  rw [WeightedComposite.isWeightedUniform_iff]
  intro hw
  obtain ⟨Q, hQ⟩ := hw 0 (EuclideanSpace.single 0 1)
  have hQ0 : IsMaterialIso neoHookeanLaw 0 (EuclideanSpace.single 0 1) Q := by
    have h0 := hQ 0
    simp only [Fin.isValue, nonHarmonizedEvolution, evolveBinaryComposite_constituent_zero,
      logisticBinaryComposite_constituent, initialIsotropicComposite] at h0
    simpa using (isMaterialIso_remodelLaw_iff _ _ _ _ _ Q).mp h0
  have hdetQ : (Matrix.det Q.1) ^ 2 = 1 := det_sq_eq_one_of_isMaterialIso_neoHookean hQ0
  have hQ1 := hQ 1
  simp only [Fin.isValue, nonHarmonizedEvolution, evolveBinaryComposite_constituent_one,
    logisticBinaryComposite_constituent, initialIsotropicComposite] at hQ1
  rw [isMaterialIso_remodelLaw_iff] at hQ1
  have hdet1 : (Matrix.det ((expUniaxialGL (1 * (EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) 0))⁻¹ * Q *
      expUniaxialGL (1 * (0 : EuclideanSpace ℝ (Fin 3)) 0)).1) ^ 2 = 1 :=
    det_sq_eq_one_of_isMaterialIso_neoHookean hQ1
  have hp0 : expUniaxialGL (1 * (0 : EuclideanSpace ℝ (Fin 3)) 0) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [expUniaxialGL, Matrix.diagonal]
  have hp1_inv_det : Matrix.det ((expUniaxialGL (1 * (EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) 0))⁻¹).1 = Real.exp (-1) := by
    have hinv : ((expUniaxialGL (1 * (EuclideanSpace.single 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) 0))⁻¹).1 =
        Matrix.diagonal ![Real.exp (-1), 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [expUniaxialGL]
    rw [hinv, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  rw [hp0, mul_one, Units.val_mul, Matrix.det_mul, mul_pow, hp1_inv_det, hdetQ, mul_one,
    ← Real.exp_nat_mul] at hdet1
  have hlt : Real.exp ((2 : ℕ) * (-1 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num : ((2 : ℕ) * (-1 : ℝ)) < 0)
  linarith

end Papers.arxiv_2610_11157
