module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2609_20316.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2609_20316.DualAttainment
import Papers.arxiv_2609_20316.DualBounds
import Papers.arxiv_2609_20316.DualityGap
import Papers.arxiv_2609_20316.SourceTransform

/-!
# Gibbs Plan Construction and Strong Value Duality

Construction of the Gibbs probability plans induced by transform-fixed admissible potentials and
proof of strong value duality `EBC_{ε, η}(ν₁, …, νₚ) = ε + sup_{(φ, ψ) ∈ 𝒜_C} J_ε(φ, ψ)`
(`thm:value-duality`).

## Main declarations

- `gibbsProbabilityMeasure`, `coe_gibbsProbabilityMeasure`
- `gibbsProbabilityMeasure_isFeasiblePlan`, `gibbsProbabilityMeasure_isOptimalPlan`
- `strong_value_duality`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Sections 4 and 6 (`thm:value-duality`, `eq:gibbs-plan`, `eq:barycenter-density`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

section Helpers

private theorem integrable_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure Z) :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := (μ : Measure Z))

private theorem integral_pos_of_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) (hf_pos : ∀ z, 0 < f z) :
    0 < ∫ z : Z, f z ∂(μ : Measure Z) := by
  have hprob : IsProbabilityMeasure (μ : Measure Z) := μ.2
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hf_pos z).le) (integrable_of_compact μ hf)]
  have hsupp : Function.support f = univ := eq_univ_of_forall fun z ↦ (hf_pos z).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private theorem integral_exp_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    0 < ∫ z : Z, Real.exp (f z) ∂(μ : Measure Z) :=
  integral_pos_of_pos μ hf.rexp fun _ ↦ Real.exp_pos _

private theorem integrable_prod_of_compact {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]
    (μ : ProbabilityMeasure A) (η : ProbabilityMeasure B) {f : A × B → ℝ} (hf : Continuous f) :
    Integrable f (refProd μ η : Measure (A × B)) :=
  integrable_of_compact (refProd μ η) hf

private theorem continuous_gibbsDensity {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    Continuous (gibbsDensity c ε φ ψ) := by
  have heq : gibbsDensity c ε φ ψ = fun z : A × Y ↦ Real.exp ((φ z.1 + ψ z.2 - c z) / ε) := by
    ext z
    exact gibbsDensity_apply c ε φ ψ z
  rw [heq]
  exact (((φ.continuous.comp continuous_fst).add
    (ψ.continuous.comp continuous_snd)).sub c.continuous).div_const ε |>.rexp

end Helpers

section StrongDuality

/-- Gibbs probability measure `dγ / d(ν ⊗ η) = exp((φ(x) + ψ(y) - c(x, y)) / ε)` when
`φ = 𝒯 ψ` (`eq:gibbs-plan`). -/
@[expose] noncomputable def gibbsProbabilityMeasure {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure Y)
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ))
    (hφ : φ = sourceTransform c ε η ψ) :
    ProbabilityMeasure (A × Y) where
  val := gibbsMeasure c ε (refProd ν η) φ ψ
  property := by
    constructor
    rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint := integrable_prod_of_compact ν η (continuous_gibbsDensity c ε φ ψ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ (Real.exp_pos _).le)]
    rw [hφ, integral_exp_sourceTransform_eq_one c hε.ne' ν η ψ, ENNReal.ofReal_one]

@[simp]
theorem coe_gibbsProbabilityMeasure {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure Y)
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ))
    (hφ : φ = sourceTransform c ε η ψ) :
    ((gibbsProbabilityMeasure c hε ν η φ ψ hφ : ProbabilityMeasure (A × Y)) : Measure (A × Y)) =
      gibbsMeasure c ε (refProd ν η) φ ψ :=
  rfl

private theorem gibbs_row_lintegral_eq_one {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (η : ProbabilityMeasure Y)
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (hφ : φ = sourceTransform c ε η ψ) (x : A) :
    ∫⁻ y, ENNReal.ofReal (gibbsDensity c ε φ ψ (x, y)) ∂(η : Measure Y) = 1 := by
  have hslice_cont : Continuous fun y : Y ↦ gibbsDensity c ε φ ψ (x, y) :=
    (continuous_gibbsDensity c ε φ ψ).comp
      ((continuous_const : Continuous fun _ : Y ↦ x).prodMk continuous_id)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_compact η hslice_cont)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hint1 : ∫ y, gibbsDensity c ε φ ψ (x, y) ∂(η : Measure Y) = 1 := by
    rw [hφ]
    simpa [gibbsDensity_apply] using
      integral_exp_sourceTransform_fiber_eq_one c hε.ne' η ψ x
  rw [hint1, ENNReal.ofReal_one]

private theorem gibbs_col_integral_eq_barycenterDensity {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (i : Fin p) (y : Y) :
    ∫ x, gibbsDensity (c i) ε (φ i) (targetTransform c lam ε ν φ i) (x, y)
      ∂(ν i : Measure (X i)) =
      ∏ j, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j := by
  have hrew :
      (fun x ↦ gibbsDensity (c i) ε (φ i) (targetTransform c lam ε ν φ i) (x, y)) =
        fun x ↦ Real.exp ((φ i x - c i (x, y)) / ε) *
          Real.exp (targetTransform c lam ε ν φ i y / ε) := by
    ext x
    simp only [gibbsDensity_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_mul_const, ← targetMarginalIntegral_def]
  have hpos : ∀ j, 0 < targetMarginalIntegral (c j) ε (ν j) (φ j) y := fun j ↦
    integral_exp_pos (ν j)
      (((φ j).continuous.sub
        ((c j).continuous.comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : X j ↦ y)))).div_const ε)
  have hdiv : targetTransform c lam ε ν φ i y / ε =
      -Real.log (targetMarginalIntegral (c i) ε (ν i) (φ i) y) +
        ∑ j, lam j * Real.log (targetMarginalIntegral (c j) ε (ν j) (φ j) y) := by
    simp only [targetTransform_apply, reverseTransform_apply, targetMarginalIntegral_def]
    rw [sub_div, Finset.sum_div]
    have h1 : (-ε * Real.log (∫ x, Real.exp ((φ i x - c i (x, y)) / ε) ∂(ν i : Measure (X i)))) /
        ε = -Real.log (∫ x, Real.exp ((φ i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) := by
      field_simp [hε.ne']
    have h2 : ∀ j ∈ Finset.univ,
        (lam j * (-ε * Real.log (∫ x, Real.exp ((φ j x - c j (x, y)) / ε)
          ∂(ν j : Measure (X j))))) / ε =
        -(lam j * Real.log (∫ x, Real.exp ((φ j x - c j (x, y)) / ε)
          ∂(ν j : Measure (X j)))) := by
      intro j _
      field_simp [hε.ne']
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log (hpos i), ← mul_assoc,
    mul_inv_cancel₀ (hpos i).ne', one_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Real.exp_mul, Real.exp_log (hpos j)]

/-- Whenever `φᵢ = 𝒯ᵢ ψᵢ` and `ψᵢ = ℬᵢ(φ)`, the induced Gibbs plans form a primal feasible
tuple with common second marginal `(∏ⱼ Aⱼ(y)^{λⱼ}) dη(y)` (`eq:gibbs-plan`,
`eq:barycenter-density`). -/
theorem gibbsProbabilityMeasure_isFeasiblePlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_sum : ∑ i, lam i = 1)
    (pot : AdmissiblePotentials X Y lam)
    (hφ : ∀ i, pot.phi i = sourceTransform (c i) ε η (pot.psi i))
    (hψ : ∀ i, pot.psi i = targetTransform c lam ε ν pot.phi i) :
    IsFeasiblePlan ν
      (fun i ↦ gibbsProbabilityMeasure (c i) hε (ν i) η (pot.phi i) (pot.psi i) (hφ i)) := by
  have huniv : (Finset.univ : Finset (Fin p)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hlam_sum
  obtain ⟨i₀, _⟩ := huniv
  let bDens : Y → ℝ := fun y ↦ ∏ j, targetMarginalIntegral (c j) ε (ν j) (pot.phi j) y ^ lam j
  have hcol_lint : ∀ i (y : Y),
      ∫⁻ x, ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) (x, y))
        ∂(ν i : Measure (X i)) = ENNReal.ofReal (bDens y) := by
    intro i y
    have hslice_cont : Continuous fun x : X i ↦
        gibbsDensity (c i) ε (pot.phi i) (pot.psi i) (x, y) :=
      (continuous_gibbsDensity (c i) ε (pot.phi i) (pot.psi i)).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : X i ↦ y))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_compact (ν i) hslice_cont)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    rw [hψ i]
    exact gibbs_col_integral_eq_barycenterDensity c lam hε ν pot.phi i y
  let μ : Measure Y := (η : Measure Y).withDensity (fun y ↦ ENNReal.ofReal (bDens y))
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hf_meas : AEMeasurable
        (fun z : X i₀ × Y ↦ ENNReal.ofReal (gibbsDensity (c i₀) ε (pot.phi i₀) (pot.psi i₀) z))
        ((ν i₀ : Measure (X i₀)).prod (η : Measure Y)) :=
      (ENNReal.continuous_ofReal.comp
        (continuous_gibbsDensity (c i₀) ε (pot.phi i₀) (pot.psi i₀))).aemeasurable
    have hfub :
        ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gibbsDensity (c i₀) ε (pot.phi i₀) (pot.psi i₀) (x, y))
          ∂(ν i₀ : Measure (X i₀))) ∂(η : Measure Y) =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (gibbsDensity (c i₀) ε (pot.phi i₀) (pot.psi i₀) (x, y))
          ∂(η : Measure Y)) ∂(ν i₀ : Measure (X i₀)) := by
      rw [← lintegral_prod_symm _ hf_meas, ← lintegral_prod _ hf_meas]
    simp_rw [hcol_lint i₀] at hfub
    rw [hfub]
    simp_rw [gibbs_row_lintegral_eq_one (c i₀) hε η (pot.phi i₀) (pot.psi i₀) (hφ i₀)]
    simp
  let μProb : ProbabilityMeasure Y := ⟨μ, hμ_prob⟩
  refine ⟨μProb, fun i ↦ ?_⟩
  rw [mem_couplingSet_iff, coe_gibbsProbabilityMeasure, gibbsMeasure_def, coe_refProd]
  let f : X i × Y → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z)
  have hf_meas : AEMeasurable f ((ν i : Measure (X i)).prod (η : Measure Y)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_gibbsDensity (c i) ε (pot.phi i) (pot.psi i))).aemeasurable
  constructor
  · ext s hs
    rw [Measure.fst_apply hs, ← prod_univ, withDensity_apply _ (hs.prod MeasurableSet.univ),
      setLIntegral_prod _ hf_meas.restrict]
    simp only [Measure.restrict_univ]
    rw [setLIntegral_congr_fun_ae hs (Filter.Eventually.of_forall fun x _ ↦
      gibbs_row_lintegral_eq_one (c i) hε η (pot.phi i) (pot.psi i) (hφ i) x),
      setLIntegral_const, one_mul]
  · ext t ht
    rw [Measure.snd_apply ht, ← univ_prod, withDensity_apply _ (MeasurableSet.univ.prod ht),
      setLIntegral_prod_symm _ hf_meas.restrict]
    simp only [Measure.restrict_univ]
    rw [setLIntegral_congr_fun_ae ht (Filter.Eventually.of_forall fun y _ ↦ hcol_lint i y)]
    exact (withDensity_apply (fun y ↦ ENNReal.ofReal (bDens y)) ht).symm

private theorem gibbsProbabilityMeasure_primalObj_eq {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (pot : AdmissiblePotentials X Y lam)
    (hφ : ∀ i, pot.phi i = sourceTransform (c i) ε η (pot.psi i))
    (hψ : ∀ i, pot.psi i = targetTransform c lam ε ν pot.phi i) :
    primalObj c lam ε ν η
      (fun i ↦ gibbsProbabilityMeasure (c i) hε (ν i) η (pot.phi i) (pot.psi i) (hφ i)) =
      ((ε + dualFunctional c lam ε ν η pot : ℝ) : EReal) := by
  let γStar : ∀ i, ProbabilityMeasure (X i × Y) :=
    fun i ↦ gibbsProbabilityMeasure (c i) hε (ν i) η (pot.phi i) (pot.psi i) (hφ i)
  have hfeas := gibbsProbabilityMeasure_isFeasiblePlan c lam hε ν η hlam_sum pot hφ hψ
  have hrn : ∀ i,
      (γStar i : Measure (X i × Y)).rnDeriv (refProd (ν i) η : Measure (X i × Y)) =ᵐ[
        (refProd (ν i) η : Measure (X i × Y))]
        fun z ↦ ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z) := by
    intro i
    let ξi : Measure (X i × Y) := (refProd (ν i) η : Measure (X i × Y))
    let f : X i × Y → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z)
    have hf_meas : AEMeasurable f ξi :=
      (ENNReal.continuous_ofReal.comp
        (continuous_gibbsDensity (c i) ε (pot.phi i) (pot.psi i))).aemeasurable
    have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
      (Measure.AbsolutelyContinuous.rfl (μ := ξi)) hf_meas
    have h2 := Measure.rnDeriv_self ξi
    change (ξi.withDensity f).rnDeriv ξi =ᵐ[ξi] f
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, mul_one]
  have hfin : primalObj c lam ε ν η γStar < ⊤ := by
    rw [primalObj_lt_top_iff hε hlam_pos]
    intro i
    let ξi : Measure (X i × Y) := (refProd (ν i) η : Measure (X i × Y))
    have hac : (γStar i : Measure (X i × Y)) ≪ ξi := withDensity_absolutelyContinuous ξi _
    refine InformationTheory.klDiv_ne_top hac ?_
    rw [← InformationTheory.integrable_klFun_rnDeriv_iff hac]
    have hcont_kl := InformationTheory.continuous_klFun.comp
      (continuous_gibbsDensity (c i) ε (pot.phi i) (pot.psi i))
    refine (integrable_prod_of_compact (ν i) η hcont_kl).congr ?_
    filter_upwards [hrn i] with z hz
    have hpos_z : 0 ≤ gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z := by
      rw [gibbsDensity_apply]
      exact (Real.exp_pos _).le
    change InformationTheory.klFun (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z) =
      InformationTheory.klFun (((γStar i : Measure (X i × Y)).rnDeriv ξi z).toReal)
    rw [hz, ENNReal.toReal_ofReal hpos_z]
  exact (duality_gap_eq_zero_iff hε hlam_pos hlam_sum hfeas hfin pot).mpr hrn

/-- Whenever `φᵢ = 𝒯ᵢ ψᵢ` and `ψᵢ = ℬᵢ(φ)`, the induced Gibbs plans are primal optimal. -/
theorem gibbsProbabilityMeasure_isOptimalPlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (pot : AdmissiblePotentials X Y lam)
    (hφ : ∀ i, pot.phi i = sourceTransform (c i) ε η (pot.psi i))
    (hψ : ∀ i, pot.psi i = targetTransform c lam ε ν pot.phi i) :
    IsOptimalPlan c lam ε ν η
      (fun i ↦ gibbsProbabilityMeasure (c i) hε (ν i) η (pot.phi i) (pot.psi i) (hφ i)) := by
  have hfeas := gibbsProbabilityMeasure_isFeasiblePlan c lam hε ν η hlam_sum pot hφ hψ
  have hgap := gibbsProbabilityMeasure_primalObj_eq c lam hε ν η hlam_pos hlam_sum pot hφ hψ
  have hweak :=
    dualFunctional_add_eps_le_ebcValue (c := c) (ν := ν) (η := η) hε hlam_pos hlam_sum pot
  refine ⟨hfeas, le_antisymm ?_ (ebcValue_le_primalObj c lam ε ν η hfeas)⟩
  exact hgap.le.trans hweak

/-- Strong value duality `EBC_{ε, η}(ν₁, …, νₚ) = ε + sup_{(φ, ψ) ∈ 𝒜_C} J_ε(φ, ψ)`
(`thm:value-duality`). -/
theorem strong_value_duality {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hsupp_ν : ∀ i, isFullSupport (ν i)) (hsupp_η : isFullSupport η) :
    ebcValue c lam ε ν η =
      ((ε + sSup (Set.range (dualFunctional c lam ε ν η)) : ℝ) : EReal) := by
  obtain ⟨potStar, hmax⟩ := exists_continuous_dual_maximizer c lam hε ν η hlam_pos hlam_sum
  obtain ⟨hφ, hψ⟩ := maximizer_transform_identities hε hlam_pos hlam_sum hsupp_ν hsupp_η hmax
  have hfeas := gibbsProbabilityMeasure_isFeasiblePlan c lam hε ν η hlam_sum potStar hφ hψ
  have hgap := gibbsProbabilityMeasure_primalObj_eq c lam hε ν η hlam_pos hlam_sum potStar hφ hψ
  have hsup : dualFunctional c lam ε ν η potStar =
      sSup (Set.range (dualFunctional c lam ε ν η)) :=
    le_antisymm
      (le_csSup (dualFunctional_bddAbove c lam hε ν η hlam_pos hlam_sum) ⟨potStar, rfl⟩)
      (csSup_le ⟨_, ⟨potStar, rfl⟩⟩ (Set.forall_mem_range.mpr hmax))
  have hweak :=
    dualFunctional_add_eps_le_ebcValue (c := c) (ν := ν) (η := η) hε hlam_pos hlam_sum potStar
  rw [← hsup]
  exact le_antisymm ((ebcValue_le_primalObj c lam ε ν η hfeas).trans_eq hgap) hweak

end StrongDuality

end Papers.arxiv_2609_20316
