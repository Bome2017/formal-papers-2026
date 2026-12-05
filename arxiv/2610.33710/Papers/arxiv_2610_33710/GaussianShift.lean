module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Papers.arxiv_2610_33710.FourierGaussianBasics

import PaperLib.Dynamics.Ergodic.ProductErgodicity
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Complex Gaussian Shifts, Non-Recurrence Criteria, and Finite Products

This module formalizes Subsections 2.2–2.4 of Zhuowei Liu, *"Weak mixing and non-recurrence along
finitely generated multiplicative semigroups of $\mathbb N$"* (`arXiv:2610.33710`), building on
`Papers.arxiv-2610.33710.FourierGaussianBasics`, under standard Lean axioms:

1. **Two-sided complex Gaussian shifts**: canonical realization `complexGaussianShiftMeasure σ` on
   `ℤ → ℂ` associated with a probability measure `σ` on `UnitAddCircle` with shift `complexShift`,
   proving atomlessness, standard complex Gaussian marginals, covariance identities, shift
   invariance, and weak mixing whenever `σ` has no atoms (`exists_complexGaussianShift`).
2. **Gaussian non-recurrence criterion**: summable Fourier-error non-recurrence criterion for
   complex Gaussian shifts (`gaussianConstA`, `gaussianConstC`,
   `exists_complexGaussianShift_nonRecurrence_of_tsum_lt`,
   `exists_complexGaussianShift_nonRecurrence_of_summable`).
3. **Finite products and finite return-time sets**: finite Cartesian products of invertible weakly
   mixing non-recurrent systems (`finProdShift`, `product_weaklyMixing_nonRecurrence`) and complex
   Gaussian shift non-recurrence along arbitrary finite subsets of positive integers
   (`exists_complexGaussianShift_nonRecurrence_of_finite`).

## Main declarations

- `Papers.arxiv_2610_33710.complexShift`,
  `Papers.arxiv_2610_33710.complexShift_apply`,
  `Papers.arxiv_2610_33710.complexShift_iterate_apply`,
  `Papers.arxiv_2610_33710.complexGaussianShiftMeasure`,
  `Papers.arxiv_2610_33710.instIsProbabilityMeasureComplexGaussianShiftMeasure`,
  `Papers.arxiv_2610_33710.instNoAtomsComplexGaussianShiftMeasure`,
  `Papers.arxiv_2610_33710.isStdComplexGaussian_coord`,
  `Papers.arxiv_2610_33710.integral_coord_mul_conj_complexGaussianShiftMeasure`,
  `Papers.arxiv_2610_33710.integral_coord_mul_coord_complexGaussianShiftMeasure`,
  `Papers.arxiv_2610_33710.measurePreserving_complexShift`,
  `Papers.arxiv_2610_33710.isWeaklyMixing_complexShift`,
  `Papers.arxiv_2610_33710.exists_complexGaussianShift`.
- `Papers.arxiv_2610_33710.gaussianConstA`,
  `Papers.arxiv_2610_33710.gaussianConstA_def`,
  `Papers.arxiv_2610_33710.gaussianConstA_pos`,
  `Papers.arxiv_2610_33710.gaussianConstC`,
  `Papers.arxiv_2610_33710.gaussianConstC_def`,
  `Papers.arxiv_2610_33710.gaussianConstC_pos`,
  `Papers.arxiv_2610_33710.exists_complexGaussianShift_nonRecurrence_of_tsum_lt`,
  `Papers.arxiv_2610_33710.exists_complexGaussianShift_nonRecurrence_of_summable`.
- `Papers.arxiv_2610_33710.finProdShift`,
  `Papers.arxiv_2610_33710.finProdShift_def`,
  `Papers.arxiv_2610_33710.finProdShift_apply`,
  `Papers.arxiv_2610_33710.finProdShift_iterate_apply`,
  `Papers.arxiv_2610_33710.product_weaklyMixing_nonRecurrence`,
  `Papers.arxiv_2610_33710.exists_complexGaussianShift_nonRecurrence_of_finite`.

## Source correspondence

Corresponds to Subsections 2.2–2.4 of
`main2.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_33710

/-! ### 1. Two-sided complex Gaussian shifts -/

/-- Two-sided left shift `z ↦ (k ↦ z (k + 1))` on bi-infinite complex sequences `ℤ → ℂ` as a
measurable equivalence. -/
noncomputable abbrev complexShift : (ℤ → ℂ) ≃ᵐ (ℤ → ℂ) :=
  (Dynamics.twoSidedShift ℂ).toMeasurableEquiv

/-- Coordinatewise evaluation of `complexShift`. -/
@[simp, grind =]
theorem complexShift_apply (z : ℤ → ℂ) (k : ℤ) : complexShift z k = z (k + 1) := by rfl

/-- Coordinatewise evaluation of the `n`-th iterate of `complexShift`. -/
theorem complexShift_iterate_apply (n : ℕ) (z : ℤ → ℂ) (k : ℤ) :
    (⇑complexShift)^[n] z k = z (k + n) :=
  Dynamics.twoSidedShift_iterate_apply n z k

private noncomputable def realGaussianKernel (σ : Measure UnitAddCircle) (p q : ℤ × Bool) : ℝ :=
  match p.2, q.2 with
  | false, false => (circleFourierCoeff σ (p.1 - q.1)).re / 2
  | true, true => (circleFourierCoeff σ (p.1 - q.1)).re / 2
  | true, false => (circleFourierCoeff σ (p.1 - q.1)).im / 2
  | false, true => -(circleFourierCoeff σ (p.1 - q.1)).im / 2

private noncomputable def realGaussianFeature (t : UnitAddCircle) (p : ℤ × Bool) : ℂ :=
  (if p.2 then -Complex.I else 1) * fourier p.1 t

private lemma realGaussianFeature_false (t : UnitAddCircle) (k : ℤ) :
    realGaussianFeature t (k, false) = fourier k t := by rw [realGaussianFeature]; simp

private lemma realGaussianFeature_true (t : UnitAddCircle) (k : ℤ) :
    realGaussianFeature t (k, true) = -Complex.I * fourier k t := by rw [realGaussianFeature]; simp

private lemma realGaussianKernel_eq_integral (σ : Measure UnitAddCircle) [IsFiniteMeasure σ]
    (p q : ℤ × Bool) :
    realGaussianKernel σ p q =
      2⁻¹ * ∫ t : UnitAddCircle,
        (realGaussianFeature t p * conj (realGaussianFeature t q)).re ∂σ := by
  have hf_int (n : ℤ) : Integrable (fourier n) σ :=
    (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_int (n : ℤ) : (circleFourierCoeff σ n).re = ∫ t, (fourier n t).re ∂σ :=
    (Complex.reCLM.integral_comp_comm (hf_int n)).symm
  have him_int (n : ℤ) : (circleFourierCoeff σ n).im = ∫ t, (fourier n t).im ∂σ :=
    (Complex.imCLM.integral_comp_comm (hf_int n)).symm
  rcases p with ⟨k, bp⟩; rcases q with ⟨l, bq⟩
  cases bp <;> cases bq
  · dsimp [realGaussianKernel]
    rw [hre_int (k - l), div_eq_inv_mul]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [realGaussianFeature_false, realGaussianFeature_false, ← fourier_neg, ← fourier_add,
        ← sub_eq_add_neg])
  · dsimp [realGaussianKernel]
    rw [him_int (k - l), neg_div, div_eq_inv_mul, ← mul_neg, ← integral_neg]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [realGaussianFeature_false, realGaussianFeature_true]
    have halg (w₁ w₂ : ℂ) : (w₁ * conj (-Complex.I * w₂)).re = -(w₁ * conj w₂).im := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [halg, ← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
  · dsimp [realGaussianKernel]
    rw [him_int (k - l), div_eq_inv_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [realGaussianFeature_true, realGaussianFeature_false]
    have halg (w₁ w₂ : ℂ) : (-Complex.I * w₁ * conj w₂).re = (w₁ * conj w₂).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [halg, ← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
  · dsimp [realGaussianKernel]
    rw [hre_int (k - l), div_eq_inv_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [realGaussianFeature_true, realGaussianFeature_true]
    have halg (w₁ w₂ : ℂ) : (-Complex.I * w₁ * conj (-Complex.I * w₂)).re = (w₁ * conj w₂).re := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [halg, ← fourier_neg, ← fourier_add, ← sub_eq_add_neg]

private lemma realGaussianKernel_symm (σ : Measure UnitAddCircle) (p q : ℤ × Bool) :
    realGaussianKernel σ p q = realGaussianKernel σ q p := by
  rcases p with ⟨k, bp⟩; rcases q with ⟨l, bq⟩
  have hneg : circleFourierCoeff σ (l - k) = conj (circleFourierCoeff σ (k - l)) := by
    rw [show l - k = -(k - l) by omega, circleFourierCoeff_neg]
  cases bp <;> cases bq <;> simp [realGaussianKernel, hneg]

private lemma isCovarianceKernel_realGaussianKernel (σ : Measure UnitAddCircle)
    [IsFiniteMeasure σ] : IsCovarianceKernel (realGaussianKernel σ) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simpa using realGaussianKernel_symm σ j.1 i.1) fun c ↦ ?_
  have hfeat_cont (p : ℤ × Bool) : Continuous (fun t ↦ realGaussianFeature t p) := by
    rcases p with ⟨k, b⟩; cases b
    · simp_rw [realGaussianFeature_false]; exact (fourier k).continuous
    · simp_rw [realGaussianFeature_true]; exact continuous_const.mul (fourier k).continuous
  have hquad : star c ⬝ᵥ (Matrix.of fun i j : I ↦ realGaussianKernel σ i j).mulVec c =
      2⁻¹ * ∫ t : UnitAddCircle, ‖∑ i : I, (c i : ℂ) * realGaussianFeature t i.1‖ ^ 2 ∂σ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    simp_rw [realGaussianKernel_eq_integral σ]
    have hpull (i j : I) :
        c i * ((2⁻¹ * ∫ t, (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)).re ∂σ) *
          c j) = 2⁻¹ * ∫ t, c i * c j *
            (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)).re ∂σ := by
      have : c i *
          ((2⁻¹ * ∫ t, (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)).re ∂σ) *
            c j) = 2⁻¹ * ((c i * c j) *
            ∫ t, (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)).re ∂σ) := by ring
      rw [this, ← integral_const_mul]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hint_ij (i j : I) : Integrable (fun t ↦ c i * c j *
        (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)).re) σ :=
      (continuous_const.mul (Complex.continuous_re.comp ((hfeat_cont i.1).mul
        (continuous_star.comp (hfeat_cont j.1))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hsq : ‖∑ i : I, (c i : ℂ) * realGaussianFeature t i.1‖ ^ 2 =
        ((∑ i : I, (c i : ℂ) * realGaussianFeature t i.1) *
          conj (∑ j : I, (c j : ℂ) * realGaussianFeature t j.1)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal]
    have : (c i : ℂ) * realGaussianFeature t i.1 * ((c j : ℂ) * conj (realGaussianFeature t j.1)) =
        ((c i * c j : ℝ) : ℂ) * (realGaussianFeature t i.1 * conj (realGaussianFeature t j.1)) := by
      push_cast; ring
    rw [this]; simp [Complex.mul_re]
  rw [hquad]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

private def realBoolToComplexPathEquiv : ((ℤ × Bool) → ℝ) ≃ᵐ (ℤ → ℂ) where
  toFun ω k := (ω (k, false) : ℂ) + (ω (k, true) : ℂ) * Complex.I
  invFun z p := if p.2 then (z p.1).im else (z p.1).re
  left_inv ω := by ext ⟨k, b⟩; cases b <;> simp
  right_inv z := by ext k; simp [Complex.re_add_im]
  measurable_toFun := Measurable.of_eval fun k ↦
    (Complex.measurable_ofReal.comp (measurable_pi_apply (k, false))).add
      ((Complex.measurable_ofReal.comp (measurable_pi_apply (k, true))).mul_const Complex.I)
  measurable_invFun := Measurable.of_eval fun ⟨k, b⟩ ↦ by
    cases b
    · exact Complex.measurable_re.comp (measurable_pi_apply k)
    · exact Complex.measurable_im.comp (measurable_pi_apply k)

private lemma indepFun_map_equiv {α β γ₁ γ₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] {P : Measure α} (e : α ≃ᵐ β)
    {f : α → γ₁} {g : α → γ₂} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P) :
    IndepFun (f ∘ e.symm) (g ∘ e.symm) (P.map e) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  have hm₁ : MeasurableSet ((f ∘ e.symm) ⁻¹' s₁) := (hf.comp e.symm.measurable) hs₁
  have hm₂ : MeasurableSet ((g ∘ e.symm) ⁻¹' s₂) := (hg.comp e.symm.measurable) hs₂
  rw [Measure.map_apply e.measurable (hm₁.inter hm₂), Measure.map_apply e.measurable hm₁,
    Measure.map_apply e.measurable hm₂]
  have hp₁ : e ⁻¹' ((f ∘ e.symm) ⁻¹' s₁) = f ⁻¹' s₁ := by ext x; simp
  have hp₂ : e ⁻¹' ((g ∘ e.symm) ⁻¹' s₂) = g ⁻¹' s₂ := by ext x; simp
  rw [Set.preimage_inter, hp₁, hp₂]
  exact hfg.meas_inter ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩

private lemma iIndepFun_map_equiv {ι α β : Type*} {γ : ι → Type*} [MeasurableSpace α]
    [MeasurableSpace β] [∀ i, MeasurableSpace (γ i)] {P : Measure α} (e : α ≃ᵐ β)
    {F : ∀ i, α → γ i} (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P) :
    iIndepFun (fun i ↦ F i ∘ e.symm) (P.map e) := by
  rw [iIndepFun_iff]
  intro S f' hf'
  choose s hs hfs using fun i : S ↦ hf' i.1 i.2
  have hm (i : S) : MeasurableSet (f' i.1) := by
    rw [← hfs i]; exact ((hF i.1).comp e.symm.measurable) (hs i)
  rw [Measure.map_apply e.measurable (Finset.measurableSet_biInter S fun i hi ↦ hm ⟨i, hi⟩)]
  have hinter_pre : e ⁻¹' (⋂ i ∈ S, f' i) = ⋂ i ∈ S, e ⁻¹' f' i := by ext x; simp
  rw [hinter_pre, hind.meas_biInter fun i hi ↦ by
    have hp : e ⁻¹' f' i = F i ⁻¹' s ⟨i, hi⟩ := by rw [← hfs ⟨i, hi⟩]; ext x; simp
    rw [hp]; exact ⟨s ⟨i, hi⟩, hs ⟨i, hi⟩, rfl⟩]
  exact Finset.prod_congr rfl fun i hi ↦ (Measure.map_apply e.measurable (hm ⟨i, hi⟩)).symm

/-- Canonical **complex Gaussian shift measure** `γ_σ` on `ℤ → ℂ` associated with a Borel
probability measure `σ` on `UnitAddCircle` (returning `0` if `σ` is not a finite measure). -/
noncomputable def complexGaussianShiftMeasure (σ : Measure UnitAddCircle) : Measure (ℤ → ℂ) := by
  classical
  exact if h : IsFiniteMeasure σ then
    (gaussianProcessLaw 0 (realGaussianKernel σ)
      (@isCovarianceKernel_realGaussianKernel σ h)).map realBoolToComplexPathEquiv
  else 0

private lemma complexGaussianShiftMeasure_eq_map (σ : Measure UnitAddCircle)
    [IsFiniteMeasure σ] :
    complexGaussianShiftMeasure σ =
      (gaussianProcessLaw 0 (realGaussianKernel σ)
        (isCovarianceKernel_realGaussianKernel σ)).map realBoolToComplexPathEquiv := by
  classical
  dsimp [complexGaussianShiftMeasure]; rw [dite_eq_left ‹IsFiniteMeasure σ›]

/-- When `σ` is a probability measure on `UnitAddCircle`, `complexGaussianShiftMeasure σ` is a
probability measure on `ℤ → ℂ`. -/
instance instIsProbabilityMeasureComplexGaussianShiftMeasure (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] : IsProbabilityMeasure (complexGaussianShiftMeasure σ) := by
  rw [complexGaussianShiftMeasure_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff
    realBoolToComplexPathEquiv.measurable.aemeasurable).mpr inferInstance

/-- Under `complexGaussianShiftMeasure σ` (`[IsProbabilityMeasure σ]`), each coordinate
`z ↦ z k` (`k : ℤ`) is a standard complex Gaussian random variable. -/
theorem isStdComplexGaussian_coord (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ] (k : ℤ) :
    IsStdComplexGaussian (fun z : ℤ → ℂ ↦ z k) (complexGaussianShiftMeasure σ) := by
  let P := gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ)
  let e := realBoolToComplexPathEquiv
  have hmp_inv : MeasurePreserving e.symm (complexGaussianShiftMeasure σ) P := by
    rw [complexGaussianShiftMeasure_eq_map]
    exact (Measurable.measurePreserving e.measurable P).symm e
  let X : (ℤ → ℂ) → ℝ := fun z ↦ Real.sqrt 2 * (z k).re
  let Y : (ℤ → ℂ) → ℝ := fun z ↦ Real.sqrt 2 * (z k).im
  have hK_diag (b : Bool) : realGaussianKernel σ (k, b) (k, b) = 2⁻¹ := by
    cases b <;> simp [realGaussianKernel, circleFourierCoeff_zero, div_eq_mul_inv]
  have hv1 : (.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) : ℝ≥0) * Real.toNNReal 2⁻¹ = 1 := by
    ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hU_law : HasLaw (fun ω : (ℤ × Bool) → ℝ ↦ Real.sqrt 2 * ω (k, false))
      (gaussianReal 0 1) P := by
    have h0 := hasLaw_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
      (isCovarianceKernel_realGaussianKernel σ) (k, false)
    rw [Pi.zero_apply, hK_diag false] at h0
    rw [← hv1, show (0 : ℝ) = Real.sqrt 2 * 0 by simp]
    exact gaussianReal_const_mul h0 (Real.sqrt 2)
  have hV_law : HasLaw (fun ω : (ℤ × Bool) → ℝ ↦ Real.sqrt 2 * ω (k, true))
      (gaussianReal 0 1) P := by
    have h0 := hasLaw_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
      (isCovarianceKernel_realGaussianKernel σ) (k, true)
    rw [Pi.zero_apply, hK_diag true] at h0
    rw [← hv1, show (0 : ℝ) = Real.sqrt 2 * 0 by simp]
    exact gaussianReal_const_mul h0 (Real.sqrt 2)
  have hUV_indep : IndepFun (fun ω : (ℤ × Bool) → ℝ ↦ Real.sqrt 2 * ω (k, false))
      (fun ω : (ℤ × Bool) → ℝ ↦ Real.sqrt 2 * ω (k, true)) P := by
    have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
      (isCovarianceKernel_realGaussianKernel σ)
    have hcov0 : cov[fun ω ↦ ω (k, false), fun ω ↦ ω (k, true); P] = 0 := by
      rw [covariance_eval_gaussianProcessLaw]; simp [realGaussianKernel, circleFourierCoeff_zero]
    exact (hgp.hasGaussianLaw_prodMk.indepFun_of_covariance_eq_zero hcov0).comp
      (measurable_const_mul _) (measurable_const_mul _)
  refine ⟨X, Y, hU_law.comp ⟨hmp_inv.measurable.aemeasurable, hmp_inv.map_eq⟩,
    hV_law.comp ⟨hmp_inv.measurable.aemeasurable, hmp_inv.map_eq⟩, ?_, fun z ↦ ?_⟩
  · rw [complexGaussianShiftMeasure_eq_map]
    exact indepFun_map_equiv e ((measurable_pi_apply _).const_mul _)
      ((measurable_pi_apply _).const_mul _) hUV_indep
  · dsimp [X, Y]
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    push_cast; field_simp [h2]; exact (Complex.re_add_im (z k)).symm

/-- When `σ` is a probability measure on `UnitAddCircle`, `complexGaussianShiftMeasure σ` has no
atoms. -/
instance instNoAtomsComplexGaussianShiftMeasure (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] : NullSingletonClass (complexGaussianShiftMeasure σ) := by
  refine ⟨fun z₀ ↦ ?_⟩
  have hmap0 : ((complexGaussianShiftMeasure σ).map (fun z : ℤ → ℂ ↦ z 0)) {z₀ 0} = 0 := by
    have := (isStdComplexGaussian_coord σ 0).noAtoms_map
    exact measure_singleton (z₀ 0)
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)] at hmap0
  exact measure_mono_null (fun w hw ↦ by rw [mem_singleton_iff.mp hw]; rfl) hmap0

private lemma integral_mul_eval_gaussianProcessLaw_realGaussianKernel (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] (p q : ℤ × Bool) :
    ∫ ω, ω p * ω q ∂gaussianProcessLaw 0 (realGaussianKernel σ)
      (isCovarianceKernel_realGaussianKernel σ) = realGaussianKernel σ p q := by
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
    (isCovarianceKernel_realGaussianKernel σ)
  have hcov := covariance_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
    (isCovarianceKernel_realGaussianKernel σ) p q
  rw [covariance_eq_sub (hgp.hasGaussianLaw_eval p).memLp_two
      (hgp.hasGaussianLaw_eval q).memLp_two,
    integral_eval_gaussianProcessLaw, integral_eval_gaussianProcessLaw] at hcov
  simpa using hcov

/-- Hermitian coordinate covariance of `complexGaussianShiftMeasure σ`:
`∫ z, z k * conj (z l) ∂(complexGaussianShiftMeasure σ) = circleFourierCoeff σ (k - l)`. -/
theorem integral_coord_mul_conj_complexGaussianShiftMeasure (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] (k l : ℤ) :
    ∫ z, z k * conj (z l) ∂complexGaussianShiftMeasure σ = circleFourierCoeff σ (k - l) := by
  let P := gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ)
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
    (isCovarianceKernel_realGaussianKernel σ)
  have hint_prod (p q : ℤ × Bool) : Integrable (fun ω : (ℤ × Bool) → ℝ ↦ ω p * ω q) P :=
    (hgp.hasGaussianLaw_eval p).memLp_two.integrable_mul (hgp.hasGaussianLaw_eval q).memLp_two
  rw [complexGaussianShiftMeasure_eq_map, integral_map_equiv]
  have hexp (ω : (ℤ × Bool) → ℝ) :
      realBoolToComplexPathEquiv ω k * conj (realBoolToComplexPathEquiv ω l) =
        ((ω (k, false) * ω (l, false) + ω (k, true) * ω (l, true) : ℝ) : ℂ) +
          ((ω (k, true) * ω (l, false) - ω (k, false) * ω (l, true) : ℝ) : ℂ) * Complex.I := by
    dsimp [realBoolToComplexPathEquiv]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp]
  have hre_int : Integrable (fun ω : (ℤ × Bool) → ℝ ↦
      ((ω (k, false) * ω (l, false) + ω (k, true) * ω (l, true) : ℝ) : ℂ)) P :=
    ((hint_prod (k, false) (l, false)).add (hint_prod (k, true) (l, true))).ofReal
  have him_int : Integrable (fun ω : (ℤ × Bool) → ℝ ↦
      ((ω (k, true) * ω (l, false) - ω (k, false) * ω (l, true) : ℝ) : ℂ) * Complex.I) P :=
    ((hint_prod (k, true) (l, false)).sub (hint_prod (k, false) (l, true))).ofReal.mul_const _
  rw [integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_add (hint_prod (k, false) (l, false)) (hint_prod (k, true) (l, true)),
    integral_sub (hint_prod (k, true) (l, false)) (hint_prod (k, false) (l, true))]
  simp only [P, integral_mul_eval_gaussianProcessLaw_realGaussianKernel, realGaussianKernel]
  rw [show (circleFourierCoeff σ (k - l)).re / 2 + (circleFourierCoeff σ (k - l)).re / 2 =
      (circleFourierCoeff σ (k - l)).re by ring,
    show (circleFourierCoeff σ (k - l)).im / 2 - -(circleFourierCoeff σ (k - l)).im / 2 =
      (circleFourierCoeff σ (k - l)).im by ring,
    Complex.re_add_im]

/-- Pseudo-covariance of `complexGaussianShiftMeasure σ`:
`∫ z, z k * z l ∂(complexGaussianShiftMeasure σ) = 0` for all `k, l : ℤ`. -/
theorem integral_coord_mul_coord_complexGaussianShiftMeasure (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] (k l : ℤ) :
    ∫ z, z k * z l ∂complexGaussianShiftMeasure σ = 0 := by
  let P := gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ)
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
    (isCovarianceKernel_realGaussianKernel σ)
  have hint_prod (p q : ℤ × Bool) : Integrable (fun ω : (ℤ × Bool) → ℝ ↦ ω p * ω q) P :=
    (hgp.hasGaussianLaw_eval p).memLp_two.integrable_mul (hgp.hasGaussianLaw_eval q).memLp_two
  rw [complexGaussianShiftMeasure_eq_map, integral_map_equiv]
  have hexp (ω : (ℤ × Bool) → ℝ) :
      realBoolToComplexPathEquiv ω k * realBoolToComplexPathEquiv ω l =
        ((ω (k, false) * ω (l, false) - ω (k, true) * ω (l, true) : ℝ) : ℂ) +
          ((ω (k, false) * ω (l, true) + ω (k, true) * ω (l, false) : ℝ) : ℂ) * Complex.I := by
    dsimp [realBoolToComplexPathEquiv]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp]
  have hre_int : Integrable (fun ω : (ℤ × Bool) → ℝ ↦
      ((ω (k, false) * ω (l, false) - ω (k, true) * ω (l, true) : ℝ) : ℂ)) P :=
    ((hint_prod (k, false) (l, false)).sub (hint_prod (k, true) (l, true))).ofReal
  have him_int : Integrable (fun ω : (ℤ × Bool) → ℝ ↦
      ((ω (k, false) * ω (l, true) + ω (k, true) * ω (l, false) : ℝ) : ℂ) * Complex.I) P :=
    ((hint_prod (k, false) (l, true)).add (hint_prod (k, true) (l, false))).ofReal.mul_const _
  rw [integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_sub (hint_prod (k, false) (l, false)) (hint_prod (k, true) (l, true)),
    integral_add (hint_prod (k, false) (l, true)) (hint_prod (k, true) (l, false))]
  simp only [P, integral_mul_eval_gaussianProcessLaw_realGaussianKernel, realGaussianKernel]
  push_cast; ring

private def realBoolShift : ((ℤ × Bool) → ℝ) → ((ℤ × Bool) → ℝ) :=
  fun ω p ↦ ω (p.1 + 1, p.2)

private lemma realBoolShift_iterate_apply (n : ℕ) (ω : (ℤ × Bool) → ℝ) (p : ℤ × Bool) :
    realBoolShift^[n] ω p = ω (p.1 + n, p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [realBoolShift]
    rw [ih (p.1 + 1, p.2)]
    exact congrArg ω (Prod.ext (by omega) rfl)

private lemma measurePreserving_realBoolShift (σ : Measure UnitAddCircle) [IsFiniteMeasure σ] :
    MeasurePreserving realBoolShift
      (gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ))
      (gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ)) := by
  refine ⟨Measurable.of_eval fun p ↦ measurable_pi_apply (p.1 + 1, p.2), ?_⟩
  have hgp := (isGaussianProcess_eval_gaussianProcessLaw 0 (realGaussianKernel σ)
    (isCovarianceKernel_realGaussianKernel σ)).comp_right (fun p : ℤ × Bool ↦ (p.1 + 1, p.2))
  obtain ⟨_, heq⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (X := fun (p : ℤ × Bool) (ω : (ℤ × Bool) → ℝ) ↦ ω (p.1 + 1, p.2))
    (fun p ↦ measurable_pi_apply (p.1 + 1, p.2)) hgp (m := 0) (K := realGaussianKernel σ)
    (fun p ↦ integral_eval_gaussianProcessLaw 0 (realGaussianKernel σ) _ (p.1 + 1, p.2))
    (fun ⟨k, bp⟩ ⟨l, bq⟩ ↦ by
      rw [covariance_eval_gaussianProcessLaw]
      have hsub : (k + 1) - (l + 1) = k - l := by omega
      cases bp <;> cases bq <;> simp [realGaussianKernel, hsub])
  exact heq

/-- The two-sided shift `complexShift` preserves `complexGaussianShiftMeasure σ` for every
probability measure `σ` on `UnitAddCircle`. -/
theorem measurePreserving_complexShift (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ] :
    MeasurePreserving complexShift (complexGaussianShiftMeasure σ)
      (complexGaussianShiftMeasure σ) := by
  let P := gaussianProcessLaw 0 (realGaussianKernel σ) (isCovarianceKernel_realGaussianKernel σ)
  have he : MeasurePreserving realBoolToComplexPathEquiv P (complexGaussianShiftMeasure σ) := by
    rw [complexGaussianShiftMeasure_eq_map]; exact ⟨realBoolToComplexPathEquiv.measurable, rfl⟩
  have hsemi : Function.Semiconj realBoolToComplexPathEquiv realBoolShift complexShift :=
    fun _ ↦ funext fun _ ↦ rfl
  exact he.of_semiconj (measurePreserving_realBoolShift σ) hsemi complexShift.measurable

section WeakMixingGaussianShift

private noncomputable def expCyl (I : Finset (ℤ × Bool)) (u : I → ℝ)
    (ω : (ℤ × Bool) → ℝ) : ℂ :=
  Complex.exp (((∑ i : I, u i * ω i.1 : ℝ) : ℂ) * Complex.I)

private lemma continuous_expCyl (I : Finset (ℤ × Bool)) (u : I → ℝ) :
    Continuous (expCyl I u) := by unfold expCyl; fun_prop

private lemma norm_expCyl (I : Finset (ℤ × Bool)) (u : I → ℝ) (ω : (ℤ × Bool) → ℝ) :
    ‖expCyl I u ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private noncomputable def expCylLp (P : Measure ((ℤ × Bool) → ℝ)) [IsFiniteMeasure P]
    (I : Finset (ℤ × Bool)) (u : I → ℝ) : Lp ℂ 2 P :=
  (MemLp.of_bound (continuous_expCyl I u).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ (norm_expCyl I u ω).le)).toLp (expCyl I u)

private lemma coeFn_expCylLp (P : Measure ((ℤ × Bool) → ℝ)) [IsFiniteMeasure P]
    (I : Finset (ℤ × Bool)) (u : I → ℝ) : ⇑(expCylLp P I u) =ᵐ[P] expCyl I u :=
  MemLp.coeFn_toLp _

private lemma ae_zero_of_integral_real_expCyl_eq_zero {P : Measure ((ℤ × Bool) → ℝ)}
    [IsProbabilityMeasure P] {f : ((ℤ × Bool) → ℝ) → ℝ} (hf : Integrable f P)
    (hchar : ∀ (I : Finset (ℤ × Bool)) (u : I → ℝ),
      ∫ ω, (f ω : ℂ) * expCyl I u ω ∂P = 0) :
    f =ᵐ[P] 0 := by
  let fPos : ((ℤ × Bool) → ℝ) → ℝ := fun ω ↦ max (f ω) 0
  let fNeg : ((ℤ × Bool) → ℝ) → ℝ := fun ω ↦ max (-f ω) 0
  have hfPos_nn (ω : (ℤ × Bool) → ℝ) : 0 ≤ fPos ω := le_max_right _ _
  have hfNeg_nn (ω : (ℤ × Bool) → ℝ) : 0 ≤ fNeg ω := le_max_right _ _
  have hf_decomp (ω : (ℤ × Bool) → ℝ) : f ω = fPos ω - fNeg ω := by
    dsimp [fPos, fNeg]
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hfPos_int : Integrable fPos P := hf.pos_part
  have hfNeg_int : Integrable fNeg P := hf.neg.pos_part
  let μ₁ : Measure ((ℤ × Bool) → ℝ) := P.withDensity fun ω ↦ ENNReal.ofReal (fPos ω)
  let μ₂ : Measure ((ℤ × Bool) → ℝ) := P.withDensity fun ω ↦ ENNReal.ofReal (fNeg ω)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal hfPos_int (Eventually.of_forall hfPos_nn)) ▸
      ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal hfNeg_int (Eventually.of_forall hfNeg_nn)) ▸
      ENNReal.ofReal_ne_top)
  have hmarginals (I : Finset (ℤ × Bool)) : μ₁.map I.restrict = μ₂.map I.restrict := by
    apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
    apply Measure.ext_of_charFun; ext u
    have hrest_meas : Measurable (Finset.restrict (π := fun _ : ℤ × Bool ↦ ℝ) I) :=
      Finset.measurable_restrict I
    have hmap_char (g : ((ℤ × Bool) → ℝ) → ℝ) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P) :
        charFun (((P.withDensity fun ω ↦ ENNReal.ofReal (g ω)).map I.restrict).map
          (MeasurableEquiv.toLp 2 (I → ℝ))) u =
          ∫ ω, (g ω : ℂ) * expCyl I (WithLp.ofLp u) ω ∂P := by
      rw [Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable hrest_meas, charFun_apply,
        integral_map ((MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp hrest_meas).aemeasurable
          (by fun_prop),
        integral_withDensity_eq_integral_toReal_smul₀ hg_int.aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg_nn ω), Complex.real_smul]
      refine congrArg ((g ω : ℂ) * ·) ?_
      unfold expCyl
      exact congrArg (fun x : ℂ ↦ Complex.exp (x * Complex.I))
        (by simp [PiLp.inner_apply, Finset.restrict_def, mul_comm])
    rw [hmap_char fPos hfPos_nn hfPos_int, hmap_char fNeg hfNeg_nn hfNeg_int]
    have h1 : Integrable (fun ω ↦ (fPos ω : ℂ) * expCyl I (WithLp.ofLp u) ω) P :=
      hfPos_int.ofReal.mul_bdd (continuous_expCyl _ _).measurable.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ (norm_expCyl _ _ ω).le)
    have h2 : Integrable (fun ω ↦ (fNeg ω : ℂ) * expCyl I (WithLp.ofLp u) ω) P :=
      hfNeg_int.ofReal.mul_bdd (continuous_expCyl _ _).measurable.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ (norm_expCyl _ _ ω).le)
    have hdiff : ∫ ω, (fPos ω : ℂ) * expCyl I (WithLp.ofLp u) ω ∂P -
        ∫ ω, (fNeg ω : ℂ) * expCyl I (WithLp.ofLp u) ω ∂P =
        ∫ ω, (f ω : ℂ) * expCyl I (WithLp.ofLp u) ω ∂P := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← sub_mul, ← Complex.ofReal_sub, ← hf_decomp ω]
    exact sub_eq_zero.mp (hdiff.trans (hchar I (WithLp.ofLp u)))
  have hμ_eq : μ₁ = μ₂ :=
    IsProjectiveLimit.unique (P := fun I ↦ μ₁.map I.restrict) (fun _ ↦ rfl)
      (fun I ↦ (hmarginals I).symm)
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hfPos_int.aemeasurable.ennreal_ofReal
    hfNeg_int.aemeasurable.ennreal_ofReal).mp hμ_eq] with ω hω
  have hpos_eq_neg : fPos ω = fNeg ω := by
    have h := congrArg ENNReal.toReal hω
    rwa [ENNReal.toReal_ofReal (hfPos_nn ω), ENNReal.toReal_ofReal (hfNeg_nn ω)] at h
  rw [Pi.zero_apply, hf_decomp ω, hpos_eq_neg, sub_self]

private lemma span_expCylLp_closure_eq_top (P : Measure ((ℤ × Bool) → ℝ))
    [IsProbabilityMeasure P] :
    (Submodule.span ℂ
      {w : Lp ℂ 2 P | ∃ (I : Finset (ℤ × Bool)) (u : I → ℝ), w = expCylLp P I u}).topologicalClosure
      = ⊤ := by
  let S : Set (Lp ℂ 2 P) :=
    {w : Lp ℂ 2 P | ∃ (I : Finset (ℤ × Bool)) (u : I → ℝ), w = expCylLp P I u}
  let W : Submodule ℂ (Lp ℂ 2 P) := (Submodule.span ℂ S).topologicalClosure
  have : IsComplete (W : Set (Lp ℂ 2 P)) := (Submodule.isClosed_topologicalClosure _).isComplete
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro g hg
  have horth (I : Finset (ℤ × Bool)) (u : I → ℝ) :
      ∫ ω, conj (g ω) * expCyl I u ω ∂P = 0 := by
    have hmem : expCylLp P I u ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨I, u, rfl⟩)
    have h0 : ⟪g, expCylLp P I u⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal W g).mp hg _ hmem)
    rw [L2.inner_def] at h0; rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expCylLp P I u] with ω hω
    simp [RCLike.inner_apply, hω, mul_comm]
  have hg_int : Integrable (fun ω ↦ conj (g ω)) P := (Lp.memLp g).star.integrable one_le_two
  have hconj_exp (I : Finset (ℤ × Bool)) (u : I → ℝ) (ω : (ℤ × Bool) → ℝ) :
      conj (expCyl I (-u) ω) = expCyl I u ω := by
    unfold expCyl; rw [← Complex.exp_conj]; congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have horth_conj (I : Finset (ℤ × Bool)) (u : I → ℝ) :
      ∫ ω, g ω * expCyl I u ω ∂P = 0 := by
    have h := congrArg (starRingEnd ℂ) (horth I (-u))
    rw [← integral_conj, map_zero] at h; rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [map_mul, starRingEnd_self_apply, hconj_exp]
  have hb_int (I : Finset (ℤ × Bool)) (u : I → ℝ) :
      Integrable (fun ω ↦ conj (g ω) * expCyl I u ω) P ∧
        Integrable (fun ω ↦ g ω * expCyl I u ω) P :=
    ⟨hg_int.mul_bdd (continuous_expCyl _ _).measurable.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ (norm_expCyl _ _ ω).le),
      ((Lp.memLp g).integrable one_le_two).mul_bdd
        (continuous_expCyl _ _).measurable.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ (norm_expCyl _ _ ω).le)⟩
  have hre_char (I : Finset (ℤ × Bool)) (u : I → ℝ) :
      ∫ ω, ((conj (g ω)).re : ℂ) * expCyl I u ω ∂P = 0 := by
    obtain ⟨h1, h2⟩ := hb_int I u
    have hsum : ∫ ω, ((conj (g ω)).re : ℂ) * expCyl I u ω ∂P =
        2⁻¹ * (∫ ω, conj (g ω) * expCyl I u ω ∂P + ∫ ω, g ω * expCyl I u ω ∂P) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have halg (w : ℂ) : ((conj w).re : ℂ) = 2⁻¹ * (conj w + w) := by
        apply Complex.ext
        · simp [Complex.add_re]; ring
        · simp [Complex.add_im]
      rw [halg (g ω)]; ring
    rw [hsum, horth, horth_conj]; simp
  have him_char (I : Finset (ℤ × Bool)) (u : I → ℝ) :
      ∫ ω, ((conj (g ω)).im : ℂ) * expCyl I u ω ∂P = 0 := by
    obtain ⟨h1, h2⟩ := hb_int I u
    have hdiff : ∫ ω, ((conj (g ω)).im : ℂ) * expCyl I u ω ∂P =
        (-2⁻¹ * Complex.I) * (∫ ω, conj (g ω) * expCyl I u ω ∂P - ∫ ω, g ω * expCyl I u ω ∂P) := by
      rw [← integral_sub h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have halg (w : ℂ) : ((conj w).im : ℂ) = (-2⁻¹ * Complex.I) * (conj w - w) := by
        apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
        ring
      rw [halg (g ω)]; ring
    rw [hdiff, horth, horth_conj]; simp
  have hre_ae := ae_zero_of_integral_real_expCyl_eq_zero
    (Complex.reCLM.integrable_comp hg_int) hre_char
  have him_ae := ae_zero_of_integral_real_expCyl_eq_zero
    (Complex.imCLM.integrable_comp hg_int) him_char
  refine Lp.ext ?_
  filter_upwards [hre_ae, him_ae, Lp.coeFn_zero ℂ 2 P] with ω hre0 him0 hz0
  rw [hz0, Pi.zero_apply]
  have hconj0 : conj (g ω) = 0 := Complex.ext (by simpa using hre0) (by simpa using him0)
  simpa using congrArg (starRingEnd ℂ) hconj0

private lemma abs_exp_sub_one_le_of_abs_le {x M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    |Real.exp x - 1| ≤ Real.exp M * |x| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0)), abs_of_nonneg hx0]
    have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at h2
    nlinarith [Real.exp_le_exp.mpr ((le_abs_self x).trans hx)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0)), abs_of_nonpos hx0]
    nlinarith [Real.add_one_le_exp x, Real.one_le_exp hM]

private lemma integral_cexp_gaussian_linear {P : Measure ((ℤ × Bool) → ℝ)}
    {X : ((ℤ × Bool) → ℝ) → ℝ} (hX : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0) :
    ∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P = Complex.exp (-(Var[X; P] : ℂ) / 2) := by
  have hchar := hX.charFun_map_eq 1
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)] at hchar
  simpa [hm, zero_sub, neg_div] using hchar

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- When the spectral probability measure `σ` on `UnitAddCircle` has no atoms, the two-sided
complex Gaussian shift `(ℤ → ℂ, complexGaussianShiftMeasure σ, complexShift)` is weakly mixing. -/
theorem isWeaklyMixing_complexShift (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ]
    [NullSingletonClass σ] :
    IsWeaklyMixing complexShift (complexGaussianShiftMeasure σ) := by
  let K := realGaussianKernel σ
  have hK := isCovarianceKernel_realGaussianKernel σ
  let P := gaussianProcessLaw 0 K hK
  have hS : MeasurePreserving realBoolShift P P := measurePreserving_realBoolShift σ
  have he : MeasurePreserving realBoolToComplexPathEquiv P (complexGaussianShiftMeasure σ) := by
    rw [complexGaussianShiftMeasure_eq_map]; exact ⟨realBoolToComplexPathEquiv.measurable, rfl⟩
  have hsemi : Function.Semiconj realBoolToComplexPathEquiv realBoolShift complexShift :=
    fun _ ↦ funext fun _ ↦ rfl
  refine he.isWeaklyMixing_of_semiconj ?_ complexShift.measurable hsemi
  refine isWeaklyMixing_of_span_dense_lp hS (span_expCylLp_closure_eq_top P) ?_
  rintro _ ⟨I, u, rfl⟩ _ ⟨J, v, rfl⟩
  let u' : I → ℝ := -u
  let linForm (F : Finset (ℤ × Bool)) (w : F → ℝ) (ω : (ℤ × Bool) → ℝ) : ℝ :=
    ∑ i : F, w i * ω i.1
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hlin_gauss (F : Finset (ℤ × Bool)) (w : F → ℝ) : HasGaussianLaw (linForm F w) P := by
    let L : (F → ℝ) →L[ℝ] ℝ := ∑ i : F, w i • ContinuousLinearMap.proj i
    have heq : linForm F w = L ∘ F.restrict := by ext ω; simp [linForm, L, Finset.restrict_def]
    rw [heq]; exact (hgp.hasGaussianLaw F).map L
  have hlin_meas (F : Finset (ℤ × Bool)) (w : F → ℝ) : Measurable (linForm F w) := by
    dsimp [linForm]; fun_prop
  have hlin_mean (F : Finset (ℤ × Bool)) (w : F → ℝ) : ∫ ω, linForm F w ω ∂P = 0 := by
    dsimp [linForm]
    rw [integral_finsetSum _ fun (i : F) _ ↦
      (hgp.hasGaussianLaw_eval i.1).integrable.const_mul (w i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_eval_gaussianProcessLaw, Pi.zero_apply, mul_zero]
  let A : ((ℤ × Bool) → ℝ) → ℝ := linForm I u'
  let B (n : ℕ) : ((ℤ × Bool) → ℝ) → ℝ := fun ω ↦ ∑ j : J, v j * ω (j.1.1 + n, j.1.2)
  have hB_comp (n : ℕ) : B n = linForm J v ∘ realBoolShift^[n] := by
    ext ω; simp [B, linForm, realBoolShift_iterate_apply]
  have hAB_gauss (n : ℕ) : HasGaussianLaw (fun ω ↦ A ω + B n ω) P := by
    classical
    let sh : ℤ × Bool → ℤ × Bool := fun p ↦ (p.1 + n, p.2)
    let F : Finset (ℤ × Bool) := I ∪ J.image sh
    let L : (F → ℝ) →L[ℝ] ℝ :=
      (∑ i : I, u' i • ContinuousLinearMap.proj ⟨i.1, Finset.mem_union_left _ i.2⟩) +
        (∑ j : J, v j • ContinuousLinearMap.proj
          ⟨sh j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem sh j.2)⟩)
    have heq : (fun ω ↦ A ω + B n ω) = L ∘ F.restrict := by
      ext ω; simp [A, B, linForm, L, sh, Finset.restrict_def]
    rw [heq]; exact (hgp.hasGaussianLaw F).map L
  have hB_mean (n : ℕ) : ∫ ω, B n ω ∂P = 0 := by
    rw [hB_comp n, Function.comp_def,
      ← integral_map (hS.iterate n).measurable.aemeasurable (hlin_meas J v).aestronglyMeasurable,
      (hS.iterate n).map_eq, hlin_mean J v]
  have hB_var (n : ℕ) : Var[B n; P] = Var[linForm J v; P] := by
    rw [hB_comp n, ← variance_map (hlin_meas J v).aemeasurable
      (hS.iterate n).measurable.aemeasurable, (hS.iterate n).map_eq]
  have hB_memLp (n : ℕ) : MemLp (B n) 2 P := by
    rw [hB_comp n]; exact (hlin_gauss J v).memLp_two.comp_measurePreserving (hS.iterate n)
  have hcov_AB (n : ℕ) :
      cov[A, B n; P] = ∑ i : I, ∑ j : J, u' i * v j * K i.1 (j.1.1 + n, j.1.2) := by
    have hcs := covariance_fun_sum_fun_sum
      (X := fun i : I ↦ fun ω ↦ u' i * ω i.1)
      (Y := fun j : J ↦ fun ω ↦ v j * ω (j.1.1 + n, j.1.2))
      (μ := P)
      (fun i ↦ (hgp.hasGaussianLaw_eval i.1).memLp_two.const_mul (u' i))
      (fun j ↦ (hgp.hasGaussianLaw_eval (j.1.1 + n, j.1.2)).memLp_two.const_mul (v j))
    dsimp only [A, B, linForm]
    rw [hcs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_gaussianProcessLaw]; ring
  have hdefect_eq (n : ℕ) :
      lpKoopmanDefect hS (expCylLp P I u) (expCylLp P J v) n =
        (∫ ω, expCyl I u' ω ∂P) * (∫ ω, expCyl J v ω ∂P) *
          (Complex.exp (-(cov[A, B n; P] : ℂ)) - 1) := by
    rw [lpKoopmanDefect_def]
    have hu_int : conj (∫ ω, (expCylLp P I u) ω ∂P) = ∫ ω, expCyl I u' ω ∂P := by
      rw [integral_congr_ae (coeFn_expCylLp P I u), ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [expCyl, u']; rw [← Complex.exp_conj]; congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hv_int : ∫ ω, (expCylLp P J v) ω ∂P = ∫ ω, expCyl J v ω ∂P :=
      integral_congr_ae (coeFn_expCylLp P J v)
    have hinner :
        ⟪expCylLp P I u, (Lp.compMeasurePreserving realBoolShift hS)^[n] (expCylLp P J v)⟫_ℂ =
          ∫ ω, Complex.exp (((A ω + B n ω : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [L2.inner_def, Lp.compMeasurePreserving_iterate hS n]
      have hiter_ae :
          ⇑(Lp.compMeasurePreserving (realBoolShift^[n]) (hS.iterate n) (expCylLp P J v)) =ᵐ[P]
            expCyl J v ∘ realBoolShift^[n] :=
        (Lp.coeFn_compMeasurePreserving _ (hS.iterate n)).trans
          ((hS.iterate n).quasiMeasurePreserving.ae_eq_comp (coeFn_expCylLp P J v))
      refine integral_congr_ae ?_
      filter_upwards [coeFn_expCylLp P I u, hiter_ae] with ω huω hvω
      simp only [RCLike.inner_apply, huω, hvω, Function.comp_apply]
      have hconj_u : conj (expCyl I u ω) = expCyl I u' ω := by
        dsimp only [expCyl, u']; rw [← Complex.exp_conj]; congr 1
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [mul_comm, hconj_u]
      dsimp only [expCyl, A, B, linForm]
      simp_rw [realBoolShift_iterate_apply]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hEA : ∫ ω, expCyl I u' ω ∂P = Complex.exp (-(Var[A; P] : ℂ) / 2) :=
      integral_cexp_gaussian_linear (hlin_gauss I u') (hlin_mean I u')
    have hEB : ∫ ω, expCyl J v ω ∂P = Complex.exp (-(Var[linForm J v; P] : ℂ) / 2) :=
      integral_cexp_gaussian_linear (hlin_gauss J v) (hlin_mean J v)
    have hEAB : ∫ ω, Complex.exp (((A ω + B n ω : ℝ) : ℂ) * Complex.I) ∂P =
        Complex.exp (-(Var[fun ω ↦ A ω + B n ω; P] : ℂ) / 2) :=
      integral_cexp_gaussian_linear (hAB_gauss n) (by
        rw [integral_add (hlin_gauss I u').integrable ((hB_memLp n).integrable one_le_two),
          hlin_mean I u', hB_mean n, add_zero])
    rw [hu_int, hv_int, hinner, hEA, hEB, hEAB]
    have hvar_add : Var[fun ω ↦ A ω + B n ω; P] =
        Var[A; P] + Var[linForm J v; P] + 2 * cov[A, B n; P] := by
      have hv := variance_add (hlin_gauss I u').memLp_two (hB_memLp n)
      change Var[fun ω ↦ A ω + B n ω; P] = Var[A; P] + 2 * cov[A, B n; P] + Var[B n; P] at hv
      rw [hv, hB_var n]; ring
    rw [hvar_add]
    have hexp_split :
        Complex.exp (-((Var[A; P] + Var[linForm J v; P] + 2 * cov[A, B n; P] : ℝ) : ℂ) / 2) =
          Complex.exp (-(Var[A; P] : ℂ) / 2) * Complex.exp (-(Var[linForm J v; P] : ℂ) / 2) *
            Complex.exp (-(cov[A, B n; P] : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]; ring
  let M : ℝ := ∑ i : I, ∑ j : J, |u' i| * |v j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hK_le (p q : ℤ × Bool) : |K p q| ≤ ‖circleFourierCoeff σ (p.1 - q.1)‖ := by
    rcases p with ⟨k, bp⟩; rcases q with ⟨l, bq⟩
    have hre := Complex.abs_re_le_norm (circleFourierCoeff σ (k - l))
    have him := Complex.abs_im_le_norm (circleFourierCoeff σ (k - l))
    have hnn := norm_nonneg (circleFourierCoeff σ (k - l))
    cases bp <;> cases bq <;> dsimp [K, realGaussianKernel]
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    · rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcov_bd (n : ℕ) : |-cov[A, B n; P]| ≤ M := by
    rw [abs_neg, hcov_AB n]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((hK_le _ _).trans (norm_circleFourierCoeff_le_one σ _))
  have hterm_bd (n : ℕ) :
      ‖lpKoopmanDefect hS (expCylLp P I u) (expCylLp P J v) n‖ ≤
        Real.exp M * ∑ i : I, ∑ j : J,
          |u' i| * |v j| * ‖circleFourierCoeff σ ((i.1.1 - j.1.1) - n)‖ := by
    rw [hdefect_eq n, norm_mul, norm_mul]
    have hint1 : ‖∫ ω, expCyl I u' ω ∂P‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_expCyl]; simp)
    have hint2 : ‖∫ ω, expCyl J v ω ∂P‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_expCyl]; simp)
    have hprod_le : ‖∫ ω, expCyl I u' ω ∂P‖ * ‖∫ ω, expCyl J v ω ∂P‖ ≤ 1 :=
      (mul_le_mul hint1 hint2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hexp_norm :
        ‖Complex.exp (-(cov[A, B n; P] : ℂ)) - 1‖ = |Real.exp (-cov[A, B n; P]) - 1| := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖∫ ω, expCyl I u' ω ∂P‖ * ‖∫ ω, expCyl J v ω ∂P‖ *
          ‖Complex.exp (-(cov[A, B n; P] : ℂ)) - 1‖
          ≤ 1 * ‖Complex.exp (-(cov[A, B n; P] : ℂ)) - 1‖ :=
            mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      _ = |Real.exp (-cov[A, B n; P]) - 1| := by rw [one_mul, hexp_norm]
      _ ≤ Real.exp M * |-cov[A, B n; P]| := abs_exp_sub_one_le_of_abs_le hM_nn (hcov_bd n)
      _ ≤ Real.exp M * ∑ i : I, ∑ j : J,
            |u' i| * |v j| * ‖circleFourierCoeff σ ((i.1.1 - j.1.1) - n)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos M).le
            rw [abs_neg, hcov_AB n]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [show i.1.1 - (j.1.1 + (n : ℤ)) = (i.1.1 - j.1.1) - n by omega] using
              hK_le i.1 (j.1.1 + n, j.1.2)
  have hrhs_tendsto : Tendsto
      (fun N : ℕ ↦ Real.exp M * ∑ i : I, ∑ j : J, |u' i| * |v j| *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ ((i.1.1 - j.1.1) - n)‖))
      atTop (𝓝 0) := by
    have hsum_ij : Tendsto
        (fun N : ℕ ↦ ∑ i : I, ∑ j : J, |u' i| * |v j| *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ ((i.1.1 - j.1.1) - n)‖))
        atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun i _ ↦ tendsto_sum_zero Finset.univ fun j _ ↦ by
        simpa only [mul_zero] using
          (tendsto_cesaro_norm_circleFourierCoeff_sub σ (i.1.1 - j.1.1)).const_mul
            (|u' i| * |v j|)
    simpa only [mul_zero] using hsum_ij.const_mul (Real.exp M)
  change Tendsto _ atTop (𝓝 0)
  refine squeeze_zero
    (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) hrhs_tendsto
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm_bd n)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹ (Real.exp M), mul_assoc]
  congr 1; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end WeakMixingGaussianShift

/-- **Existence and properties of the complex Gaussian shift**: for every Borel probability measure
`σ` on `UnitAddCircle`, there exists an atomless Borel probability measure `γ` on `ℤ → ℂ` whose
coordinates are standard complex Gaussians with `E[Z_k conj(Z_l)] = circleFourierCoeff σ (k - l)`
and `E[Z_k Z_l] = 0`, preserved by `complexShift`, and weakly mixing whenever `σ` has no atoms. -/
theorem exists_complexGaussianShift (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ] :
    ∃ γ : Measure (ℤ → ℂ),
      IsProbabilityMeasure γ ∧
      NullSingletonClass γ ∧
      (∀ k : ℤ, IsStdComplexGaussian (fun z : ℤ → ℂ ↦ z k) γ) ∧
      (∀ k l : ℤ, ∫ z, z k * conj (z l) ∂γ = circleFourierCoeff σ (k - l)) ∧
      (∀ k l : ℤ, ∫ z, z k * z l ∂γ = 0) ∧
      MeasurePreserving complexShift γ γ ∧
      (NullSingletonClass σ → IsWeaklyMixing complexShift γ) :=
  ⟨complexGaussianShiftMeasure σ, inferInstance, inferInstance,
    isStdComplexGaussian_coord σ,
    integral_coord_mul_conj_complexGaussianShiftMeasure σ,
    integral_coord_mul_coord_complexGaussianShiftMeasure σ,
    measurePreserving_complexShift σ,
    fun _ ↦ isWeaklyMixing_complexShift σ⟩

/-! ### 2. Summable Fourier-error Gaussian non-recurrence criterion -/

/-- Radius parameter `a = δ / 8` used in the disk around `1 : ℂ` for the Gaussian non-recurrence
criterion. -/
noncomputable def gaussianConstA (δ : ℝ) : ℝ := δ / 8

/-- Definitional unfolding of `gaussianConstA`. -/
theorem gaussianConstA_def (δ : ℝ) : gaussianConstA δ = δ / 8 := by rfl

/-- Positivity of `gaussianConstA δ` when `0 < δ`. -/
theorem gaussianConstA_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gaussianConstA δ := by
  dsimp [gaussianConstA]; positivity

/-- Gaussian disk lower-bound constant `c_δ = (δ / 8) ^ 2 * exp (-(1 + δ / 8) ^ 2)`. -/
noncomputable def gaussianConstC (δ : ℝ) : ℝ :=
  (δ / 8) ^ 2 * Real.exp (-(1 + δ / 8) ^ 2)

/-- Definitional unfolding of `gaussianConstC`. -/
theorem gaussianConstC_def (δ : ℝ) :
    gaussianConstC δ = (δ / 8) ^ 2 * Real.exp (-(1 + δ / 8) ^ 2) := by rfl

/-- Positivity of `gaussianConstC δ` when `0 < δ`. -/
theorem gaussianConstC_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gaussianConstC δ := by
  dsimp [gaussianConstC]; positivity

/-- **Gaussian non-recurrence criterion (`ℝ≥0∞` `tsum` form)**: if a unit-modulus complex number
`ζ` separates `ζ ^ r` from `1` by at least `δ > 0` for all `r ∈ Q`, and `ν` is an atomless
probability measure on `UnitAddCircle` with
`∑' r : Q, ENNReal.ofReal (∫ t, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν) <`
`ENNReal.ofReal (δ ^ 2 * gaussianConstC δ / 8)`, then translating `ν` produces an atomless
probability measure `σ` on `UnitAddCircle` and a measurable set `A ⊆ ℤ → ℂ` with
`complexGaussianShiftMeasure σ A > ENNReal.ofReal (gaussianConstC δ / 2)` and
`A ∩ (⇑complexShift)^[r] ⁻¹' A = ∅` for every `r ∈ Q`.
(Holds for any `Q : Set ℕ`; note `0 ∉ Q` follows automatically from `0 < δ` and `δ ≤ ‖ζ ^ r - 1‖`.)
-/
theorem exists_complexGaussianShift_nonRecurrence_of_tsum_lt {Q : Set ℕ} {ζ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hζ : ‖ζ‖ = 1) (hsep : ∀ r ∈ Q, δ ≤ ‖ζ ^ r - 1‖)
    (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsum : ∑' r : Q, ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν) <
      ENNReal.ofReal (δ ^ 2 * gaussianConstC δ / 8)) :
    ∃ (σ : Measure UnitAddCircle) (A : Set (ℤ → ℂ)),
      IsProbabilityMeasure σ ∧
      NullSingletonClass σ ∧
      MeasurableSet A ∧
      ENNReal.ofReal (gaussianConstC δ / 2) < complexGaussianShiftMeasure σ A ∧
      gaussianConstC δ / 2 < (complexGaussianShiftMeasure σ).real A ∧
      ∀ r ∈ Q, A ∩ (⇑complexShift)^[r] ⁻¹' A = ∅ := by
  let ζc : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩
  let α : UnitAddCircle := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm ζc
  have htoCircle_α : (AddCircle.toCircle α : ℂ) = ζ := by
    have h := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).apply_symm_apply ζc
    rw [AddCircle.homeomorphCircle_apply] at h; exact congrArg Subtype.val h
  have hfourier_α (r : ℕ) : fourier (r : ℤ) α = ζ ^ r := by
    rw [fourier_natCast_eq_pow, fourier_one, htoCircle_α]
  let σ : Measure UnitAddCircle := ν.map (· + α)
  have hσ_prob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const α).aemeasurable).mpr inferInstance
  have hσ_noAtoms : NullSingletonClass σ := ⟨fun x ↦ by
    dsimp [σ]
    rw [Measure.map_apply (measurable_add_const α) (measurableSet_singleton x),
      show (· + α) ⁻¹' {x} = {x - α} from by
        ext y; exact ⟨fun hy ↦ eq_sub_of_add_eq (mem_singleton_iff.mp hy), fun hy ↦
          mem_singleton_iff.mpr (by dsimp only; rw [mem_singleton_iff.mp hy, sub_add_cancel])⟩,
      measure_singleton]⟩
  let μ := complexGaussianShiftMeasure σ
  let a : ℝ := gaussianConstA δ
  let C : Set (ℤ → ℂ) := {z | ‖z 0 - 1‖ < a}
  have hC_meas : MeasurableSet C :=
    (isOpen_lt ((continuous_apply (0 : ℤ)).sub continuous_const).norm
      continuous_const).measurableSet
  have hμC : ENNReal.ofReal (gaussianConstC δ) ≤ μ C := by
    simpa [μ, C, a, gaussianConstA, gaussianConstC] using
      (isStdComplexGaussian_coord σ 0).measure_ball_one_ge (gaussianConstA_pos hδ)
  have hdiff_L2 (r : ℕ) :
      ∫ z, ‖z (r : ℤ) - ζ ^ r * z 0‖ ^ 2 ∂μ =
        ∫ t : UnitAddCircle, ‖fourier (r : ℤ) t - 1‖ ^ 2 ∂ν := by
    have hZr := isStdComplexGaussian_coord σ (r : ℤ)
    have hZ0 := isStdComplexGaussian_coord σ 0
    have hexp_z (z : ℤ → ℂ) :
        ‖z (r : ℤ) - ζ ^ r * z 0‖ ^ 2 =
          (‖z (r : ℤ)‖ ^ 2 + ‖z 0‖ ^ 2) - 2 * (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re := by
      have hns (w : ℂ) : ‖w‖ ^ 2 = (w * conj w).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hns, hns (z (r : ℤ)), hns (z 0)]
      have hmid : ((ζ ^ r * z 0) * conj (z (r : ℤ))).re =
          (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Complex.conj_re ((ζ ^ r * z 0) * conj (z (r : ℤ)))).symm
      have hlast : ((ζ ^ r * z 0) * conj (ζ ^ r * z 0)).re = (z 0 * conj (z 0)).re := by
        rw [map_mul, show (ζ ^ r * z 0) * (conj (ζ ^ r) * conj (z 0)) =
            (ζ ^ r * conj (ζ ^ r)) * (z 0 * conj (z 0)) by ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ]
        norm_num
      have halg : (z (r : ℤ) - ζ ^ r * z 0) * conj (z (r : ℤ) - ζ ^ r * z 0) =
          z (r : ℤ) * conj (z (r : ℤ)) - z (r : ℤ) * conj (ζ ^ r * z 0) -
            (ζ ^ r * z 0) * conj (z (r : ℤ)) + (ζ ^ r * z 0) * conj (ζ ^ r * z 0) := by
        rw [map_sub]; ring
      have hmid2 : (z (r : ℤ) * conj (ζ ^ r * z 0)).re =
          (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re := by
        rw [map_mul]; ring_nf
      rw [halg, Complex.add_re, Complex.sub_re, Complex.sub_re, hmid, hmid2, hlast]; ring
    have hint_r : Integrable (fun z : ℤ → ℂ ↦ ‖z (r : ℤ)‖ ^ 2) μ :=
      hZr.memLp_two.norm.integrable_sq
    have hint_0 : Integrable (fun z : ℤ → ℂ ↦ ‖z 0‖ ^ 2) μ :=
      hZ0.memLp_two.norm.integrable_sq
    have hint_cross_c : Integrable (fun z : ℤ → ℂ ↦ conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))) μ :=
      (hZr.memLp_two.integrable_mul hZ0.memLp_two.star).const_mul (conj (ζ ^ r))
    have hint_cross : Integrable
        (fun z : ℤ → ℂ ↦ (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re) μ :=
      Complex.reCLM.integrable_comp hint_cross_c
    simp_rw [hexp_z]
    rw [integral_sub (f := fun z ↦ ‖z (r : ℤ)‖ ^ 2 + ‖z 0‖ ^ 2) (hint_r.add hint_0)
        (hint_cross.const_mul 2),
      integral_add hint_r hint_0, integral_const_mul, hZr.integral_norm_sq_eq_one,
      hZ0.integral_norm_sq_eq_one]
    have hcross_eq : ∫ z, (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re ∂μ =
        (circleFourierCoeff ν (r : ℤ)).re := by
      have hre_comm : ∫ z, (conj (ζ ^ r) * (z (r : ℤ) * conj (z 0))).re ∂μ =
          (∫ z, conj (ζ ^ r) * (z (r : ℤ) * conj (z 0)) ∂μ).re :=
        Complex.reCLM.integral_comp_comm hint_cross_c
      rw [hre_comm, integral_const_mul, integral_coord_mul_conj_complexGaussianShiftMeasure,
        sub_zero, circleFourierCoeff_map_add_right, hfourier_α r, ← mul_assoc,
        mul_comm (conj (ζ ^ r)), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ]
      norm_num
    rw [hcross_eq]
    have hexp_t (t : UnitAddCircle) :
        ‖fourier (r : ℤ) t - 1‖ ^ 2 = 2 - 2 * (fourier (r : ℤ) t).re := by
      have h1 : ‖fourier (r : ℤ) t - 1‖ ^ 2 =
          ((fourier (r : ℤ) t - 1) * conj (fourier (r : ℤ) t - 1)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h2 : (fourier (r : ℤ) t * conj (fourier (r : ℤ) t)).re = 1 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hn1 : ‖fourier (r : ℤ) t‖ = 1 := Circle.norm_coe _
        rw [hn1, one_pow]
      rw [h1]
      simp only [map_sub, map_one, sub_mul, mul_sub, mul_one, one_mul, Complex.sub_re,
        Complex.conj_re, Complex.one_re, h2]
      ring
    simp_rw [hexp_t]
    have hf_int : Integrable (fourier (r : ℤ)) ν :=
      (fourier (r : ℤ)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_fn_int : Integrable (fun t : UnitAddCircle ↦ (fourier (r : ℤ) t).re) ν :=
      Complex.reCLM.integrable_comp hf_int
    have hre_nu : ∫ t, (fourier (r : ℤ) t).re ∂ν = (circleFourierCoeff ν (r : ℤ)).re :=
      Complex.reCLM.integral_comp_comm hf_int
    rw [integral_sub (integrable_const 2) (hre_fn_int.const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hre_nu]
    ring
  have hmarkov (r : ℕ) (hr : r ∈ Q) :
      μ (C ∩ (⇑complexShift)^[r] ⁻¹' C) ≤
        ENNReal.ofReal (4 / δ ^ 2) *
          ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r : ℤ) t - 1‖ ^ 2 ∂ν) := by
    have hsub : C ∩ (⇑complexShift)^[r] ⁻¹' C ⊆
        {z : ℤ → ℂ | ENNReal.ofReal (δ ^ 2 / 4) ≤
          ENNReal.ofReal (‖z (r : ℤ) - ζ ^ r * z 0‖ ^ 2)} := by
      intro z ⟨hz0, hzr⟩
      change ‖z 0 - 1‖ < a at hz0
      have hzr' : ‖z (r : ℤ) - 1‖ < a := by simpa [C] using hzr
      have htri : ‖ζ ^ r - 1‖ ≤
          ‖z (r : ℤ) - 1‖ + ‖z (r : ℤ) - ζ ^ r * z 0‖ + ‖z 0 - 1‖ := by
        rw [show ζ ^ r - 1 = (z (r : ℤ) - 1) - (z (r : ℤ) - ζ ^ r * z 0) - ζ ^ r * (z 0 - 1)
          by ring]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow, hζ, one_pow, one_mul]
        linarith [norm_sub_le (z (r : ℤ) - 1) (z (r : ℤ) - ζ ^ r * z 0)]
      have hgt : δ / 2 < ‖z (r : ℤ) - ζ ^ r * z 0‖ := by
        dsimp [a, gaussianConstA] at hz0 hzr'; linarith [hsep r hr]
      have hsq : δ ^ 2 / 4 ≤ ‖z (r : ℤ) - ζ ^ r * z 0‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ / 2) hgt.le 2]
      exact ENNReal.ofReal_le_ofReal hsq
    let g : (ℤ → ℂ) → ℝ := fun z ↦ ‖z (r : ℤ) - ζ ^ r * z 0‖ ^ 2
    have hg_meas : Measurable g := by dsimp [g]; fun_prop
    have hg_int : Integrable g μ :=
      (((isStdComplexGaussian_coord σ (r : ℤ)).memLp_two.sub
        ((isStdComplexGaussian_coord σ 0).memLp_two.const_smul (ζ ^ r))).norm).integrable_sq
    have hm := mul_meas_ge_le_lintegral (μ := μ) hg_meas.ennreal_ofReal
      (ENNReal.ofReal (δ ^ 2 / 4))
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      hdiff_L2 r] at hm
    have hc_ne0 : ENNReal.ofReal (δ ^ 2 / 4) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    calc
      μ (C ∩ (⇑complexShift)^[r] ⁻¹' C)
          ≤ μ {z | ENNReal.ofReal (δ ^ 2 / 4) ≤ ENNReal.ofReal (g z)} := measure_mono hsub
      _ = (ENNReal.ofReal (δ ^ 2 / 4))⁻¹ *
            (ENNReal.ofReal (δ ^ 2 / 4) *
              μ {z | ENNReal.ofReal (δ ^ 2 / 4) ≤ ENNReal.ofReal (g z)}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (4 / δ ^ 2) *
            ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r : ℤ) t - 1‖ ^ 2 ∂ν) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
            exact mul_le_mul_of_nonneg_left hm zero_le
  let A : Set (ℤ → ℂ) := C \ ⋃ r : Q, (⇑complexShift)^[r.1] ⁻¹' C
  have hA_meas : MeasurableSet A :=
    hC_meas.diff (MeasurableSet.iUnion fun r : Q ↦ (complexShift.measurable.iterate r.1) hC_meas)
  have hC_sub : C ⊆ A ∪ ⋃ r : Q, (C ∩ (⇑complexShift)^[r.1] ⁻¹' C) := fun z hz ↦ by
    by_cases hmem : z ∈ ⋃ r : Q, (⇑complexShift)^[r.1] ⁻¹' C
    · rcases mem_iUnion.mp hmem with ⟨r, hr⟩
      exact Or.inr (mem_iUnion.mpr ⟨r, hz, hr⟩)
    · exact Or.inl ⟨hz, hmem⟩
  have htsum_lt : ∑' r : Q, μ (C ∩ (⇑complexShift)^[r.1] ⁻¹' C) <
      ENNReal.ofReal (gaussianConstC δ / 2) := by
    calc
      ∑' r : Q, μ (C ∩ (⇑complexShift)^[r.1] ⁻¹' C)
          ≤ ∑' r : Q, ENNReal.ofReal (4 / δ ^ 2) *
              ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν) :=
            tsum_le_tsum fun r ↦ hmarkov r.1 r.2
      _ = ENNReal.ofReal (4 / δ ^ 2) *
            ∑' r : Q, ENNReal.ofReal (∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν) :=
            ENNReal.tsum_mul_left
      _ < ENNReal.ofReal (4 / δ ^ 2) * ENNReal.ofReal (δ ^ 2 * gaussianConstC δ / 8) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
              ENNReal.ofReal_ne_top hsum
      _ = ENNReal.ofReal (gaussianConstC δ / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hδ.ne']; ring
  have hC_le : μ C ≤ μ A + ∑' r : Q, μ (C ∩ (⇑complexShift)^[r.1] ⁻¹' C) :=
    (measure_mono hC_sub).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
  have hc_pos : 0 < gaussianConstC δ := gaussianConstC_pos hδ
  have hμA_gt : ENNReal.ofReal (gaussianConstC δ / 2) < μ A := by
    by_contra! hle
    have hlt : μ C < ENNReal.ofReal (gaussianConstC δ) := by
      calc
        μ C ≤ μ A + ∑' r : Q, μ (C ∩ (⇑complexShift)^[r.1] ⁻¹' C) := hC_le
        _ < ENNReal.ofReal (gaussianConstC δ / 2) + ENNReal.ofReal (gaussianConstC δ / 2) :=
              ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ A) hle htsum_lt
        _ = ENNReal.ofReal (gaussianConstC δ) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact not_lt_of_ge hμC hlt
  have hμA_real_gt : gaussianConstC δ / 2 < μ.real A := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ A)).mpr hμA_gt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  refine ⟨σ, A, hσ_prob, hσ_noAtoms, hA_meas, hμA_gt, hμA_real_gt, fun r hr ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzA, hzrA⟩
  exact hzA.2 (mem_iUnion.mpr ⟨⟨r, hr⟩, hzrA.1⟩)

/-- **Gaussian non-recurrence criterion (real `Summable` form)**: under summability of the squared
Fourier-error integrals over `Q` with real sum `< δ ^ 2 * gaussianConstC δ / 8`, there exist an
atomless probability measure `σ` on `UnitAddCircle` and a measurable set `A ⊆ ℤ → ℂ` with
`complexGaussianShiftMeasure σ A > ENNReal.ofReal (gaussianConstC δ / 2)` and zero returns along
`Q`. -/
theorem exists_complexGaussianShift_nonRecurrence_of_summable {Q : Set ℕ} {ζ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hζ : ‖ζ‖ = 1) (hsep : ∀ r ∈ Q, δ ≤ ‖ζ ^ r - 1‖)
    (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsum_ble : Summable (fun r : Q ↦ ∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν))
    (hsum : ∑' r : Q, ∫ t : UnitAddCircle, ‖fourier (r.1 : ℤ) t - 1‖ ^ 2 ∂ν <
      δ ^ 2 * gaussianConstC δ / 8) :
    ∃ (σ : Measure UnitAddCircle) (A : Set (ℤ → ℂ)),
      IsProbabilityMeasure σ ∧
      NullSingletonClass σ ∧
      MeasurableSet A ∧
      ENNReal.ofReal (gaussianConstC δ / 2) < complexGaussianShiftMeasure σ A ∧
      gaussianConstC δ / 2 < (complexGaussianShiftMeasure σ).real A ∧
      ∀ r ∈ Q, A ∩ (⇑complexShift)^[r] ⁻¹' A = ∅ := by
  have hc := gaussianConstC_pos hδ
  refine exists_complexGaussianShift_nonRecurrence_of_tsum_lt hδ hζ hsep ν ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r : Q ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_ble]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsum

/-! ### 3. Finite products of weakly mixing systems and finite return-time sets -/

/-- Coordinatewise product measurable equivalence `(x ↦ fun j ↦ T j (x j))` on `∀ j : Fin l, X j`.
-/
def finProdShift {l : ℕ} {X : Fin l → Type*} [∀ j, MeasurableSpace (X j)]
    (T : ∀ j, X j ≃ᵐ X j) : (∀ j, X j) ≃ᵐ (∀ j, X j) :=
  MeasurableEquiv.piCongrRight T

/-- Definitional unfolding of `finProdShift`. -/
theorem finProdShift_def {l : ℕ} {X : Fin l → Type*} [∀ j, MeasurableSpace (X j)]
    (T : ∀ j, X j ≃ᵐ X j) : finProdShift T = MeasurableEquiv.piCongrRight T := by rfl

/-- Coordinatewise evaluation of `finProdShift`. -/
@[simp, grind =]
theorem finProdShift_apply {l : ℕ} {X : Fin l → Type*} [∀ j, MeasurableSpace (X j)]
    (T : ∀ j, X j ≃ᵐ X j) (x : ∀ j, X j) (j : Fin l) : finProdShift T x j = T j (x j) := by rfl

/-- Coordinatewise evaluation of the `n`-th iterate of `finProdShift`. -/
@[simp]
theorem finProdShift_iterate_apply {l : ℕ} {X : Fin l → Type*} [∀ j, MeasurableSpace (X j)]
    (T : ∀ j, X j ≃ᵐ X j) (n : ℕ) (x : ∀ j, X j) (j : Fin l) :
    (⇑(finProdShift T))^[n] x j = (⇑(T j))^[n] (x j) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', finProdShift_apply, ih, Function.iterate_succ_apply']

/-- **Finite product of weakly mixing non-recurrent systems**: the finite product of `l` invertible
weakly mixing probability-preserving systems `(X j, μ j, T j)` is probability-preserving, weakly
mixing (and atomless when `1 ≤ l` and each `μ j` has no atoms), and if `A j` has positive measure
with no returns along `Q j`, then `Set.univ.pi A` is measurable of positive product measure with no
returns along `⋃ j, Q j`. -/
theorem product_weaklyMixing_nonRecurrence {l : ℕ} {X : Fin l → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (T : ∀ j, X j ≃ᵐ X j) (hTW : ∀ j, IsWeaklyMixing (T j) (μ j))
    {Q : Fin l → Set ℕ} {A : ∀ j, Set (X j)}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_pos : ∀ j, 0 < μ j (A j))
    (hA_disj : ∀ j, ∀ r ∈ Q j, A j ∩ (⇑(T j))^[r] ⁻¹' A j = ∅) :
    IsProbabilityMeasure (Measure.pi μ) ∧
      MeasurePreserving (finProdShift T) (Measure.pi μ) (Measure.pi μ) ∧
      IsWeaklyMixing (finProdShift T) (Measure.pi μ) ∧
      (1 ≤ l → (∀ j, NullSingletonClass (μ j)) → NullSingletonClass (Measure.pi μ)) ∧
      MeasurableSet (Set.univ.pi A) ∧
      0 < Measure.pi μ (Set.univ.pi A) ∧
      ∀ r ∈ ⋃ j, Q j, Set.univ.pi A ∩ (⇑(finProdShift T))^[r] ⁻¹' Set.univ.pi A = ∅ := by
  have hwm : IsWeaklyMixing (finProdShift T) (Measure.pi μ) := by
    change IsWeaklyMixing (fun x j ↦ T j (x j)) (Measure.pi μ)
    exact MeasureTheory.isWeaklyMixing_pi hTW
  refine ⟨inferInstance, hwm.measurePreserving, hwm, ?_, MeasurableSet.univ_pi hA_meas, ?_, ?_⟩
  · intro hl _
    let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    infer_instance
  · rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hA_pos j).ne')
  · intro r hr
    rcases mem_iUnion.mp hr with ⟨j, hrj⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    have hxj1 : x j ∈ A j := hx1 j (mem_univ j)
    have hxj2 : x j ∈ (⇑(T j))^[r] ⁻¹' A j :=
      Set.mem_preimage.mpr (by simpa only [finProdShift_iterate_apply] using hx2 j (mem_univ j))
    have hempty := hA_disj j r hrj
    rw [Set.eq_empty_iff_forall_notMem] at hempty
    exact hempty (x j) ⟨hxj1, hxj2⟩

private lemma iIndepFun_coord_haarAddCircle :
    iIndepFun (fun (k : ℤ) (z : ℤ → ℂ) ↦ z k)
      (complexGaussianShiftMeasure AddCircle.haarAddCircle) := by
  let σ := AddCircle.haarAddCircle (T := 1)
  let K := realGaussianKernel σ
  have hK := isCovarianceKernel_realGaussianKernel σ
  let P := gaussianProcessLaw 0 K hK
  have hgp_pair : IsGaussianProcess
      (fun (p : (_ : ℤ) × Bool) (ω : (ℤ × Bool) → ℝ) ↦ ω (p.1, p.2)) P :=
    (isGaussianProcess_eval_gaussianProcessLaw 0 K hK).comp_right
      (fun p : (_ : ℤ) × Bool ↦ (p.1, p.2))
  have hindep_P : iIndepFun (fun (k : ℤ) (ω : (ℤ × Bool) → ℝ) (b : Bool) ↦ ω (k, b)) P := by
    refine hgp_pair.iIndepFun_of_covariance_eq_zero
      (fun k b ↦ (measurable_pi_apply (k, b)).aemeasurable) fun k₁ k₂ hne b₁ b₂ ↦ ?_
    rw [covariance_eval_gaussianProcessLaw]
    have h0 : circleFourierCoeff σ (k₁ - k₂) = 0 := by
      simpa [σ, sub_ne_zero.mpr hne] using circleFourierCoeff_haarAddCircle (k₁ - k₂)
    cases b₁ <;> cases b₂ <;> simp [K, realGaussianKernel, h0]
  let mkC : (Bool → ℝ) → ℂ := fun u ↦ (u false : ℂ) + (u true : ℂ) * Complex.I
  have hmkC : Measurable mkC :=
    (Complex.measurable_ofReal.comp (measurable_pi_apply false)).add
      ((Complex.measurable_ofReal.comp (measurable_pi_apply true)).mul_const Complex.I)
  have hindep_C : iIndepFun
      (fun (k : ℤ) (ω : (ℤ × Bool) → ℝ) ↦ mkC (fun b ↦ ω (k, b))) P :=
    hindep_P.comp (fun _ ↦ mkC) (fun _ ↦ hmkC)
  have hcomp_eq : (fun (k : ℤ) (z : ℤ → ℂ) ↦ z k) =
      fun k ↦ (fun ω : (ℤ × Bool) → ℝ ↦ mkC (fun b ↦ ω (k, b))) ∘
        realBoolToComplexPathEquiv.symm := by
    ext k z : 2; apply Complex.ext <;> simp [mkC, realBoolToComplexPathEquiv]
  rw [hcomp_eq, complexGaussianShiftMeasure_eq_map]
  exact iIndepFun_map_equiv realBoolToComplexPathEquiv
    (fun k ↦ show Measurable (mkC ∘ fun (ω : (ℤ × Bool) → ℝ) (b : Bool) ↦ ω (k, b)) from
      hmkC.comp (Measurable.of_eval fun b ↦ measurable_pi_apply (k, b))) hindep_C

/-- **Non-recurrence along arbitrary finite sets of positive integers**: for any finite set
`H ⊆ ℕ` of positive integers (`∀ r ∈ H, 0 < r`), the weakly mixing complex Gaussian shift
associated with `AddCircle.haarAddCircle` admits a measurable set `B ⊆ ℤ → ℂ` of positive measure
such that `B ∩ (⇑complexShift)^[r] ⁻¹' B = ∅` for every `r ∈ H`. -/
theorem exists_complexGaussianShift_nonRecurrence_of_finite {H : Set ℕ} (hH_fin : H.Finite)
    (hH_pos : ∀ r ∈ H, 0 < r) :
    ∃ B : Set (ℤ → ℂ),
      MeasurableSet B ∧
      0 < complexGaussianShiftMeasure AddCircle.haarAddCircle B ∧
      ∀ r ∈ H, B ∩ (⇑complexShift)^[r] ⁻¹' B = ∅ := by
  let μ := complexGaussianShiftMeasure (AddCircle.haarAddCircle (T := 1))
  let L : ℕ := hH_fin.toFinset.sup id
  let S : ℤ → Set ℂ := fun k ↦
    if k = 0 then Metric.ball (1 : ℂ) (1 / 4) else Metric.ball (0 : ℂ) (1 / 4)
  let B : Set (ℤ → ℂ) := ⋂ k ∈ Finset.Icc (0 : ℤ) (L : ℤ), (fun z : ℤ → ℂ ↦ z k) ⁻¹' S k
  have hS_meas (k : ℤ) : MeasurableSet (S k) := by
    dsimp [S]; split_ifs <;> exact measurableSet_ball
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biInter _ fun k _ ↦ measurable_pi_apply k (hS_meas k)
  have hcoord_pos (k : ℤ) : 0 < μ ((fun z : ℤ → ℂ ↦ z k) ⁻¹' S k) := by
    dsimp [S]
    split_ifs with hk0
    · subst hk0
      have hpre : ((fun z : ℤ → ℂ ↦ z 0) ⁻¹' Metric.ball (1 : ℂ) (1 / 4)) =
          {z : ℤ → ℂ | ‖z 0 - 1‖ < 1 / 4} := by ext z; simp [Metric.mem_ball, dist_eq_norm]
      rw [hpre]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
        ((isStdComplexGaussian_coord (AddCircle.haarAddCircle (T := 1)) 0).measure_ball_one_ge
          (by norm_num : (0 : ℝ) < 1 / 4))
    · have hb_meas : MeasurableSet (Metric.ball (0 : ℂ) (1 / 4)) := measurableSet_ball
      rw [← Measure.map_apply (measurable_pi_apply k) hb_meas,
        (isStdComplexGaussian_coord (AddCircle.haarAddCircle (T := 1)) k).map_eq_withDensity,
        withDensity_apply _ hb_meas]
      have hpt : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
          ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(1 / 4 : ℝ) ^ 2)) ≤
            ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2)) := fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hsq : ‖w‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr Real.pi_pos.le))
      have hpos_const : 0 < ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(1 / 4 : ℝ) ^ 2)) *
          (volume : Measure ℂ) (Metric.ball (0 : ℂ) (1 / 4)) := by
        rw [Complex.volume_ball]
        exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
            (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)))
      refine lt_of_lt_of_le hpos_const ?_
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hb_meas hpt
  have hμB_pos : 0 < μ B := by
    rw [iIndepFun_coord_haarAddCircle.meas_biInter (S := Finset.Icc (0 : ℤ) (L : ℤ))
      (s := fun k ↦ (fun z : ℤ → ℂ ↦ z k) ⁻¹' S k) (fun k _ ↦ ⟨S k, hS_meas k, rfl⟩)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hcoord_pos k).ne')
  refine ⟨B, hB_meas, hμB_pos, fun r hr ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzB, hzrB⟩
  have hr_pos : 0 < r := hH_pos r hr
  have hr_le : r ≤ L := Finset.le_sup (f := id) (hH_fin.mem_toFinset.mpr hr)
  have hr_mem : (r : ℤ) ∈ Finset.Icc (0 : ℤ) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (L : ℤ) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hzr_zero : ‖z (r : ℤ)‖ < 1 / 4 := by
    have hmem : z (r : ℤ) ∈ S (r : ℤ) := (mem_iInter₂.mp hzB) (r : ℤ) hr_mem
    dsimp [S] at hmem
    rwa [ite_eq_right (by omega : (r : ℤ) ≠ 0), Metric.mem_ball, dist_zero_right] at hmem
  have hzr_one : ‖z (r : ℤ) - 1‖ < 1 / 4 := by
    simpa [S, Metric.mem_ball, dist_eq_norm] using (mem_iInter₂.mp hzrB) 0 h0_mem
  have htri : (1 : ℝ) ≤ ‖z (r : ℤ)‖ + ‖z (r : ℤ) - 1‖ := by
    have h := norm_sub_le (z (r : ℤ)) (z (r : ℤ) - 1)
    rw [sub_sub_cancel, norm_one] at h; exact h
  linarith

end Papers.arxiv_2610_33710
