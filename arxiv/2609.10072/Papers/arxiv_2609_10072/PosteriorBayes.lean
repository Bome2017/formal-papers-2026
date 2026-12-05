module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10072.Model

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Posterior Predictive State, Posterior Entropy Risk, and Measurement Affinity

Formalizes the fixed-measurement Bayes predictive density operator, the Pythagorean decomposition
of posterior relative-entropy loss, the posterior-entropy representation of optimized Bayes risk,
and affinity under branch-labelled randomized measurements for `arXiv:2609.10072v1` (Section 2,
Subsections 2.3 and 2.5), under standard Lean axioms.

## Main declarations

- `matrixExpectation`, `densityExpectation`: entrywise Bochner expectation of matrix- and
  density-state-valued functions under probability measures, with trace/quadratic-form linearity
  and measurability over Markov kernels.
- `posteriorPredictiveMatrix`, `posteriorPredictiveState`, `posteriorConditionalLoss`:
  the posterior predictive state `μ_M(x) = ∫ ρ_φ π_M(dφ | x)` and conditional loss `L_x(σ)`.
- `posteriorConditionalLoss_eq_entropy_add_reLoss`, `thm_fixed_measurement_bayes_act`,
  `optimizedBayesRisk`, `optimizedEntropyRisk`, `cor_fixed_measurement_entropy_risk`:
  the fixed-measurement Bayes-act theorem and posterior-entropy risk formula
  (`thm:fixed_measurement_bayes_act`, `cor:fixed_measurement_entropy_risk`).
- `branchMixturePOVM`, `lem_measurement_affinity`: branch-labelled randomized mixture
  `λ M₁ ⊕ (1 - λ) M₂` on `𝓧₁ ⊕ 𝓧₂` and affinity of optimized prediction risk
  (`lem:measurement_affinity`).

## Source correspondence

- `main.tex`: Subsection `subsec:posterior_predictive_state`
  (L446-547) and Subsection `subsec:randomized_measurements_affinity` (L590-622).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Probability-measure expectation of density states -/

section MatrixExpectation

/-- Entrywise Bochner integral `∫ a, F a ∂μ` of a `Matrix ι ι ℂ`-valued map. -/
def matrixExpectation {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∫ a, F a i j ∂μ

@[simp]
theorem matrixExpectation_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix ι ι ℂ) (i j : ι) :
    matrixExpectation μ F i j = ∫ a, F a i j ∂μ := by rfl

theorem integrable_densityMatrix_entry {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] {F : α → Matrix ι ι ℂ} (hF : Measurable F)
    (hdens : ∀ a, (F a).IsDensityMatrix) (i j : ι) :
    Integrable (fun a ↦ F a i j) μ :=
  Integrable.of_bound hF.eval_matrix.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun a ↦ densityMatrix_entry_norm_le_two (hdens a) i j)

theorem integrable_re_trace_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] {F : α → Matrix ι ι ℂ} (hF : Measurable F)
    (hdens : ∀ a, (F a).IsDensityMatrix) (A : Matrix ι ι ℂ) :
    Integrable (fun a ↦ RCLike.re (F a * A).trace) μ := by
  have hint := integrable_densityMatrix_entry (μ := μ) hF hdens
  have htr_int : Integrable (fun a ↦ (F a * A).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const (A j i)
  exact Complex.reCLM.integrable_comp htr_int

theorem trace_matrixExpectation_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {F : α → Matrix ι ι ℂ}
    (hint : ∀ i j, Integrable (fun a ↦ F a i j) μ) (A : Matrix ι ι ℂ) :
    (matrixExpectation μ F * A).trace = ∫ a, (F a * A).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matrixExpectation_apply]
  have hrow : ∀ i : ι, ∑ j : ι, (∫ a, F a i j ∂μ) * A j i =
      ∫ a, ∑ j : ι, F a i j * A j i ∂μ := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ (hint i j).mul_const (A j i)]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const (A j i) _).symm
  simp_rw [hrow]
  exact (integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const (A j i)).symm

theorem re_trace_matrixExpectation_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {F : α → Matrix ι ι ℂ}
    (hint : ∀ i j, Integrable (fun a ↦ F a i j) μ) (A : Matrix ι ι ℂ) :
    RCLike.re (matrixExpectation μ F * A).trace = ∫ a, RCLike.re (F a * A).trace ∂μ := by
  have hprod_int : Integrable (fun a ↦ (F a * A).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const (A j i)
  rw [trace_matrixExpectation_mul hint A]
  exact (Complex.reCLM.integral_comp_comm hprod_int).symm

theorem matrixExpectation_isDensityMatrix {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] {F : α → Matrix ι ι ℂ} (hF : Measurable F)
    (hdens : ∀ a, (F a).IsDensityMatrix) :
    (matrixExpectation μ F).IsDensityMatrix := by
  have hint := integrable_densityMatrix_entry (μ := μ) hF hdens
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hH : (matrixExpectation μ F).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, matrixExpectation_apply]
      have hstar : star (∫ a, F a j i ∂μ) = ∫ a, star (F a j i) ∂μ :=
        ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integral_comp_comm (hint j i)).symm
      rw [hstar]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun a ↦ (hdens a).isHermitian.apply i j)
    refine ⟨hH, fun x ↦ ?_⟩
    have hsum_eq : ∀ M : Matrix ι ι ℂ,
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
          ∑ i, ∑ j, star (x i) * M i j * x j := fun M ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    rw [hsum_eq]
    have hint_quad : Integrable (fun a ↦ ∑ i, ∑ j, star (x i) * F a i j * x j) μ :=
      integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).mul_const _
    have hquad_int : (∑ i, ∑ j, star (x i) * matrixExpectation μ F i j * x j) =
        ∫ a, (∑ i, ∑ j, star (x i) * F a i j * x j) ∂μ := by
      simp only [matrixExpectation_apply]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).mul_const _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← integral_const_mul, ← integral_mul_const]
    rw [hquad_int]
    have hre : (∫ a, (∑ i, ∑ j, star (x i) * F a i j * x j) ∂μ).re =
        ∫ a, (∑ i, ∑ j, star (x i) * F a i j * x j).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hint_quad).symm
    have him : (∫ a, (∑ i, ∑ j, star (x i) * F a i j * x j) ∂μ).im =
        ∫ a, (∑ i, ∑ j, star (x i) * F a i j * x j).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_quad).symm
    have ha_quad : ∀ a, 0 ≤ (∑ i, ∑ j, star (x i) * F a i j * x j).re ∧
        (∑ i, ∑ j, star (x i) * F a i j * x j).im = 0 := fun a ↦ by
      have hp := (hdens a).posSemidef.2 x
      rw [hsum_eq] at hp
      exact ⟨(Complex.le_def.mp hp).1, (Complex.le_def.mp hp).2.symm⟩
    refine Complex.le_def.mpr ⟨?_, ?_⟩
    · simp only [Complex.zero_re, hre]; exact integral_nonneg fun a ↦ (ha_quad a).1
    · simp only [Complex.zero_im, him, fun a ↦ (ha_quad a).2, integral_zero]
  · classical
    have h1 := trace_matrixExpectation_mul hint (1 : Matrix ι ι ℂ)
    have htr : ∀ a, (F a).trace = 1 := fun a ↦ (hdens a).trace
    simp only [mul_one, htr, integral_const] at h1
    simpa [Measure.real] using h1

/-- Expectation of a measurable `DensityState ι`-valued map under a probability measure. -/
def densityExpectation {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : α → DensityState ι) (hF : Measurable F) : DensityState ι :=
  ⟨matrixExpectation μ (fun a ↦ (F a : Matrix ι ι ℂ)),
    matrixExpectation_isDensityMatrix μ (measurable_subtype_coe.comp hF) fun a ↦ (F a).2⟩

@[simp]
theorem coe_densityExpectation {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : α → DensityState ι) (hF : Measurable F) :
    (densityExpectation μ F hF : Matrix ι ι ℂ) =
      matrixExpectation μ (fun a ↦ (F a : Matrix ι ι ℂ)) := by rfl

theorem measurable_kernel_matrixExpectation {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : Kernel α β) {F : β → Matrix ι ι ℂ}
    (hF : Measurable F) :
    Measurable (fun a ↦ matrixExpectation (κ a) F) :=
  Measurable.of_eval_matrix _ fun i j ↦
    (hF.eval_matrix (i := i) (j := j)).stronglyMeasurable.integral_kernel.measurable

end MatrixExpectation

/-! ### 2. Posterior predictive state and fixed-measurement Bayes act (Subsection 2.3) -/

section PosteriorPredictiveState

variable {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧]

/-- Underlying matrix of the posterior predictive state `μ_M(x) = ∫ ρ_φ π_M(dφ | x)`
(`main.tex` L453). -/
def posteriorPredictiveMatrix (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) : Matrix ι ι ℂ :=
  matrixExpectation (posteriorKernel n M x) pureState

theorem posteriorPredictiveMatrix_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    posteriorPredictiveMatrix n M x =
      matrixExpectation (posteriorKernel n M x) pureState := by rfl

theorem posteriorPredictiveMatrix_isDensityMatrix (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    (posteriorPredictiveMatrix n M x).IsDensityMatrix :=
  matrixExpectation_isDensityMatrix (posteriorKernel n M x) measurable_pureState
    pureState_isDensityMatrix

/-- Posterior predictive density state `μ_M(x) ∈ DensityState ι` (`main.tex` L453). -/
def posteriorPredictiveState (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) : DensityState ι :=
  ⟨posteriorPredictiveMatrix n M x, posteriorPredictiveMatrix_isDensityMatrix n M x⟩

theorem posteriorPredictiveState_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    posteriorPredictiveState n M x =
      ⟨posteriorPredictiveMatrix n M x, posteriorPredictiveMatrix_isDensityMatrix n M x⟩ := by rfl

@[simp]
theorem coe_posteriorPredictiveState (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    (posteriorPredictiveState n M x : Matrix ι ι ℂ) = posteriorPredictiveMatrix n M x := by rfl

theorem measurable_posteriorPredictiveState (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    Measurable (posteriorPredictiveState n M) :=
  (measurable_kernel_matrixExpectation (posteriorKernel n M) measurable_pureState).subtype_mk

theorem re_trace_posteriorPredictiveState_mul (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧)
    (A : Matrix ι ι ℂ) :
    RCLike.re ((posteriorPredictiveState n M x : Matrix ι ι ℂ) * A).trace =
      ∫ φ, RCLike.re (pureState φ * A).trace ∂posteriorKernel n M x :=
  re_trace_matrixExpectation_mul
    (integrable_densityMatrix_entry measurable_pureState pureState_isDensityMatrix) A

/-- Posterior expected relative-entropy loss `L_x(σ) = ∫ D(ρ_φ ‖ σ) π_M(dφ | x)`
(`main.tex` L472, L490). -/
def posteriorConditionalLoss (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧)
    (σ : DensityState ι) : ℝ≥0∞ :=
  ∫⁻ φ, reLoss φ σ ∂posteriorKernel n M x

theorem posteriorConditionalLoss_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧)
    (σ : DensityState ι) :
    posteriorConditionalLoss n M x σ = ∫⁻ φ, reLoss φ σ ∂posteriorKernel n M x := by rfl

omit [Nonempty ι] in
private lemma neg_re_trace_pureState_mul_cfc_log_nonneg (φ : ℙ ℂ (ι → ℂ)) (σ : DensityState ι) :
    0 ≤ -RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace := by
  have hφH := pureState_isHermitian φ
  have hσH := σ.2.isHermitian
  have hσP := σ.2.posSemidef
  have hsum_eig : ∑ j : ι, hσH.eigenvalues j = 1 := by
    simpa [σ.2.re_trace] using (congrArg RCLike.re hσH.trace_eq_sum_eigenvalues).symm
  have hlog_nonpos : ∀ j : ι, Real.log (hσH.eigenvalues j) ≤ 0 := fun j ↦ by
    rcases (hσP.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
    · exact Real.log_nonpos hpos.le
        (hsum_eig ▸ Finset.single_le_sum (fun k _ ↦ hσP.eigenvalues_nonneg k) (Finset.mem_univ j))
  have htr_nonpos : RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace ≤ 0 := by
    conv_lhs => rw [(cfc_id' ℝ (pureState φ) hφH.isSelfAdjoint).symm]
    rw [hφH.re_trace_cfc_mul_cfc hσH (fun t : ℝ ↦ t) Real.log]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      ((pureState_posSemidef φ).eigenvalues_nonneg i) (hlog_nonpos j)) (sq_nonneg _)
  linarith

/-- Exact Pythagorean decomposition `L_x(σ) = S(μ_M(x)) + D(μ_M(x) ‖ σ)` in `ℝ≥0∞`
(`main.tex` L494-534, valid both inside and outside `supp σ`). -/
theorem posteriorConditionalLoss_eq_entropy_add_reLoss (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (x : 𝓧) (σ : DensityState ι) :
    posteriorConditionalLoss n M x σ =
      ENNReal.ofReal (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy +
        matrixReLoss (posteriorPredictiveState n M x : Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) := by
  let π := posteriorKernel n M x
  let μ := (posteriorPredictiveState n M x : Matrix ι ι ℂ)
  have hμ : μ.IsDensityMatrix := (posteriorPredictiveState n M x).2
  have hσ : (σ : Matrix ι ι ℂ).IsDensityMatrix := σ.2
  let P₀ := kerProjector (σ : Matrix ι ι ℂ)
  have hP₀_psd : P₀.PosSemidef := kerProjector_posSemidef _
  have hre_int : ∀ A : Matrix ι ι ℂ,
      Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦ RCLike.re (pureState φ * A).trace) π :=
    fun A ↦ integrable_re_trace_mul measurable_pureState pureState_isDensityMatrix A
  by_cases hker : LinearMap.ker (σ : Matrix ι ι ℂ).mulVecLin ≤ LinearMap.ker μ.mulVecLin
  · have htr0 : RCLike.re (μ * P₀).trace = 0 :=
      (ker_le_iff_re_trace_mul_kerProjector_eq_zero hμ.posSemidef hσ.posSemidef).mp hker
    have hae0 : (fun φ ↦ RCLike.re (pureState φ * P₀).trace) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun φ ↦ re_trace_mul_posSemidef_nonneg (pureState_posSemidef φ) hP₀_psd)
        (hre_int P₀)).mp ((re_trace_posteriorPredictiveState_mul n M x P₀).symm.trans htr0)
    have hae_loss : (fun φ ↦ reLoss φ σ) =ᵐ[π] fun φ ↦
        ENNReal.ofReal (-RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace) := by
      filter_upwards [hae0] with φ hφ
      exact reLoss_of_ker_le φ σ
        ((ker_le_iff_re_trace_mul_kerProjector_eq_zero (pureState_posSemidef φ) hσ.posSemidef).mpr
          hφ)
    have hlog_int : Integrable
        (fun φ ↦ -RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace) π :=
      (hre_int (cfc Real.log (σ : Matrix ι ι ℂ))).neg
    have hlog_nn : ∀ᵐ φ ∂π,
        0 ≤ -RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace :=
      Filter.Eventually.of_forall fun φ ↦ neg_re_trace_pureState_mul_cfc_log_nonneg φ σ
    rw [posteriorConditionalLoss_def, lintegral_congr_ae hae_loss,
      ← ofReal_integral_eq_lintegral_ofReal hlog_int hlog_nn, integral_neg,
      ← re_trace_posteriorPredictiveState_mul n M x (cfc Real.log (σ : Matrix ι ι ℂ))]
    have hre_nn : 0 ≤ -μ.vonNeumannEntropy -
        RCLike.re (μ * cfc Real.log (σ : Matrix ι ι ℂ)).trace := by
      have hnonneg := hμ.relativeEntropy_nonneg hσ
      rw [hμ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker] at hnonneg
      exact EReal.coe_nonneg.mp hnonneg
    rw [matrixReLoss_of_ker_le hμ.isHermitian hker,
      ← ENNReal.ofReal_add hμ.vonNeumannEntropy_nonneg hre_nn]
    congr 1; ring
  · have htr_ne : RCLike.re (μ * P₀).trace ≠ 0 :=
      mt (ker_le_iff_re_trace_mul_kerProjector_eq_zero hμ.posSemidef hσ.posSemidef).mpr hker
    have hint_pos : 0 < ∫ φ, RCLike.re (pureState φ * P₀).trace ∂π := by
      rw [← re_trace_posteriorPredictiveState_mul n M x P₀]
      exact lt_of_le_of_ne (re_trace_mul_posSemidef_nonneg hμ.posSemidef hP₀_psd) htr_ne.symm
    have hmeas_ne : π {φ | 0 < RCLike.re (pureState φ * P₀).trace} ≠ 0 := fun hzero ↦ by
      have hae0 : (fun φ ↦ RCLike.re (pureState φ * P₀).trace) =ᵐ[π] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (fun φ hφ ↦ lt_of_le_of_ne
          (re_trace_mul_posSemidef_nonneg (pureState_posSemidef φ) hP₀_psd) (Ne.symm hφ)) hzero
      linarith [integral_eq_zero_of_ae hae0]
    have htop_ne : π {φ | reLoss φ σ = ⊤} ≠ 0 := fun hzero ↦ hmeas_ne <| measure_mono_null
      (fun φ hφ ↦ (reLoss_eq_top_iff φ σ).mpr fun hle ↦ hφ.ne'
        ((ker_le_iff_re_trace_mul_kerProjector_eq_zero (pureState_posSemidef φ)
          hσ.posSemidef).mp hle)) hzero
    have haemeas : AEMeasurable (fun φ ↦ reLoss φ σ) π :=
      (measurable_reLoss.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [posteriorConditionalLoss_def, lintegral_eq_top_of_measure_eq_top_ne_zero haemeas htop_ne,
      matrixReLoss_eq_top_iff.mpr hker, add_top]

@[simp]
theorem posteriorConditionalLoss_posteriorPredictiveState (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (x : 𝓧) :
    posteriorConditionalLoss n M x (posteriorPredictiveState n M x) =
      ENNReal.ofReal (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy := by
  rw [posteriorConditionalLoss_eq_entropy_add_reLoss, matrixReLoss_self, add_zero]

theorem posteriorConditionalLoss_le (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧)
    (σ : DensityState ι) :
    posteriorConditionalLoss n M x (posteriorPredictiveState n M x) ≤
      posteriorConditionalLoss n M x σ := by
  rw [posteriorConditionalLoss_posteriorPredictiveState,
    posteriorConditionalLoss_eq_entropy_add_reLoss]
  exact le_self_add

theorem posteriorConditionalLoss_eq_iff (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧)
    (σ : DensityState ι) :
    posteriorConditionalLoss n M x σ =
      posteriorConditionalLoss n M x (posteriorPredictiveState n M x) ↔
        σ = posteriorPredictiveState n M x := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  rw [posteriorConditionalLoss_eq_entropy_add_reLoss,
    posteriorConditionalLoss_posteriorPredictiveState] at heq
  have hre0 :
      matrixReLoss (posteriorPredictiveState n M x : Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) = 0 :=
    (WithTop.add_left_cancel ENNReal.ofReal_ne_top (heq.trans (add_zero _).symm).symm).symm
  have hrel0 : Matrix.relativeEntropy (posteriorPredictiveState n M x : Matrix ι ι ℂ)
      (σ : Matrix ι ι ℂ) = 0 :=
    le_antisymm (EReal.toENNReal_eq_zero_iff.mp (by simpa [matrixReLoss_def] using hre0))
      ((posteriorPredictiveState n M x).2.relativeEntropy_nonneg σ.2)
  exact Subtype.ext
    (((posteriorPredictiveState n M x).2.relativeEntropy_eq_zero_iff σ.2).mp hrel0).symm

theorem iInf_posteriorConditionalLoss (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    (⨅ σ : DensityState ι, posteriorConditionalLoss n M x σ) =
      ENNReal.ofReal (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy :=
  le_antisymm ((iInf_le _ (posteriorPredictiveState n M x)).trans_eq
      (posteriorConditionalLoss_posteriorPredictiveState n M x))
    (le_iInf fun σ ↦ posteriorConditionalLoss_posteriorPredictiveState n M x ▸
      posteriorConditionalLoss_le n M x σ)

/-- **Theorem (Fixed-measurement Bayes act)** (`thm:fixed_measurement_bayes_act`, `main.tex`
L466-485): at every outcome `x`, the posterior conditional loss `L_x(σ)` is uniquely minimized at
the posterior predictive state `μ_M(x)`, with minimum value `S(μ_M(x))`. -/
theorem thm_fixed_measurement_bayes_act (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    (∀ σ : DensityState ι,
      posteriorConditionalLoss n M x (posteriorPredictiveState n M x) ≤
        posteriorConditionalLoss n M x σ) ∧
    (∀ σ : DensityState ι,
      posteriorConditionalLoss n M x σ =
        posteriorConditionalLoss n M x (posteriorPredictiveState n M x) ↔
          σ = posteriorPredictiveState n M x) ∧
    posteriorConditionalLoss n M x (posteriorPredictiveState n M x) =
      ENNReal.ofReal (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy :=
  ⟨posteriorConditionalLoss_le n M x, posteriorConditionalLoss_eq_iff n M x,
    posteriorConditionalLoss_posteriorPredictiveState n M x⟩

/-- Posterior-entropy risk `∫ S(μ_M(x)) p_M(dx)` of a fixed POVM `M` (`main.tex` L483). -/
def optimizedEntropyRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : ℝ :=
  ∫ x, (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy ∂priorOutcomeMeasure n M

theorem optimizedEntropyRisk_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedEntropyRisk n M =
      ∫ x, (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy
        ∂priorOutcomeMeasure n M := by rfl

theorem measurable_vonNeumannEntropy_posteriorPredictiveState (n : ℕ)
    (M : POVM 𝓧 (Fin n → ι)) :
    Measurable (fun x ↦ (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy) :=
  measurable_vonNeumannEntropy.comp
    (measurable_subtype_coe.comp (measurable_posteriorPredictiveState n M))

theorem integrable_vonNeumannEntropy_posteriorPredictiveState (n : ℕ)
    (M : POVM 𝓧 (Fin n → ι)) :
    Integrable (fun x ↦ (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy)
      (priorOutcomeMeasure n M) :=
  Integrable.of_mem_Icc 0 (Real.log (Fintype.card ι))
    (measurable_vonNeumannEntropy_posteriorPredictiveState n M).aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      ⟨(posteriorPredictiveState n M x).2.vonNeumannEntropy_nonneg,
        (posteriorPredictiveState n M x).2.vonNeumannEntropy_le_log_card⟩)

theorem optimizedEntropyRisk_nonneg (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    0 ≤ optimizedEntropyRisk n M :=
  integral_nonneg fun x ↦ (posteriorPredictiveState n M x).2.vonNeumannEntropy_nonneg

theorem optimizedEntropyRisk_le_log_card (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedEntropyRisk n M ≤ Real.log (Fintype.card ι) := by
  simpa [optimizedEntropyRisk_def, integral_const, Measure.real] using
    integral_mono (integrable_vonNeumannEntropy_posteriorPredictiveState n M) (integrable_const _)
      fun x ↦ (posteriorPredictiveState n M x).2.vonNeumannEntropy_le_log_card

/-- Optimized fixed-measurement Bayes prediction risk `R(M) = inf_σ R(M, σ)` over measurable
predictive rules `σ : 𝓧 → DensityState ι` (`main.tex` L479-483). -/
def optimizedBayesRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : ℝ≥0∞ :=
  ⨅ (σ : {σ : 𝓧 → DensityState ι // Measurable σ}), bayesRisk n M σ.1

theorem optimizedBayesRisk_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedBayesRisk n M =
      ⨅ (σ : {σ : 𝓧 → DensityState ι // Measurable σ}), bayesRisk n M σ.1 := by rfl

theorem optimizedBayesRisk_eq_sInf (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedBayesRisk n M =
      sInf {r : ℝ≥0∞ | ∃ σ : 𝓧 → DensityState ι, Measurable σ ∧ bayesRisk n M σ = r} := by
  rw [optimizedBayesRisk_def, iInf]; congr 1; ext r; simp

theorem bayesRisk_posteriorPredictiveState (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    bayesRisk n M (posteriorPredictiveState n M) = ENNReal.ofReal (optimizedEntropyRisk n M) := by
  rw [bayesRisk_eq_lintegral_priorOutcomeMeasure n M (measurable_posteriorPredictiveState n M),
    show (fun x ↦ ∫⁻ φ, reLoss φ (posteriorPredictiveState n M x) ∂posteriorKernel n M x) =
      fun x ↦ ENNReal.ofReal
        (posteriorPredictiveState n M x : Matrix ι ι ℂ).vonNeumannEntropy from
      funext fun x ↦ posteriorConditionalLoss_posteriorPredictiveState n M x,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_vonNeumannEntropy_posteriorPredictiveState n M) (Filter.Eventually.of_forall
        fun x ↦ (posteriorPredictiveState n M x).2.vonNeumannEntropy_nonneg),
    optimizedEntropyRisk_def]

theorem bayesRisk_posteriorPredictiveState_le (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    bayesRisk n M (posteriorPredictiveState n M) ≤ bayesRisk n M σ := by
  rw [bayesRisk_eq_lintegral_priorOutcomeMeasure n M (measurable_posteriorPredictiveState n M),
    bayesRisk_eq_lintegral_priorOutcomeMeasure n M hσ]
  exact lintegral_mono fun x ↦ posteriorConditionalLoss_le n M x (σ x)

theorem optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedBayesRisk n M = ENNReal.ofReal (optimizedEntropyRisk n M) := by
  rw [optimizedBayesRisk_def]
  exact le_antisymm
    ((iInf_le _ ⟨posteriorPredictiveState n M, measurable_posteriorPredictiveState n M⟩).trans_eq
      (bayesRisk_posteriorPredictiveState n M))
    (le_iInf fun σ ↦ (bayesRisk_posteriorPredictiveState n M).symm.trans_le
      (bayesRisk_posteriorPredictiveState_le n M σ.2))

theorem bayesRisk_posteriorPredictiveState_eq_optimizedBayesRisk (n : ℕ)
    (M : POVM 𝓧 (Fin n → ι)) :
    bayesRisk n M (posteriorPredictiveState n M) = optimizedBayesRisk n M :=
  (bayesRisk_posteriorPredictiveState n M).trans
    (optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk n M).symm

/-- **Corollary (Posterior-entropy representation of optimized risk)**
(`cor:fixed_measurement_entropy_risk`, `main.tex` L477-484): the optimized fixed-measurement Bayes
risk equals `ENNReal.ofReal (∫ S(μ_M(x)) p_M(dx))` and is attained by `μ_M`. -/
theorem cor_fixed_measurement_entropy_risk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    optimizedBayesRisk n M = ENNReal.ofReal (optimizedEntropyRisk n M) ∧
      bayesRisk n M (posteriorPredictiveState n M) = optimizedBayesRisk n M :=
  ⟨optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk n M,
    bayesRisk_posteriorPredictiveState_eq_optimizedBayesRisk n M⟩

end PosteriorPredictiveState

/-! ### 3. Randomized measurements and affinity of the prediction risk (Subsection 2.5) -/

section RandomizedMeasurementsAffinity

section BranchMixture

variable {𝓧₁ 𝓧₂ m : Type*} [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂] [Fintype m] [DecidableEq m]

/-- Branch-labelled randomized mixture `λ M₁ ⊕ (1 - λ) M₂` of two POVMs `M₁` and `M₂` on
`𝓧₁ ⊕ 𝓧₂` (`main.tex` L592-600). -/
def branchMixturePOVM (M₁ : POVM 𝓧₁ m) (M₂ : POVM 𝓧₂ m) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) : POVM (𝓧₁ ⊕ 𝓧₂) m where
  toVectorMeasure :=
    lam • M₁.toVectorMeasure.map Sum.inl + (1 - lam) • M₂.toVectorMeasure.map Sum.inr
  posSemidef' B hB := by
    change (lam • (M₁.toVectorMeasure.map Sum.inl) B +
      (1 - lam) • (M₂.toVectorMeasure.map Sum.inr) B).PosSemidef
    rw [VectorMeasure.map_apply M₁.toVectorMeasure measurable_inl hB,
      VectorMeasure.map_apply M₂.toVectorMeasure measurable_inr hB]
    exact ((M₁.posSemidef' (measurable_inl hB)).smul h0).add
      ((M₂.posSemidef' (measurable_inr hB)).smul (sub_nonneg.mpr h1))
  univ_eq_one' := by
    change lam • (M₁.toVectorMeasure.map Sum.inl) Set.univ +
      (1 - lam) • (M₂.toVectorMeasure.map Sum.inr) Set.univ = 1
    rw [VectorMeasure.map_apply M₁.toVectorMeasure measurable_inl MeasurableSet.univ,
      VectorMeasure.map_apply M₂.toVectorMeasure measurable_inr MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, coe_toVectorMeasure, coe_toVectorMeasure,
      povm_univ, povm_univ, ← add_smul, add_sub_cancel, one_smul]

theorem branchMixturePOVM_def (M₁ : POVM 𝓧₁ m) (M₂ : POVM 𝓧₂ m) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) :
    (branchMixturePOVM M₁ M₂ h0 h1).toVectorMeasure =
      lam • M₁.toVectorMeasure.map Sum.inl + (1 - lam) • M₂.toVectorMeasure.map Sum.inr := by rfl

theorem branchMixturePOVM_apply (M₁ : POVM 𝓧₁ m) (M₂ : POVM 𝓧₂ m) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {B : Set (𝓧₁ ⊕ 𝓧₂)} (hB : MeasurableSet B) :
    branchMixturePOVM M₁ M₂ h0 h1 B =
      lam • M₁ (Sum.inl ⁻¹' B) + (1 - lam) • M₂ (Sum.inr ⁻¹' B) := by
  change lam • (M₁.toVectorMeasure.map Sum.inl) B +
    (1 - lam) • (M₂.toVectorMeasure.map Sum.inr) B = _
  rw [VectorMeasure.map_apply M₁.toVectorMeasure measurable_inl hB,
    VectorMeasure.map_apply M₂.toVectorMeasure measurable_inr hB]

theorem outcomeMeasure_branchMixturePOVM (M₁ : POVM 𝓧₁ m) (M₂ : POVM 𝓧₂ m) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ : Matrix m m ℂ) (hρ : ρ.PosSemidef) :
    outcomeMeasure (branchMixturePOVM M₁ M₂ h0 h1) ρ hρ =
      ENNReal.ofReal lam • (outcomeMeasure M₁ ρ hρ).map Sum.inl +
        ENNReal.ofReal (1 - lam) • (outcomeMeasure M₂ ρ hρ).map Sum.inr := by
  ext B hB
  have hB1 : MeasurableSet (Sum.inl ⁻¹' B) := measurable_inl hB
  have hB2 : MeasurableSet (Sum.inr ⁻¹' B) := measurable_inr hB
  rw [outcomeMeasure_apply _ _ _ hB, branchMixturePOVM_apply M₁ M₂ h0 h1 hB,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply measurable_inl hB,
    Measure.map_apply measurable_inr hB, outcomeMeasure_apply M₁ ρ hρ hB1,
    outcomeMeasure_apply M₂ ρ hρ hB2]
  have htr : RCLike.re (ρ * (lam • M₁ (Sum.inl ⁻¹' B) + (1 - lam) • M₂ (Sum.inr ⁻¹' B))).trace =
      lam * RCLike.re (ρ * M₁ (Sum.inl ⁻¹' B)).trace +
        (1 - lam) * RCLike.re (ρ * M₂ (Sum.inr ⁻¹' B)).trace := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, map_add,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  rw [htr, ENNReal.ofReal_add
      (mul_nonneg h0 (re_trace_mul_posSemidef_nonneg hρ (M₁.posSemidef' hB1)))
      (mul_nonneg (sub_nonneg.mpr h1) (re_trace_mul_posSemidef_nonneg hρ (M₂.posSemidef' hB2))),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (sub_nonneg.mpr h1)]

end BranchMixture

section Affinity

variable {ι 𝓧₁ 𝓧₂ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧₁]
  [MeasurableSpace 𝓧₂]

theorem outcomeKernel_branchMixturePOVM (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (φ : ℙ ℂ (ι → ℂ)) :
    outcomeKernel n (branchMixturePOVM M₁ M₂ h0 h1) φ =
      ENNReal.ofReal lam • (outcomeKernel n M₁ φ).map Sum.inl +
        ENNReal.ofReal (1 - lam) • (outcomeKernel n M₂ φ).map Sum.inr := by
  simp only [outcomeKernel_def]
  exact outcomeMeasure_branchMixturePOVM M₁ M₂ h0 h1 _ _

variable [Nonempty ι]

theorem priorOutcomeMeasure_branchMixturePOVM (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    priorOutcomeMeasure n (branchMixturePOVM M₁ M₂ h0 h1) =
      ENNReal.ofReal lam • (priorOutcomeMeasure n M₁).map Sum.inl +
        ENNReal.ofReal (1 - lam) • (priorOutcomeMeasure n M₂).map Sum.inr := by
  ext B hB
  have hB1 : MeasurableSet (Sum.inl ⁻¹' B) := measurable_inl hB
  have hB2 : MeasurableSet (Sum.inr ⁻¹' B) := measurable_inr hB
  rw [priorOutcomeMeasure_apply _ _ hB, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply measurable_inl hB, Measure.map_apply measurable_inr hB,
    priorOutcomeMeasure_apply _ _ hB1, priorOutcomeMeasure_apply _ _ hB2]
  have heq : (fun φ ↦ outcomeKernel n (branchMixturePOVM M₁ M₂ h0 h1) φ B) =
      fun φ ↦ ENNReal.ofReal lam * outcomeKernel n M₁ φ (Sum.inl ⁻¹' B) +
        ENNReal.ofReal (1 - lam) * outcomeKernel n M₂ φ (Sum.inr ⁻¹' B) := by
    ext φ
    rw [outcomeKernel_branchMixturePOVM, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_inl hB, Measure.map_apply measurable_inr hB]
  rw [heq, lintegral_add_left (((outcomeKernel n M₁).measurable_coe hB1).const_mul _),
    lintegral_const_mul _ ((outcomeKernel n M₁).measurable_coe hB1),
    lintegral_const_mul _ ((outcomeKernel n M₂).measurable_coe hB2)]

private theorem setIntegral_posteriorPredictiveMatrix_entry (n : ℕ) {𝓧 : Type*}
    [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧} (hB : MeasurableSet B)
    (i j : ι) :
    ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ φ, (outcomeKernel n M φ).real B • pureState φ i j ∂haarPureStateMeasure (ι := ι) := by
  have hf_int : Integrable (fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ pureState w.2 i j)
      (priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M) :=
    Integrable.of_bound
      ((measurable_pureState.eval_matrix).comp measurable_snd).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun w ↦
        densityMatrix_entry_norm_le_two (pureState_isDensityMatrix w.2) i j)
  have hlhs : ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ w in B ×ˢ Set.univ, pureState w.2 i j
        ∂(priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M) := by
    rw [Measure.setIntegral_compProd (μ := priorOutcomeMeasure n M) (κ := posteriorKernel n M) hB
      MeasurableSet.univ hf_int.integrableOn]
    exact setIntegral_congr_fun hB fun x _ ↦ by
      simp [posteriorPredictiveMatrix_def, matrixExpectation_apply, Measure.restrict_univ]
  have hpre : (MeasurableEquiv.prodComm : ℙ ℂ (ι → ℂ) × 𝓧 ≃ᵐ _) ⁻¹' (B ×ˢ Set.univ) =
      Set.univ ×ˢ B := by
    ext ⟨φ, x⟩; simp [MeasurableEquiv.prodComm]
  have hf'_int : Integrable (fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ pureState z.1 i j)
      (haarPureStateMeasure (ι := ι) ⊗ₘ outcomeKernel n M) :=
    Integrable.of_bound
      ((measurable_pureState.eval_matrix).comp measurable_fst).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z ↦
        densityMatrix_entry_norm_le_two (pureState_isDensityMatrix z.1) i j)
  rw [hlhs, compProd_priorOutcomeMeasure_posteriorKernel,
    show (jointLaw n M).map Prod.swap =
      Measure.map (MeasurableEquiv.prodComm : ℙ ℂ (ι → ℂ) × 𝓧 ≃ᵐ _) (jointLaw n M) from rfl,
    setIntegral_map_equiv, hpre,
    show (fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ pureState (MeasurableEquiv.prodComm z).2 i j) =
      fun z ↦ pureState z.1 i j from rfl,
    jointLaw_def, Measure.setIntegral_compProd (μ := haarPureStateMeasure (ι := ι))
      (κ := outcomeKernel n M) MeasurableSet.univ hB hf'_int.integrableOn, Measure.restrict_univ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by simp)

private theorem posteriorPredictiveMatrix_branch_ae {𝓧₀ 𝓧 : Type*} [MeasurableSpace 𝓧₀]
    [MeasurableSpace 𝓧] (n : ℕ) (M₀ : POVM 𝓧₀ (Fin n → ι)) (M : POVM 𝓧 (Fin n → ι))
    (k : 𝓧₀ → 𝓧) (hk : MeasurableEmbedding k) {w : ℝ} (hw : 0 < w) (r : Measure 𝓧)
    (hp : priorOutcomeMeasure n M = ENNReal.ofReal w • (priorOutcomeMeasure n M₀).map k + r)
    (hr : ∀ B₀ : Set 𝓧₀, MeasurableSet B₀ → r (k '' B₀) = 0)
    (hker : ∀ (B₀ : Set 𝓧₀) (φ : ℙ ℂ (ι → ℂ)), MeasurableSet B₀ →
      (outcomeKernel n M φ).real (k '' B₀) = w * (outcomeKernel n M₀ φ).real B₀) :
    ∀ᵐ x₀ ∂priorOutcomeMeasure n M₀,
      posteriorPredictiveMatrix n M (k x₀) = posteriorPredictiveMatrix n M₀ x₀ := by
  let p := priorOutcomeMeasure n M
  let p₀ := priorOutcomeMeasure n M₀
  have hentry : ∀ i j : ι, (fun x₀ ↦ posteriorPredictiveMatrix n M (k x₀) i j) =ᵐ[p₀]
      fun x₀ ↦ posteriorPredictiveMatrix n M₀ x₀ i j := fun i j ↦ by
    have hint1 : Integrable (fun x₀ ↦ posteriorPredictiveMatrix n M (k x₀) i j) p₀ :=
      Integrable.of_bound
        (((measurable_kernel_matrixExpectation (posteriorKernel n M) measurable_pureState).comp
          hk.measurable).eval_matrix).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun x₀ ↦ densityMatrix_entry_norm_le_two
          (posteriorPredictiveMatrix_isDensityMatrix n M (k x₀)) i j)
    have hint2 : Integrable (fun x₀ ↦ posteriorPredictiveMatrix n M₀ x₀ i j) p₀ :=
      Integrable.of_bound
        ((measurable_kernel_matrixExpectation (posteriorKernel n M₀)
          measurable_pureState).eval_matrix).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun x₀ ↦
          densityMatrix_entry_norm_le_two (posteriorPredictiveMatrix_isDensityMatrix n M₀ x₀) i j)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint1 hint2 fun B₀ hB₀ _ ↦ ?_
    have hB : MeasurableSet (k '' B₀) := hk.measurableSet_image.mpr hB₀
    have hres : p.restrict (k '' B₀) = ENNReal.ofReal w • ((p₀.map k).restrict (k '' B₀)) := by
      rw [show p = priorOutcomeMeasure n M from rfl, hp, Measure.restrict_add,
        Measure.restrict_smul, Measure.restrict_eq_zero.mpr (hr B₀ hB₀), add_zero]
    have hlhs : ∫ x in k '' B₀, posteriorPredictiveMatrix n M x i j ∂p =
        w • ∫ x₀ in B₀, posteriorPredictiveMatrix n M (k x₀) i j ∂p₀ := by
      rw [hres, integral_smul_measure, ENNReal.toReal_ofReal hw.le]
      change w • ∫ x in k '' B₀, posteriorPredictiveMatrix n M x i j ∂(p₀.map k) = _
      rw [hk.setIntegral_map, hk.injective.preimage_image B₀]
    have hrhs : ∫ x in k '' B₀, posteriorPredictiveMatrix n M x i j ∂p =
        w • ∫ x₀ in B₀, posteriorPredictiveMatrix n M₀ x₀ i j ∂p₀ := by
      rw [setIntegral_posteriorPredictiveMatrix_entry n M hB i j]
      simp_rw [hker B₀ _ hB₀, ← smul_smul, integral_smul]
      rw [← setIntegral_posteriorPredictiveMatrix_entry n M₀ hB₀ i j]
    have hsmul := hlhs.symm.trans hrhs
    simp only [Complex.real_smul] at hsmul
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne') hsmul
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with x₀ hx₀
  ext i j; exact hx₀ i j

theorem posteriorPredictiveMatrix_branchMixturePOVM_inl_ae (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hlam : 0 < lam) :
    ∀ᵐ x₁ ∂priorOutcomeMeasure n M₁,
      posteriorPredictiveMatrix n (branchMixturePOVM M₁ M₂ h0 h1) (Sum.inl x₁) =
        posteriorPredictiveMatrix n M₁ x₁ := by
  refine posteriorPredictiveMatrix_branch_ae n M₁ (branchMixturePOVM M₁ M₂ h0 h1) Sum.inl
    MeasurableEmbedding.inl hlam
    (ENNReal.ofReal (1 - lam) • (priorOutcomeMeasure n M₂).map Sum.inr)
    (priorOutcomeMeasure_branchMixturePOVM n M₁ M₂ h0 h1) (fun B₁ hB₁ ↦ ?_) (fun B₁ φ hB₁ ↦ ?_)
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply measurable_inr
      ((MeasurableEmbedding.inl (β := 𝓧₂)).measurableSet_image.mpr hB₁),
      show Sum.inr ⁻¹' (Sum.inl '' B₁ : Set (𝓧₁ ⊕ 𝓧₂)) = ∅ by ext; simp, measure_empty, mul_zero]
  · have hB := (MeasurableEmbedding.inl (β := 𝓧₂)).measurableSet_image.mpr hB₁
    rw [Measure.real_def, outcomeKernel_branchMixturePOVM, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_inl hB, Measure.map_apply measurable_inr hB,
      Sum.inl_injective.preimage_image B₁,
      show Sum.inr ⁻¹' (Sum.inl '' B₁ : Set (𝓧₁ ⊕ 𝓧₂)) = ∅ by ext; simp, measure_empty, mul_zero,
      add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ← Measure.real_def]

theorem posteriorPredictiveMatrix_branchMixturePOVM_inr_ae (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hlam : 0 < 1 - lam) :
    ∀ᵐ x₂ ∂priorOutcomeMeasure n M₂,
      posteriorPredictiveMatrix n (branchMixturePOVM M₁ M₂ h0 h1) (Sum.inr x₂) =
        posteriorPredictiveMatrix n M₂ x₂ := by
  refine posteriorPredictiveMatrix_branch_ae n M₂ (branchMixturePOVM M₁ M₂ h0 h1) Sum.inr
    MeasurableEmbedding.inr hlam (ENNReal.ofReal lam • (priorOutcomeMeasure n M₁).map Sum.inl)
    ((priorOutcomeMeasure_branchMixturePOVM n M₁ M₂ h0 h1).trans (add_comm _ _))
    (fun B₂ hB₂ ↦ ?_) (fun B₂ φ hB₂ ↦ ?_)
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply measurable_inl
      ((MeasurableEmbedding.inr (α := 𝓧₁)).measurableSet_image.mpr hB₂),
      show Sum.inl ⁻¹' (Sum.inr '' B₂ : Set (𝓧₁ ⊕ 𝓧₂)) = ∅ by ext; simp, measure_empty, mul_zero]
  · have hB := (MeasurableEmbedding.inr (α := 𝓧₁)).measurableSet_image.mpr hB₂
    rw [Measure.real_def, outcomeKernel_branchMixturePOVM, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_inl hB, Measure.map_apply measurable_inr hB,
      show Sum.inl ⁻¹' (Sum.inr '' B₂ : Set (𝓧₁ ⊕ 𝓧₂)) = ∅ by ext; simp,
      Sum.inr_injective.preimage_image B₂, measure_empty, mul_zero, zero_add, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ← Measure.real_def]

theorem optimizedEntropyRisk_branchMixturePOVM (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    optimizedEntropyRisk n (branchMixturePOVM M₁ M₂ h0 h1) =
      lam * optimizedEntropyRisk n M₁ + (1 - lam) * optimizedEntropyRisk n M₂ := by
  let M := branchMixturePOVM M₁ M₂ h0 h1
  let F : 𝓧₁ ⊕ 𝓧₂ → ℝ := fun x ↦ (posteriorPredictiveMatrix n M x).vonNeumannEntropy
  have hint : ∀ (ν : Measure (𝓧₁ ⊕ 𝓧₂)), IsFiniteMeasure ν → Integrable F ν := fun ν _ ↦
    Integrable.of_mem_Icc 0 (Real.log (Fintype.card ι))
      (measurable_vonNeumannEntropy_posteriorPredictiveState n M).aemeasurable
      (Filter.Eventually.of_forall fun x ↦
        ⟨(posteriorPredictiveState n M x).2.vonNeumannEntropy_nonneg,
          (posteriorPredictiveState n M x).2.vonNeumannEntropy_le_log_card⟩)
  have hsplit : optimizedEntropyRisk n M =
      lam * ∫ x₁, F (Sum.inl x₁) ∂priorOutcomeMeasure n M₁ +
        (1 - lam) * ∫ x₂, F (Sum.inr x₂) ∂priorOutcomeMeasure n M₂ := by
    rw [optimizedEntropyRisk_def, priorOutcomeMeasure_branchMixturePOVM]
    change ∫ x, F x ∂(ENNReal.ofReal lam • (priorOutcomeMeasure n M₁).map Sum.inl +
      ENNReal.ofReal (1 - lam) • (priorOutcomeMeasure n M₂).map Sum.inr) = _
    rw [integral_add_measure ((hint _ inferInstance).smul_measure ENNReal.ofReal_ne_top)
        ((hint _ inferInstance).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h1), MeasurableEmbedding.inl.integral_map,
      MeasurableEmbedding.inr.integral_map, smul_eq_mul, smul_eq_mul]
  have hterm1 : lam * ∫ x₁, F (Sum.inl x₁) ∂priorOutcomeMeasure n M₁ =
      lam * optimizedEntropyRisk n M₁ := by
    by_cases hlam0 : lam = 0
    · simp [hlam0]
    · have hae := posteriorPredictiveMatrix_branchMixturePOVM_inl_ae n M₁ M₂ h0 h1
        (lt_of_le_of_ne h0 (Ne.symm hlam0))
      have haeF : (fun x₁ ↦ F (Sum.inl x₁)) =ᵐ[priorOutcomeMeasure n M₁]
          fun x₁ ↦ (posteriorPredictiveMatrix n M₁ x₁).vonNeumannEntropy := by
        filter_upwards [hae] with x₁ hx₁; dsimp only [F]; rw [hx₁]
      rw [integral_congr_ae haeF, optimizedEntropyRisk_def]; rfl
  have hterm2 : (1 - lam) * ∫ x₂, F (Sum.inr x₂) ∂priorOutcomeMeasure n M₂ =
      (1 - lam) * optimizedEntropyRisk n M₂ := by
    by_cases hlam1 : lam = 1
    · simp [hlam1]
    · have hae := posteriorPredictiveMatrix_branchMixturePOVM_inr_ae n M₁ M₂ h0 h1
        (sub_pos.mpr (lt_of_le_of_ne h1 hlam1))
      have haeF : (fun x₂ ↦ F (Sum.inr x₂)) =ᵐ[priorOutcomeMeasure n M₂]
          fun x₂ ↦ (posteriorPredictiveMatrix n M₂ x₂).vonNeumannEntropy := by
        filter_upwards [hae] with x₂ hx₂; dsimp only [F]; rw [hx₂]
      rw [integral_congr_ae haeF, optimizedEntropyRisk_def]; rfl
  rw [hsplit, hterm1, hterm2]

theorem optimizedBayesRisk_branchMixturePOVM (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    optimizedBayesRisk n (branchMixturePOVM M₁ M₂ h0 h1) =
      ENNReal.ofReal lam * optimizedBayesRisk n M₁ +
        ENNReal.ofReal (1 - lam) * optimizedBayesRisk n M₂ := by
  rw [optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk,
    optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk,
    optimizedBayesRisk_eq_ofReal_optimizedEntropyRisk, optimizedEntropyRisk_branchMixturePOVM,
    ENNReal.ofReal_add (mul_nonneg h0 (optimizedEntropyRisk_nonneg n M₁))
      (mul_nonneg (sub_nonneg.mpr h1) (optimizedEntropyRisk_nonneg n M₂)),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (sub_nonneg.mpr h1)]

/-- **Lemma (Affinity under branch-labelled randomized measurements)**
(`lem:measurement_affinity`, `main.tex` L604-618): the optimized prediction risk is affine under
branch-labelled convex combinations of POVMs. -/
theorem lem_measurement_affinity (n : ℕ) (M₁ : POVM 𝓧₁ (Fin n → ι))
    (M₂ : POVM 𝓧₂ (Fin n → ι)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    optimizedEntropyRisk n (branchMixturePOVM M₁ M₂ h0 h1) =
        lam * optimizedEntropyRisk n M₁ + (1 - lam) * optimizedEntropyRisk n M₂ ∧
      optimizedBayesRisk n (branchMixturePOVM M₁ M₂ h0 h1) =
        ENNReal.ofReal lam * optimizedBayesRisk n M₁ +
          ENNReal.ofReal (1 - lam) * optimizedBayesRisk n M₂ :=
  ⟨optimizedEntropyRisk_branchMixturePOVM n M₁ M₂ h0 h1,
    optimizedBayesRisk_branchMixturePOVM n M₁ M₂ h0 h1⟩

end Affinity

end RandomizedMeasurementsAffinity

end Papers.arxiv_2609_10072
