module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Nayak, Julia White, Urchade
   Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George
   Hurn-Maloney, Ash Lewis, "Correcting Stochastic Update Bias in Preconditioned Language Model
   Optimizers", arXiv:2605.20756 (v1), https://arxiv.org/abs/2605.20756v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20756.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Bias Decomposition and Delta-Method Inverse Reduction (`arxiv:2605.20756v1`)

Formalization of Sections 2.3, 3, 4, Theorem 1 (`thm:bias-reduction`), and Appendices B.1–B.2
of `arxiv:2605.20756v1` in Lean 4 with standard Lean axioms:

1. **Finite-Sample Bias Decomposition & Cross-Fitting** (`sec:two-biases`, `sec:method`,
   `thm:bias-reduction` displays 1–2): `condUpdateBias_scalar_ae_eq_coupling_add_inverse`,
   `condUpdateBias_matrix_ae_eq_coupling_add_inverse`, `integral_mul_sub_eq_of_indepFun`,
   `integral_mulVec_sub_eq_of_indepFun`, `integral_toEuclideanCLM_sub_eq_of_indepFun`, and
   witnesses `exists_condIndepFun_couplingBias_eq_and_ne`,
   `exists_twoPoint_sameBatch_vs_crossfit_bias` (`\eqref{eq:not-unbiased}`).
2. **Smoothness, Exact Derivatives, and Strict Jensen Upward Bias** (`sec:inverse-bias`,
   `eq:jensen-inverse-bias`): `ContDiffOn ℝ 4`, exact 1st–4th `iteratedDerivWithin` formulas,
   strict Jensen upward bias (`invDamped_lt_integral_of_variance_pos`,
   `invRootDamped_lt_integral_of_variance_pos`), and `{0.5, 1.5}` witness
   `exists_twoPoint_invDamped_bias_strict`.
3. **Delta-Method Inverse & Inverse-Root Bias Reduction Rates** (`thm:bias-reduction`,
   `app:delta-method-inverse`, `app:inverse-root-proof`): plug-in curvature perturbations
   `abs_inv_cube_sub_le` and `abs_inv_cube_sub_linear_le`, `O(m⁻¹)` vs `O(m⁻³/²)` / `O(m⁻²)`
   bounds, full Theorem 1 (`thm_bias_reduction_diagonal_cond`,
   `thm_bias_reduction_aligned_matrix_cond`), and the Shampoo eigenbasis-rotation caveat
   (`l2_opNorm_matrixCorrectedInvRoot_sub_le`, `frobenius_norm_basis_rotation_error_le`).
4. **Jackknife Inverse-Bias Cancellation** (`app:jackknife-correction`, `eq:jackknife`):
   cancellation of the leading `m⁻¹` bias term via
   `integral_jackknifeInvCorrected_sub_eq_of_second_order_bias` and
   `integral_jackknifeInvCorrected_matrixInv_sub_eq`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2605_20756

/-! ### 1. Finite-Sample Bias Decomposition & Cross-Fitting -/

section ScalarBiasDecomposition

variable {Ω : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}

/-- On `L²(P)`, `couplingBiasScalar` agrees a.e. with `cov[hHat, gHat; P | m']`. -/
theorem couplingBiasScalar_ae_eq_condCov (hm' : m' ≤ mΩ) [IsFiniteMeasure P]
    {hHat gHat : Ω → ℝ} (hh : MemLp hHat 2 P) (hg : MemLp gHat 2 P) :
    couplingBiasScalar m' P hHat gHat =ᵐ[P] cov[hHat, gHat; P | m'] := by
  filter_upwards [ProbabilityTheory.condCov_ae_eq_condExp_mul_sub_mul_condExp hm' hh hg]
    with ω hω
  rw [couplingBiasScalar_apply]; exact hω.symm

/-- Scalar update bias decomposes into `couplingBiasScalar` plus inverse-preconditioner bias. -/
theorem condUpdateBias_scalar_ae_eq_coupling_add_inverse {hHat gHat : Ω → ℝ} {hPop grad : ℝ}
    (hg_unbiased : P[gHat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ hHat ω * gHat ω) (fun _ ↦ hPop * grad) =ᵐ[P]
      fun ω ↦ couplingBiasScalar m' P hHat gHat ω + (P[hHat | m'] ω - hPop) * grad := by
  filter_upwards [hg_unbiased] with ω hω
  rw [condUpdateBias_apply, couplingBiasScalar_apply, hω]; ring

/-- Under `CondIndepFun`, scalar coupling bias vanishes almost surely. -/
theorem couplingBiasScalar_ae_eq_zero_of_condIndepFun [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {hHat gHat : Ω → ℝ}
    (hHg : ProbabilityTheory.CondIndepFun m' hm' hHat gHat P) (hh_meas : Measurable hHat)
    (hg_meas : Measurable gHat) (hh_int : Integrable hHat P) (hg_int : Integrable gHat P)
    (hhg_int : Integrable (fun ω ↦ hHat ω * gHat ω) P) :
    couplingBiasScalar m' P hHat gHat =ᵐ[P] 0 := by
  filter_upwards [hHg.condExp_fun_mul_ae_eq hh_meas hg_meas hh_int hg_int hhg_int] with ω hω
  rw [couplingBiasScalar_apply, Pi.zero_apply, hω, sub_self]

/-- Cross-fitting removes scalar coupling bias, leaving pure inverse-preconditioner bias. -/
theorem condUpdateBias_scalar_crossfit_ae_eq [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {hHat gHat : Ω → ℝ} {hPop grad : ℝ}
    (hHg : ProbabilityTheory.CondIndepFun m' hm' hHat gHat P) (hh_meas : Measurable hHat)
    (hg_meas : Measurable gHat) (hh_int : Integrable hHat P) (hg_int : Integrable gHat P)
    (hhg_int : Integrable (fun ω ↦ hHat ω * gHat ω) P)
    (hg_unbiased : P[gHat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ hHat ω * gHat ω) (fun _ ↦ hPop * grad) =ᵐ[P]
      fun ω ↦ (P[hHat | m'] ω - hPop) * grad := by
  filter_upwards [condUpdateBias_scalar_ae_eq_coupling_add_inverse hg_unbiased,
    couplingBiasScalar_ae_eq_zero_of_condIndepFun hm' hHg hh_meas hg_meas hh_int hg_int hhg_int]
    with ω h1 h2
  rw [h1, h2, Pi.zero_apply, zero_add]

/-- Unconditional (`IndepFun`) scalar cross-fitting identity `\eqref{eq:crossfit-update}`. -/
theorem integral_mul_sub_eq_of_indepFun {hHat gHat : Ω → ℝ} {hPop grad : ℝ}
    (hHg : ProbabilityTheory.IndepFun hHat gHat P) (hh_meas : AEStronglyMeasurable hHat P)
    (hg_meas : AEStronglyMeasurable gHat P) (hg_mean : ∫ ω, gHat ω ∂P = grad) :
    ∫ ω, hHat ω * gHat ω ∂P - hPop * grad = ((∫ ω, hHat ω ∂P) - hPop) * grad := by
  rw [hHg.integral_fun_mul_eq_mul_integral hh_meas hg_meas, hg_mean]; ring

end ScalarBiasDecomposition

section MatrixElementwiseCrossfit

open scoped Matrix.Norms.Elementwise

variable {Ω d : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [Fintype d] {P : Measure[mΩ] Ω}

private lemma norm_mulVec_elementwise_le (A : Matrix d d ℝ) (v : d → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card d : ℝ) * ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [Matrix.mulVec_apply, Real.norm_eq_abs]
  calc |∑ j : d, A i j * v j|
      ≤ ∑ j : d, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : d, |A i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ _j : d, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
        (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := i) (j := j))
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card d : ℝ) * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Same-batch matrix update bias decomposes into `couplingBiasMat + inverseBiasMat`. -/
theorem condUpdateBias_matrix_ae_eq_coupling_add_inverse {Hhat : Ω → Matrix d d ℝ}
    {ghat : Ω → d → ℝ} {H : Matrix d d ℝ} {grad : d → ℝ}
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ Hhat ω *ᵥ ghat ω) (fun _ ↦ H *ᵥ grad) =ᵐ[P]
      fun ω ↦ couplingBiasMat m' P Hhat ghat ω + inverseBiasMat m' P Hhat H grad ω := by
  filter_upwards [hg_unbiased] with ω hω
  rw [condUpdateBias_apply, couplingBiasMat_apply, inverseBiasMat_apply, hω, Matrix.sub_mulVec]
  abel

/-- Cross-fitting eliminates `couplingBiasMat` almost surely under `CondIndepFun`. -/
theorem couplingBiasMat_ae_eq_zero_of_condIndepFun [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → d → ℝ}
    (hHg : ProbabilityTheory.CondIndepFun m' hm' Hhat ghat P) (hH_meas : Measurable Hhat)
    (hg_meas : Measurable ghat) (hH_int : Integrable Hhat P) (hg_int : Integrable ghat P)
    (hHg_int : Integrable (fun ω ↦ Hhat ω *ᵥ ghat ω) P) :
    couplingBiasMat m' P Hhat ghat =ᵐ[P] 0 := by
  filter_upwards [hHg.condExp_mulVec_ae_eq hH_meas hg_meas hH_int hg_int hHg_int] with ω hω
  rw [couplingBiasMat_apply, Pi.zero_apply, hω, sub_self]

/-- Cross-fitted matrix update bias equals `inverseBiasMat m' P Hhat H grad` almost surely. -/
theorem condUpdateBias_matrix_crossfit_ae_eq [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → d → ℝ} {H : Matrix d d ℝ}
    {grad : d → ℝ} (hHg : ProbabilityTheory.CondIndepFun m' hm' Hhat ghat P)
    (hH_meas : Measurable Hhat) (hg_meas : Measurable ghat) (hH_int : Integrable Hhat P)
    (hg_int : Integrable ghat P) (hHg_int : Integrable (fun ω ↦ Hhat ω *ᵥ ghat ω) P)
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ Hhat ω *ᵥ ghat ω) (fun _ ↦ H *ᵥ grad) =ᵐ[P]
      inverseBiasMat m' P Hhat H grad := by
  filter_upwards [condUpdateBias_matrix_ae_eq_coupling_add_inverse hg_unbiased,
    couplingBiasMat_ae_eq_zero_of_condIndepFun hm' hHg hH_meas hg_meas hH_int hg_int hHg_int]
    with ω h1 h2
  rw [h1, h2, Pi.zero_apply, zero_add]

/-- Norm bound on cross-fitted matrix update bias under `Matrix.Norms.Elementwise`. -/
theorem norm_condUpdateBias_matrix_crossfit_ae_le [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → d → ℝ} {H : Matrix d d ℝ}
    {grad : d → ℝ} (hHg : ProbabilityTheory.CondIndepFun m' hm' Hhat ghat P)
    (hH_meas : Measurable Hhat) (hg_meas : Measurable ghat) (hH_int : Integrable Hhat P)
    (hg_int : Integrable ghat P) (hHg_int : Integrable (fun ω ↦ Hhat ω *ᵥ ghat ω) P)
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    ∀ᵐ ω ∂P, ‖condUpdateBias m' P (fun ω' ↦ Hhat ω' *ᵥ ghat ω') (fun _ ↦ H *ᵥ grad) ω‖ ≤
      (Fintype.card d : ℝ) * ‖P[Hhat | m'] ω - H‖ * ‖grad‖ := by
  filter_upwards [condUpdateBias_matrix_crossfit_ae_eq hm' hHg hH_meas hg_meas hH_int hg_int
    hHg_int hg_unbiased] with ω hω
  rw [hω, inverseBiasMat_apply]; exact norm_mulVec_elementwise_le _ _

end MatrixElementwiseCrossfit

section MatrixL2OperatorCrossfit

open scoped Matrix.Norms.L2Operator

variable {Ω d : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [Fintype d] [DecidableEq d] {P : Measure[mΩ] Ω}

private def mulVecBilinOp : Matrix d d ℝ →L[ℝ] (d → ℝ) →L[ℝ] (d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun A B ↦ by ext v i; simp
      map_smul' := fun c A ↦ by ext v i; simp }

private def toEuclideanCLMBilinOp :
    Matrix d d ℝ →L[ℝ] EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A
      map_add' := map_add _
      map_smul' := map_smul _ }

/-- Unconditional (`IndepFun`) matrix cross-fitting factorization for `*ᵥ`. -/
theorem integral_mulVec_sub_eq_of_indepFun {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → d → ℝ}
    {H : Matrix d d ℝ} {grad : d → ℝ} (hHg : ProbabilityTheory.IndepFun Hhat ghat P)
    (hH_int : Integrable Hhat P) (hg_int : Integrable ghat P)
    (hg_mean : ∫ ω, ghat ω ∂P = grad) :
    (∫ ω, Hhat ω *ᵥ ghat ω ∂P) - H *ᵥ grad = ((∫ ω, Hhat ω ∂P) - H) *ᵥ grad := by
  have : CompleteSpace (Matrix d d ℝ) := FiniteDimensional.completeSpace ℝ (Matrix d d ℝ)
  have hfac := hHg.integral_bilin hH_int hg_int (mulVecBilinOp (d := d))
  change ∫ ω, Hhat ω *ᵥ ghat ω ∂P = (∫ ω, Hhat ω ∂P) *ᵥ (∫ ω, ghat ω ∂P) at hfac
  rw [hfac, hg_mean, Matrix.sub_mulVec]

/-- Euclidean operator decomposition of `condUpdateBias` into coupling plus inverse bias. -/
theorem condUpdateBias_euclideanCLM_ae_eq_coupling_add_inverse {Hhat : Ω → Matrix d d ℝ}
    {ghat : Ω → EuclideanSpace ℝ d} {H : Matrix d d ℝ} {grad : EuclideanSpace ℝ d}
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω))
        (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H grad) =ᵐ[P]
      fun ω ↦ (P[fun ω' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω') (ghat ω') | m'] ω -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (P[Hhat | m'] ω) (P[ghat | m'] ω)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P[Hhat | m'] ω - H) grad := by
  filter_upwards [hg_unbiased] with ω hω
  rw [condUpdateBias_apply, hω, map_sub, sub_apply]; abel

/-- Cross-fitted Euclidean operator update bias reduces to
`Matrix.toEuclideanCLM (P[Hhat | m'] ω - H) grad` under `CondIndepFun`. -/
theorem condUpdateBias_euclideanCLM_crossfit_ae_eq [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {grad : EuclideanSpace ℝ d}
    (hHg : ProbabilityTheory.CondIndepFun m' hm' Hhat ghat P) (hH_meas : Measurable Hhat)
    (hg_meas : Measurable ghat) (hH_int : Integrable Hhat P) (hg_int : Integrable ghat P)
    (hHg_int : Integrable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω)) P)
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    condUpdateBias m' P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω))
        (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H grad) =ᵐ[P]
      fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (P[Hhat | m'] ω - H) grad := by
  filter_upwards [condUpdateBias_euclideanCLM_ae_eq_coupling_add_inverse hg_unbiased,
    hHg.condExp_toEuclideanCLM_ae_eq hH_meas hg_meas hH_int hg_int hHg_int] with ω h1 h2
  rw [h1, h2, sub_self, zero_add]

/-- Euclidean `ℓ²` operator-norm bound
`‖E[Hhat ghat | m'] - H grad‖ ≤ ‖E[Hhat | m'] - H‖ * ‖grad‖`. -/
theorem norm_condUpdateBias_euclideanCLM_crossfit_ae_le [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsFiniteMeasure P] {Hhat : Ω → Matrix d d ℝ} {ghat : Ω → EuclideanSpace ℝ d}
    {H : Matrix d d ℝ} {grad : EuclideanSpace ℝ d}
    (hHg : ProbabilityTheory.CondIndepFun m' hm' Hhat ghat P) (hH_meas : Measurable Hhat)
    (hg_meas : Measurable ghat) (hH_int : Integrable Hhat P) (hg_int : Integrable ghat P)
    (hHg_int : Integrable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω)) P)
    (hg_unbiased : P[ghat | m'] =ᵐ[P] fun _ ↦ grad) :
    ∀ᵐ ω ∂P, ‖condUpdateBias m' P (fun ω' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω') (ghat ω'))
        (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H grad) ω‖ ≤
      ‖P[Hhat | m'] ω - H‖ * ‖grad‖ := by
  filter_upwards [condUpdateBias_euclideanCLM_crossfit_ae_eq hm' hHg hH_meas hg_meas hH_int hg_int
    hHg_int hg_unbiased] with ω hω
  rw [hω, ← Matrix.l2_opNorm_toEuclideanCLM (P[Hhat | m'] ω - H)]
  exact ContinuousLinearMap.le_opNorm _ grad

/-- Unconditional (`IndepFun`) Euclidean operator cross-fitting identity. -/
theorem integral_toEuclideanCLM_sub_eq_of_indepFun {Hhat : Ω → Matrix d d ℝ}
    {ghat : Ω → EuclideanSpace ℝ d} {H : Matrix d d ℝ} {grad : EuclideanSpace ℝ d}
    (hHg : ProbabilityTheory.IndepFun Hhat ghat P) (hH_int : Integrable Hhat P)
    (hg_int : Integrable ghat P) (hg_mean : ∫ ω, ghat ω ∂P = grad) :
    (∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω) ∂P) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) H grad =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((∫ ω, Hhat ω ∂P) - H) grad := by
  have : CompleteSpace (Matrix d d ℝ) := FiniteDimensional.completeSpace ℝ (Matrix d d ℝ)
  have hfac := hHg.integral_bilin hH_int hg_int (toEuclideanCLMBilinOp (d := d))
  change ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (Hhat ω) (ghat ω) ∂P =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (∫ ω, Hhat ω ∂P) (∫ ω, ghat ω ∂P) at hfac
  rw [hfac, hg_mean, map_sub, sub_apply]

end MatrixL2OperatorCrossfit

section BiasWitnesses

private lemma integral_uniformBoolPair (f : Bool → ℝ) :
    ∫ ω, f ω ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) =
      (f false + f true) / 2 := by
  have hF0 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (false : Bool)) := ⟨by simp⟩
  have hF1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (true : Bool)) := ⟨by simp⟩
  rw [integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; norm_num; ring

/-- Finite conditional-independence witness separating cross-fitted vanishing coupling bias from
same-batch nonzero coupling bias (`\eqref{eq:coupling-bias}`, `\eqref{eq:not-unbiased}`). -/
theorem exists_condIndepFun_couplingBias_eq_and_ne :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X Y Z : Bool × Bool × Bool → ℝ)
      (m' : MeasurableSpace (Bool × Bool × Bool)) (hm' : m' ≤ Prod.instMeasurableSpace),
      ProbabilityTheory.CondIndepFun m' hm' X Y μ ∧
      couplingBiasScalar m' μ X Y =ᵐ[μ] 0 ∧ cov[X, Y; μ | m'] =ᵐ[μ] 0 ∧
      ¬ ProbabilityTheory.CondIndepFun m' hm' X Z μ ∧
      ¬ (couplingBiasScalar m' μ X Z =ᵐ[μ] 0) ∧ ¬ (cov[X, Z; μ | m'] =ᵐ[μ] 0) := by
  obtain ⟨μ, hμ, X, Y, Z, _, _, _, _, _, _, _, m', hm', hXY, hmulXY, hcovXY, hXZ,
    hmulXZ, hcovXZ⟩ := ProbabilityTheory.exists_condIndepFun_condExp_mul_eq_and_ne
  refine ⟨μ, hμ, X, Y, Z, m', hm', hXY, ?_, hcovXY, hXZ, ?_, hcovXZ⟩
  · filter_upwards [hmulXY] with ω hω
    rw [couplingBiasScalar_apply, Pi.zero_apply, show (fun ω' ↦ X ω' * Y ω') = X * Y from rfl,
      hω, Pi.mul_apply, sub_self]
  · intro h0; apply hmulXZ
    filter_upwards [h0] with ω hω
    rw [couplingBiasScalar_apply, Pi.zero_apply, show (fun ω' ↦ X ω' * Z ω') = X * Z from rfl,
      sub_eq_zero] at hω
    exact hω

/-- Explicit 2-point witness for `\eqref{eq:not-unbiased}`: for uniform `p ∈ {1, 2}`,
`g ∈ {1, 3}`, `E[p⁻¹ g] = 5/4 ≠ 3/2 = E[p⁻¹] E[g] ≠ 4/3 = (E[p])⁻¹ E[g]`. -/
theorem exists_twoPoint_sameBatch_vs_crossfit_bias :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p g : Ω → ℝ),
      (∀ ω, 0 < p ω) ∧ Integrable p P ∧ Integrable g P ∧
      Integrable (fun ω ↦ (p ω)⁻¹) P ∧ Integrable (fun ω ↦ (p ω)⁻¹ * g ω) P ∧
      ∫ ω, (p ω)⁻¹ * g ω ∂P ≠ (∫ ω, (p ω)⁻¹ ∂P) * ∫ ω, g ω ∂P ∧
      (∫ ω, (p ω)⁻¹ ∂P) * ∫ ω, g ω ∂P ≠ (∫ ω, p ω ∂P)⁻¹ * ∫ ω, g ω ∂P ∧
      ∫ ω, (p ω)⁻¹ * g ω ∂P ≠ (∫ ω, p ω ∂P)⁻¹ * ∫ ω, g ω ∂P := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let p : Bool → ℝ := fun b ↦ if b then 2 else 1
  let g : Bool → ℝ := fun b ↦ if b then 3 else 1
  refine ⟨Bool, inferInstance, P, hP, p, g, ?_, .of_finite, .of_finite, .of_finite, .of_finite,
    ?_, ?_, ?_⟩
  · intro b; cases b <;> norm_num [p]
  all_goals simp only [P, integral_uniformBoolPair, p, g]; norm_num

end BiasWitnesses

/-! ### 2. Smoothness, Exact Derivatives, and Strict Jensen Upward Bias -/

section DerivativesAndJensen

private lemma derivWithin_const_mul_add_rpow {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {lam c p : ℝ}
    (hpos : ∀ x ∈ I, 0 < x + lam) :
    Set.EqOn (derivWithin (fun x ↦ c * (x + lam) ^ p) I)
      (fun x ↦ c * p * (x + lam) ^ (p - 1)) I := fun x hx ↦ by
  have hd : HasDerivAt (fun y ↦ c * (y + lam) ^ p) (c * p * (x + lam) ^ (p - 1)) x := by
    have h := (((hasDerivAt_id x).add_const lam).rpow_const (p := p)
      (Or.inl (hpos x hx).ne')).const_mul c
    simpa only [id_eq, one_mul, mul_assoc] using h
  exact hd.hasDerivWithinAt.derivWithin (hU x hx)

private lemma iteratedDerivWithin_succ_rpow {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {lam c p : ℝ}
    (hpos : ∀ x ∈ I, 0 < x + lam) (k : ℕ) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin (k + 1) (fun y ↦ c * (y + lam) ^ p) I x =
      iteratedDerivWithin k (fun y ↦ c * p * (y + lam) ^ (p - 1)) I x := by
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr (derivWithin_const_mul_add_rpow hU hpos) hx

private lemma iteratedDerivWithin_rpow_four {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {lam p : ℝ}
    (hpos : ∀ x ∈ I, 0 < x + lam) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 1 (fun y ↦ (1 : ℝ) * (y + lam) ^ p) I x = p * (x + lam) ^ (p - 1) ∧
    iteratedDerivWithin 2 (fun y ↦ (1 : ℝ) * (y + lam) ^ p) I x =
      p * (p - 1) * (x + lam) ^ (p - 2) ∧
    iteratedDerivWithin 3 (fun y ↦ (1 : ℝ) * (y + lam) ^ p) I x =
      p * (p - 1) * (p - 2) * (x + lam) ^ (p - 3) ∧
    iteratedDerivWithin 4 (fun y ↦ (1 : ℝ) * (y + lam) ^ p) I x =
      p * (p - 1) * (p - 2) * (p - 3) * (x + lam) ^ (p - 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_succ_rpow hU hpos 0 hx, iteratedDerivWithin_zero, one_mul]
  · rw [iteratedDerivWithin_succ_rpow hU hpos 1 hx, iteratedDerivWithin_succ_rpow hU hpos 0 hx,
      iteratedDerivWithin_zero]; ring_nf
  · rw [iteratedDerivWithin_succ_rpow hU hpos 2 hx, iteratedDerivWithin_succ_rpow hU hpos 1 hx,
      iteratedDerivWithin_succ_rpow hU hpos 0 hx, iteratedDerivWithin_zero]; ring_nf
  · rw [iteratedDerivWithin_succ_rpow hU hpos 3 hx, iteratedDerivWithin_succ_rpow hU hpos 2 hx,
      iteratedDerivWithin_succ_rpow hU hpos 1 hx, iteratedDerivWithin_succ_rpow hU hpos 0 hx,
      iteratedDerivWithin_zero]; ring_nf

/-- `invDamped lam` is `C^4` on any subset `I ⊆ ℝ` with `∀ x ∈ I, 0 < x + lam`. -/
theorem contDiffOn_invDamped_of_pos {I : Set ℝ} {lam : ℝ} (hpos : ∀ x ∈ I, 0 < x + lam) :
    ContDiffOn ℝ 4 (invDamped lam) I := by
  rw [invDamped_def]
  exact (contDiffOn_id.add contDiffOn_const).inv fun x hx ↦ (hpos x hx).ne'

/-- `invDamped lam` (`lam > 0`) is `C^4` on `[0, ∞)`. -/
theorem contDiffOn_invDamped {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ 4 (invDamped lam) (Ici (0 : ℝ)) :=
  contDiffOn_invDamped_of_pos fun x hx ↦ by linarith [Set.mem_Ici.mp hx]

/-- `invDamped lam` (`lam > 0`) is `C^4` on `[a, b]` for `0 ≤ a`. -/
theorem contDiffOn_invDamped_Icc {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    ContDiffOn ℝ 4 (invDamped lam) (Icc a b) :=
  contDiffOn_invDamped_of_pos fun x hx ↦ by linarith [hx.1]

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invDamped lam` on `I` (`0 < x + lam`). -/
theorem iteratedDerivWithin_invDamped_of_pos {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {lam : ℝ}
    (hpos : ∀ x ∈ I, 0 < x + lam) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 1 (invDamped lam) I x = -(1 / (x + lam) ^ 2) ∧
    iteratedDerivWithin 2 (invDamped lam) I x = invDampedDeriv2 lam x ∧
    iteratedDerivWithin 3 (invDamped lam) I x = -(6 / (x + lam) ^ 4) ∧
    iteratedDerivWithin 4 (invDamped lam) I x = 24 / (x + lam) ^ 5 := by
  have heq : Set.EqOn (invDamped lam) (fun y ↦ (1 : ℝ) * (y + lam) ^ (-1 : ℝ)) I := fun y _ ↦ by
    dsimp only; rw [invDamped_apply, one_mul, Real.rpow_neg_one]
  rcases iteratedDerivWithin_rpow_four hU hpos (p := -1) hx with ⟨h1, h2, h3, h4⟩
  have hr : ∀ m : ℕ, (x + lam) ^ (-(m : ℝ)) = 1 / (x + lam) ^ m := fun m ↦ by
    rw [Real.rpow_neg (hpos x hx).le, Real.rpow_natCast, one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr heq hx, h1, show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      hr 2]; ring
  · rw [iteratedDerivWithin_congr heq hx, h2, invDampedDeriv2_apply,
      show (-1 - 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, hr 3]; ring
  · rw [iteratedDerivWithin_congr heq hx, h3, show (-1 - 3 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      hr 4]; ring
  · rw [iteratedDerivWithin_congr heq hx, h4, show (-1 - 4 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      hr 5]; ring

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invDamped lam` on `[0, ∞)` (`lam > 0`). -/
theorem iteratedDerivWithin_invDamped_Ici {lam : ℝ} (hlam : 0 < lam) {x : ℝ}
    (hx : x ∈ Ici (0 : ℝ)) :
    iteratedDerivWithin 1 (invDamped lam) (Ici 0) x = -(1 / (x + lam) ^ 2) ∧
    iteratedDerivWithin 2 (invDamped lam) (Ici 0) x = invDampedDeriv2 lam x ∧
    iteratedDerivWithin 3 (invDamped lam) (Ici 0) x = -(6 / (x + lam) ^ 4) ∧
    iteratedDerivWithin 4 (invDamped lam) (Ici 0) x = 24 / (x + lam) ^ 5 :=
  iteratedDerivWithin_invDamped_of_pos (uniqueDiffOn_Ici 0)
    (fun z hz ↦ by linarith [Set.mem_Ici.mp hz]) hx

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invDamped lam` on `[a, b]` (`0 ≤ a < b`). -/
theorem iteratedDerivWithin_invDamped_Icc {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a)
    (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 1 (invDamped lam) (Icc a b) x = -(1 / (x + lam) ^ 2) ∧
    iteratedDerivWithin 2 (invDamped lam) (Icc a b) x = invDampedDeriv2 lam x ∧
    iteratedDerivWithin 3 (invDamped lam) (Icc a b) x = -(6 / (x + lam) ^ 4) ∧
    iteratedDerivWithin 4 (invDamped lam) (Icc a b) x = 24 / (x + lam) ^ 5 :=
  iteratedDerivWithin_invDamped_of_pos (uniqueDiffOn_Icc hab) (fun z hz ↦ by linarith [hz.1]) hx

/-- Strict positivity of `invDampedDeriv2 lam x` on `0 ≤ x` (`lam > 0`). -/
theorem invDampedDeriv2_pos {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    0 < invDampedDeriv2 lam x := by rw [invDampedDeriv2_apply]; positivity

/-- Uniform derivative bounds on `[0, ∞)` for `invDamped lam` (`lam > 0`). -/
theorem abs_iteratedDerivWithin_invDamped_le {lam : ℝ} (hlam : 0 < lam) {x : ℝ}
    (hx : x ∈ Ici (0 : ℝ)) :
    |iteratedDerivWithin 2 (invDamped lam) (Ici 0) x| ≤ 2 / lam ^ 3 ∧
    |iteratedDerivWithin 3 (invDamped lam) (Ici 0) x| ≤ 6 / lam ^ 4 ∧
    |iteratedDerivWithin 4 (invDamped lam) (Ici 0) x| ≤ 24 / lam ^ 5 := by
  rcases iteratedDerivWithin_invDamped_Ici hlam hx with ⟨_, hd2, hd3, hd4⟩
  have hpos : 0 < x + lam := by linarith [Set.mem_Ici.mp hx]
  have hle : lam ≤ x + lam := by linarith [Set.mem_Ici.mp hx]
  rw [hd2, invDampedDeriv2_apply, hd3, hd4, abs_of_pos (by positivity), abs_neg,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr),
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr),
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)⟩

/-- `invRootDamped alpha lam0` is `C^4` on any subset `I ⊆ ℝ` with `∀ x ∈ I, 0 < x + lam0`. -/
theorem contDiffOn_invRootDamped_of_pos {I : Set ℝ} {alpha lam0 : ℝ}
    (hpos : ∀ x ∈ I, 0 < x + lam0) : ContDiffOn ℝ 4 (invRootDamped alpha lam0) I := by
  rw [invRootDamped_def]
  exact (contDiffOn_id.add contDiffOn_const).rpow_const_of_ne fun x hx ↦ (hpos x hx).ne'

/-- `invRootDamped alpha lam0` (`lam0 > 0`) is `C^4` on `[0, ∞)`. -/
theorem contDiffOn_invRootDamped {alpha lam0 : ℝ} (hlam0 : 0 < lam0) :
    ContDiffOn ℝ 4 (invRootDamped alpha lam0) (Ici (0 : ℝ)) :=
  contDiffOn_invRootDamped_of_pos fun x hx ↦ by linarith [Set.mem_Ici.mp hx]

/-- `invRootDamped alpha lam0` (`lam0 > 0`) is `C^4` on `[a, b]` for `0 ≤ a`. -/
theorem contDiffOn_invRootDamped_Icc {alpha lam0 a b : ℝ} (hlam0 : 0 < lam0) (ha : 0 ≤ a) :
    ContDiffOn ℝ 4 (invRootDamped alpha lam0) (Icc a b) :=
  contDiffOn_invRootDamped_of_pos fun x hx ↦ by linarith [hx.1]

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invRootDamped alpha lam0` on `I`. -/
theorem iteratedDerivWithin_invRootDamped_of_pos {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {alpha lam0 : ℝ} (hpos : ∀ x ∈ I, 0 < x + lam0) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 1 (invRootDamped alpha lam0) I x =
      -alpha * (x + lam0) ^ (-alpha - 1) ∧
    iteratedDerivWithin 2 (invRootDamped alpha lam0) I x =
      invRootDampedDeriv2 alpha lam0 x ∧
    iteratedDerivWithin 3 (invRootDamped alpha lam0) I x =
      -alpha * (alpha + 1) * (alpha + 2) * (x + lam0) ^ (-alpha - 3) ∧
    iteratedDerivWithin 4 (invRootDamped alpha lam0) I x =
      alpha * (alpha + 1) * (alpha + 2) * (alpha + 3) * (x + lam0) ^ (-alpha - 4) := by
  have heq : Set.EqOn (invRootDamped alpha lam0)
      (fun y ↦ (1 : ℝ) * (y + lam0) ^ (-alpha)) I := fun y _ ↦ by
    dsimp only; rw [invRootDamped_apply, one_mul]
  rcases iteratedDerivWithin_rpow_four hU hpos (p := -alpha) hx with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr heq hx, h1]
  · rw [iteratedDerivWithin_congr heq hx, h2, invRootDampedDeriv2_apply]; ring_nf
  · rw [iteratedDerivWithin_congr heq hx, h3]; ring_nf
  · rw [iteratedDerivWithin_congr heq hx, h4]; ring_nf

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invRootDamped alpha lam0` on `[0, ∞)`. -/
theorem iteratedDerivWithin_invRootDamped_Ici {alpha lam0 : ℝ} (hlam0 : 0 < lam0) {x : ℝ}
    (hx : x ∈ Ici (0 : ℝ)) :
    iteratedDerivWithin 1 (invRootDamped alpha lam0) (Ici 0) x =
      -alpha * (x + lam0) ^ (-alpha - 1) ∧
    iteratedDerivWithin 2 (invRootDamped alpha lam0) (Ici 0) x =
      invRootDampedDeriv2 alpha lam0 x ∧
    iteratedDerivWithin 3 (invRootDamped alpha lam0) (Ici 0) x =
      -alpha * (alpha + 1) * (alpha + 2) * (x + lam0) ^ (-alpha - 3) ∧
    iteratedDerivWithin 4 (invRootDamped alpha lam0) (Ici 0) x =
      alpha * (alpha + 1) * (alpha + 2) * (alpha + 3) * (x + lam0) ^ (-alpha - 4) :=
  iteratedDerivWithin_invRootDamped_of_pos (uniqueDiffOn_Ici 0)
    (fun z hz ↦ by linarith [Set.mem_Ici.mp hz]) hx

/-- Exact 1st–4th `iteratedDerivWithin` formulas for `invRootDamped` on `[a, b]`. -/
theorem iteratedDerivWithin_invRootDamped_Icc {alpha lam0 a b : ℝ} (hlam0 : 0 < lam0) (ha : 0 ≤ a)
    (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 1 (invRootDamped alpha lam0) (Icc a b) x =
      -alpha * (x + lam0) ^ (-alpha - 1) ∧
    iteratedDerivWithin 2 (invRootDamped alpha lam0) (Icc a b) x =
      invRootDampedDeriv2 alpha lam0 x ∧
    iteratedDerivWithin 3 (invRootDamped alpha lam0) (Icc a b) x =
      -alpha * (alpha + 1) * (alpha + 2) * (x + lam0) ^ (-alpha - 3) ∧
    iteratedDerivWithin 4 (invRootDamped alpha lam0) (Icc a b) x =
      alpha * (alpha + 1) * (alpha + 2) * (alpha + 3) * (x + lam0) ^ (-alpha - 4) :=
  iteratedDerivWithin_invRootDamped_of_pos (uniqueDiffOn_Icc hab) (fun z hz ↦ by linarith [hz.1])
    hx

/-- Strict positivity of `invRootDampedDeriv2 alpha lam0 x` on `0 ≤ x` (`alpha, lam0 > 0`). -/
theorem invRootDampedDeriv2_pos {alpha lam0 x : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0)
    (hx : 0 ≤ x) : 0 < invRootDampedDeriv2 alpha lam0 x := by
  rw [invRootDampedDeriv2_apply]
  exact mul_pos (mul_pos halpha (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

/-- Uniform derivative bounds on `[0, ∞)` for `invRootDamped alpha lam0` (`alpha, lam0 > 0`). -/
theorem abs_iteratedDerivWithin_invRootDamped_le {alpha lam0 : ℝ} (halpha : 0 < alpha)
    (hlam0 : 0 < lam0) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    |iteratedDerivWithin 2 (invRootDamped alpha lam0) (Ici 0) x| ≤
      alpha * (alpha + 1) * lam0 ^ (-alpha - 2) ∧
    |iteratedDerivWithin 3 (invRootDamped alpha lam0) (Ici 0) x| ≤
      alpha * (alpha + 1) * (alpha + 2) * lam0 ^ (-alpha - 3) ∧
    |iteratedDerivWithin 4 (invRootDamped alpha lam0) (Ici 0) x| ≤
      alpha * (alpha + 1) * (alpha + 2) * (alpha + 3) * lam0 ^ (-alpha - 4) := by
  rcases iteratedDerivWithin_invRootDamped_Ici (alpha := alpha) hlam0 hx with ⟨_, hd2, hd3, hd4⟩
  have hle : lam0 ≤ x + lam0 := by linarith [Set.mem_Ici.mp hx]
  have hpos : 0 < x + lam0 := by linarith
  rw [hd2, invRootDampedDeriv2_apply, hd3, hd4,
    abs_of_pos (mul_pos (mul_pos halpha (by linarith)) (Real.rpow_pos_of_pos hpos _)),
    show -alpha * (alpha + 1) * (alpha + 2) * (x + lam0) ^ (-alpha - 3) =
      -(alpha * (alpha + 1) * (alpha + 2) * (x + lam0) ^ (-alpha - 3)) by ring, abs_neg,
    abs_of_pos (mul_pos (mul_pos (mul_pos halpha (by linarith)) (by linarith))
      (Real.rpow_pos_of_pos hpos _)),
    abs_of_pos (mul_pos (mul_pos (mul_pos (mul_pos halpha (by linarith)) (by linarith))
      (by linarith)) (Real.rpow_pos_of_pos hpos _))]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam0 hle (by linarith))
      (by positivity),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam0 hle (by linarith))
      (by positivity),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam0 hle (by linarith))
      (by positivity)⟩

/-- Non-strict Jensen upward bias for `invDamped lam` (`\eqref{eq:jensen-inverse-bias}`). -/
theorem invDamped_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) :
    invDamped lam (∫ ω, X ω ∂P) ≤ ∫ ω, invDamped lam (X ω) ∂P := by
  simp_rw [invDamped_apply]; exact ProbabilityTheory.integral_inv_add_ge hlam hX_nonneg hX_int

/-- Strict Jensen upward bias for `invDamped lam` when `0 < Var[X; P]`. -/
theorem invDamped_lt_integral_of_variance_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P)
    (hvar : 0 < ProbabilityTheory.variance X P) :
    invDamped lam (∫ ω, X ω ∂P) < ∫ ω, invDamped lam (X ω) ∂P := by
  simp_rw [invDamped_apply]
  exact ProbabilityTheory.integral_inv_add_strict_lt_of_variance_pos hlam hX_nonneg hX_int hvar

/-- Non-strict Jensen upward bias for `invRootDamped alpha lam0`. -/
theorem invRootDamped_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {alpha lam0 : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P) :
    invRootDamped alpha lam0 (∫ ω, X ω ∂P) ≤ ∫ ω, invRootDamped alpha lam0 (X ω) ∂P := by
  simp_rw [invRootDamped_apply]
  exact ProbabilityTheory.integral_rpow_neg_add_ge halpha hlam0 hX_nonneg hX_int

/-- Strict Jensen upward bias for `invRootDamped alpha lam0` when `0 < Var[X; P]`. -/
theorem invRootDamped_lt_integral_of_variance_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {alpha lam0 : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_int : Integrable X P)
    (hvar : 0 < ProbabilityTheory.variance X P) :
    invRootDamped alpha lam0 (∫ ω, X ω ∂P) < ∫ ω, invRootDamped alpha lam0 (X ω) ∂P := by
  simp_rw [invRootDamped_apply]
  exact ProbabilityTheory.integral_rpow_neg_add_strict_lt_of_variance_pos halpha hlam0 hX_nonneg
    hX_int hvar

/-- Two-point `{0.5, 1.5}` witness from Section 2.2 (`E[p] = 1`, `E[1/p] = 4/3 > 1`). -/
theorem exists_twoPoint_invDamped_bias_strict :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p : Ω → ℝ), (∀ ω, 0 < p ω) ∧ Integrable p P ∧ Integrable (fun ω ↦ (p ω)⁻¹) P ∧
      ∫ ω, p ω ∂P = 1 ∧ ∫ ω, (p ω)⁻¹ ∂P = 4 / 3 ∧
      (∫ ω, p ω ∂P)⁻¹ < ∫ ω, (p ω)⁻¹ ∂P :=
  ProbabilityTheory.exists_twoPoint_inv_bias_strict

end DerivativesAndJensen

/-! ### 3. Delta-Method Bias Reduction, Full Theorem 1, and Rotation Caveat -/

section PlugInPerturbationAndRates

/-- Explicit plug-in curvature Lipschitz bound on `[0, ∞)`:
`|1 / (pBar + lam) ^ 3 - 1 / (p + lam) ^ 3| ≤ (3 / lam ^ 4) * |pBar - p|`. -/
theorem abs_inv_cube_sub_le {pBar p lam : ℝ} (hpBar : 0 ≤ pBar) (hp : 0 ≤ p) (hlam : 0 < lam) :
    |1 / (pBar + lam) ^ 3 - 1 / (p + lam) ^ 3| ≤ (3 / lam ^ 4) * |pBar - p| := by
  set u := pBar + lam; set v := p + lam
  have hu : lam ≤ u := by linarith
  have hv : lam ≤ v := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hdiff : 1 / u ^ 3 - 1 / v ^ 3 =
      -(pBar - p) * (1 / (u * v ^ 3) + 1 / (u ^ 2 * v ^ 2) + 1 / (u ^ 3 * v)) := by
    field_simp; simp only [u, v]; ring
  have h1 : 1 / (u * v ^ 3) ≤ 1 / lam ^ 4 := one_div_le_one_div_of_le (by positivity)
    ((show lam ^ 4 = lam * lam ^ 3 by ring).symm ▸
      mul_le_mul hu (pow_le_pow_left₀ hlam.le hv 3) (by positivity) hu_pos.le)
  have h2 : 1 / (u ^ 2 * v ^ 2) ≤ 1 / lam ^ 4 := one_div_le_one_div_of_le (by positivity)
    ((show lam ^ 4 = lam ^ 2 * lam ^ 2 by ring).symm ▸
      mul_le_mul (pow_le_pow_left₀ hlam.le hu 2) (pow_le_pow_left₀ hlam.le hv 2)
        (by positivity) (by positivity))
  have h3 : 1 / (u ^ 3 * v) ≤ 1 / lam ^ 4 := one_div_le_one_div_of_le (by positivity)
    ((show lam ^ 4 = lam ^ 3 * lam by ring).symm ▸
      mul_le_mul (pow_le_pow_left₀ hlam.le hu 3) hv (by positivity) (by positivity))
  have hsum_pos : 0 < 1 / (u * v ^ 3) + 1 / (u ^ 2 * v ^ 2) + 1 / (u ^ 3 * v) := by positivity
  have hle : 1 / (u * v ^ 3) + 1 / (u ^ 2 * v ^ 2) + 1 / (u ^ 3 * v) ≤ 3 / lam ^ 4 :=
    (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
  rw [hdiff, abs_mul, abs_neg, abs_of_pos hsum_pos]
  exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)

/-- Explicit second-order plug-in curvature Taylor bound on `[0, ∞)`:
`|1/(pBar + lam)^3 - (1/(p + lam)^3 - 3*(pBar - p)/(p + lam)^4)| ≤ (6/lam^5) * (pBar - p)^2`. -/
theorem abs_inv_cube_sub_linear_le {pBar p lam : ℝ} (hpBar : 0 ≤ pBar) (hp : 0 ≤ p)
    (hlam : 0 < lam) :
    |1 / (pBar + lam) ^ 3 - (1 / (p + lam) ^ 3 - 3 * (pBar - p) / (p + lam) ^ 4)| ≤
      (6 / lam ^ 5) * (pBar - p) ^ 2 := by
  set u := pBar + lam; set v := p + lam
  have hu : lam ≤ u := by linarith
  have hv : lam ≤ v := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hdiff : 1 / u ^ 3 - (1 / v ^ 3 - 3 * (pBar - p) / v ^ 4) =
      (pBar - p) ^ 2 * (3 / (u * v ^ 4) + 2 / (u ^ 2 * v ^ 3) + 1 / (u ^ 3 * v ^ 2)) := by
    field_simp; simp only [u, v]; ring
  have h1 : 3 / (u * v ^ 4) ≤ 3 / lam ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((show lam ^ 5 = lam * lam ^ 4 by ring).symm ▸
        mul_le_mul hu (pow_le_pow_left₀ hlam.le hv 4) (by positivity) hu_pos.le)
  have h2 : 2 / (u ^ 2 * v ^ 3) ≤ 2 / lam ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((show lam ^ 5 = lam ^ 2 * lam ^ 3 by ring).symm ▸
        mul_le_mul (pow_le_pow_left₀ hlam.le hu 2) (pow_le_pow_left₀ hlam.le hv 3)
          (by positivity) (by positivity))
  have h3 : 1 / (u ^ 3 * v ^ 2) ≤ 1 / lam ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((show lam ^ 5 = lam ^ 3 * lam ^ 2 by ring).symm ▸
        mul_le_mul (pow_le_pow_left₀ hlam.le hu 3) (pow_le_pow_left₀ hlam.le hv 2)
          (by positivity) (by positivity))
  have hsum_pos : 0 < 3 / (u * v ^ 4) + 2 / (u ^ 2 * v ^ 3) + 1 / (u ^ 3 * v ^ 2) := by positivity
  have hle : 3 / (u * v ^ 4) + 2 / (u ^ 2 * v ^ 3) + 1 / (u ^ 3 * v ^ 2) ≤ 6 / lam ^ 5 :=
    (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
  rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hsum_pos]
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (by ring)

private lemma diagCorrectedInv_ae_eq_deltaMethod {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {lam : ℝ} (hlam : 0 < lam) {X : ι → Ω → ℝ}
    (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) :
    (fun ω ↦ diagCorrectedInv lam (fun j ↦ X j ω)) =ᵐ[P]
      fun ω ↦ ProbabilityTheory.deltaMethodBiasCorrected (invDamped lam)
        (iteratedDerivWithin 2 (invDamped lam) (Ici 0)) (fun j ↦ X j ω) := by
  filter_upwards [ae_all_iff.mpr hmem] with ω hω
  have hmean : ProbabilityTheory.sampleMean (fun j ↦ X j ω) ∈ Ici (0 : ℝ) := by
    rw [Set.mem_Ici, ProbabilityTheory.sampleMean_apply]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hω j) (Nat.cast_nonneg _)
  rw [diagCorrectedInv_apply, ProbabilityTheory.deltaMethodBiasCorrected_apply, invDamped_apply,
    (iteratedDerivWithin_invDamped_Ici hlam hmean).2.1, invDampedDeriv2_apply]; ring

private lemma invRoot_ae_eq_deltaMethod {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {alpha lam0 : ℝ} (hlam0 : 0 < lam0) {X : ι → Ω → ℝ}
    (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) :
    (fun ω ↦ ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
      (invRootDampedDeriv2 alpha lam0) (fun j ↦ X j ω)) =ᵐ[P]
      fun ω ↦ ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
        (iteratedDerivWithin 2 (invRootDamped alpha lam0) (Ici 0)) (fun j ↦ X j ω) := by
  filter_upwards [ae_all_iff.mpr hmem] with ω hω
  have hmean : ProbabilityTheory.sampleMean (fun j ↦ X j ω) ∈ Ici (0 : ℝ) := by
    rw [Set.mem_Ici, ProbabilityTheory.sampleMean_apply]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hω j) (Nat.cast_nonneg _)
  rw [ProbabilityTheory.deltaMethodBiasCorrected_apply,
    ProbabilityTheory.deltaMethodBiasCorrected_apply,
    (iteratedDerivWithin_invRootDamped_Ici (alpha := alpha) hlam0 hmean).2.1]

/-- Uncorrected `O(m⁻¹)` bias bound for `invDamped lam (sampleMean X)`. -/
theorem abs_integral_inv_sampleMean_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) :
    |(∫ ω, invDamped lam (ProbabilityTheory.sampleMean (fun j ↦ X j ω)) ∂P) -
        invDamped lam (∫ ω, X i₀ ω ∂P)| ≤
      ProbabilityTheory.variance (X i₀) P / (lam ^ 3 * (Fintype.card ι : ℝ)) := by
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (ProbabilityTheory.abs_integral_comp_sampleMean_sub_le isClosed_Ici (convex_Ici 0)
    (uniqueDiffOn_Ici 0) ((contDiffOn_invDamped hlam).of_le (by norm_num))
    (fun z hz ↦ (abs_iteratedDerivWithin_invDamped_le hlam hz).1)
    i₀ h_indep h_ident hL2 (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω)).trans_eq ?_
  field_simp

/-- Order-`m⁻³/²` bias bound for `diagCorrectedInv lam` (`C³` regularity). -/
theorem abs_integral_diagCorrectedInv_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι) {lam : ℝ}
    (hlam : 0 < lam) {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, diagCorrectedInv lam (fun j ↦ X j ω) ∂P) - invDamped lam (∫ ω, X i₀ ω ∂P)| ≤
      (6 / lam ^ 4) * Real.sqrt (ProbabilityTheory.variance (X i₀) P * M4) *
        (Real.sqrt 3 / 6 + 1) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  rw [integral_congr_ae (diagCorrectedInv_ae_eq_deltaMethod hlam hmem)]
  exact ProbabilityTheory.abs_integral_deltaMethodBiasCorrected_sub_le hcard isClosed_Ici
    (convex_Ici 0) (uniqueDiffOn_Ici 0) ((contDiffOn_invDamped hlam).of_le (by norm_num))
    (fun z hz ↦ (abs_iteratedDerivWithin_invDamped_le hlam hz).2.1) i₀ h_indep h_ident hL4
    (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω) hM4

/-- Order-`m⁻²` bias bound for `diagCorrectedInv lam` (`C⁴` with bounded 4th moment). -/
theorem abs_integral_diagCorrectedInv_sub_le_of_bounded {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι) {lam : ℝ}
    (hlam : 0 < lam) {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, diagCorrectedInv lam (fun j ↦ X j ω) ∂P) - invDamped lam (∫ ω, X i₀ ω ∂P)| ≤
      ((2 / lam ^ 4) * Real.sqrt (ProbabilityTheory.variance (X i₀) P * M4) +
        (3 + 12 * Real.sqrt 3) / lam ^ 5 * M4) / (Fintype.card ι : ℝ) ^ 2 := by
  rw [integral_congr_ae (diagCorrectedInv_ae_eq_deltaMethod hlam hmem)]
  refine (ProbabilityTheory.abs_integral_deltaMethodBiasCorrected_sub_le_of_contDiff_four hcard
    isClosed_Ici (convex_Ici 0) (uniqueDiffOn_Ici 0) (contDiffOn_invDamped hlam)
    (fun z hz ↦ (abs_iteratedDerivWithin_invDamped_le hlam hz).2.1)
    (fun z hz ↦ (abs_iteratedDerivWithin_invDamped_le hlam hz).2.2) i₀ h_indep h_ident hL4
    (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω) hM4).trans_eq (by ring)

/-- Uncorrected `O(m⁻¹)` bias bound for `invRootDamped alpha lam0 (sampleMean X)`. -/
theorem abs_integral_invRoot_sampleMean_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {alpha lam0 : ℝ} (halpha : 0 < alpha)
    (hlam0 : 0 < lam0) {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) :
    |(∫ ω, invRootDamped alpha lam0 (ProbabilityTheory.sampleMean (fun j ↦ X j ω)) ∂P) -
        invRootDamped alpha lam0 (∫ ω, X i₀ ω ∂P)| ≤
      alpha * (alpha + 1) * lam0 ^ (-alpha - 2) * ProbabilityTheory.variance (X i₀) P /
        (2 * (Fintype.card ι : ℝ)) :=
  ProbabilityTheory.abs_integral_comp_sampleMean_sub_le isClosed_Ici (convex_Ici 0)
    (uniqueDiffOn_Ici 0) ((contDiffOn_invRootDamped hlam0).of_le (by norm_num))
    (fun z hz ↦ (abs_iteratedDerivWithin_invRootDamped_le halpha hlam0 hz).1)
    i₀ h_indep h_ident hL2 (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω)

/-- Order-`m⁻³/²` bias bound for `deltaMethodBiasCorrected (invRootDamped alpha lam0)`. -/
theorem abs_integral_deltaMethodCorrected_invRoot_sub_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι)
    {alpha lam0 : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0) {X : ι → Ω → ℝ} (i₀ : ι)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
          (invRootDampedDeriv2 alpha lam0) (fun j ↦ X j ω) ∂P) -
        invRootDamped alpha lam0 (∫ ω, X i₀ ω ∂P)| ≤
      (alpha * (alpha + 1) * (alpha + 2) * lam0 ^ (-alpha - 3)) *
          Real.sqrt (ProbabilityTheory.variance (X i₀) P * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  rw [integral_congr_ae (invRoot_ae_eq_deltaMethod hlam0 hmem)]
  exact ProbabilityTheory.abs_integral_deltaMethodBiasCorrected_sub_le hcard isClosed_Ici
    (convex_Ici 0) (uniqueDiffOn_Ici 0) ((contDiffOn_invRootDamped hlam0).of_le (by norm_num))
    (fun z hz ↦ (abs_iteratedDerivWithin_invRootDamped_le halpha hlam0 hz).2.1) i₀ h_indep
    h_ident hL4 (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω) hM4

/-- Order-`m⁻²` bias bound for `deltaMethodBiasCorrected (invRootDamped alpha lam0)`. -/
theorem abs_integral_deltaMethodCorrected_invRoot_sub_le_of_bounded {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (hcard : 2 ≤ Fintype.card ι) {alpha lam0 : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0)
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hmem : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) {M4 : ℝ}
    (hM4 : ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P ≤ M4) :
    |(∫ ω, ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
          (invRootDampedDeriv2 alpha lam0) (fun j ↦ X j ω) ∂P) -
        invRootDamped alpha lam0 (∫ ω, X i₀ ω ∂P)| ≤
      ((1 / 3 : ℝ) * (alpha * (alpha + 1) * (alpha + 2) * lam0 ^ (-alpha - 3)) *
          Real.sqrt (ProbabilityTheory.variance (X i₀) P * M4) +
        (1 / 8 + Real.sqrt 3 / 2) *
          (alpha * (alpha + 1) * (alpha + 2) * (alpha + 3) * lam0 ^ (-alpha - 4)) * M4) /
        (Fintype.card ι : ℝ) ^ 2 := by
  rw [integral_congr_ae (invRoot_ae_eq_deltaMethod hlam0 hmem)]
  exact ProbabilityTheory.abs_integral_deltaMethodBiasCorrected_sub_le_of_contDiff_four hcard
    isClosed_Ici (convex_Ici 0) (uniqueDiffOn_Ici 0) (contDiffOn_invRootDamped hlam0)
    (fun z hz ↦ (abs_iteratedDerivWithin_invRootDamped_le halpha hlam0 hz).2.1)
    (fun z hz ↦ (abs_iteratedDerivWithin_invRootDamped_le halpha hlam0 hz).2.2) i₀ h_indep
    h_ident hL4 (fun j ↦ by filter_upwards [hmem j] with ω hω; exact hω) hM4

end PlugInPerturbationAndRates

section DiagonalTheorem1

variable {Ω ι κ : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Fintype κ] {P : Measure[mΩ] Ω}

private def diagMulBilinCLM : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ LinearMap.toContinuousLinearMap
        { toFun := fun g ↦ diagPrecondUpdate h g
          map_add' := fun x y ↦ by ext k; simp [diagPrecondUpdate_apply, mul_add]
          map_smul' := fun c x ↦ by ext k; simp [diagPrecondUpdate_apply]; ring }
      map_add' := fun h₁ h₂ ↦ by ext g k; simp [diagPrecondUpdate_apply, add_mul]
      map_smul' := fun c h ↦ by ext g k; simp [diagPrecondUpdate_apply]; ring }

private lemma norm_diagPrecondUpdate_le (h g : κ → ℝ) : ‖diagPrecondUpdate h g‖ ≤ ‖h‖ * ‖g‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro k; rw [diagPrecondUpdate_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h k)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g k) (abs_nonneg _) (norm_nonneg _)

omit [Fintype ι] [Fintype κ] in
private lemma ae_condExpKernel_forall_nonneg [StandardBorelSpace Ω] [Countable ι] [Countable κ]
    (hm' : m' ≤ mΩ) [IsFiniteMeasure P] {X : ι → κ → Ω → ℝ}
    (hnn : ∀ k j, ∀ᵐ ω ∂P, 0 ≤ X j k ω) :
    ∀ᵐ ω ∂P, ∀ k j, ∀ᵐ ω' ∂(ProbabilityTheory.condExpKernel P m' ω), 0 ≤ X j k ω' := by
  refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
  have hbind : ∀ᵐ ω ∂(ProbabilityTheory.condExpKernel P m' ∘ₘ P.trim hm'), 0 ≤ X j k ω := by
    rw [ProbabilityTheory.condExpKernel_comp_trim hm']; exact hnn k j
  exact ae_of_ae_trim hm' (Measure.ae_ae_of_ae_bind
    (ProbabilityTheory.condExpKernel P m').measurable.aemeasurable hbind)

/-- **Theorem 1 (diagonal preconditioner, unconditional)**: `O(m⁻¹)` uncorrected vs `O(m⁻³/²)`
bias-corrected error in `κ → ℝ` sup norm. -/
theorem thm_bias_reduction_diagonal_integral [IsProbabilityMeasure P]
    (hcard : 2 ≤ Fintype.card ι) {lam sigmaSq M4 : ℝ} (hlam : 0 < lam)
    (hσ : 0 ≤ sigmaSq) (hM4_nn : 0 ≤ M4) {p : ι → κ → Ω → ℝ} (i₀ : ι)
    (h_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ p j k ω) P)
    (h_ident : ∀ k i, ProbabilityTheory.IdentDistrib (fun ω ↦ p i k ω) (fun ω ↦ p i₀ k ω) P P)
    (hL4 : ∀ k, MemLp (fun ω ↦ p i₀ k ω) 4 P) (hmem : ∀ k j, ∀ᵐ ω ∂P, 0 ≤ p j k ω)
    (hvar : ∀ k, ProbabilityTheory.variance (fun ω ↦ p i₀ k ω) P ≤ sigmaSq)
    (hM4 : ∀ k, ∫ ω, (p i₀ k ω - ∫ ω', p i₀ k ω' ∂P) ^ 4 ∂P ≤ M4)
    (hInt_hat : ∀ k, Integrable (fun ω ↦ invDamped lam
      (ProbabilityTheory.sampleMean (fun j ↦ p j k ω))) P)
    (hInt_tilde : ∀ k, Integrable (fun ω ↦ diagCorrectedInv lam (fun j ↦ p j k ω)) P) :
    ‖(∫ ω, (fun k ↦ invDamped lam (ProbabilityTheory.sampleMean (fun j ↦ p j k ω))) ∂P) -
        (fun k ↦ invDamped lam (∫ ω, p i₀ k ω ∂P))‖ ≤
      sigmaSq / (lam ^ 3 * (Fintype.card ι : ℝ)) ∧
    ‖(∫ ω, (fun k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)) ∂P) -
        (fun k ↦ invDamped lam (∫ ω, p i₀ k ω ∂P))‖ ≤
      (6 / lam ^ 4) * Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_⟩
  · rw [Pi.sub_apply, MeasureTheory.eval_integral hInt_hat k, Real.norm_eq_abs]
    exact (abs_integral_inv_sampleMean_sub_le hlam i₀ (h_indep k) (h_ident k)
      ((hL4 k).mono_exponent (by norm_num)) (hmem k)).trans
      (div_le_div_of_nonneg_right (hvar k) (by positivity))
  · rw [Pi.sub_apply, MeasureTheory.eval_integral hInt_tilde k, Real.norm_eq_abs]
    exact (abs_integral_diagCorrectedInv_sub_le hcard hlam i₀ (h_indep k) (h_ident k) (hL4 k)
      (hmem k) (hM4 k)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hvar k) hM4_nn))
        (by positivity)) (by positivity)) (by positivity))

/-- **Theorem 1 (`\label{thm:bias-reduction}`, diagonal cross-fitted case)**:
under `CondIndepFun` given `m' ≤ mΩ` and conditional i.i.d. moments under `condExpKernel`,
cross-fitting + delta-method correction bounds `‖E[hTilde_B * gHat_A | m'] - hPop * grad‖` by
`O(m⁻³/²) * ‖grad‖`. -/
theorem thm_bias_reduction_diagonal_cond [StandardBorelSpace Ω] (hm' : m' ≤ mΩ)
    [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι) {lam sigmaSq M4 : ℝ} (hlam : 0 < lam)
    (hM4_nn : 0 ≤ M4) {p : ι → κ → Ω → ℝ} (i₀ : ι) {gHat_A : Ω → κ → ℝ} {pPop grad : κ → ℝ}
    (hp_nonneg : ∀ k j, ∀ᵐ ω ∂P, 0 ≤ p j k ω)
    (hcond_iid : ∀ᵐ ω ∂P, ∀ k,
      ProbabilityTheory.iIndepFun (fun j ω' ↦ p j k ω') (ProbabilityTheory.condExpKernel P m' ω) ∧
      (∀ i, ProbabilityTheory.IdentDistrib (fun ω' ↦ p i k ω') (fun ω' ↦ p i₀ k ω')
        (ProbabilityTheory.condExpKernel P m' ω) (ProbabilityTheory.condExpKernel P m' ω)) ∧
      MemLp (fun ω' ↦ p i₀ k ω') 4 (ProbabilityTheory.condExpKernel P m' ω) ∧
      ∫ ω', p i₀ k ω' ∂(ProbabilityTheory.condExpKernel P m' ω) = pPop k ∧
      ProbabilityTheory.variance (fun ω' ↦ p i₀ k ω')
        (ProbabilityTheory.condExpKernel P m' ω) ≤ sigmaSq ∧
      ∫ ω', (p i₀ k ω' - pPop k) ^ 4 ∂(ProbabilityTheory.condExpKernel P m' ω) ≤ M4)
    (hH_meas : Measurable (fun ω k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)))
    (hg_meas : Measurable gHat_A)
    (hH_int : Integrable (fun ω k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)) P)
    (hg_int : Integrable gHat_A P)
    (hHg_int : Integrable (fun ω ↦ diagPrecondUpdate
      (fun k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)) (gHat_A ω)) P)
    (hIndep_cf : ProbabilityTheory.CondIndepFun m' hm'
      (fun ω k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)) gHat_A P)
    (hg_unbiased : P[gHat_A | m'] =ᵐ[P] fun _ ↦ grad) :
    (∀ᵐ ω ∂P, ‖P[fun ω' k ↦ diagCorrectedInv lam (fun j ↦ p j k ω') | m'] ω -
        (fun k ↦ invDamped lam (pPop k))‖ ≤
      (6 / lam ^ 4) * Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ᵐ ω ∂P, ‖condUpdateBias m' P
        (fun ω' ↦ diagPrecondUpdate (fun k ↦ diagCorrectedInv lam (fun j ↦ p j k ω'))
          (gHat_A ω'))
        (fun _ ↦ diagPrecondUpdate (fun k ↦ invDamped lam (pPop k)) grad) ω‖ ≤
      ((6 / lam ^ 4) * Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) * ‖grad‖) := by
  let hTilde : Ω → κ → ℝ := fun ω k ↦ diagCorrectedInv lam (fun j ↦ p j k ω)
  let hPop : κ → ℝ := fun k ↦ invDamped lam (pPop k)
  let C₂ : ℝ := (6 / lam ^ 4) * Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) /
    (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)
  have hce_proj : ∀ k, (fun ω ↦ P[hTilde | m'] ω k) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ hTilde ω' k | m'] ω := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).comp_condExp_comm hH_int
  have hce_kern : ∀ k, P[fun ω' ↦ hTilde ω' k | m'] =ᵐ[P]
      fun ω ↦ ∫ ω', hTilde ω' k ∂(ProbabilityTheory.condExpKernel P m' ω) := fun k ↦
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm'
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).integrable_comp hH_int)
  have hbound_pre : ∀ᵐ ω ∂P, ‖P[hTilde | m'] ω - hPop‖ ≤ C₂ := by
    filter_upwards [hcond_iid, ae_condExpKernel_forall_nonneg hm' hp_nonneg,
      ae_all_iff.mpr hce_proj, ae_all_iff.mpr hce_kern] with ω hiid hnn hproj hkern
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    rw [Pi.sub_apply, hproj k, hkern k, Real.norm_eq_abs]
    rcases hiid k with ⟨hind, hident, hL4, hmean, hvar, hM4⟩
    have hbd := abs_integral_diagCorrectedInv_sub_le hcard hlam i₀ hind hident hL4 (hnn k)
      (by simpa [hmean] using hM4)
    rw [hmean] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar hM4_nn))
        (by positivity)) (by positivity)) (by positivity))
  refine ⟨hbound_pre, ?_⟩
  have hfac := hIndep_cf.condExp_bilin_ae_eq (diagMulBilinCLM (κ := κ)) hH_meas hg_meas hH_int
    hg_int hHg_int
  change P[fun ω' ↦ diagPrecondUpdate (hTilde ω') (gHat_A ω') | m'] =ᵐ[P]
    fun ω ↦ diagPrecondUpdate (P[hTilde | m'] ω) (P[gHat_A | m'] ω) at hfac
  filter_upwards [hfac, hg_unbiased, hbound_pre] with ω hω hgω hbω
  have hsub : diagPrecondUpdate (P[hTilde | m'] ω) grad - diagPrecondUpdate hPop grad =
      diagPrecondUpdate (P[hTilde | m'] ω - hPop) grad := by
    ext k; simp [diagPrecondUpdate_apply]; ring
  rw [condUpdateBias_apply, hω, hgω, hsub]
  exact (norm_diagPrecondUpdate_le _ _).trans (mul_le_mul_of_nonneg_right hbω (norm_nonneg _))

end DiagonalTheorem1

section AlignedEigenbasisAndTheorem1

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- Conjugation by an orthogonal eigenbasis `Q` diagonalizes aligned microbatch matrices. -/
theorem transpose_mul_diagonal_mul_self_of_mem_orthogonalGroup {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (eigs : d → ℝ) :
    Qᵀ * (Q * Matrix.diagonal eigs * Qᵀ) * Q = Matrix.diagonal eigs ∧
      ∀ k : d, (Qᵀ * (Q * Matrix.diagonal eigs * Qᵀ) * Q) k k = eigs k := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' d ℝ).mp hQ
  have hdiag : Qᵀ * (Q * Matrix.diagonal eigs * Qᵀ) * Q = Matrix.diagonal eigs := by
    calc Qᵀ * (Q * Matrix.diagonal eigs * Qᵀ) * Q
        = (Qᵀ * Q) * Matrix.diagonal eigs * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eigs := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hdiag, fun k ↦ by rw [hdiag, Matrix.diagonal_apply_eq]⟩

/-- Averaging aligned-eigenbasis microbatch matrices produces the averaged diagonal in `Q`. -/
theorem microbatchMean_aligned_eigenbasis (Q : Matrix d d ℝ) (eigs : ι → d → ℝ) :
    microbatchMean (fun j ↦ Q * Matrix.diagonal (eigs j) * Qᵀ) =
      Q * Matrix.diagonal (fun k ↦ ProbabilityTheory.sampleMean (fun j ↦ eigs j k)) * Qᵀ := by
  rw [microbatchMean_apply]
  have hdiag : ∑ j : ι, Matrix.diagonal (eigs j) =
      Matrix.diagonal (fun k ↦ ∑ j : ι, eigs j k) := by
    ext i k; by_cases hik : i = k <;> simp [Matrix.sum_apply, hik]
  have hsum : ∑ j : ι, Q * Matrix.diagonal (eigs j) * Qᵀ =
      Q * Matrix.diagonal (fun k ↦ ∑ j : ι, eigs j k) * Qᵀ := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hdiag]
  have hsmul : (Fintype.card ι : ℝ)⁻¹ • Matrix.diagonal (fun k ↦ ∑ j : ι, eigs j k) =
      Matrix.diagonal (fun k ↦ ProbabilityTheory.sampleMean (fun j ↦ eigs j k)) := by
    ext i k; by_cases hik : i = k <;>
      simp [hik, ProbabilityTheory.sampleMean_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hsum, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul]

/-- The matrix power `(P̄ + λ₀ I)^(-α)` of aligned PSD microbatch matrices equals
`Q * diagonal (invRootDamped alpha lam0 ∘ sampleMean eigs) * Qᵀ`. -/
theorem rpow_microbatchMean_add_smul_aligned_eigenbasis {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) {eigs : ι → d → ℝ} (heigs : ∀ j k, 0 ≤ eigs j k)
    {alpha lam0 : ℝ} (hlam0 : 0 < lam0) :
    (microbatchMean (fun j ↦ Q * Matrix.diagonal (eigs j) * Qᵀ) + lam0 • (1 : Matrix d d ℝ)) ^
        (-alpha) =
      Q * Matrix.diagonal (fun k ↦ invRootDamped alpha lam0
        (ProbabilityTheory.sampleMean (fun j ↦ eigs j k))) * Qᵀ := by
  have hU : Q ∈ Matrix.unitaryGroup d ℝ := Matrix.mem_unitaryGroup_iff.mpr (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff d ℝ).mp hQ)
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff d ℝ).mp hQ
  have hadd : microbatchMean (fun j ↦ Q * Matrix.diagonal (eigs j) * Qᵀ) + lam0 • 1 =
      Q * Matrix.diagonal (fun k ↦ ProbabilityTheory.sampleMean (fun j ↦ eigs j k) + lam0) *
        Qᵀ := by
    rw [microbatchMean_aligned_eigenbasis]
    have h1 : Q * Matrix.diagonal (fun _ : d ↦ lam0) * Qᵀ = lam0 • (1 : Matrix d d ℝ) := by
      rw [show Matrix.diagonal (fun _ : d ↦ lam0) = lam0 • (1 : Matrix d d ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
    rw [← h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hnn : ∀ k, 0 ≤ ProbabilityTheory.sampleMean (fun j ↦ eigs j k) + lam0 := fun k ↦ by
    rw [ProbabilityTheory.sampleMean_apply]
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ heigs j k) (Nat.cast_nonneg _))
      hlam0.le
  have hpsd : (Matrix.diagonal
      (fun k ↦ ProbabilityTheory.sampleMean (fun j ↦ eigs j k) + lam0)).PosSemidef :=
    Matrix.PosSemidef.diagonal hnn
  have hrpow_diag : (Matrix.diagonal
      (fun k ↦ ProbabilityTheory.sampleMean (fun j ↦ eigs j k) + lam0)) ^ (-alpha) =
      Matrix.diagonal
        (fun k ↦ (ProbabilityTheory.sampleMean (fun j ↦ eigs j k) + lam0) ^ (-alpha)) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hnn (-alpha)
  rw [hadd]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, invRootDamped_apply, hrpow_diag] using
    hpsd.rpow_unitary_conj hU (-alpha)

/-- When `projMicrobatchDiag hPbar j k = eigs j k`, `matrixInvRootEig` reduces to
`deltaMethodBiasCorrected` along each coordinate. -/
theorem matrixInvRootEig_eq_deltaMethodBiasCorrected (alpha lam0 : ℝ) {P : ι → Matrix d d ℝ}
    (hPbar : (microbatchMean P).IsSymm) (eigs : ι → d → ℝ)
    (hproj : ∀ j k, projMicrobatchDiag hPbar j k = eigs j k) (k : d) :
    matrixInvRootEig alpha lam0 hPbar k = ProbabilityTheory.deltaMethodBiasCorrected
      (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k) := by
  rw [matrixInvRootEig_def]; dsimp only; congr 1; ext j; exact hproj j k

private lemma l2_opNorm_mem_orthogonalGroup_le {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) : ‖Q‖ ≤ 1 ∧ ‖Qᵀ‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by norm_num
  have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.mem_orthogonalGroup_iff' d ℝ).mp hQ]
    exact h1
  have hQn : ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg Q]
  exact ⟨hQn, by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose Q).symm ▸ hQn⟩

private lemma l2_opNorm_orthogonal_conj {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    (A : Matrix d d ℝ) : ‖Q * A * Qᵀ‖ = ‖A‖ := by
  rcases l2_opNorm_mem_orthogonalGroup_le hQ with ⟨hQn, hQtn⟩
  refine le_antisymm ?_ ?_
  · exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (Matrix.l2_opNorm_mul _ _) hQtn
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (by nlinarith [norm_nonneg A]))
  · have hA : A = Qᵀ * (Q * A * Qᵀ) * Q := by
      calc A = (Qᵀ * Q) * A * (Qᵀ * Q) := by
            rw [(Matrix.mem_orthogonalGroup_iff' d ℝ).mp hQ, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * A * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hA]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (Matrix.l2_opNorm_mul _ _) hQn
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (by nlinarith [norm_nonneg (Q * A * Qᵀ)]))

private def conjDiagCLM (Q : Matrix d d ℝ) : (d → ℝ) →L[ℝ] Matrix d d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ Q * Matrix.diagonal δ * Qᵀ
      map_add' := fun x y ↦ by
        change Q * Matrix.diagonal (fun i ↦ x i + y i) * Qᵀ = _
        rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        change Q * Matrix.diagonal (fun i ↦ c * x i) * Qᵀ = _
        rw [show Matrix.diagonal (fun i ↦ c * x i) = c • Matrix.diagonal x by
          ext i j; by_cases h : i = j <;> simp [h]]
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

/-- **Theorem 1 (aligned-eigenbasis matrix, unconditional)**: `O(m⁻¹)` uncorrected vs `O(m⁻³/²)`
corrected bias in `L2Operator` norm. -/
theorem thm_bias_reduction_aligned_matrix_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι)
    {alpha lam0 sigmaSq M4 : ℝ} (halpha : 0 < alpha) (hlam0 : 0 < lam0) (hσ : 0 ≤ sigmaSq)
    (hM4_nn : 0 ≤ M4) {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    {eigs : ι → d → Ω → ℝ} (i₀ : ι)
    (h_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ eigs j k ω) P)
    (h_ident : ∀ k i, ProbabilityTheory.IdentDistrib (fun ω ↦ eigs i k ω)
      (fun ω ↦ eigs i₀ k ω) P P)
    (hL4 : ∀ k, MemLp (fun ω ↦ eigs i₀ k ω) 4 P) (hmem : ∀ k j, ∀ᵐ ω ∂P, 0 ≤ eigs j k ω)
    (hvar : ∀ k, ProbabilityTheory.variance (fun ω ↦ eigs i₀ k ω) P ≤ sigmaSq)
    (hM4 : ∀ k, ∫ ω, (eigs i₀ k ω - ∫ ω', eigs i₀ k ω' ∂P) ^ 4 ∂P ≤ M4)
    (hInt_hat : Integrable (fun ω k ↦ invRootDamped alpha lam0
      (ProbabilityTheory.sampleMean (fun j ↦ eigs j k ω))) P)
    (hInt_tilde : Integrable (fun ω k ↦ ProbabilityTheory.deltaMethodBiasCorrected
      (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)) P) :
    ‖(∫ ω, Q * Matrix.diagonal (fun k ↦ invRootDamped alpha lam0
        (ProbabilityTheory.sampleMean (fun j ↦ eigs j k ω))) * Qᵀ ∂P) -
        Q * Matrix.diagonal (fun k ↦ invRootDamped alpha lam0 (∫ ω, eigs i₀ k ω ∂P)) * Qᵀ‖ ≤
      alpha * (alpha + 1) * lam0 ^ (-alpha - 2) * sigmaSq / (2 * (Fintype.card ι : ℝ)) ∧
    ‖(∫ ω, Q * Matrix.diagonal (fun k ↦ ProbabilityTheory.deltaMethodBiasCorrected
          (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0)
          (fun j ↦ eigs j k ω)) * Qᵀ ∂P) -
        Q * Matrix.diagonal (fun k ↦ invRootDamped alpha lam0 (∫ ω, eigs i₀ k ω ∂P)) * Qᵀ‖ ≤
      (alpha * (alpha + 1) * (alpha + 2) * lam0 ^ (-alpha - 3)) *
          Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) /
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h1 : ∀ k, Integrable (fun ω ↦ invRootDamped alpha lam0
      (ProbabilityTheory.sampleMean (fun j ↦ eigs j k ω))) P := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) k).integrable_comp hInt_hat
  have h2 : ∀ k, Integrable (fun ω ↦ ProbabilityTheory.deltaMethodBiasCorrected
      (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)) P :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) k).integrable_comp hInt_tilde
  change ‖(∫ ω, conjDiagCLM Q _ ∂P) - conjDiagCLM Q _‖ ≤ _ ∧
    ‖(∫ ω, conjDiagCLM Q _ ∂P) - conjDiagCLM Q _‖ ≤ _
  rw [(conjDiagCLM Q).integral_comp_comm hInt_hat, (conjDiagCLM Q).integral_comp_comm hInt_tilde,
    ← map_sub, ← map_sub]
  change ‖Q * Matrix.diagonal _ * Qᵀ‖ ≤ _ ∧ ‖Q * Matrix.diagonal _ * Qᵀ‖ ≤ _
  rw [l2_opNorm_orthogonal_conj hQ, l2_opNorm_orthogonal_conj hQ,
    Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
  have hlam_nn : 0 ≤ lam0 ^ (-alpha - 2) := (Real.rpow_pos_of_pos hlam0 _).le
  have hlam3_nn : 0 ≤ lam0 ^ (-alpha - 3) := (Real.rpow_pos_of_pos hlam0 _).le
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_⟩
  · rw [Pi.sub_apply, MeasureTheory.eval_integral h1 k, Real.norm_eq_abs]
    exact (abs_integral_invRoot_sampleMean_sub_le halpha hlam0 i₀ (h_indep k) (h_ident k)
      ((hL4 k).mono_exponent (by norm_num)) (hmem k)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvar k) (by positivity))
        (by positivity))
  · rw [Pi.sub_apply, MeasureTheory.eval_integral h2 k, Real.norm_eq_abs]
    exact (abs_integral_deltaMethodCorrected_invRoot_sub_le hcard halpha hlam0 i₀
      (h_indep k) (h_ident k) (hL4 k) (hmem k) (hM4 k)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (hvar k) hM4_nn)) (by positivity)) (by positivity))
      (by positivity))

/-- **Theorem 1 (`\label{thm:bias-reduction}`, aligned-eigenbasis conditional cross-fitted)**:
under `CondIndepFun` given `m' ≤ mΩ` and conditional i.i.d. eigenvalue moments,
`‖E[Htilde_B * gHat_A | m'] - H * grad‖ ≤ O(m⁻³/²) * ‖grad‖`. -/
theorem thm_bias_reduction_aligned_matrix_cond {Ω : Type*} {m' : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card ι) {alpha lam0 sigmaSq M4 : ℝ}
    (halpha : 0 < alpha) (hlam0 : 0 < lam0) (hM4_nn : 0 ≤ M4)
    {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) {eigs : ι → d → Ω → ℝ} (i₀ : ι)
    {gHat_A : Ω → EuclideanSpace ℝ d} {eigPop : d → ℝ} {grad : EuclideanSpace ℝ d}
    (heigs_nonneg : ∀ k j, ∀ᵐ ω ∂P, 0 ≤ eigs j k ω)
    (hcond_iid : ∀ᵐ ω ∂P, ∀ k,
      ProbabilityTheory.iIndepFun (fun j ω' ↦ eigs j k ω')
        (ProbabilityTheory.condExpKernel P m' ω) ∧
      (∀ i, ProbabilityTheory.IdentDistrib (fun ω' ↦ eigs i k ω') (fun ω' ↦ eigs i₀ k ω')
        (ProbabilityTheory.condExpKernel P m' ω) (ProbabilityTheory.condExpKernel P m' ω)) ∧
      MemLp (fun ω' ↦ eigs i₀ k ω') 4 (ProbabilityTheory.condExpKernel P m' ω) ∧
      ∫ ω', eigs i₀ k ω' ∂(ProbabilityTheory.condExpKernel P m' ω) = eigPop k ∧
      ProbabilityTheory.variance (fun ω' ↦ eigs i₀ k ω')
        (ProbabilityTheory.condExpKernel P m' ω) ≤ sigmaSq ∧
      ∫ ω', (eigs i₀ k ω' - eigPop k) ^ 4 ∂(ProbabilityTheory.condExpKernel P m' ω) ≤ M4)
    (hd_meas : Measurable (fun ω k ↦ ProbabilityTheory.deltaMethodBiasCorrected
      (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)))
    (hg_meas : Measurable gHat_A)
    (hd_int : Integrable (fun ω k ↦ ProbabilityTheory.deltaMethodBiasCorrected
      (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)) P)
    (hg_int : Integrable gHat_A P)
    (hHg_int : Integrable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Q * Matrix.diagonal (fun k ↦ ProbabilityTheory.deltaMethodBiasCorrected
        (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0)
        (fun j ↦ eigs j k ω)) * Qᵀ) (gHat_A ω)) P)
    (hIndep_cf : ProbabilityTheory.CondIndepFun m' hm'
      (fun ω ↦ Q * Matrix.diagonal (fun k ↦ ProbabilityTheory.deltaMethodBiasCorrected
        (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0)
        (fun j ↦ eigs j k ω)) * Qᵀ) gHat_A P)
    (hg_unbiased : P[gHat_A | m'] =ᵐ[P] fun _ ↦ grad) :
    let Htilde_B : Ω → Matrix d d ℝ := fun ω ↦ Q * Matrix.diagonal (fun k ↦
      ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
        (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)) * Qᵀ
    let H : Matrix d d ℝ := Q * Matrix.diagonal (fun k ↦ invRootDamped alpha lam0 (eigPop k)) * Qᵀ
    let C₂ : ℝ := (alpha * (alpha + 1) * (alpha + 2) * lam0 ^ (-alpha - 3)) *
      Real.sqrt (sigmaSq * M4) * (Real.sqrt 3 / 6 + 1) / (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)
    (∀ᵐ ω ∂P, ‖P[Htilde_B | m'] ω - H‖ ≤ C₂) ∧
    (∀ᵐ ω ∂P, ‖condUpdateBias m' P
        (fun ω' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Htilde_B ω') (gHat_A ω'))
        (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H grad) ω‖ ≤ C₂ * ‖grad‖) := by
  intro Htilde_B H C₂
  have : CompleteSpace (Matrix d d ℝ) := FiniteDimensional.completeSpace ℝ (Matrix d d ℝ)
  have hH_meas : Measurable Htilde_B := (conjDiagCLM Q).continuous.measurable.comp hd_meas
  have hH_int : Integrable Htilde_B P := (conjDiagCLM Q).integrable_comp hd_int
  have hlam3_nn : 0 ≤ lam0 ^ (-alpha - 3) := (Real.rpow_pos_of_pos hlam0 _).le
  let dTilde : Ω → d → ℝ := fun ω k ↦ ProbabilityTheory.deltaMethodBiasCorrected
    (invRootDamped alpha lam0) (invRootDampedDeriv2 alpha lam0) (fun j ↦ eigs j k ω)
  have hce_conj : P[Htilde_B | m'] =ᵐ[P] fun ω ↦ conjDiagCLM Q (P[dTilde | m'] ω) :=
    ((conjDiagCLM Q).comp_condExp_comm hd_int).symm
  have hce_proj : ∀ k, (fun ω ↦ P[dTilde | m'] ω k) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ dTilde ω' k | m'] ω := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) k).comp_condExp_comm hd_int
  have hce_kern : ∀ k, P[fun ω' ↦ dTilde ω' k | m'] =ᵐ[P]
      fun ω ↦ ∫ ω', dTilde ω' k ∂(ProbabilityTheory.condExpKernel P m' ω) := fun k ↦
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm'
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) k).integrable_comp hd_int)
  have hbound_pre : ∀ᵐ ω ∂P, ‖P[Htilde_B | m'] ω - H‖ ≤ C₂ := by
    filter_upwards [hcond_iid, ae_condExpKernel_forall_nonneg hm' heigs_nonneg, hce_conj,
      ae_all_iff.mpr hce_proj, ae_all_iff.mpr hce_kern] with ω hiid hnn hconj hproj hkern
    rw [hconj]
    change ‖conjDiagCLM Q (P[dTilde | m'] ω) -
      conjDiagCLM Q (fun k ↦ invRootDamped alpha lam0 (eigPop k))‖ ≤ C₂
    rw [← map_sub]; change ‖Q * Matrix.diagonal _ * Qᵀ‖ ≤ C₂
    rw [l2_opNorm_orthogonal_conj hQ, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    rw [Pi.sub_apply, hproj k, hkern k, Real.norm_eq_abs]
    rcases hiid k with ⟨hind, hident, hL4, hmean, hvar, hM4⟩
    have hbd := abs_integral_deltaMethodCorrected_invRoot_sub_le hcard halpha hlam0 i₀
      hind hident hL4 (hnn k) (by simpa [hmean] using hM4)
    rw [hmean] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar hM4_nn))
        (by positivity)) (by positivity)) (by positivity))
  refine ⟨hbound_pre, ?_⟩
  filter_upwards [norm_condUpdateBias_euclideanCLM_crossfit_ae_le hm' hIndep_cf hH_meas hg_meas
    hH_int hg_int hHg_int hg_unbiased, hbound_pre] with ω hω hbω
  exact hω.trans (mul_le_mul_of_nonneg_right hbω (norm_nonneg _))

end AlignedEigenbasisAndTheorem1

section ShampooRotationCaveatL2

open scoped Matrix.Norms.L2Operator

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- Exact decomposition of `matrixCorrectedInvRoot ... - Q⋆ diag(T_α(λ⋆)) Q⋆ᵀ` into spectral
and eigenvector basis-rotation error. -/
theorem matrixCorrectedInvRoot_sub_population_eq (alpha lam0 : ℝ) (dMax : Option ℝ)
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (Qstar : Matrix d d ℝ)
    (lamStar : d → ℝ) :
    let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
    let dTilde : d → ℝ := fun k ↦ clipSpectrum dMax (matrixInvRootEig alpha lam0 hPbar k)
    let dStar : d → ℝ := fun k ↦ invRootDamped alpha lam0 (lamStar k)
    matrixCorrectedInvRoot alpha lam0 dMax hPbar - Qstar * Matrix.diagonal dStar * Qstarᵀ =
      (Q * Matrix.diagonal dTilde * Qᵀ - Q * Matrix.diagonal dStar * Qᵀ) +
        (Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ) ∧
    Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ =
      (Q - Qstar) * Matrix.diagonal dStar * Qᵀ +
        Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ := by
  intro Q dTilde dStar; rw [matrixCorrectedInvRoot_def]
  exact ⟨by abel, by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel⟩

/-- `L2Operator` norm bound `2 * ‖diag(T_α(λ⋆))‖ * ‖Q - Q⋆‖` on the basis-rotation error,
vanishing when `Q = Q⋆`. -/
theorem l2_opNorm_basis_rotation_error_le {Q Qstar : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (hQstar : Qstar ∈ Matrix.orthogonalGroup d ℝ)
    (dStar : d → ℝ) :
    ‖Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ‖ ≤
      2 * ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ := by
  have htel : Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ =
      (Q - Qstar) * Matrix.diagonal dStar * Qᵀ +
        Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have hQtn : ‖Qᵀ‖ ≤ 1 := (l2_opNorm_mem_orthogonalGroup_le hQ).2
  have hQsn : ‖Qstar‖ ≤ 1 := (l2_opNorm_mem_orthogonalGroup_le hQstar).1
  have hQt_eq : ‖(Q - Qstar)ᵀ‖ = ‖Q - Qstar‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (Q - Qstar)
  have ht1 : ‖(Q - Qstar) * Matrix.diagonal dStar * Qᵀ‖ ≤
      ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (Matrix.l2_opNorm_mul _ _) hQtn
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
  have ht2 : ‖Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ‖ ≤
      ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hQsn (norm_nonneg _))) (le_of_eq hQt_eq) (norm_nonneg _)
      (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring))
  rw [htel]
  linarith [norm_add_le ((Q - Qstar) * Matrix.diagonal dStar * Qᵀ)
    (Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ)]

/-- Combined `L2Operator` spectral + basis-rotation bound for `matrixCorrectedInvRoot`. -/
theorem l2_opNorm_matrixCorrectedInvRoot_sub_le (alpha lam0 : ℝ) (dMax : Option ℝ)
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm)
    {Qstar : Matrix d d ℝ} (hQstar : Qstar ∈ Matrix.orthogonalGroup d ℝ) (lamStar : d → ℝ) :
    let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
    let dTilde : d → ℝ := fun k ↦ clipSpectrum dMax (matrixInvRootEig alpha lam0 hPbar k)
    let dStar : d → ℝ := fun k ↦ invRootDamped alpha lam0 (lamStar k)
    ‖matrixCorrectedInvRoot alpha lam0 dMax hPbar - Qstar * Matrix.diagonal dStar * Qstarᵀ‖ ≤
      ‖dTilde - dStar‖ + 2 * ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ := by
  intro Q dTilde dStar
  have hQ : Q ∈ Matrix.orthogonalGroup d ℝ := (Matrix.mem_orthogonalGroup_iff d ℝ).mpr (by
    have hU := Matrix.mem_unitaryGroup_iff.mp
      (Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary.2
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hU)
  rw [(matrixCorrectedInvRoot_sub_population_eq alpha lam0 dMax hPbar Qstar lamStar).1]
  have hspec : ‖Q * Matrix.diagonal dTilde * Qᵀ - Q * Matrix.diagonal dStar * Qᵀ‖ =
      ‖dTilde - dStar‖ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
      l2_opNorm_orthogonal_conj hQ, Matrix.l2_opNorm_diagonal]; rfl
  exact (norm_add_le _ _).trans (add_le_add (le_of_eq hspec)
    (l2_opNorm_basis_rotation_error_le hQ hQstar dStar))

end ShampooRotationCaveatL2

section ShampooRotationCaveatFrobenius

open scoped Matrix.Norms.Frobenius

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma frobenius_norm_orth_mul {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    (A : Matrix d d ℝ) : ‖Q * A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have hQQ := (Matrix.mem_orthogonalGroup_iff' d ℝ).mp hQ
  calc ∑ i : d, ∑ j : d, (Q * A) i j ^ 2
      = ∑ i : d, ∑ j : d, (∑ k : d, Q i k * A k j) * (∑ l : d, Q i l * A l j) := by
        simp only [Matrix.mul_apply, sq]
    _ = ∑ j : d, ∑ k : d, ∑ l : d, (∑ i : d, Qᵀ k i * Q i l) * (A k j * A l j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : d, ∑ k : d, ∑ l : d, (1 : Matrix d d ℝ) k l * (A k j * A l j) := by
        simp_rw [← Matrix.mul_apply, hQQ]
    _ = ∑ i : d, ∑ j : d, A i j ^ 2 := by
        simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, sq]; exact Finset.sum_comm

private lemma frobenius_norm_mul_orth_transpose {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (A : Matrix d d ℝ) : ‖A * Qᵀ‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * Qᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, frobenius_norm_orth_mul hQ, Matrix.frobenius_norm_transpose]

/-- `Frobenius` norm bound `2 * ‖diag(T_α(λ⋆))‖ * ‖Q - Q⋆‖` on the basis-rotation error,
vanishing when `Q = Q⋆`. -/
theorem frobenius_norm_basis_rotation_error_le {Q Qstar : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (hQstar : Qstar ∈ Matrix.orthogonalGroup d ℝ)
    (dStar : d → ℝ) :
    ‖Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ‖ ≤
      2 * ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ := by
  have htel : Q * Matrix.diagonal dStar * Qᵀ - Qstar * Matrix.diagonal dStar * Qstarᵀ =
      (Q - Qstar) * Matrix.diagonal dStar * Qᵀ +
        Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have ht1 : ‖(Q - Qstar) * Matrix.diagonal dStar * Qᵀ‖ ≤
      ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ := by
    rw [frobenius_norm_mul_orth_transpose hQ]; exact (norm_mul_le _ _).trans_eq (mul_comm _ _)
  have ht2 : ‖Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ‖ ≤
      ‖Matrix.diagonal dStar‖ * ‖Q - Qstar‖ := by
    rw [Matrix.mul_assoc, frobenius_norm_orth_mul hQstar]
    refine (norm_mul_le _ _).trans ?_; rw [Matrix.frobenius_norm_transpose]
  rw [htel]
  linarith [norm_add_le ((Q - Qstar) * Matrix.diagonal dStar * Qᵀ)
    (Qstar * Matrix.diagonal dStar * (Q - Qstar)ᵀ)]

end ShampooRotationCaveatFrobenius

/-! ### 4. Jackknife Inverse-Bias Cancellation -/

section JackknifeCancellation

/-- Quenouille delete-one jackknife estimator `jackknifeInvCorrected` cancels the leading
`m⁻¹` (`(n + 1)⁻¹`) bias `a₁` completely, leaving `O(m⁻²)` remainder
`-((n * (n + 1))⁻¹ • a₂)`. -/
theorem integral_jackknifeInvCorrected_sub_eq_of_second_order_bias {n : ℕ} {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Fin (n + 1) → E)}
    {T : E → E} {θ a₁ a₂ : E} (hn : 0 < n)
    (hS_int : Integrable (fun P : Fin (n + 1) → E ↦ T (microbatchMean P)) μ)
    (hT_int : ∀ j : Fin (n + 1),
      Integrable (fun P : Fin (n + 1) → E ↦ T (looMicrobatchMean P j)) μ)
    (hS : ∫ P, T (microbatchMean P) ∂μ =
      θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁ + (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ • a₂)
    (hT : ∀ j : Fin (n + 1), ∫ P, T (looMicrobatchMean P j) ∂μ =
      θ + (n : ℝ)⁻¹ • a₁ + ((n : ℝ) ^ 2)⁻¹ • a₂) :
    ∫ P, jackknifeInvCorrected T P ∂μ - θ = -(((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ • a₂) := by
  rw [jackknifeInvCorrected_def]
  exact ProbabilityTheory.integral_jackknifeBiasCorrected_sub_eq_of_second_order_bias hn hS_int
    (by simpa only [ProbabilityTheory.jackknifeReplicate_apply, looMicrobatchMean_def]
      using hT_int)
    hS (by simpa only [ProbabilityTheory.jackknifeReplicate_apply, looMicrobatchMean_def]
      using hT)

/-- Explicit `O(m⁻²)` norm bound on the residual bias of `jackknifeInvCorrected`. -/
theorem norm_integral_jackknifeInvCorrected_sub_le_of_second_order_bias {n : ℕ} {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Fin (n + 1) → E)}
    {T : E → E} {θ a₁ a₂ : E} (hn : 0 < n)
    (hS_int : Integrable (fun P : Fin (n + 1) → E ↦ T (microbatchMean P)) μ)
    (hT_int : ∀ j : Fin (n + 1),
      Integrable (fun P : Fin (n + 1) → E ↦ T (looMicrobatchMean P j)) μ)
    (hS : ∫ P, T (microbatchMean P) ∂μ =
      θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁ + (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ • a₂)
    (hT : ∀ j : Fin (n + 1), ∫ P, T (looMicrobatchMean P j) ∂μ =
      θ + (n : ℝ)⁻¹ • a₁ + ((n : ℝ) ^ 2)⁻¹ • a₂) :
    ‖∫ P, jackknifeInvCorrected T P ∂μ - θ‖ ≤ 2 * ‖a₂‖ / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [integral_jackknifeInvCorrected_sub_eq_of_second_order_bias hn hS_int hT_int hS hT,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
  have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := sq _
      _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * n) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ = 2 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by ring
  rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq (by ring)

/-- Exact unbiasedness of `jackknifeInvCorrected` under purely first-order `m⁻¹` bias. -/
theorem integral_jackknifeInvCorrected_eq_of_first_order_bias {n : ℕ} {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Fin (n + 1) → E)}
    {T : E → E} {θ a₁ : E} (hn : 0 < n)
    (hS_int : Integrable (fun P : Fin (n + 1) → E ↦ T (microbatchMean P)) μ)
    (hT_int : ∀ j : Fin (n + 1),
      Integrable (fun P : Fin (n + 1) → E ↦ T (looMicrobatchMean P j)) μ)
    (hS : ∫ P, T (microbatchMean P) ∂μ = θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁)
    (hT : ∀ j : Fin (n + 1), ∫ P, T (looMicrobatchMean P j) ∂μ = θ + (n : ℝ)⁻¹ • a₁) :
    ∫ P, jackknifeInvCorrected T P ∂μ = θ := by
  have h := integral_jackknifeInvCorrected_sub_eq_of_second_order_bias (θ := θ) (a₁ := a₁)
    (a₂ := 0) hn hS_int hT_int (by rw [hS, smul_zero, add_zero])
    (fun j ↦ by rw [hT j, smul_zero, add_zero])
  simpa only [smul_zero, neg_zero, sub_eq_zero] using h

end JackknifeCancellation

section JackknifeMatrixInverse

open scoped Matrix.Norms.L2Operator

/-- Matrix inverse specialization `\eqref{eq:jackknife}` (`T(P) = (P + λ I)⁻¹`): cancels the
`O(m⁻¹)` bias term down to `-((n * (n + 1))⁻¹ • a₂)`. -/
theorem integral_jackknifeInvCorrected_matrixInv_sub_eq {n : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] {μ : Measure (Fin (n + 1) → Matrix d d ℝ)} (lam : ℝ)
    {θ a₁ a₂ : Matrix d d ℝ} (hn : 0 < n)
    (hS_int : Integrable (fun P : Fin (n + 1) → Matrix d d ℝ ↦
      (microbatchMean P + lam • (1 : Matrix d d ℝ))⁻¹) μ)
    (hT_int : ∀ j : Fin (n + 1), Integrable (fun P : Fin (n + 1) → Matrix d d ℝ ↦
      (looMicrobatchMean P j + lam • (1 : Matrix d d ℝ))⁻¹) μ)
    (hS : ∫ P, (microbatchMean P + lam • (1 : Matrix d d ℝ))⁻¹ ∂μ =
      θ + ((n + 1 : ℕ) : ℝ)⁻¹ • a₁ + (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ • a₂)
    (hT : ∀ j : Fin (n + 1), ∫ P, (looMicrobatchMean P j + lam • (1 : Matrix d d ℝ))⁻¹ ∂μ =
      θ + (n : ℝ)⁻¹ • a₁ + ((n : ℝ) ^ 2)⁻¹ • a₂) :
    ∫ P, jackknifeInvCorrected (fun A : Matrix d d ℝ ↦ (A + lam • 1)⁻¹) P ∂μ - θ =
      -(((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ • a₂) :=
  integral_jackknifeInvCorrected_sub_eq_of_second_order_bias hn hS_int hT_int hS hT

end JackknifeMatrixInverse

end Papers.arxiv_2605_20756

end
