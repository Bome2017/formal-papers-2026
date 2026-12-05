module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashun Jin, Zheng Tracy Ke, Jingming Wang,
   "Applications of Royen's Gaussian Correlation Inequality in high-dimensional testing",
   arXiv:2610.15188, https://arxiv.org/abs/2610.15188. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2610_15188.ModelAndTests

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2610_15188.TwoSidedAndFWER
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Sample and Asymptotic Type I Error Control for the Hybrid Test

This module formalizes the finite-sample Royen Gaussian correlation inequality bound, the exact
normalized sum law, the quadratic-form Lindeberg--Feller central limit theorem, the combined
asymptotic Type I error bound for the hybrid test `H_n`, and a non-diagonal correlation witness
from Jin, Ke, and Wang, *Applications of Royen's Gaussian Correlation Inequality in high-dimensional
testing* (`arXiv:2610.15188`).

## Main declarations

- `Papers.arxiv_2610_15188.hybridTypeIError`,
  `Papers.arxiv_2610_15188.hybridTypeIErrorLe`,
  `Papers.arxiv_2610_15188.hybridTypeIError_le_general`,
  `Papers.arxiv_2610_15188.hybridTypeIError_calibrated_le`:
  strict and non-strict hybrid Type I error probabilities and finite-sample Royen GCI bounds.
- `Papers.arxiv_2610_15188.multivariateGaussian_quadStat_eq_zero`,
  `Papers.arxiv_2610_15188.hybridTypeIErrorLe_eq_hybridTypeIError`:
  boundary-nullity for `quadStat` and equivalence between strict and non-strict hybrid rejection.
- `Papers.arxiv_2610_15188.hybridSum_prob_eq`:
  exact standard-normal calibration identity for the linear sum statistic `sumStat`.
- `Papers.arxiv_2610_15188.QuadCondition`,
  `Papers.arxiv_2610_15188.sum_eigenvalues_sq_eq_trace_mul`,
  `Papers.arxiv_2610_15188.tendstoInDistribution_hybridQuad`,
  `Papers.arxiv_2610_15188.tendsto_hybridQuad_prob`:
  spectral eigenvalue-decay condition and asymptotic normality of normalized `quadStat`.
- `Papers.arxiv_2610_15188.hybridTest_typeIError_asymptotic`,
  `Papers.arxiv_2610_15188.hybridTestLe_typeIError_asymptotic`,
  `Papers.arxiv_2610_15188.hybridTest_typeIError_one_asymptotic`:
  main hybrid test Type I error asymptotics under correlation matrices and `S = 1`.
- `Papers.arxiv_2610_15188.blockTwoCorr`,
  `Papers.arxiv_2610_15188.blockTwoCorr_hybridTest_witness`:
  non-diagonal `2 × 2`-block correlation family satisfying every hypothesis of the asymptotic
  hybrid test bound.

## Source correspondence

- `GCI_arXiv.tex` (`arXiv:2610.15188`), Sections 1--2:
  - Section 1 hybrid test (`H_n`) and Section 2 equation (`\ref{GIC2}`):
    `hybridTypeIError`, `hybridTypeIErrorLe`, `hybridTypeIError_le_general`,
    `hybridTypeIError_calibrated_le`, `hybridTypeIErrorLe_eq_hybridTypeIError`.
  - Section 2 spectral condition (`\ref{Q-condition}`) and thresholds (`\ref{hybrid-threshold}`):
    `QuadCondition`, `hybridSum_prob_eq`, `tendstoInDistribution_hybridQuad`,
    `tendsto_hybridQuad_prob`.
  - Section 2 Theorem:
    `hybridTest_typeIError_asymptotic`, `hybridTestLe_typeIError_asymptotic`,
    `hybridTest_typeIError_one_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15188

/-! ### 1. Hybrid Type I Error and Finite-Sample Royen GCI Bounds -/

section HybridFiniteSample

/-- Null Type I error probability of the strict hybrid test rejecting when
`t₁ < twoSidedMaxStat z ∨ t₂ < sumStat n z ∨ t₃ < quadStat n z`. -/
def hybridTypeIError (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | hybridReject n t₁ t₂ t₃ z.ofLp}

/-- Definitional unfolding of `hybridTypeIError`. -/
theorem hybridTypeIError_def (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIError n t₁ t₂ t₃ S =
      (multivariateGaussian 0 S).real {z | hybridReject n t₁ t₂ t₃ z.ofLp} :=
  rfl

/-- `hybridTypeIError` is always nonnegative. -/
theorem hybridTypeIError_nonneg (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ hybridTypeIError n t₁ t₂ t₃ S :=
  measureReal_nonneg

/-- `hybridTypeIError` is always at most `1`. -/
theorem hybridTypeIError_le_one (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIError n t₁ t₂ t₃ S ≤ 1 :=
  measureReal_le_one

/-- Complement identity expressing `hybridTypeIError` as `1` minus the intersection probability of
the three convex origin-symmetric acceptance regions. -/
theorem hybridTypeIError_eq_one_sub (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIError n t₁ t₂ t₃ S =
      1 - (multivariateGaussian 0 S).real
        (twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃) := by
  have hcompl :
      {z : EuclideanSpace ℝ (Fin n) | hybridReject n t₁ t₂ t₃ z.ofLp} =
        {z : EuclideanSpace ℝ (Fin n) | ¬ hybridReject n t₁ t₂ t₃ z.ofLp}ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
  have hmeas :
      MeasurableSet (twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃) :=
    ((measurableSet_twoSidedSlabSet n t₁).inter (measurableSet_sumSlabSet n t₂)).inter
      (measurableSet_quadBallSet n t₃)
  rw [hybridTypeIError_def, hcompl, not_hybridReject_eq_inter,
    probReal_compl_eq_one_sub hmeas]

/-- Null Type I error probability of the non-strict hybrid test rejecting when
`t₁ ≤ twoSidedMaxStat z ∨ t₂ ≤ sumStat n z ∨ t₃ ≤ quadStat n z`. -/
def hybridTypeIErrorLe (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | hybridRejectLe n t₁ t₂ t₃ z.ofLp}

/-- Definitional unfolding of `hybridTypeIErrorLe`. -/
theorem hybridTypeIErrorLe_def (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIErrorLe n t₁ t₂ t₃ S =
      (multivariateGaussian 0 S).real {z | hybridRejectLe n t₁ t₂ t₃ z.ofLp} :=
  rfl

/-- `hybridTypeIErrorLe` is always nonnegative. -/
theorem hybridTypeIErrorLe_nonneg (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ hybridTypeIErrorLe n t₁ t₂ t₃ S :=
  measureReal_nonneg

/-- `hybridTypeIErrorLe` is always at most `1`. -/
theorem hybridTypeIErrorLe_le_one (n : ℕ) (t₁ t₂ t₃ : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIErrorLe n t₁ t₂ t₃ S ≤ 1 :=
  measureReal_le_one

/-- Strict hybrid Type I error is bounded above by non-strict hybrid Type I error. -/
theorem hybridTypeIError_le_hybridTypeIErrorLe (n : ℕ) (t₁ t₂ t₃ : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridTypeIError n t₁ t₂ t₃ S ≤ hybridTypeIErrorLe n t₁ t₂ t₃ S :=
  measureReal_mono fun _ hz ↦ hybridReject_imp_hybridRejectLe hz

/-- Finite-sample Royen GCI bound for `hybridTypeIError` under an arbitrary correlation matrix `S`
and arbitrary thresholds `t₁, t₂, t₃ : ℝ`. -/
theorem hybridTypeIError_le_general (n : ℕ) (t₁ t₂ t₃ : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) :
    hybridTypeIError n t₁ t₂ t₃ S ≤
      1 - twoSidedMaxCdf n t₁ 1 *
        (multivariateGaussian 0 S).real {z | sumStat n z.ofLp ≤ t₂} *
        (multivariateGaussian 0 S).real {z | quadStat n z.ofLp ≤ t₃} := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  let K : Fin 3 → Set (EuclideanSpace ℝ (Fin n)) :=
    ![twoSidedSlabSet n t₁, sumSlabSet n t₂, quadBallSet n t₃]
  have hmean : ∫ z : EuclideanSpace ℝ (Fin n), z ∂μ = 0 := by
    simp [μ, integral_id_multivariateGaussian]
  have hK_meas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (K i) := fun i _ ↦ by
    fin_cases i
    · exact measurableSet_twoSidedSlabSet n t₁
    · exact measurableSet_sumSlabSet n t₂
    · exact measurableSet_quadBallSet n t₃
  have hK_conv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Convex ℝ (K i) := fun i _ ↦ by
    fin_cases i
    · exact convex_twoSidedSlabSet n t₁
    · exact convex_sumSlabSet n t₂
    · exact convex_quadBallSet n t₃
  have hK_sym : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ z ∈ K i, -z ∈ K i := fun i _ z hz ↦ by
    fin_cases i
    · exact neg_mem_twoSidedSlabSet hz
    · exact neg_mem_sumSlabSet hz
    · exact neg_mem_quadBallSet hz
  have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric
    μ hmean Finset.univ hK_meas hK_conv hK_sym
  have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin 3)), K i) =
      twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃ := by
    ext z
    simp only [mem_iInter, Finset.mem_univ, forall_const, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true,
      mem_inter_iff, K]
    tauto
  have hprod : ∏ i ∈ (Finset.univ : Finset (Fin 3)), μ (K i) =
      μ (twoSidedSlabSet n t₁) * μ (sumSlabSet n t₂) * μ (quadBallSet n t₃) := by
    simp [Fin.prod_univ_three, K, mul_assoc]
  rw [hinter, hprod] at hroyen
  have hreal_royen :
      μ.real (twoSidedSlabSet n t₁) * μ.real (sumSlabSet n t₂) * μ.real (quadBallSet n t₃) ≤
        μ.real (twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hroyen
    simpa only [measureReal_def, ENNReal.toReal_mul] using h
  have hcdf : twoSidedMaxCdf n t₁ 1 ≤ μ.real (twoSidedSlabSet n t₁) := by
    simpa only [μ, twoSidedMaxCdf_def, twoSidedSlabSet_def] using twoSidedMaxCdf_one_le n t₁ hS
  have hmul :
      twoSidedMaxCdf n t₁ 1 * μ.real (sumSlabSet n t₂) * μ.real (quadBallSet n t₃) ≤
        μ.real (twoSidedSlabSet n t₁) * μ.real (sumSlabSet n t₂) * μ.real (quadBallSet n t₃) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcdf (mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [hybridTypeIError_eq_one_sub]
  change 1 - μ.real (twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃) ≤ _
  have hsum_set : sumSlabSet n t₂ = {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp ≤ t₂} :=
    sumSlabSet_def n t₂
  have hquad_set : quadBallSet n t₃ = {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp ≤ t₃} :=
    quadBallSet_def n t₃
  rw [← hsum_set, ← hquad_set]
  linarith [hmul.trans hreal_royen]

/-- Finite-sample Royen GCI bound at calibrated thresholds `t₁ = twoSidedThreshold n α`,
`t₂ = √(hybridVarSum n S) * x₀`, and `t₃ = √(hybridVarQuad n S) * y₀`. -/
theorem hybridTypeIError_calibrated_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (x₀ y₀ : ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    hybridTypeIError n (twoSidedThreshold n α)
        (Real.sqrt (hybridVarSum n S) * x₀) (Real.sqrt (hybridVarQuad n S) * y₀) S ≤
      1 - (1 - α) *
        (multivariateGaussian 0 S).real
          {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n S) * x₀} *
        (multivariateGaussian 0 S).real
          {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n S) * y₀} := by
  have h := hybridTypeIError_le_general n (twoSidedThreshold n α)
    (Real.sqrt (hybridVarSum n S) * x₀) (Real.sqrt (hybridVarQuad n S) * y₀) hS
  rwa [twoSidedMaxCdf_twoSidedThreshold_one hn hα0 hα1] at h

end HybridFiniteSample

/-! ### 2. Spectral Trace Identities, Orthogonal Representation, and Null Boundaries -/

section SpectralAndNullity

/-- For any Hermitian matrix `S : Matrix (Fin n) (Fin n) ℝ`, the sum of squared eigenvalues equals
`(S * S).trace`. -/
theorem sum_eigenvalues_sq_eq_trace_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    ∑ j : Fin n, hS.eigenvalues j ^ 2 = (S * S).trace := by
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  let lam : Fin n → ℝ := hS.eigenvalues
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have h := hS.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSS : S * S = U * Matrix.diagonal (fun j ↦ lam j ^ 2) * Uᵀ := by
    calc S * S
        = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by
          rw [hspec]
      _ = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
          rw [hUt_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun j ↦ lam j ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp_rw [sq]
  rw [hSS, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUt_mul, Matrix.mul_one,
    Matrix.trace_diagonal]

/-- For `1 ≤ n` and any Hermitian matrix `S`, `∑ j, eigenvalues j ^ 2 = n * hybridVarQuad n S`. -/
theorem sum_eigenvalues_sq_eq_mul_hybridVarQuad {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    ∑ j : Fin n, hS.eigenvalues j ^ 2 = (n : ℝ) * hybridVarQuad n S := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_eigenvalues_sq_eq_trace_mul hS, hybridVarQuad_def, mul_inv_cancel_left₀ hn0]

private lemma spectral_sqrt_pushforward {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (((hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun j ↦ Real.sqrt (hS.isHermitian.eigenvalues j))).toEuclideanLin) =
        multivariateGaussian 0 S ∧
      ∀ w : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin n, (((hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal (fun j ↦ Real.sqrt (hS.isHermitian.eigenvalues j))).toEuclideanLin
            w) i ^ 2 =
          ∑ j : Fin n, hS.isHermitian.eigenvalues j * w j ^ 2 := by
  set hHerm := hS.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam : Fin n → ℝ := hHerm.eigenvalues
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (lam j))
  set M : Matrix (Fin n) (Fin n) ℝ := U * D
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have h := hHerm.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hD_sq : D * D = Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    exact Real.mul_self_sqrt (hS.eigenvalues_nonneg j)
  have hcov : M * (1 : Matrix (Fin n) (Fin n) ℝ) * Mᵀ = S := by
    calc M * (1 : Matrix (Fin n) (Fin n) ℝ) * Mᵀ
        = (U * D) * (Dᵀ * Uᵀ) := by simp [M, Matrix.transpose_mul]
      _ = U * (D * D) * Uᵀ := by
          simp only [D, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = S := by rw [hD_sq, hspec]
  refine ⟨?_, fun w ↦ ?_⟩
  · have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one M 0
    simpa only [add_zero, map_zero, hcov] using hmap
  · have hM_apply : (M.toEuclideanLin w).ofLp = U *ᵥ (D *ᵥ w.ofLp) := by
      rw [show (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp from
        by simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M w]
      simp only [M, Matrix.mulVec_mulVec]
    have hdot_U (v : Fin n → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
      calc (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
          = Matrix.vecMul (U *ᵥ v) U ⬝ᵥ v := Matrix.dotProduct_mulVec (U *ᵥ v) U v
        _ = (Uᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((Uᵀ * U) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hUt_mul, Matrix.one_mulVec]
    have hsum_sq (v : Fin n → ℝ) : ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := by
      simp [dotProduct, sq]
    change ∑ i : Fin n, ((M.toEuclideanLin w).ofLp) i ^ 2 = _
    rw [hsum_sq, hM_apply, hdot_U]
    simp only [dotProduct, D, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc √(lam j) * w.ofLp j * (√(lam j) * w.ofLp j)
        = (√(lam j) * √(lam j)) * w.ofLp j ^ 2 := by ring
      _ = lam j * w.ofLp j ^ 2 := by rw [Real.mul_self_sqrt (hS.eigenvalues_nonneg j)]

/-- Under any correlation matrix `S` with `1 ≤ n`, the level set `{quadStat n z.ofLp = t}` has
`multivariateGaussian 0 S`-measure zero. -/
theorem multivariateGaussian_quadStat_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | quadStat n z.ofLp = t} = 0 := by
  set hHerm := hS.posSemidef.isHermitian
  set lam := hHerm.eigenvalues
  set M : Matrix (Fin n) (Fin n) ℝ :=
    (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun j ↦ Real.sqrt (lam j))
  obtain ⟨hmap_M, hquad_M⟩ := spectral_sqrt_pushforward hS.posSemidef
  have htr : ∑ j : Fin n, lam j = n := by
    have htr' := hHerm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr'
    change ∑ j : Fin n, hHerm.eigenvalues j = n
    rw [← htr']
    simp only [Matrix.trace, Matrix.diag_apply, hS.diag_eq_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  have hex_pos : ∃ j₀ : Fin n, 0 < lam j₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ j : Fin n, lam j = 0 := fun j ↦
      le_antisymm (hnot j) (hS.posSemidef.eigenvalues_nonneg j)
    have hsum0 : ∑ j : Fin n, lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    rw [htr] at hsum0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin n))
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | quadStat n z.ofLp = t}
  have hA_meas : MeasurableSet A :=
    (isClosed_eq ((continuous_quadStat n).comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  let B : Set (Fin n → ℝ) := {w | ∑ j : Fin n, lam j * w j ^ 2 = Real.sqrt (2 * n) * t + n}
  have hB_meas : MeasurableSet B := by
    have hcont : Continuous (fun w : Fin n → ℝ ↦ ∑ j : Fin n, lam j * w j ^ 2) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).pow 2)
    exact (isClosed_eq hcont continuous_const).measurableSet
  have hsqrt2n : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
  have hpre_M : M.toEuclideanLin ⁻¹' A =
      {w : EuclideanSpace ℝ (Fin n) |
        ∑ j : Fin n, lam j * w j ^ 2 = Real.sqrt (2 * n) * t + n} := by
    ext w
    simp only [mem_preimage, A, mem_ofPred_eq, quadStat_def,
      inv_mul_eq_iff_eq_mul₀ hsqrt2n.ne', sub_eq_iff_eq_add]
    rw [← hquad_M w]
  have hpre_lp : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      (M.toEuclideanLin ⁻¹' A) = B := by
    rw [hpre_M]
    ext w
    rfl
  rw [← hmap_M, Measure.map_apply (by fun_prop) hA_meas, hpi,
    Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
      (hA_meas.preimage (by fun_prop)), hpre_lp]
  let μpi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hlint : μpi B = ∫⁻ w, B.indicator 1 w ∂μpi :=
    (lintegral_indicator_one hB_meas).symm
  rw [hlint, ← TauCeti.lintegral_pi_update (fun _ : Fin n ↦ gaussianReal 0 1)
    (measurable_one.indicator hB_meas) j₀]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ?_)
  change (∫⁻ y, B.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (Function.update w j₀ y)
      ∂gaussianReal 0 1) = 0
  let C : ℝ := Real.sqrt (2 * n) * t + n - ∑ j ∈ Finset.univ.erase j₀, lam j * w j ^ 2
  have hslice_eq :
      (fun y : ℝ ↦ B.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (Function.update w j₀ y)) =
        ({y : ℝ | y ^ 2 = C / lam j₀}).indicator (1 : ℝ → ℝ≥0∞) := by
    ext y
    by_cases hy : y ^ 2 = C / lam j₀
    · have hyB : Function.update w j₀ y ∈ B := by
        simp only [B, mem_ofPred_eq,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ lam j * Function.update w j₀ y j ^ 2)
            (Finset.mem_univ j₀),
          Function.update_self]
        have hsum_er :
            ∑ j ∈ Finset.univ.erase j₀, lam j * Function.update w j₀ y j ^ 2 =
              ∑ j ∈ Finset.univ.erase j₀, lam j * w j ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hsum_er, hy, mul_div_cancel₀ _ hj₀.ne']
        dsimp [C]; ring
      simp [hy, hyB]
    · have hyB : Function.update w j₀ y ∉ B := by
        intro hmem
        simp only [B, mem_ofPred_eq,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ lam j * Function.update w j₀ y j ^ 2)
            (Finset.mem_univ j₀),
          Function.update_self] at hmem
        have hsum_er :
            ∑ j ∈ Finset.univ.erase j₀, lam j * Function.update w j₀ y j ^ 2 =
              ∑ j ∈ Finset.univ.erase j₀, lam j * w j ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hsum_er] at hmem
        have hmul : lam j₀ * y ^ 2 = C := by dsimp [C]; linarith
        exact hy (eq_div_of_mul_eq hj₀.ne' (by linarith))
      simp [hy, hyB]
  have hsq_meas : MeasurableSet {y : ℝ | y ^ 2 = C / lam j₀} :=
    (isClosed_eq (continuous_pow 2) continuous_const).measurableSet
  have hsq_null : gaussianReal 0 1 {y : ℝ | y ^ 2 = C / lam j₀} = 0 := by
    have hsub : {y : ℝ | y ^ 2 = C / lam j₀} ⊆
        ({Real.sqrt (C / lam j₀)} ∪ {-Real.sqrt (C / lam j₀)}) := fun y (hy : y ^ 2 = _) ↦ by
      have hr : 0 ≤ C / lam j₀ := hy ▸ sq_nonneg y
      have hy2 : y ^ 2 = Real.sqrt (C / lam j₀) ^ 2 := hy.trans (Real.sq_sqrt hr).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    exact measure_mono_null hsub <| measure_union_null
      ((nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton _)
      ((nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton _)
  rw [hslice_eq, lintegral_indicator_one hsq_meas, hsq_null]

/-- Under `S.PosSemidef`, `{quadStat n z.ofLp < t}` and `{quadStat n z.ofLp ≤ t}` have the same
`multivariateGaussian 0 S`-measure whenever `1 ≤ n` and `S` is a correlation matrix. -/
theorem multivariateGaussian_quadStat_lt_eq_le {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | quadStat n z.ofLp < t} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | quadStat n z.ofLp ≤ t} := by
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp = t} :=
    (isClosed_eq ((continuous_quadStat n).comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  have hdisj : Disjoint {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp < t}
      {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp = t} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ (hlt.ne heq).elim
  have hunion : {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp ≤ t} =
      {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp < t} ∪
        {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp = t} := by
    ext z; simp [le_iff_lt_or_eq]
  rw [hunion, measure_union hdisj hmeas, multivariateGaussian_quadStat_eq_zero hn hS t, add_zero]

/-- Under `S.PosSemidef`, for any `t ≠ 0`, `{sumStat n z.ofLp = t}` has
`multivariateGaussian 0 S`-measure zero even without `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`. -/
theorem multivariateGaussian_sumStat_eq_zero_of_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {t : ℝ} (ht : t ≠ 0) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | sumStat n z.ofLp = t} = 0 := by
  by_cases hsum : 1 ⬝ᵥ (S *ᵥ 1) = 0
  · by_cases ht_neg : t < 0
    · have hempty : {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp = t} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact (ht_neg.trans_le (sumStat_nonneg n z.ofLp)).ne'
      rw [hempty, measure_empty]
    · have ht_pos : 0 < t := lt_of_le_of_ne (not_lt.mp ht_neg) ht.symm
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i
      have hmap := map_normalizedSum_multivariateGaussian hS
      have hvar : hybridVarSum n S = 0 := by simp [hybridVarSum_def, hsum]
      rw [hvar, Real.toNNReal_zero, gaussianReal_zero_var] at hmap
      have hpre : {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp = t} =
          f ⁻¹' ({t} ∪ {-t}) := by
        ext z
        simp only [mem_ofPred_eq, sumStat_def, mem_preimage, mem_union, mem_singleton_iff, f]
        rw [show (Real.sqrt n)⁻¹ * |∑ i : Fin n, z.ofLp i| =
            |(Real.sqrt n)⁻¹ * ∑ i : Fin n, z.ofLp i| by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]]
        exact abs_eq ht_pos.le
      have hmeas_f : Measurable f := by fun_prop
      rw [hpre, ← Measure.map_apply hmeas_f
        ((measurableSet_singleton t).union (measurableSet_singleton (-t))), hmap]
      have hnt : (0 : ℝ) ≠ t := ht.symm
      have hnnt : (0 : ℝ) ≠ -t := (neg_ne_zero.mpr ht).symm
      simp [hnt, hnnt]
  · exact multivariateGaussian_sumStat_eq_zero hS hsum t

private lemma hybridTypeIErrorLe_eq_of_boundary_null {n : ℕ} (t₁ t₂ t₃ : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ}
    (h1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      {z | twoSidedMaxStat z.ofLp = t₁} = 0)
    (h2 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      {z | sumStat n z.ofLp = t₂} = 0)
    (h3 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      {z | quadStat n z.ofLp = t₃} = 0) :
    hybridTypeIErrorLe n t₁ t₂ t₃ S = hybridTypeIError n t₁ t₂ t₃ S := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  let Rlt : Set (EuclideanSpace ℝ (Fin n)) := {z | hybridReject n t₁ t₂ t₃ z.ofLp}
  let Rle : Set (EuclideanSpace ℝ (Fin n)) := {z | hybridRejectLe n t₁ t₂ t₃ z.ofLp}
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | twoSidedMaxStat z.ofLp = t₁} ∪
      ({z | sumStat n z.ofLp = t₂} ∪ {z | quadStat n z.ofLp = t₃})
  have hsub1 : Rlt ⊆ Rle := fun _ hz ↦ hybridReject_imp_hybridRejectLe hz
  have hsub2 : Rle ⊆ Rlt ∪ B := fun z hz ↦ by
    rcases hz with h₁ | h₂ | h₃
    · rcases lt_or_eq_of_le h₁ with hlt | heq
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr (Or.inl heq.symm)
    · rcases lt_or_eq_of_le h₂ with hlt | heq
      · exact Or.inl (Or.inr (Or.inl hlt))
      · exact Or.inr (Or.inr (Or.inl heq.symm))
    · rcases lt_or_eq_of_le h₃ with hlt | heq
      · exact Or.inl (Or.inr (Or.inr hlt))
      · exact Or.inr (Or.inr (Or.inr heq.symm))
  have hB : μ B = 0 :=
    measure_union_null h1 (measure_union_null h2 h3)
  have hle : μ Rle ≤ μ Rlt :=
    (measure_mono hsub2).trans ((measure_union_le _ _).trans (by rw [hB, add_zero]))
  have heq : μ Rle = μ Rlt := le_antisymm hle (measure_mono hsub1)
  simpa only [hybridTypeIErrorLe_def, hybridTypeIError_def, measureReal_def] using
    congrArg ENNReal.toReal heq

/-- For `1 ≤ n`, correlation matrix `S` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`, and any `t₁, t₂, t₃ : ℝ`,
non-strict and strict hybrid Type I errors coincide. -/
theorem hybridTypeIErrorLe_eq_hybridTypeIError {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S)
    (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (t₁ t₂ t₃ : ℝ) :
    hybridTypeIErrorLe n t₁ t₂ t₃ S = hybridTypeIError n t₁ t₂ t₃ S :=
  hybridTypeIErrorLe_eq_of_boundary_null t₁ t₂ t₃
    (multivariateGaussian_twoSidedMaxStat_eq_zero hn hS t₁)
    (multivariateGaussian_sumStat_eq_zero hS.posSemidef hsum t₂)
    (multivariateGaussian_quadStat_eq_zero hn hS t₃)

/-- For `1 ≤ n`, any correlation matrix `S`, and `t₂ ≠ 0`, non-strict and strict hybrid Type I
errors coincide even without assuming `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`. -/
theorem hybridTypeIErrorLe_eq_hybridTypeIError_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S)
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : t₂ ≠ 0) (t₃ : ℝ) :
    hybridTypeIErrorLe n t₁ t₂ t₃ S = hybridTypeIError n t₁ t₂ t₃ S :=
  hybridTypeIErrorLe_eq_of_boundary_null t₁ t₂ t₃
    (multivariateGaussian_twoSidedMaxStat_eq_zero hn hS t₁)
    (multivariateGaussian_sumStat_eq_zero_of_ne_zero hS.posSemidef ht₂)
    (multivariateGaussian_quadStat_eq_zero hn hS t₃)

/-- Finite-sample Royen GCI bound for `hybridTypeIErrorLe` at calibrated thresholds when
`1 ⬝ᵥ (S *ᵥ 1) ≠ 0`. -/
theorem hybridTypeIErrorLe_calibrated_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (x₀ y₀ : ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S)
    (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) :
    hybridTypeIErrorLe n (twoSidedThreshold n α)
        (Real.sqrt (hybridVarSum n S) * x₀) (Real.sqrt (hybridVarQuad n S) * y₀) S ≤
      1 - (1 - α) *
        (multivariateGaussian 0 S).real
          {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n S) * x₀} *
        (multivariateGaussian 0 S).real
          {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n S) * y₀} := by
  rw [hybridTypeIErrorLe_eq_hybridTypeIError hn hS hsum]
  exact hybridTypeIError_calibrated_le hn hα0 hα1 x₀ y₀ hS

end SpectralAndNullity

/-! ### 3. Exact Normalized Sum Law and Quadratic CLT -/

section SumAndQuadraticAsymptotics

/-- For `1 ≤ n` and a positive semidefinite matrix `S` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`, `hybridVarSum n S`
is strictly positive. -/
theorem hybridVarSum_pos {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) :
    0 < hybridVarSum n S := by
  have h1S1_nn : 0 ≤ 1 ⬝ᵥ (S *ᵥ 1) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg 1
  have h1S1_pos : 0 < 1 ⬝ᵥ (S *ᵥ 1) := lt_of_le_of_ne h1S1_nn hsum.symm
  rw [hybridVarSum_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) h1S1_pos

/-- Exact standard-normal law for `sumStat n z / √(hybridVarSum n S)` under any positive
semidefinite matrix `S` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`. -/
theorem hybridSum_prob_eq_of_posSemidef {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (x₀ : ℝ) :
    (multivariateGaussian 0 S).real
        {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n S) * x₀} =
      (gaussianReal 0 1).real {z | |z| ≤ x₀} := by
  have ha_pos : 0 < hybridVarSum n S := hybridVarSum_pos hn hS hsum
  have hsqa_pos : 0 < Real.sqrt (hybridVarSum n S) := Real.sqrt_pos.mpr ha_pos
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i
  have hf_meas : Measurable f := by fun_prop
  have hset1 :
      {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n S) * x₀} =
        f ⁻¹' {y : ℝ | |y| ≤ Real.sqrt (hybridVarSum n S) * x₀} := by
    ext z
    simp only [mem_ofPred_eq, sumStat_def, mem_preimage, f]
    rw [← abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)), ← abs_mul]
    simp only [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  have hA_meas : MeasurableSet {y : ℝ | |y| ≤ Real.sqrt (hybridVarSum n S) * x₀} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hmap1 : (multivariateGaussian 0 S).map f = gaussianReal 0 (hybridVarSum n S).toNNReal :=
    map_normalizedSum_multivariateGaussian hS
  have hmap2 :
      (gaussianReal 0 1).map (fun z : ℝ ↦ 0 + Real.sqrt (hybridVarSum n S) * z) =
        gaussianReal 0 (hybridVarSum n S).toNNReal := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, zero_add, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, Real.sq_sqrt ha_pos.le, Real.coe_toNNReal _ ha_pos.le]
  have hset2 :
      (fun z : ℝ ↦ 0 + Real.sqrt (hybridVarSum n S) * z) ⁻¹'
          {y : ℝ | |y| ≤ Real.sqrt (hybridVarSum n S) * x₀} =
        {z : ℝ | |z| ≤ x₀} := by
    ext z
    simp only [mem_preimage, zero_add, mem_ofPred_eq, abs_mul, abs_of_pos hsqa_pos]
    exact mul_le_mul_iff_right₀ hsqa_pos
  rw [hset1, ← map_measureReal_apply hf_meas hA_meas, hmap1, ← hmap2,
    map_measureReal_apply (by fun_prop) hA_meas, hset2]

/-- Exact standard-normal law for `sumStat n z / √(hybridVarSum n S)` under any correlation
matrix `S` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`. -/
theorem hybridSum_prob_eq {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (x₀ : ℝ) :
    (multivariateGaussian 0 S).real
        {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n S) * x₀} =
      (gaussianReal 0 1).real {z | |z| ≤ x₀} :=
  hybridSum_prob_eq_of_posSemidef hn hS.posSemidef hsum x₀

/-- Spectral decay condition on a sequence of correlation matrices `S n`:
`⨆ i, λ_i(S n)^2 / ∑ i, λ_i(S n)^2 → 0` as `n → ∞`. -/
def QuadCondition (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ hS : ∀ n, (S n).IsHermitian,
    Tendsto
      (fun n ↦ (⨆ i : Fin n, (hS n).eigenvalues i ^ 2) /
        ∑ i : Fin n, (hS n).eigenvalues i ^ 2)
      atTop (𝓝 0)

/-- Definitional unfolding of `QuadCondition`. -/
theorem quadCondition_def (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) :
    QuadCondition S =
      (∃ hS : ∀ n, (S n).IsHermitian,
        Tendsto
          (fun n ↦ (⨆ i : Fin n, (hS n).eigenvalues i ^ 2) /
            ∑ i : Fin n, (hS n).eigenvalues i ^ 2)
          atTop (𝓝 0)) :=
  rfl

/-- Characterization of `QuadCondition` given an explicit proof that each `S n` is Hermitian. -/
theorem quadCondition_iff (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).IsHermitian) :
    QuadCondition S ↔
      Tendsto
        (fun n ↦ (⨆ i : Fin n, (hS n).eigenvalues i ^ 2) /
          ∑ i : Fin n, (hS n).eigenvalues i ^ 2)
        atTop (𝓝 0) := by
  refine ⟨fun ⟨hS', h⟩ ↦ ?_, fun h ↦ ⟨hS, h⟩⟩
  have heq : hS' = hS := funext fun n ↦ Subsingleton.elim _ _
  subst heq
  exact h

/-- Reformulation of `QuadCondition` with denominator `n * hybridVarQuad n (S n)`. -/
theorem quadCondition_iff_div_hybridVarQuad (S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).IsHermitian) :
    QuadCondition S ↔
      Tendsto
        (fun n ↦ (⨆ i : Fin n, (hS n).eigenvalues i ^ 2) /
          ((n : ℝ) * hybridVarQuad n (S n)))
        atTop (𝓝 0) := by
  rw [quadCondition_iff S hS]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_eigenvalues_sq_eq_mul_hybridVarQuad hn (hS n)]

private lemma integral_chi_sq_std_eq_zero :
    ∫ x : ℝ, (x ^ 2 - 1) / Real.sqrt 2 ∂gaussianReal 0 1 = 0 := by
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hrew : (fun x : ℝ ↦ (x ^ 2 - 1) / Real.sqrt 2) =
      fun x ↦ (Real.sqrt 2)⁻¹ * (x ^ 2 - 1) := by
    ext x; rw [div_eq_inv_mul]
  rw [hrew, integral_const_mul, integral_sub hint_sq (integrable_const 1),
    TauCeti.Probability.integral_sq_gaussianReal, integral_const, probReal_univ]
  norm_num

private lemma integral_chi_sq_std_sq_eq_one :
    ∫ x : ℝ, ((x ^ 2 - 1) / Real.sqrt 2) ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hint4_val : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hint4_val]; exact three_ne_zero)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hrew : (fun x : ℝ ↦ ((x ^ 2 - 1) / Real.sqrt 2) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * (x ^ 4 - 2 * x ^ 2 + 1) := by
    ext x
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have hsum :
      ∫ x : ℝ, (x ^ 4 - 2 * x ^ 2 + 1) ∂gaussianReal 0 1 =
        (∫ x : ℝ, (x ^ 4 - 2 * x ^ 2) ∂gaussianReal 0 1) +
          ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
    integral_add (hint4.sub (hint2.const_mul 2)) (integrable_const 1)
  have hsub :
      ∫ x : ℝ, (x ^ 4 - 2 * x ^ 2) ∂gaussianReal 0 1 =
        (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) - ∫ x : ℝ, 2 * x ^ 2 ∂gaussianReal 0 1 :=
    integral_sub hint4 (hint2.const_mul 2)
  rw [hrew, integral_const_mul, hsum, hsub, integral_const_mul, hint4_val,
    TauCeti.Probability.integral_sq_gaussianReal, integral_const, probReal_univ]
  norm_num

/-- **Asymptotic normality of normalized `quadStat`** under `QuadCondition`:
`quadStat n z / √(hybridVarQuad n (S n))` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_hybridQuad {S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (S n)) (hQ : QuadCondition S) :
    TendstoInDistribution
      (fun n (z : EuclideanSpace ℝ (Fin n)) ↦
        quadStat n z.ofLp / Real.sqrt (hybridVarQuad n (S n)))
      atTop (id : ℝ → ℝ) (fun n ↦ multivariateGaussian 0 (S n)) (gaussianReal 0 1) := by
  obtain ⟨hHerm, hQ_lim⟩ := hQ
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (ω j ^ 2 - 1) / Real.sqrt 2
  have hindep : iIndepFun X P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ (x ^ 2 - 1) / Real.sqrt 2) (fun _ ↦ by fun_prop)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P₀ P₀ := fun j ↦ by
    have heval (k : ℕ) : P₀.map (fun ω : ℕ → ℝ ↦ ω k) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ k
    have hid_coord : IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) P₀ P₀ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (heval j).trans (heval 0).symm⟩
    exact hid_coord.comp (u := fun x : ℝ ↦ (x ^ 2 - 1) / Real.sqrt 2) (by fun_prop)
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
  have h0 : ∫ ω, X 0 ω ∂P₀ = 0 := by
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ (x ^ 2 - 1) / Real.sqrt 2) (gaussianReal 0 1) :=
      (by fun_prop : Measurable (fun x : ℝ ↦ (x ^ 2 - 1) / Real.sqrt 2)).aestronglyMeasurable
    exact (hmp0.hasLaw.integral_comp hg).trans integral_chi_sq_std_eq_zero
  have h1 : ∫ ω, X 0 ω ^ 2 ∂P₀ = 1 := by
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ ((x ^ 2 - 1) / Real.sqrt 2) ^ 2)
        (gaussianReal 0 1) :=
      (by fun_prop : Measurable (fun x : ℝ ↦ ((x ^ 2 - 1) / Real.sqrt 2) ^ 2)).aestronglyMeasurable
    exact (hmp0.hasLaw.integral_comp hg).trans integral_chi_sq_std_sq_eq_one
  let c : ℕ → ℕ → ℝ := fun n j ↦
    if hn : 1 ≤ n then
      if hj : j < n then
        (hHerm n).eigenvalues ⟨j, hj⟩ / Real.sqrt ((n : ℝ) * hybridVarQuad n (S n))
      else 0
    else 0
  have hc_sq :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    have hsum_range :
        ∑ j ∈ Finset.range n, c n j ^ 2 =
          ∑ j : Fin n, ((hHerm n).eigenvalues j ^ 2) / ((n : ℝ) * hybridVarQuad n (S n)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      rw [dite_eq_left hn, dite_eq_left j.isLt, div_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hybridVarQuad_nonneg (hS n hn).isSymm))]
    have hb_pos : 0 < (n : ℝ) * hybridVarQuad n (S n) :=
      mul_pos (Nat.cast_pos.mpr hn) (hybridVarQuad_pos hn (hS n hn))
    rw [hsum_range, ← Finset.sum_div, sum_eigenvalues_sq_eq_mul_hybridVarQuad hn (hHerm n),
      div_self hb_pos.ne']
    norm_num
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := fun ε hε ↦ by
    filter_upwards [(tendsto_order.mp hQ_lim).2 (ε ^ 2) (sq_pos_of_pos hε),
      eventually_ge_atTop 1] with n hn_lim hn j hj
    have hsq_eq :
        c n j ^ 2 =
          (hHerm n).eigenvalues ⟨j, hj⟩ ^ 2 / ∑ i : Fin n, (hHerm n).eigenvalues i ^ 2 := by
      dsimp only [c]
      rw [dite_eq_left hn, dite_eq_left hj, div_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hybridVarQuad_nonneg (hS n hn).isSymm)),
        sum_eigenvalues_sq_eq_mul_hybridVarQuad hn (hHerm n)]
    have hle_sup :
        (hHerm n).eigenvalues ⟨j, hj⟩ ^ 2 ≤ ⨆ i : Fin n, (hHerm n).eigenvalues i ^ 2 :=
      le_ciSup (Finite.bddAbove_range (fun i : Fin n ↦ (hHerm n).eigenvalues i ^ 2)) ⟨j, hj⟩
    have hsq_lt : c n j ^ 2 < ε ^ 2 := by
      rw [hsq_eq]
      exact (div_le_div_of_nonneg_right hle_sup
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_lt hn_lim
    exact (abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt hε.le)).le
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib h0 h1 hindep hident hc_sq hc_max
    (HasLaw.id (μ := gaussianReal 0 1))
  have hmap_eq : ∀ᶠ n in atTop,
      (multivariateGaussian 0 (S n)).map
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            quadStat n z.ofLp / Real.sqrt (hybridVarQuad n (S n))) =
        P₀.map (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, c n j * X j ω) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let T₁ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ WithLp.toLp 2 (fun j : Fin n ↦ ω j.val)
    have hT₁_meas : Measurable T₁ :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    have hT₁_map :
        P₀.map T₁ =
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hcomp : T₁ = (WithLp.toLp 2) ∘ (fun ω (j : Fin n) ↦ ω j.val) := rfl
      have hpi :
          P₀.map (fun ω (j : Fin n) ↦ ω j.val) = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
        rw [← Measure.infinitePi_eq_pi]
        exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
      rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val), hpi]
      simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin n))).symm
    let M : Matrix (Fin n) (Fin n) ℝ :=
      ((hS n hn).posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun j ↦ Real.sqrt ((hS n hn).posSemidef.isHermitian.eigenvalues j))
    obtain ⟨hM_map, hM_quad⟩ := spectral_sqrt_pushforward (hS n hn).posSemidef
    have hMT₁_map : P₀.map (fun ω ↦ M.toEuclideanLin (T₁ ω)) = multivariateGaussian 0 (S n) := by
      change P₀.map (M.toEuclideanLin ∘ T₁) = _
      rw [← Measure.map_map (by fun_prop) hT₁_meas, hT₁_map, hM_map]
    have htr : ∑ j : Fin n, (hHerm n).eigenvalues j = n := by
      have htr' := (hHerm n).trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at htr'
      rw [← htr']
      simp only [Matrix.trace, Matrix.diag_apply, (hS n hn).diag_eq_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
    have hb_pos : 0 < hybridVarQuad n (S n) := hybridVarQuad_pos hn (hS n hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfun_eq :
        (fun ω : ℕ → ℝ ↦
            quadStat n (M.toEuclideanLin (T₁ ω)).ofLp / Real.sqrt (hybridVarQuad n (S n))) =
          fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, c n j * X j ω := by
      ext ω
      have hquad_w := hM_quad (T₁ ω)
      have heig_eq : (hS n hn).posSemidef.isHermitian.eigenvalues = (hHerm n).eigenvalues := rfl
      rw [heig_eq] at hquad_w
      have hT₁_coord (j : Fin n) : (T₁ ω) j = ω j.val := rfl
      simp_rw [hT₁_coord] at hquad_w
      rw [quadStat_def, hquad_w]
      calc ((Real.sqrt (2 * ↑n))⁻¹ *
              ((∑ j : Fin n, (hHerm n).eigenvalues j * ω j.val ^ 2) - ↑n)) /
            Real.sqrt (hybridVarQuad n (S n))
          = ((∑ j : Fin n, (hHerm n).eigenvalues j * ω j.val ^ 2) -
                ∑ j : Fin n, (hHerm n).eigenvalues j) /
              (Real.sqrt (2 * ↑n) * Real.sqrt (hybridVarQuad n (S n))) := by
            rw [htr, inv_mul_eq_div, div_div]
        _ = (∑ j : Fin n, (hHerm n).eigenvalues j * (ω j.val ^ 2 - 1)) /
              (Real.sqrt 2 * Real.sqrt (↑n * hybridVarQuad n (S n))) := by
            congr 1
            · rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
              congr 1; ring
        _ = ∑ j : Fin n,
              ((hHerm n).eigenvalues j / Real.sqrt (↑n * hybridVarQuad n (S n))) *
                ((ω j.val ^ 2 - 1) / Real.sqrt 2) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ j ∈ Finset.range n, c n j * X j ω := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [c, X, hn, j.isLt]
    rw [← hMT₁_map, Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · P₀) hfun_eq
  refine ⟨fun n ↦ (((continuous_quadStat n).comp
      (PiLp.continuous_ofLp 2 _)).div_const _).measurable.aemeasurable,
    aemeasurable_id, ?_⟩
  refine hclt.tendsto.congr' (hmap_eq.mono fun n hn ↦ ?_)
  exact Subtype.ext hn.symm

/-- Uniform Kolmogorov CDF convergence of `quadStat n z / √(hybridVarQuad n (S n))` to the
standard normal CDF under `QuadCondition`. -/
theorem tendsto_sSup_abs_hybridQuad_prob_sub {S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (S n)) (hQ : QuadCondition S) :
    Tendsto
      (fun n ↦ sSup (Set.range fun y₀ : ℝ ↦
        |(multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} -
          cdf (gaussianReal 0 1) y₀|))
      atTop (𝓝 0) := by
  have hdist := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero
    (fun n ↦ (tendstoInDistribution_hybridQuad hS hQ).forall_aemeasurable n)
    (HasLaw.id (μ := gaussianReal 0 1))).mp (tendstoInDistribution_hybridQuad hS hQ)
  refine hdist.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq_pos : 0 < Real.sqrt (hybridVarQuad n (S n)) :=
    Real.sqrt_pos.mpr (hybridVarQuad_pos hn (hS n hn))
  have hset (y₀ : ℝ) :
      {z : EuclideanSpace ℝ (Fin n) |
          quadStat n z.ofLp / Real.sqrt (hybridVarQuad n (S n)) ≤ y₀} =
        {z : EuclideanSpace ℝ (Fin n) |
          quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} := by
    ext z
    simp only [mem_ofPred_eq, div_le_iff₀ hsq_pos, mul_comm y₀]
  simp_rw [hset]

/-- Pointwise asymptotic normality of the normalized quadratic statistic: for every `y₀ : ℝ`,
`P(Q_n ≤ √b_n * y₀) → Φ(y₀)` under `QuadCondition`. -/
theorem tendsto_hybridQuad_prob {S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (S n)) (hQ : QuadCondition S) (y₀ : ℝ) :
    Tendsto
      (fun n ↦ (multivariateGaussian 0 (S n)).real
        {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀})
      atTop (𝓝 (cdf (gaussianReal 0 1) y₀)) := by
  have hsSup := tendsto_sSup_abs_hybridQuad_prob_sub hS hQ
  have hbdd (n : ℕ) :
      BddAbove (Set.range fun y : ℝ ↦
        |(multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y} -
          cdf (gaussianReal 0 1) y|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)]
    linarith [measureReal_le_one (μ := multivariateGaussian 0 (S n))
        (s := {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y}),
      cdf_le_one (gaussianReal 0 1) y]
  have hzero :
      Tendsto
        (fun n ↦ |(multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} -
          cdf (gaussianReal 0 1) y₀|)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ le_csSup (hbdd n) ⟨y₀, rfl⟩) hsSup
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero

end SumAndQuadraticAsymptotics

/-! ### 4. Main Asymptotic Theorem for the Hybrid Test and Non-Diagonal Witness -/

section MainTheoremAndWitness

/-- **Asymptotic Type I error bound for the hybrid test `H_n`**:
under correlation matrices `(S n)` satisfying `∀ᶠ n in atTop, 1 ⬝ᵥ (S n *ᵥ 1) ≠ 0` and
`QuadCondition S`, for `0 < α < 1` and `x₀, y₀ > 0`, the calibrated thresholds are eventually
positive, the Type I error satisfies the Royen GCI finite-sample bound for all `n ≥ 1`, the sum
factor equals `(gaussianReal 0 1).real {z | |z| ≤ x₀}` eventually, and the GCI upper bound
converges to `1 - (1 - α) * P(|z| ≤ x₀) * Φ(y₀)`. -/
theorem hybridTest_typeIError_asymptotic
    {S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (S n))
    (hsum : ∀ᶠ n in atTop, 1 ⬝ᵥ (S n *ᵥ 1) ≠ 0)
    (hQ : QuadCondition S)
    {α x₀ y₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    (∀ n, 1 ≤ n →
      hybridTypeIError n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) ≤
        1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀}) ∧
    (∀ᶠ n in atTop,
      0 < twoSidedThreshold n α ∧
        0 < Real.sqrt (hybridVarSum n (S n)) * x₀ ∧
        0 < Real.sqrt (hybridVarQuad n (S n)) * y₀) ∧
    (∀ᶠ n in atTop,
      1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} =
        1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀}) ∧
    Tendsto
      (fun n ↦ 1 - (1 - α) *
        (multivariateGaussian 0 (S n)).real
          {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
        (multivariateGaussian 0 (S n)).real
          {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀})
      atTop
      (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
        cdf (gaussianReal 0 1) y₀)) := by
  have hfin : ∀ n, 1 ≤ n →
      hybridTypeIError n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) ≤
        1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} :=
    fun n hn ↦ hybridTypeIError_calibrated_le hn hα0 hα1 x₀ y₀ (hS n hn)
  have hpos : ∀ᶠ n in atTop,
      0 < twoSidedThreshold n α ∧
        0 < Real.sqrt (hybridVarSum n (S n)) * x₀ ∧
        0 < Real.sqrt (hybridVarQuad n (S n)) * y₀ := by
    filter_upwards [eventually_ge_atTop 1, hsum] with n hn hsn
    refine ⟨twoSidedThreshold_pos hn hα0 hα1, ?_, ?_⟩
    · exact mul_pos (Real.sqrt_pos.mpr (hybridVarSum_pos hn (hS n hn).posSemidef hsn)) hx₀
    · exact mul_pos (Real.sqrt_pos.mpr (hybridVarQuad_pos hn (hS n hn))) hy₀
  have heq : ∀ᶠ n in atTop,
      1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} =
        1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} := by
    filter_upwards [eventually_ge_atTop 1, hsum] with n hn hsn
    rw [hybridSum_prob_eq hn (hS n hn) hsn x₀]
  have hlim_rhs :
      Tendsto
        (fun n ↦ 1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀})
        atTop
        (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          cdf (gaussianReal 0 1) y₀)) :=
    tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul tendsto_const_nhds).mul (tendsto_hybridQuad_prob hS hQ y₀))
  exact ⟨hfin, hpos, heq, hlim_rhs.congr' (heq.mono fun _ h ↦ h.symm)⟩

/-- Non-strict (`≤`) counterpart of `hybridTest_typeIError_asymptotic`: eventually
`hybridTypeIErrorLe` agrees with `hybridTypeIError` and satisfies the exact same finite-sample
and asymptotic Royen GCI bounds. -/
theorem hybridTestLe_typeIError_asymptotic
    {S : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (S n))
    (hsum : ∀ᶠ n in atTop, 1 ⬝ᵥ (S n *ᵥ 1) ≠ 0)
    (hQ : QuadCondition S)
    {α x₀ y₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    (∀ᶠ n in atTop,
      hybridTypeIErrorLe n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) ≤
        1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀}) ∧
    (∀ᶠ n in atTop,
      hybridTypeIErrorLe n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) =
        hybridTypeIError n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n)) ∧
    Tendsto
      (fun n ↦ 1 - (1 - α) *
        (multivariateGaussian 0 (S n)).real
          {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
        (multivariateGaussian 0 (S n)).real
          {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀})
      atTop
      (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
        cdf (gaussianReal 0 1) y₀)) := by
  obtain ⟨_, _, _, hlim⟩ := hybridTest_typeIError_asymptotic hS hsum hQ hα0 hα1 hx₀ hy₀
  have hev_le : ∀ᶠ n in atTop,
      hybridTypeIErrorLe n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) ≤
        1 - (1 - α) *
          (multivariateGaussian 0 (S n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (S n)) * x₀} *
          (multivariateGaussian 0 (S n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (S n)) * y₀} := by
    filter_upwards [eventually_ge_atTop 1, hsum] with n hn hsn
    exact hybridTypeIErrorLe_calibrated_le hn hα0 hα1 x₀ y₀ (hS n hn) hsn
  have hev_eq : ∀ᶠ n in atTop,
      hybridTypeIErrorLe n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) =
        hybridTypeIError n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (S n)) * x₀)
          (Real.sqrt (hybridVarQuad n (S n)) * y₀) (S n) := by
    filter_upwards [eventually_ge_atTop 1, hsum] with n hn hsn
    exact hybridTypeIErrorLe_eq_hybridTypeIError hn (hS n hn) hsn _ _ _
  exact ⟨hev_le, hev_eq, hlim⟩

/-- The identity correlation sequence `fun n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)` satisfies
`QuadCondition`. -/
theorem quadCondition_one : QuadCondition (fun n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hHerm : ∀ n, (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := fun _ ↦ Matrix.isHermitian_one
  rw [quadCondition_iff_div_hybridVarQuad _ hHerm]
  have hbound : ∀ᶠ n in atTop,
      (⨆ i : Fin n, (hHerm n).eigenvalues i ^ 2) /
          ((n : ℝ) * hybridVarQuad n (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlam (i : Fin n) : (hHerm n).eigenvalues i = 1 := by
      have heig := (hHerm n).eigenvalues_eq i
      simp only [Matrix.one_mulVec, star_trivial, RCLike.re_to_real] at heig
      have hnorm : (⇑((hHerm n).eigenvectorBasis i) ⬝ᵥ ⇑((hHerm n).eigenvectorBasis i)) = 1 := by
        have hsq : ∑ k : Fin n, ((hHerm n).eigenvectorBasis i) k ^ 2 = 1 := by
          rw [← EuclideanSpace.real_norm_sq_eq, (hHerm n).eigenvectorBasis.orthonormal.1 i, one_pow]
        simpa [dotProduct, sq] using hsq
      rw [heig, hnorm]
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hsup : ⨆ i : Fin n, (hHerm n).eigenvalues i ^ 2 = 1 := by
      simp_rw [hlam, one_pow]
      exact ciSup_const
    rw [hsup, hybridVarQuad_one hn, mul_one, one_div]
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
    (hbound.mono fun _ h ↦ h.symm)

/-- Specialization of `hybridTest_typeIError_asymptotic` to the identity covariance `S = 1`,
where `hybridVarSum n 1 = 1` and `hybridVarQuad n 1 = 1` for all `n ≥ 1`. -/
theorem hybridTest_typeIError_one_asymptotic {α x₀ y₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    (∀ n, 1 ≤ n →
      hybridTypeIError n (twoSidedThreshold n α) x₀ y₀ 1 ≤
        1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).real
            {z | quadStat n z.ofLp ≤ y₀}) ∧
    Tendsto
      (fun n ↦ 1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
        (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).real
          {z | quadStat n z.ofLp ≤ y₀})
      atTop
      (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
        cdf (gaussianReal 0 1) y₀)) := by
  have hS : ∀ n, 1 ≤ n → IsCorrelationMatrix (1 : Matrix (Fin n) (Fin n) ℝ) :=
    fun _ _ ↦ isCorrelationMatrix_one
  have hsum : ∀ᶠ n in atTop, 1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Matrix.one_mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hfin, _, _, hlim⟩ := hybridTest_typeIError_asymptotic hS hsum quadCondition_one
    hα0 hα1 hx₀ hy₀
  have hfin1 : ∀ n, 1 ≤ n →
      hybridTypeIError n (twoSidedThreshold n α) x₀ y₀ 1 ≤
        1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).real
            {z | quadStat n z.ofLp ≤ y₀} := fun n hn ↦ by
    have h := hfin n hn
    have hsn : 1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ 1) ≠ 0 := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hprob := hybridSum_prob_eq hn isCorrelationMatrix_one hsn x₀
    simp only [hybridVarSum_one hn, hybridVarQuad_one hn, Real.sqrt_one, one_mul] at h hprob
    rwa [hprob] at h
  have hlim1 :
      Tendsto
        (fun n ↦ 1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).real
            {z | quadStat n z.ofLp ≤ y₀})
        atTop
        (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
          cdf (gaussianReal 0 1) y₀)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ 1) ≠ 0 := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hprob := hybridSum_prob_eq hn isCorrelationMatrix_one hsn x₀
    simp only [hybridVarSum_one hn, hybridVarQuad_one hn, Real.sqrt_one, one_mul] at hprob ⊢
    rw [hprob]
  exact ⟨hfin1, hlim1⟩

/-- Concrete non-diagonal `2 × 2`-block correlation matrix with `1` on the diagonal and `1 / 2`
between adjacent paired coordinates `(2k, 2k + 1)`. -/
def blockTwoCorr (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val / 2 = j.val / 2 then 1 / 2
    else 0

/-- Definitional unfolding of `blockTwoCorr`. -/
theorem blockTwoCorr_def (n : ℕ) :
    blockTwoCorr n =
      Matrix.of (fun i j : Fin n ↦
        if i = j then 1
        else if i.val / 2 = j.val / 2 then 1 / 2
        else 0) :=
  rfl

/-- Entrywise evaluation of `blockTwoCorr`. -/
@[simp, grind =]
theorem blockTwoCorr_apply (n : ℕ) (i j : Fin n) :
    blockTwoCorr n i j =
      if i = j then 1
      else if i.val / 2 = j.val / 2 then 1 / 2
      else 0 :=
  rfl

/-- `blockTwoCorr n` is symmetric (Hermitian) for every `n : ℕ`. -/
theorem isHermitian_blockTwoCorr (n : ℕ) : (blockTwoCorr n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, blockTwoCorr_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji, eq_comm]

private lemma blockTwoCorr_quadForm_bounds (n : ℕ) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin n, x i ^ 2) ≤ x ⬝ᵥ (blockTwoCorr n *ᵥ x) ∧
      x ⬝ᵥ (blockTwoCorr n *ᵥ x) ≤ (3 / 2 : ℝ) * (∑ i : Fin n, x i ^ 2) := by
  let fiber : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i : Fin n ↦ i.val / 2 = k
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val / 2 ∈ Finset.range n := fun i _ ↦
    Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self i.val 2) i.isLt)
  have hB_split (i j : Fin n) :
      blockTwoCorr n i j =
        (1 / 2 : ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
          (1 / 2 : ℝ) * (if i.val / 2 = j.val / 2 then 1 else 0) := by
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · by_cases hblk : i.val / 2 = j.val / 2
      · simp [hij, hblk]
      · simp [hij, hblk]
  have hE_eq :
      (∑ i : Fin n, ∑ j : Fin n, (if i.val / 2 = j.val / 2 then x i * x j else 0)) =
        ∑ k ∈ Finset.range n, (∑ i ∈ fiber k, x i) ^ 2 := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range n)
      (g := fun i : Fin n ↦ i.val / 2) hmaps
      (fun i : Fin n ↦ ∑ j : Fin n, (if i.val / 2 = j.val / 2 then x i * x j else 0))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ i ∈ fiber k,
        (∑ j : Fin n, (if i.val / 2 = j.val / 2 then x i * x j else 0)) =
          ∑ j ∈ fiber k, x i * x j := fun i hi ↦ by
      have hik : i.val / 2 = k := (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [fiber, hik, eq_comm]) fun j _ ↦ rfl
    rw [Finset.sum_congr rfl hinner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hE_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, (if i.val / 2 = j.val / 2 then x i * x j else 0) := by
    rw [hE_eq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_le :
      (∑ i : Fin n, ∑ j : Fin n, (if i.val / 2 = j.val / 2 then x i * x j else 0)) ≤
        2 * ∑ i : Fin n, x i ^ 2 := by
    rw [hE_eq]
    have hcard (k : ℕ) : (fiber k).card ≤ 2 := by
      have himg : (fiber k).image Fin.val ⊆ ({2 * k, 2 * k + 1} : Finset ℕ) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        have hik : i.val / 2 = k := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc (fiber k).card
          = ((fiber k).image Fin.val).card :=
            (Finset.card_image_of_injective (fiber k) Fin.val_injective).symm
        _ ≤ ({2 * k, 2 * k + 1} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    have hterm (k : ℕ) :
        (∑ i ∈ fiber k, x i) ^ 2 ≤ 2 * ∑ i ∈ fiber k, x i ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := fiber k) (f := x)
      have hc : ((fiber k).card : ℝ) ≤ 2 := by exact_mod_cast hcard k
      exact hcs.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc ∑ k ∈ Finset.range n, (∑ i ∈ fiber k, x i) ^ 2
        ≤ ∑ k ∈ Finset.range n, 2 * ∑ i ∈ fiber k, x i ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * ∑ k ∈ Finset.range n, ∑ i ∈ fiber k, x i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ i : Fin n, x i ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to hmaps fun i : Fin n ↦ x i ^ 2
  have hquad_eq :
      x ⬝ᵥ (blockTwoCorr n *ᵥ x) =
        (1 / 2 : ℝ) * (∑ i : Fin n, x i ^ 2) +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            (if i.val / 2 = j.val / 2 then x i * x j else 0) := by
    calc x ⬝ᵥ (blockTwoCorr n *ᵥ x)
        = ∑ i : Fin n, ∑ j : Fin n, x i * (blockTwoCorr n i j * x j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((1 / 2 : ℝ) * ((1 : Matrix (Fin n) (Fin n) ℝ) i j * (x i * x j)) +
              (1 / 2 : ℝ) * (if i.val / 2 = j.val / 2 then x i * x j else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hB_split i j]
          split_ifs <;> ring
      _ = (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
              (1 : Matrix (Fin n) (Fin n) ℝ) i j * (x i * x j)) +
            (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              (if i.val / 2 = j.val / 2 then x i * x j else 0) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * (∑ i : Fin n, x i ^ 2) +
            (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              (if i.val / 2 = j.val / 2 then x i * x j else 0) := by
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.one_apply, sq]
  rw [hquad_eq]
  exact ⟨by linarith, by linarith⟩

/-- Every `blockTwoCorr n` is a correlation matrix. -/
theorem isCorrelationMatrix_blockTwoCorr (n : ℕ) : IsCorrelationMatrix (blockTwoCorr n) := by
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blockTwoCorr n) fun x ↦ ?_,
    fun i ↦ by simp⟩
  have h1 := (blockTwoCorr_quadForm_bounds n x).1
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, x i ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [star_trivial] using hnn.trans h1

/-- For `2 ≤ n`, `blockTwoCorr n` is strictly non-diagonal (`blockTwoCorr n ≠ 1`). -/
theorem blockTwoCorr_ne_one {n : ℕ} (hn : 2 ≤ n) : blockTwoCorr n ≠ 1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, by omega⟩ ⟨1, by omega⟩) h
  norm_num [blockTwoCorr_apply, Matrix.one_apply, Fin.ext_iff] at h01

/-- For `1 ≤ n`, `1 ⬝ᵥ (blockTwoCorr n *ᵥ 1) ≠ 0`. -/
theorem dotProduct_blockTwoCorr_ones_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    1 ⬝ᵥ (blockTwoCorr n *ᵥ 1) ≠ 0 := by
  have h1 := (blockTwoCorr_quadForm_bounds n 1).1
  have hsum : (∑ i : Fin n, (1 : Fin n → ℝ) i ^ 2) = n := by simp
  rw [hsum] at h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith

/-- Every eigenvalue of `blockTwoCorr n` is at most `3 / 2`. -/
theorem eigenvalues_blockTwoCorr_le (n : ℕ) (j : Fin n) :
    (isHermitian_blockTwoCorr n).eigenvalues j ≤ 3 / 2 := by
  let hB := isHermitian_blockTwoCorr n
  have heig := hB.eigenvalues_eq j
  simp only [star_trivial, RCLike.re_to_real] at heig
  have hnorm :
      (∑ i : Fin n, (⇑(hB.eigenvectorBasis j) i) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hB.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hupper := (blockTwoCorr_quadForm_bounds n (⇑(hB.eigenvectorBasis j))).2
  rw [hnorm, mul_one] at hupper
  exact heig.le.trans hupper

/-- `blockTwoCorr` satisfies `QuadCondition`. -/
theorem quadCondition_blockTwoCorr : QuadCondition blockTwoCorr := by
  rw [quadCondition_iff_div_hybridVarQuad _ isHermitian_blockTwoCorr]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (9 / 4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      Tendsto.mul (tendsto_const_nhds (x := (9 / 4 : ℝ)))
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hsup_nn : 0 ≤ ⨆ i : Fin n, (isHermitian_blockTwoCorr n).eigenvalues i ^ 2 :=
      le_ciSup_of_le
        (Finite.bddAbove_range (fun i : Fin n ↦ (isHermitian_blockTwoCorr n).eigenvalues i ^ 2))
        ⟨0, hn⟩ (sq_nonneg _)
    have hden_nn : 0 ≤ (n : ℝ) * hybridVarQuad n (blockTwoCorr n) :=
      mul_nonneg (Nat.cast_nonneg n)
        (hybridVarQuad_nonneg (isCorrelationMatrix_blockTwoCorr n).isSymm)
    exact div_nonneg hsup_nn hden_nn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hsup_le : ⨆ i : Fin n, (isHermitian_blockTwoCorr n).eigenvalues i ^ 2 ≤ 9 / 4 := by
      refine ciSup_le fun j ↦ ?_
      have h0 : 0 ≤ (isHermitian_blockTwoCorr n).eigenvalues j :=
        (isCorrelationMatrix_blockTwoCorr n).posSemidef.eigenvalues_nonneg j
      have h32 : (isHermitian_blockTwoCorr n).eigenvalues j ≤ 3 / 2 :=
        eigenvalues_blockTwoCorr_le n j
      nlinarith
    have hvar_ge : (1 : ℝ) ≤ hybridVarQuad n (blockTwoCorr n) :=
      one_le_hybridVarQuad hn (isCorrelationMatrix_blockTwoCorr n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden_ge : (n : ℝ) ≤ (n : ℝ) * hybridVarQuad n (blockTwoCorr n) := by
      nlinarith
    calc (⨆ i : Fin n, (isHermitian_blockTwoCorr n).eigenvalues i ^ 2) /
          ((n : ℝ) * hybridVarQuad n (blockTwoCorr n))
        ≤ (9 / 4 : ℝ) / ((n : ℝ) * hybridVarQuad n (blockTwoCorr n)) :=
          div_le_div_of_nonneg_right hsup_le (le_trans hn_pos.le hden_ge)
      _ ≤ (9 / 4 : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hn_pos hden_ge
      _ = (9 / 4 : ℝ) * (n : ℝ)⁻¹ := div_eq_mul_inv _ _

/-- **Non-vacuity witness**: the non-diagonal correlation family `blockTwoCorr` satisfies every
hypothesis and conclusion of `hybridTest_typeIError_asymptotic`. -/
theorem blockTwoCorr_hybridTest_witness {α x₀ y₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    (∀ n, IsCorrelationMatrix (blockTwoCorr n)) ∧
    (∀ n, 2 ≤ n → blockTwoCorr n ≠ 1) ∧
    (∀ n, 1 ≤ n → 1 ⬝ᵥ (blockTwoCorr n *ᵥ 1) ≠ 0) ∧
    QuadCondition blockTwoCorr ∧
    (∀ n, 1 ≤ n →
      hybridTypeIError n (twoSidedThreshold n α)
          (Real.sqrt (hybridVarSum n (blockTwoCorr n)) * x₀)
          (Real.sqrt (hybridVarQuad n (blockTwoCorr n)) * y₀) (blockTwoCorr n) ≤
        1 - (1 - α) *
          (multivariateGaussian 0 (blockTwoCorr n)).real
            {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (blockTwoCorr n)) * x₀} *
          (multivariateGaussian 0 (blockTwoCorr n)).real
            {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (blockTwoCorr n)) * y₀}) ∧
    Tendsto
      (fun n ↦ 1 - (1 - α) *
        (multivariateGaussian 0 (blockTwoCorr n)).real
          {z | sumStat n z.ofLp ≤ Real.sqrt (hybridVarSum n (blockTwoCorr n)) * x₀} *
        (multivariateGaussian 0 (blockTwoCorr n)).real
          {z | quadStat n z.ofLp ≤ Real.sqrt (hybridVarQuad n (blockTwoCorr n)) * y₀})
      atTop
      (𝓝 (1 - (1 - α) * (gaussianReal 0 1).real {z | |z| ≤ x₀} *
        cdf (gaussianReal 0 1) y₀)) := by
  have hmain := hybridTest_typeIError_asymptotic
    (fun n _ ↦ isCorrelationMatrix_blockTwoCorr n)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ dotProduct_blockTwoCorr_ones_ne_zero hn)
    quadCondition_blockTwoCorr hα0 hα1 hx₀ hy₀
  exact ⟨isCorrelationMatrix_blockTwoCorr, fun _ hn ↦ blockTwoCorr_ne_one hn,
    fun _ hn ↦ dotProduct_blockTwoCorr_ones_ne_zero hn, quadCondition_blockTwoCorr,
    hmain.1, hmain.2.2.2⟩

end MainTheoremAndWitness

end Papers.arxiv_2610_15188
