module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_2610_13916.PoissonMartingale
public import Papers.arxiv_2610_13916.SobolevSpectrum

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Deterministic Setup and Error Decomposition for Trajectory Kernel Ridge Regression

This module formalizes the deterministic statistical-learning and operator-theoretic setup for
single-trajectory Markov-chain kernel ridge regression (KRR) from Section 4 (`stats_learning.tex`,
`non_linear_ls.tex`, `learning_guarantees.tex`) and Appendix D.1 (`error_bounds_proof.tex`) of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`).

## Main declarations

- `oneStepTarget`, `populationRisk`, `integral_second_moment_invariant`, `memLp_oneStepTarget`,
  `populationRisk_sub_oneStepTarget`, `populationRisk_oneStepTarget_le`,
  `populationRisk_eq_oneStepTarget_iff_ae_eq`.
- `rkhsFeature`, `trajInputs`, `trajTargets`, `trajKRRObjective`, `trajEmpiricalCov`,
  `trajEmpiricalRHS`, `trajKRREstimator`, `rkhsToL2`, `popTargetVec`, `popKRREstimator`,
  `adjoint_comp_rkhsToL2`, `norm_le_of_mem_orthogonal_ker_rkhsToL2`,
  `invariant_measure_abs_resp_le_eq_one`.
- `covFeature`, `regSqrt`, `regInvSqrt`, `norm_regInvSqrt_le`, `norm_sqrt_comp_regInvSqrt_le`,
  `mul_norm_regInvSqrt_posOpPow_le`, `precondFeature`, `precondCovFeature`,
  `mmd_precondCovFeature_le`, `integral_norm_precondCovFeature_eq_effectiveDim`,
  `integral_norm_precondCovFeature_sq_le`, `precondCovFluct`, `isHilbertSchmidt_precondCovFluct`,
  `norm_precondCovFluct_le_hilbertSchmidtNorm`, `hilbertSchmidtNorm_precondCovFluct_eq_mmd`,
  `integral_trajKRREstimator_sub_sq`, `norm_sqrt_covOp_trajKRREstimator_sub_le`,
  `norm_krrStabilityOp_le_inv_one_sub`, `norm_krrStabilityOp_le_two`,
  `regInvSqrt_trajEmpiricalRHS_sub_trajEmpiricalCov`.
- `norm_comp_posAddSmulEquiv_symm_le_one`,
  `singularValue_comp_posAddSmulEquiv_symm_le`,
  `effectiveDim_le_of_singularValue_decay`,
  `effectiveDim_le_of_singularValue_decay_mul_rpow`.

## Source correspondence

- `stats_learning.tex:7-42`: `oneStepTarget`, `populationRisk`, `integral_second_moment_invariant`,
  `memLp_oneStepTarget`, `populationRisk_sub_oneStepTarget`,
  `populationRisk_sub_oneStepTarget_eq_norm_toLp_sq`, `populationRisk_oneStepTarget_le`,
  `populationRisk_eq_oneStepTarget_iff_ae_eq`.
- `non_linear_ls.tex:3-35`: `rkhsFeature`, `trajInputs`, `trajTargets`, `trajKRRObjective`,
  `trajKRRObjective_eq_sum`, `trajEmpiricalCov`, `trajEmpiricalCov_apply_eq_sum`,
  `trajEmpiricalRHS`, `trajEmpiricalRHS_eq_sum`, `trajKRREstimator`, `isLeast_trajKRRObjective`,
  `trajKRREstimator_normal_eq`, `trajKRREstimator_eq_empiricalResolvent_symm`, `popTargetVec`,
  `popKRREstimator`, `rkhsToL2`, `adjoint_comp_rkhsToL2`.
- `learning_guarantees.tex:28-112`: `covFeature`, `ker_rkhsToL2_eq_ker_covOp`,
  `norm_le_of_mem_orthogonal_ker_rkhsToL2`, `popTargetVec_eq_covOp_apply`,
  `invariant_measure_abs_resp_le_eq_one`.
- `error_bounds_proof.tex:1-297`: `regSqrt`, `regInvSqrt`, `norm_regInvSqrt_le` and
  `norm_sqrt_comp_regInvSqrt_le` (`\label{eq:det-op-bound}`), `mul_norm_regInvSqrt_posOpPow_le`
  (`\label{eq:reg-term}`), `precondFeature` (`\label{eq:phi-lambda-def}`), `precondCovFeature`,
  `precondHSOp`, `mmd_precondCovFeature_le`, `integral_norm_precondCovFeature_eq_effectiveDim`
  (`\label{eq:phi-lambda-pre-l2-norm}`), `integral_norm_precondCovFeature_sq_le`
  (`\label{eq:phi-lambda-l2-norm}`), `precondCovFluct`, `hilbertSchmidtNorm_precondCovFluct_eq_mmd`,
  `integral_trajKRREstimator_sub_sq`, `norm_sqrt_covOp_trajKRREstimator_sub_le`
  (`\label{eq:error-decom-well}`), `norm_krrStabilityOp_le_inv_one_sub`
  (`\label{eq:stab-bound}`), `norm_krrStabilityOp_le_two`,
  `regInvSqrt_trajEmpiricalRHS_sub_trajEmpiricalCov`.
- `sample_rate_proof.tex:2-7` (`\label{eq:effective-dimension-polynomial}`):
  `norm_comp_posAddSmulEquiv_symm_le_one`, `singularValue_comp_posAddSmulEquiv_symm_le`,
  `effectiveDim_le_of_singularValue_decay`, `effectiveDim_le_of_singularValue_decay_mul_rpow`.

-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Population one-step prediction and excess risk -/

section PopulationRisk

variable {X : Type*} [MeasurableSpace X]

/-- One-step Markov conditional expectation
$f_\star(x) := \int \mathrm{resp}(x')\,P(x, \mathrm{d}x')$. -/
def oneStepTarget (P : Kernel X X) (resp : X → ℝ) (x : X) : ℝ := ∫ x', resp x' ∂(P x)

theorem oneStepTarget_def (P : Kernel X X) (resp : X → ℝ) :
    oneStepTarget P resp = fun x ↦ ∫ x', resp x' ∂(P x) := by rfl

@[simp, grind =]
theorem oneStepTarget_apply (P : Kernel X X) (resp : X → ℝ) (x : X) :
    oneStepTarget P resp x = ∫ x', resp x' ∂(P x) := by rfl

/-- Population squared-error prediction risk
$\mathcal{R}(f) :=
\int (\int (\mathrm{resp}(x') - f(x))^2\,P(x, \mathrm{d}x'))\,\pi(\mathrm{d}x)$. -/
def populationRisk (P : Kernel X X) (π : Measure X) (resp f : X → ℝ) : ℝ :=
  ∫ x, (∫ x', (resp x' - f x) ^ 2 ∂(P x)) ∂π

theorem populationRisk_def (P : Kernel X X) (π : Measure X) (resp f : X → ℝ) :
    populationRisk P π resp f = ∫ x, (∫ x', (resp x' - f x) ^ 2 ∂(P x)) ∂π := by rfl

@[simp, grind =]
theorem populationRisk_apply (P : Kernel X X) (π : Measure X) (resp f : X → ℝ) :
    populationRisk P π resp f = ∫ x, (∫ x', (resp x' - f x) ^ 2 ∂(P x)) ∂π := by rfl

private lemma ae_memLp_two_kernel {P : Kernel X X} {π : Measure X}
    (hπ : P.Invariant π) {resp : X → ℝ} (hresp_meas : Measurable resp) (hresp : MemLp resp 2 π) :
    ∀ᵐ x ∂π, MemLp resp 2 (P x) := by
  have hmeas_nn : Measurable (fun x' ↦ ENNReal.ofReal (resp x' ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hresp_meas.pow_const 2)
  have hlt : (∫⁻ x, (∫⁻ x', ENNReal.ofReal (resp x' ^ 2) ∂(P x)) ∂π) < ∞ := by
    rw [← Kernel.const_apply (a := ()) π, ← Kernel.lintegral_comp _ _ () hmeas_nn,
      ← Measure.comp_eq_comp_const_apply, hπ.def]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hresp.integrable_sq.2
  filter_upwards [ae_lt_top hmeas_nn.lintegral_kernel hlt.ne] with x hx
  refine (memLp_two_iff_integrable_sq hresp_meas.aestronglyMeasurable).mpr
    ⟨(hresp_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hx

private lemma integrable_kernel_sq {P : Kernel X X} {π : Measure X} (hπ : P.Invariant π)
    {resp : X → ℝ} (hresp : MemLp resp 2 π) :
    Integrable (fun x ↦ ∫ x', resp x' ^ 2 ∂(P x)) π := by
  have hcomp : Integrable (fun x' ↦ resp x' ^ 2) ((P ∘ₖ Kernel.const Unit π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, hπ.def]; exact hresp.integrable_sq
  simpa only [Kernel.const_apply] using hcomp.integral_comp

private lemma cond_sq_error_decomp {μ : Measure X} [IsProbabilityMeasure μ] {resp : X → ℝ}
    (hx : MemLp resp 2 μ) (c : ℝ) :
    (∫ x', (resp x' - c) ^ 2 ∂μ) =
      (∫ x', (resp x' - ∫ y, resp y ∂μ) ^ 2 ∂μ) + (c - ∫ y, resp y ∂μ) ^ 2 := by
  have hint : Integrable resp μ := hx.integrable one_le_two
  have hint_c (a : ℝ) : Integrable (fun x' ↦ (resp x' - a) ^ 2) μ := by
    have h : (fun x' ↦ (resp x' - a) ^ 2) = fun x' ↦ resp x' ^ 2 - 2 * a * resp x' + a ^ 2 := by
      ext x'; ring
    exact h ▸ ((hx.integrable_sq.sub (hint.const_mul (2 * a))).add (integrable_const (a ^ 2)))
  set m : ℝ := ∫ y, resp y ∂μ
  have hzm : Integrable (fun x' ↦ resp x' - m) μ := hint.sub (integrable_const m)
  calc (∫ x', (resp x' - c) ^ 2 ∂μ)
      = ∫ x', ((resp x' - m) ^ 2 + 2 * (m - c) * (resp x' - m)) + (c - m) ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun x' ↦ by dsimp only; ring)
    _ = (∫ x', (resp x' - m) ^ 2 + 2 * (m - c) * (resp x' - m) ∂μ) + ∫ _x', (c - m) ^ 2 ∂μ :=
        integral_add ((hint_c m).add (hzm.const_mul _)) (integrable_const _)
    _ = (∫ x', (resp x' - m) ^ 2 ∂μ) + 2 * (m - c) * ((∫ x', resp x' ∂μ) - ∫ _x', m ∂μ) +
          ∫ _x', (c - m) ^ 2 ∂μ := by
        rw [integral_add (hint_c m) (hzm.const_mul _), integral_const_mul,
          integral_sub hint (integrable_const m), add_assoc]
    _ = (∫ x', (resp x' - m) ^ 2 ∂μ) + (c - m) ^ 2 := by
        rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]
        change (∫ x', (resp x' - m) ^ 2 ∂μ) + 2 * (m - c) * (m - m) + (c - m) ^ 2 = _; ring

/-- Stationarity of the second moment under an invariant Markov kernel. -/
theorem integral_second_moment_invariant {P : Kernel X X} {π : Measure X}
    (hπ : P.Invariant π) {resp : X → ℝ} (hresp : MemLp resp 2 π) :
    (∫ x, (∫ x', resp x' ^ 2 ∂(P x)) ∂π) = ∫ x, resp x ^ 2 ∂π := by
  have hsq_comp : Integrable (fun x' ↦ resp x' ^ 2) ((P ∘ₖ Kernel.const Unit π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, hπ.def]; exact hresp.integrable_sq
  have h := Kernel.integral_comp hsq_comp
  rw [← Measure.comp_eq_comp_const_apply, hπ.def, Kernel.const_apply] at h; exact h.symm

/-- Conditional Jensen / stationarity bound: `oneStepTarget P resp ∈ L^2(π)`. -/
theorem memLp_oneStepTarget {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
    (hπ : P.Invariant π) {resp : X → ℝ} (hresp_meas : Measurable resp) (hresp : MemLp resp 2 π) :
    MemLp (oneStepTarget P resp) 2 π := by
  have hf_sm : StronglyMeasurable (oneStepTarget P resp) :=
    hresp_meas.stronglyMeasurable.integral_kernel
  refine (memLp_two_iff_integrable_sq hf_sm.aestronglyMeasurable).mpr <|
    (integrable_kernel_sq hπ hresp).mono' (hf_sm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_two_kernel hπ hresp_meas hresp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), oneStepTarget_apply]
  have h0 := cond_sq_error_decomp hx 0; simp only [sub_zero] at h0
  linarith [integral_nonneg (μ := P x) fun x' ↦ sq_nonneg (resp x' - ∫ y, resp y ∂(P x))]

/-- **Excess risk identity**:
$\mathcal{R}(f) - \mathcal{R}(f_\star) = \int (f(x) - f_\star(x))^2\,\pi(\mathrm{d}x)$. -/
theorem populationRisk_sub_oneStepTarget {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
    (hπ : P.Invariant π) {resp f : X → ℝ} (hresp_meas : Measurable resp)
    (hresp : MemLp resp 2 π) (hf : MemLp f 2 π) :
    populationRisk P π resp f - populationRisk P π resp (oneStepTarget P resp) =
      ∫ x, (f x - oneStepTarget P resp x) ^ 2 ∂π := by
  set f_star := oneStepTarget P resp; have hae := ae_memLp_two_kernel hπ hresp_meas hresp
  have hsub_meas : Measurable (fun p : X × X ↦ (resp p.2 - f_star p.1) ^ 2) :=
    ((hresp_meas.comp measurable_snd).sub
      (hresp_meas.stronglyMeasurable.integral_kernel.measurable.comp measurable_fst)).pow_const 2
  have hbase_int : Integrable (fun x ↦ ∫ x', (resp x' - f_star x) ^ 2 ∂(P x)) π := by
    refine (integrable_kernel_sq hπ hresp).mono'
      hsub_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have h0 := cond_sq_error_decomp hx 0; simp only [sub_zero] at h0
    change ∫ x', (resp x' - oneStepTarget P resp x) ^ 2 ∂(P x) ≤ ∫ x', resp x' ^ 2 ∂(P x)
    rw [oneStepTarget_apply]; linarith [sq_nonneg (0 - ∫ y, resp y ∂(P x))]
  have hae_eq : (fun x ↦ ∫ x', (resp x' - f x) ^ 2 ∂(P x)) =ᵐ[π]
      fun x ↦ (∫ x', (resp x' - f_star x) ^ 2 ∂(P x)) + (f x - f_star x) ^ 2 := by
    filter_upwards [hae] with x hx; exact cond_sq_error_decomp hx (f x)
  have hdiff_int : Integrable (fun x ↦ (f x - f_star x) ^ 2) π :=
    (hf.sub (memLp_oneStepTarget hπ hresp_meas hresp)).integrable_sq
  rw [populationRisk_def, populationRisk_def, integral_congr_ae hae_eq,
    integral_add hbase_int hdiff_int, add_sub_cancel_left]

/-- Excess risk expressed via the squared $L^2(\pi)$ norm $\|f - f_\star\|_{L^2(\pi)}^2$. -/
theorem populationRisk_sub_oneStepTarget_eq_norm_toLp_sq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} (hπ : P.Invariant π) {resp f : X → ℝ}
    (hresp_meas : Measurable resp) (hresp : MemLp resp 2 π) (hf : MemLp f 2 π) :
    populationRisk P π resp f - populationRisk P π resp (oneStepTarget P resp) =
      ‖hf.toLp f - (memLp_oneStepTarget hπ hresp_meas hresp).toLp (oneStepTarget P resp)‖ ^ 2 := by
  set hf_star := memLp_oneStepTarget hπ hresp_meas hresp
  rw [populationRisk_sub_oneStepTarget hπ hresp_meas hresp hf, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hf_star.toLp (oneStepTarget P resp)),
    hf.coeFn_toLp, hf_star.coeFn_toLp] with x hsub h1 h2
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1, h2, sq]

theorem populationRisk_oneStepTarget_le {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
    (hπ : P.Invariant π) {resp f : X → ℝ} (hresp_meas : Measurable resp)
    (hresp : MemLp resp 2 π) (hf : MemLp f 2 π) :
    populationRisk P π resp (oneStepTarget P resp) ≤ populationRisk P π resp f := by
  linarith [populationRisk_sub_oneStepTarget hπ hresp_meas hresp hf,
    integral_nonneg (μ := π) fun x : X ↦ sq_nonneg (f x - oneStepTarget P resp x)]

theorem populationRisk_eq_oneStepTarget_iff_ae_eq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} (hπ : P.Invariant π) {resp f : X → ℝ}
    (hresp_meas : Measurable resp) (hresp : MemLp resp 2 π) (hf : MemLp f 2 π) :
    populationRisk P π resp f = populationRisk P π resp (oneStepTarget P resp) ↔
      f =ᵐ[π] oneStepTarget P resp := by
  rw [← sub_eq_zero, populationRisk_sub_oneStepTarget_eq_norm_toLp_sq hπ hresp_meas hresp hf,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, MemLp.toLp_eq_toLp_iff]

end PopulationRisk

/-! ### 2. Trajectory KRR, $L^2(\pi)$ inclusion, minimum-norm representer, and bounded domain -/

section TrajectoryKRR

/-- Trajectory input samples $(X_0, \ldots, X_{T-1})$ indexed by `Fin T`. -/
def trajInputs {X : Type*} (X_traj : ℕ → X) (T : ℕ) : Fin T → X := fun i ↦ X_traj i.1

theorem trajInputs_def {X : Type*} (X_traj : ℕ → X) (T : ℕ) :
    trajInputs X_traj T = fun i ↦ X_traj i.1 := by rfl

@[simp, grind =]
theorem trajInputs_apply {X : Type*} (X_traj : ℕ → X) (T : ℕ) (i : Fin T) :
    trajInputs X_traj T i = X_traj i.1 := by rfl

/-- Trajectory one-step response targets $(\mathrm{resp}(X_1), \ldots, \mathrm{resp}(X_T))$. -/
def trajTargets {X : Type*} (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) : Fin T → ℝ :=
  fun i ↦ resp (X_traj (i.1 + 1))

theorem trajTargets_def {X : Type*} (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) :
    trajTargets X_traj resp T = fun i ↦ resp (X_traj (i.1 + 1)) := by rfl

@[simp, grind =]
theorem trajTargets_apply {X : Type*} (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) (i : Fin T) :
    trajTargets X_traj resp T i = resp (X_traj (i.1 + 1)) := by rfl

section ScalarRKHS

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [RKHS ℝ H X ℝ]

/-- Canonical scalar RKHS feature map $\phi(x) := \mathrm{kerFun}\,H\,x\,1$. -/
def rkhsFeature (x : X) : H := RKHS.kerFun H x 1

theorem rkhsFeature_def (x : X) : rkhsFeature H x = RKHS.kerFun H x 1 := by rfl

/-- Unregularized rank-one covariance feature $\Phi(x) := \phi(x) \otimes \phi(x)$. -/
def covFeature (x : X) : TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.rankOne (rkhsFeature H x) (rkhsFeature H x)

theorem covFeature_def (x : X) :
    covFeature H x = TauCeti.HilbertSchmidtOp.rankOne (rkhsFeature H x) (rkhsFeature H x) := by rfl

/-- Empirical regularized least-squares objective on a trajectory of length `T`. -/
def trajKRRObjective (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) (lam : ℝ) (w : H) : ℝ :=
  RKHS.krrObjective H (trajInputs X_traj T) (trajTargets X_traj resp T) lam w

omit [CompleteSpace H] in
theorem trajKRRObjective_def (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) (lam : ℝ) (w : H) :
    trajKRRObjective H X_traj resp T lam w =
      RKHS.krrObjective H (trajInputs X_traj T) (trajTargets X_traj resp T) lam w := by rfl

omit [CompleteSpace H] in
theorem trajKRRObjective_eq_sum (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) (lam : ℝ) (w : H) :
    trajKRRObjective H X_traj resp T lam w =
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, (resp (X_traj (t + 1)) - w (X_traj t)) ^ 2) +
        lam * ‖w‖ ^ 2 := by
  rw [trajKRRObjective_def, RKHS.krrObjective_def]; simp only [trajInputs_apply, trajTargets_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ ‖w (X_traj t) - resp (X_traj (t + 1))‖ ^ 2)]
  congr 2; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]; ring

/-- Trajectory empirical covariance operator $\hat{\Sigma}$. -/
def trajEmpiricalCov (X_traj : ℕ → X) (T : ℕ) : H →L[ℝ] H :=
  RKHS.empiricalCovOp H (trajInputs X_traj T)

theorem trajEmpiricalCov_def (X_traj : ℕ → X) (T : ℕ) :
    trajEmpiricalCov H X_traj T = RKHS.empiricalCovOp H (trajInputs X_traj T) := by rfl

theorem trajEmpiricalCov_apply_eq_sum (X_traj : ℕ → X) (T : ℕ) (w : H) :
    trajEmpiricalCov H X_traj T w =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, w (X_traj t) • rkhsFeature H (X_traj t) := by
  rw [trajEmpiricalCov_def, RKHS.empiricalCovOp_apply]; simp only [trajInputs_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ RKHS.kerFun H (X_traj t) (w (X_traj t)))]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  conv_lhs => rw [show (w (X_traj t) : ℝ) = w (X_traj t) • (1 : ℝ) from (mul_one _).symm]
  rw [map_smul, rkhsFeature_def]

theorem isPositive_trajEmpiricalCov (X_traj : ℕ → X) (T : ℕ) :
    (trajEmpiricalCov H X_traj T).IsPositive :=
  RKHS.isPositive_empiricalCovOp H (trajInputs X_traj T)

theorem isSelfAdjoint_trajEmpiricalCov (X_traj : ℕ → X) (T : ℕ) :
    IsSelfAdjoint (trajEmpiricalCov H X_traj T) :=
  RKHS.isSelfAdjoint_empiricalCovOp H (trajInputs X_traj T)

/-- Trajectory empirical cross-covariance vector $\hat{h}$. -/
def trajEmpiricalRHS (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) : H :=
  RKHS.empiricalRHS H (trajInputs X_traj T) (trajTargets X_traj resp T)

theorem trajEmpiricalRHS_def (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) :
    trajEmpiricalRHS H X_traj resp T =
      RKHS.empiricalRHS H (trajInputs X_traj T) (trajTargets X_traj resp T) := by rfl

theorem trajEmpiricalRHS_eq_sum (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) :
    trajEmpiricalRHS H X_traj resp T =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, resp (X_traj (t + 1)) • rkhsFeature H (X_traj t) := by
  rw [trajEmpiricalRHS_def, RKHS.empiricalRHS_def]; simp only [trajInputs_apply, trajTargets_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ RKHS.kerFun H (X_traj t) (resp (X_traj (t + 1))))]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  conv_lhs => rw [show (resp (X_traj (t + 1)) : ℝ) = resp (X_traj (t + 1)) • (1 : ℝ) from
    (mul_one _).symm]
  rw [map_smul, rkhsFeature_def]

/-- Trajectory KRR estimator $\hat{w}_\lambda := (\hat{\Sigma} + \lambda I)^{-1}\hat{h}$. -/
def trajKRREstimator (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ} (hlam : 0 < lam) : H :=
  RKHS.krrEstimator H (trajInputs X_traj T) (trajTargets X_traj resp T) hlam

theorem trajKRREstimator_def (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    trajKRREstimator H X_traj resp T hlam =
      RKHS.krrEstimator H (trajInputs X_traj T) (trajTargets X_traj resp T) hlam := by rfl

theorem isLeast_trajKRRObjective (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ}
    (hlam : 0 < lam) : IsLeast (Set.range (trajKRRObjective H X_traj resp T lam))
      (trajKRRObjective H X_traj resp T lam (trajKRREstimator H X_traj resp T hlam)) :=
  RKHS.isLeast_krrObjective H (trajInputs X_traj T) (trajTargets X_traj resp T) hlam

theorem trajKRRObjective_lt_of_ne_trajKRREstimator (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ)
    {lam : ℝ} (hlam : 0 < lam) {w : H} (hw : w ≠ trajKRREstimator H X_traj resp T hlam) :
    trajKRRObjective H X_traj resp T lam (trajKRREstimator H X_traj resp T hlam) <
      trajKRRObjective H X_traj resp T lam w :=
  RKHS.krrObjective_lt_of_ne_krrEstimator H (trajInputs X_traj T) (trajTargets X_traj resp T)
    hlam hw

theorem trajKRREstimator_normal_eq (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ}
    (hlam : 0 < lam) : trajEmpiricalCov H X_traj T (trajKRREstimator H X_traj resp T hlam) +
        lam • trajKRREstimator H X_traj resp T hlam =
      trajEmpiricalRHS H X_traj resp T :=
  RKHS.krrEstimator_normal_eq H (trajInputs X_traj T) (trajTargets X_traj resp T) hlam

theorem trajKRREstimator_eq_empiricalResolvent_symm (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ)
    {lam : ℝ} (hlam : 0 < lam) : trajKRREstimator H X_traj resp T hlam =
      (RKHS.empiricalResolvent H (trajInputs X_traj T) hlam).symm
        (trajEmpiricalRHS H X_traj resp T) :=
  RKHS.krrEstimator_eq_empiricalResolvent_symm H (trajInputs X_traj T)
    (trajTargets X_traj resp T) hlam

end ScalarRKHS

section ImplicitRKHS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [RKHS ℝ H X ℝ]

@[simp, grind =]
theorem inner_rkhsFeature_right (w : H) (x : X) : ⟪w, rkhsFeature H x⟫_ℝ = w x := by
  rw [rkhsFeature_def, real_inner_comm]; simp

@[simp, grind =]
theorem inner_rkhsFeature_left (x : X) (w : H) : ⟪rkhsFeature H x, w⟫_ℝ = w x := by
  rw [real_inner_comm, inner_rkhsFeature_right]

theorem abs_apply_le_norm_mul_rkhsFeature (w : H) (x : X) : |w x| ≤ ‖w‖ * ‖rkhsFeature H x‖ := by
  rw [← inner_rkhsFeature_right w x]; exact abs_real_inner_le_norm w (rkhsFeature H x)

private lemma kerFun_comp_eval_eq_rankOne (x : X) : (RKHS.kerFun H x).comp (RKHS.eval H x) =
    (innerSL ℝ (rkhsFeature H x)).smulRight (rkhsFeature H x) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [comp_apply, RKHS.eval_apply, smulRight_apply, innerSL_apply_apply,
    inner_rkhsFeature_left]
  conv_lhs => rw [show (w x : ℝ) = w x • (1 : ℝ) from (mul_one _).symm]
  rw [map_smul, rkhsFeature_def]

theorem toContinuousLinearMap_covFeature (x : X) :
    (covFeature H x).toContinuousLinearMap = (RKHS.kerFun H x).comp (RKHS.eval H x) := by
  rw [covFeature_def, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    kerFun_comp_eval_eq_rankOne]

@[simp, grind =]
theorem inner_covFeature (x y : X) :
    ⟪covFeature H x, covFeature H y⟫_ℝ = ⟪rkhsFeature H x, rkhsFeature H y⟫_ℝ ^ 2 := by
  rw [covFeature_def, covFeature_def, TauCeti.HilbertSchmidtOp.inner_rankOne,
    real_inner_comm (rkhsFeature H y) (rkhsFeature H x), sq]

theorem inner_covFeature_eq_apply_sq (x y : X) :
    ⟪covFeature H x, covFeature H y⟫_ℝ = (rkhsFeature H x y) ^ 2 := by
  rw [inner_covFeature, inner_rkhsFeature_right]

@[simp, grind =]
theorem norm_covFeature (x : X) : ‖covFeature H x‖ = ‖rkhsFeature H x‖ ^ 2 := by
  rw [covFeature_def, TauCeti.HilbertSchmidtOp.norm_rankOne, sq]

end ImplicitRKHS

section MeasurableRKHS

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

theorem stronglyMeasurable_covFeature (hϕ : StronglyMeasurable (rkhsFeature H)) :
    StronglyMeasurable (covFeature H) :=
  TauCeti.HilbertSchmidtOp.continuous_rankOne.comp_stronglyMeasurable (hϕ.prodMk hϕ)

theorem integrable_kerFun_comp_eval {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) :
    Integrable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) π := by
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)
  have heq : (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) = fun x ↦ L (covFeature H x) :=
    funext fun x ↦ by rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      toContinuousLinearMap_covFeature]
  rw [heq]; exact L.integrable_comp <| hϕ_l2.integrable_sq.mono'
    (stronglyMeasurable_covFeature H hϕ).aestronglyMeasurable
    (.of_forall fun x ↦ by simp [norm_covFeature])

/-- Population cross-covariance vector $h := \int f_\star(x)\,\phi(x)\,\pi(\mathrm{d}x)$. -/
def popTargetVec (P : Kernel X X) (π : Measure X) (resp : X → ℝ) : H :=
  ∫ x, oneStepTarget P resp x • rkhsFeature H x ∂π

theorem popTargetVec_def (P : Kernel X X) (π : Measure X) (resp : X → ℝ) :
    popTargetVec H P π resp = ∫ x, oneStepTarget P resp x • rkhsFeature H x ∂π := by rfl

/-- Population regularized KRR vector $w_\lambda := (\Sigma + \lambda I)^{-1} h$. -/
def popKRREstimator (P : Kernel X X) (π : Measure X) (resp : X → ℝ)
    (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ} (hlam : 0 < lam) : H :=
  ((RKHS.covOp H π).posAddSmulEquiv hcov hlam).symm (popTargetVec H P π resp)

theorem popKRREstimator_def (P : Kernel X X) (π : Measure X) (resp : X → ℝ)
    (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    popKRREstimator H P π resp hcov hlam =
      ((RKHS.covOp H π).posAddSmulEquiv hcov hlam).symm (popTargetVec H P π resp) := by rfl

/-- Continuous $L^2(\pi)$ inclusion operator $S : \mathcal{H} \to L^2(\pi)$. -/
def rkhsToL2 (π : Measure X) : H →L[ℝ] Lp ℝ 2 π := by
  classical
  exact
    if h : ∃ (hm : ∀ w : H, MemLp (⇑w) 2 π) (C : ℝ), ∀ w : H, ‖(hm w).toLp ⇑w‖ ≤ C * ‖w‖ then
      LinearMap.mkContinuous
        { toFun := fun w ↦ (h.choose w).toLp ⇑w
          map_add' := fun u v ↦ by
            have huv : (⇑(u + v) : X → ℝ) =ᵐ[π] ⇑u + ⇑v := .of_forall fun x ↦ by
              rw [← RKHS.eval_apply, map_add, RKHS.eval_apply, RKHS.eval_apply]; rfl
            exact (MemLp.toLp_congr (h.choose (u + v)) ((h.choose u).add (h.choose v)) huv).trans
              (MemLp.toLp_add (h.choose u) (h.choose v))
          map_smul' := fun c u ↦ by
            dsimp only [RingHom.id_apply]
            have hcu : (⇑(c • u) : X → ℝ) =ᵐ[π] c • ⇑u := .of_forall fun x ↦ by
              rw [← RKHS.eval_apply, map_smul, RKHS.eval_apply]; rfl
            exact (MemLp.toLp_congr (h.choose (c • u)) ((h.choose u).const_smul c) hcu).trans
              (MemLp.toLp_const_smul c (h.choose u)) }
        h.choose_spec.choose h.choose_spec.choose_spec
    else 0

private lemma memLp_coe_rkhs {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (w : H) : MemLp (⇑w) 2 π := by
  have hsm : AEStronglyMeasurable (⇑w) π := by
    have hw : (⇑w : X → ℝ) = fun x ↦ (innerSL ℝ w) (rkhsFeature H x) :=
      funext fun x ↦ (inner_rkhsFeature_right w x).symm
    exact hw ▸ (innerSL ℝ w).continuous.comp_aestronglyMeasurable hϕ.aestronglyMeasurable
  exact (hϕ_l2.const_mul ‖w‖).mono' hsm
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_apply_le_norm_mul_rkhsFeature w x)

private lemma exists_rkhsToL2_bound {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) :
    ∃ (hm : ∀ w : H, MemLp (⇑w) 2 π) (C : ℝ), ∀ w : H, ‖(hm w).toLp ⇑w‖ ≤ C * ‖w‖ := by
  refine ⟨fun w ↦ memLp_coe_rkhs H hϕ hϕ_l2 w, (eLpNorm (fun x ↦ ‖rkhsFeature H x‖) 2 π).toReal,
    fun w ↦ ?_⟩
  rw [Lp.norm_toLp]
  have hle : eLpNorm (⇑w) 2 π ≤ eLpNorm (‖w‖ • fun x ↦ ‖rkhsFeature H x‖) 2 π :=
    eLpNorm_mono_ae (memLp_coe_rkhs H hϕ hϕ_l2 w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _))]
        exact abs_apply_le_norm_mul_rkhsFeature w x)
  have hle2 : eLpNorm (‖w‖ • fun x ↦ ‖rkhsFeature H x‖) 2 π ≤
      ENNReal.ofReal ‖w‖ * eLpNorm (fun x ↦ ‖rkhsFeature H x‖) 2 π := by
    simpa only [Real.eNorm_eq_ofReal (norm_nonneg w)] using
      eLpNorm_const_smul_le (c := ‖w‖) (f := fun x ↦ ‖rkhsFeature H x‖) (p := 2) (μ := π)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hϕ_l2.eLpNorm_lt_top.ne)
    (hle.trans hle2)).trans_eq <| by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg w), mul_comm]

theorem coeFn_rkhsToL2 {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (w : H) :
    (rkhsToL2 H π w : X → ℝ) =ᵐ[π] ⇑w := by
  have hex := exists_rkhsToL2_bound H hϕ hϕ_l2
  unfold rkhsToL2; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (hex.choose w).coeFn_toLp

theorem inner_rkhsToL2 {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (u v : H) :
    ⟪rkhsToL2 H π u, rkhsToL2 H π v⟫_ℝ = ∫ x, u x * v x ∂π := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_rkhsToL2 H hϕ hϕ_l2 u, coeFn_rkhsToL2 H hϕ hϕ_l2 v] with x hxu hxv
  simp [hxu, hxv, mul_comm]

theorem norm_rkhsToL2_sq {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (w : H) :
    ‖rkhsToL2 H π w‖ ^ 2 = ∫ x, w x ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, inner_rkhsToL2 H hϕ hϕ_l2]; simp_rw [sq]

/-- Factorization $\Sigma = S^* S$ of the population covariance operator `RKHS.covOp H π`. -/
theorem adjoint_comp_rkhsToL2 {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) :
    (rkhsToL2 H π).adjoint.comp (rkhsToL2 H π) = RKHS.covOp H π := by
  have hint := integrable_kerFun_comp_eval H hϕ hϕ_l2
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [comp_apply, adjoint_inner_left, inner_rkhsToL2 H hϕ hϕ_l2 u v,
    RKHS.inner_covOp_eq_integral H hint u v]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

theorem ker_rkhsToL2_eq_ker_covOp {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) :
    LinearMap.ker (rkhsToL2 H π).toLinearMap = LinearMap.ker (RKHS.covOp H π).toLinearMap := by
  ext w; simp only [LinearMap.mem_ker, coe_coe]
  rw [← adjoint_comp_rkhsToL2 H hϕ hϕ_l2, comp_apply]
  refine ⟨fun hw ↦ by rw [hw, map_zero], fun hw ↦ inner_self_eq_zero (𝕜 := ℝ).mp ?_⟩
  rw [← adjoint_inner_left, hw, inner_zero_left]

/-- Well-specified population normal identity $h = \Sigma w_\star$ when $f_\star = w_\star$ a.e. -/
theorem popTargetVec_eq_covOp_apply {P : Kernel X X} {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {resp : X → ℝ} {w_star : H} (hf_star : oneStepTarget P resp =ᵐ[π] ⇑w_star) :
    popTargetVec H P π resp = RKHS.covOp H π w_star := by
  have hint := integrable_kerFun_comp_eval H hϕ hϕ_l2
  have hw_mem := memLp_coe_rkhs H hϕ hϕ_l2 w_star
  have hprod_int : Integrable (fun x ↦ w_star x • rkhsFeature H x) π :=
    (hw_mem.norm.integrable_mul hϕ_l2).mono'
      (hw_mem.aestronglyMeasurable.smul hϕ.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [norm_smul])
  have hf_int : Integrable (fun x ↦ oneStepTarget P resp x • rkhsFeature H x) π :=
    hprod_int.congr (by filter_upwards [hf_star] with x hx; rw [hx])
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [popTargetVec_def, ← integral_inner hf_int v, real_inner_comm (RKHS.covOp H π w_star) v,
    RKHS.inner_covOp_eq_integral H hint w_star v]
  refine integral_congr_ae ?_; filter_upwards [hf_star] with x hx
  rw [real_inner_smul_right, inner_rkhsFeature_right, hx]; simp [mul_comm]

end MeasurableRKHS

section ImplicitMeasurableRKHS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- **Minimum-$\mathcal{H}$-norm representer property** on $(\ker S)^\perp$. -/
theorem norm_le_of_mem_orthogonal_ker_rkhsToL2 {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {w_star w : H} (horth : w_star ∈ (LinearMap.ker (rkhsToL2 H π).toLinearMap)ᗮ)
    (hae : (⇑w : X → ℝ) =ᵐ[π] ⇑w_star) : ‖w_star‖ ≤ ‖w‖ := by
  have hdiff_ker : w - w_star ∈ LinearMap.ker (rkhsToL2 H π).toLinearMap := by
    rw [LinearMap.mem_ker, coe_coe, ← norm_eq_zero, ← sq_eq_zero_iff, norm_rkhsToL2_sq H hϕ hϕ_l2]
    refine integral_eq_zero_of_ae ?_; filter_upwards [hae] with x hx
    rw [← RKHS.eval_apply, map_sub, RKHS.eval_apply, RKHS.eval_apply, hx, sub_self,
      zero_pow two_ne_zero, Pi.zero_apply]
  have hinner : ⟪w_star, w - w_star⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp horth _ hdiff_ker
  have hpyth : ‖w‖ ^ 2 = ‖w_star‖ ^ 2 + ‖w - w_star‖ ^ 2 := by
    conv_lhs => rw [show w = w_star + (w - w_star) by abel]
    rw [norm_add_sq_real, hinner, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖w - w_star‖, norm_nonneg w_star, norm_nonneg w]

/-- **Bounded-domain remark**:
$\pi(\{x \mid |\mathrm{resp}(x)| \le \kappa \|w_\star\| + M\}) = 1$. -/
theorem invariant_measure_abs_resp_le_eq_one {P : Kernel X X} {π : Measure X}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {resp : X → ℝ} (hresp : Measurable resp)
    {κ M : ℝ} (hκ : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) {w_star : H}
    (hf_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    (hinnov : ∀ x : X, ∀ᵐ x' ∂(P x), |resp x' - oneStepTarget P resp x| ≤ M) :
    π {x | |resp x| ≤ κ * ‖w_star‖ + M} = 1 := by
  set S : Set X := {x | |resp x| ≤ κ * ‖w_star‖ + M}; have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hresp) measurable_const
  refine (prob_compl_eq_zero_iff hS).mp ?_
  rw [← hπ.def, Measure.bind_apply hS.compl P.aemeasurable,
    lintegral_eq_zero_iff (P.measurable_coe hS.compl)]
  filter_upwards [hf_star] with x hx; rw [Pi.zero_apply]; refine ae_iff.mp ?_
  filter_upwards [hinnov x] with x' hx'; dsimp only [S]
  have hfw : |oneStepTarget P resp x| ≤ κ * ‖w_star‖ := by
    rw [hx]; exact (abs_apply_le_norm_mul_rkhsFeature w_star x).trans
      ((mul_le_mul_of_nonneg_left (hκ x) (norm_nonneg w_star)).trans_eq (mul_comm _ _))
  have htri : |resp x'| ≤ |resp x' - oneStepTarget P resp x| + |oneStepTarget P resp x| := by
    simpa using abs_add_le (resp x' - oneStepTarget P resp x) (oneStepTarget P resp x)
  exact htri.trans (by linarith)

end ImplicitMeasurableRKHS

end TrajectoryKRR

/-! ### 3. Covariance features, preconditioned MMD identity, and KRR error decomposition -/

section PreconditionedCovarianceAndError

section RegPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Regularized square-root operator $\Sigma_\lambda^{1/2} := (\Sigma + \lambda I)^{1/2}$. -/
def regSqrt (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H := cfc (fun t : ℝ ↦ (t + lam) ^ (1 / 2 : ℝ)) T

theorem regSqrt_def (T : H →L[ℝ] H) (lam : ℝ) :
    regSqrt T lam = cfc (fun t : ℝ ↦ (t + lam) ^ (1 / 2 : ℝ)) T := by rfl

/-- Regularized inverse square-root operator
$\Sigma_\lambda^{-1/2} := (\Sigma + \lambda I)^{-1/2}$. -/
def regInvSqrt (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) T

theorem regInvSqrt_def (T : H →L[ℝ] H) (lam : ℝ) :
    regInvSqrt T lam = cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) T := by rfl

private lemma continuousOn_rpow_add_spectrum {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) (p : ℝ) : ContinuousOn (fun t : ℝ ↦ (t + lam) ^ p) (spectrum ℝ T) :=
  ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun _ ht ↦
    Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos
      (spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT) ht) hlam))

private lemma isPositive_cfc_rpow_add {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) (p : ℝ) : (cfc (fun t : ℝ ↦ (t + lam) ^ p) T).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]; exact cfc_nonneg fun t ht ↦ Real.rpow_nonneg
    (add_pos_of_nonneg_of_pos
      (spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT) ht) hlam).le _

theorem isPositive_regInvSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    (regInvSqrt T lam).IsPositive := by rw [regInvSqrt_def]; exact isPositive_cfc_rpow_add hT hlam _

theorem isSelfAdjoint_regInvSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (regInvSqrt T lam) := (isPositive_regInvSqrt hT hlam).isSelfAdjoint

theorem isPositive_regSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    (regSqrt T lam).IsPositive := by rw [regSqrt_def]; exact isPositive_cfc_rpow_add hT hlam _

theorem isSelfAdjoint_regSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (regSqrt T lam) := (isPositive_regSqrt hT hlam).isSelfAdjoint

private lemma cfc_rpow_add_comp_neg {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) (p : ℝ) :
    (cfc (fun t : ℝ ↦ (t + lam) ^ p) T).comp (cfc (fun t : ℝ ↦ (t + lam) ^ (-p)) T) =
      ContinuousLinearMap.id ℝ H := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  change cfc (fun t : ℝ ↦ (t + lam) ^ p) T * cfc (fun t : ℝ ↦ (t + lam) ^ (-p)) T = 1
  rw [← cfc_mul _ _ T (continuousOn_rpow_add_spectrum hT hlam _)
    (continuousOn_rpow_add_spectrum hT hlam _), ← cfc_one ℝ T hT.isSelfAdjoint]
  exact cfc_congr fun t ht ↦ by
    rw [← Real.rpow_add (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hnn ht) hlam),
      add_neg_cancel, Real.rpow_zero, Pi.one_apply]

theorem regSqrt_comp_regInvSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    (regSqrt T lam).comp (regInvSqrt T lam) = ContinuousLinearMap.id ℝ H := by
  rw [regSqrt_def, regInvSqrt_def]; exact cfc_rpow_add_comp_neg hT hlam (1 / 2)

theorem regInvSqrt_comp_regSqrt {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    (regInvSqrt T lam).comp (regSqrt T lam) = ContinuousLinearMap.id ℝ H := by
  rw [regInvSqrt_def, regSqrt_def]
  simpa only [neg_neg] using cfc_rpow_add_comp_neg hT hlam (-(1 / 2 : ℝ))

theorem regSqrt_sq {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    regSqrt T lam ^ 2 = (T.posAddSmulEquiv hT hlam : H →L[ℝ] H) := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hadd : T + lam • (1 : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) T := by
    rw [cfc_add_const lam (fun t : ℝ ↦ t) T continuousOn_id hT.isSelfAdjoint,
      cfc_id' ℝ T hT.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [sq, posAddSmulEquiv_toCLM, hadd, regSqrt_def, ← cfc_mul _ _ T
    (continuousOn_rpow_add_spectrum hT hlam _) (continuousOn_rpow_add_spectrum hT hlam _)]
  exact cfc_congr fun t ht ↦ by
    rw [← Real.rpow_add (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hnn ht) hlam),
      add_halves, Real.rpow_one]

theorem regInvSqrt_sq {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    regInvSqrt T lam ^ 2 = (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ (T.posAddSmulEquiv hT hlam).injective ?_
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change (T.posAddSmulEquiv hT hlam : H →L[ℝ] H) ((regInvSqrt T lam ^ 2) y) = y
  rw [← regSqrt_sq hT hlam, sq, sq]
  change regSqrt T lam (regSqrt T lam (regInvSqrt T lam (regInvSqrt T lam y))) = y
  have h1 := congrArg (fun L : H →L[ℝ] H ↦ L (regInvSqrt T lam y)) (regSqrt_comp_regInvSqrt hT hlam)
  have h2 := congrArg (fun L : H →L[ℝ] H ↦ L y) (regSqrt_comp_regInvSqrt hT hlam)
  dsimp at h1 h2; rw [h1, h2]

theorem norm_regInvSqrt_le {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    ‖regInvSqrt T lam‖ ≤ 1 / Real.sqrt lam := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [regInvSqrt_def]; refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
    show 1 / Real.sqrt lam = lam ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]]
  exact Real.rpow_le_rpow_of_nonpos hlam (by linarith) (by norm_num)

theorem norm_sqrt_comp_regInvSqrt_le {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) : ‖(CFC.sqrt T).comp (regInvSqrt T lam)‖ ≤ 1 := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hmul : (CFC.sqrt T).comp (regInvSqrt T lam) =
      cfc (fun t : ℝ ↦ Real.sqrt t * (t + lam) ^ (-(1 / 2 : ℝ))) T := by
    change CFC.sqrt T * regInvSqrt T lam = _
    rw [CFC.sqrt_eq_real_sqrt T hnn, cfcₙ_eq_cfc, regInvSqrt_def,
      ← cfc_mul Real.sqrt _ T Real.continuous_sqrt.continuousOn
        (continuousOn_rpow_add_spectrum hT hlam _)]
  rw [hmul]; refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht; have htl : 0 < t + lam := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg t) (Real.rpow_nonneg htl.le _))]
  calc Real.sqrt t * (t + lam) ^ (-(1 / 2 : ℝ))
      ≤ Real.sqrt (t + lam) * (t + lam) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.rpow_nonneg htl.le _)
    _ = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add htl, add_neg_cancel, Real.rpow_zero]

theorem mul_norm_regInvSqrt_posOpPow_le {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) {r : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 1) (g_star : H) :
    lam * ‖regInvSqrt T lam (posOpPow T (r - 1 / 2) g_star)‖ ≤ lam ^ r * ‖g_star‖ := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hr0 : 0 ≤ r - 1 / 2 := by linarith
  let S : H →L[ℝ] H := cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * t ^ (r - 1 / 2)) T
  have hS_eq : (regInvSqrt T lam).comp (posOpPow T (r - 1 / 2)) = S := by
    change regInvSqrt T lam * posOpPow T (r - 1 / 2) = S
    rw [regInvSqrt_def, posOpPow_def, ← cfc_mul _ _ T (continuousOn_rpow_add_spectrum hT hlam _)
      (Real.continuous_rpow_const hr0).continuousOn]
  have hnorm_S : ‖S‖ ≤ lam ^ (r - 1) := by
    refine norm_cfc_le (Real.rpow_nonneg hlam.le _) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht; have htl : 0 < t + lam := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg htl.le _) (Real.rpow_nonneg ht0 _))]
    calc (t + lam) ^ (-(1 / 2 : ℝ)) * t ^ (r - 1 / 2)
        ≤ (t + lam) ^ (-(1 / 2 : ℝ)) * (t + lam) ^ (r - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 (by linarith) hr0)
            (Real.rpow_nonneg htl.le _)
      _ = (t + lam) ^ (r - 1) := by rw [← Real.rpow_add htl]; ring_nf
      _ ≤ lam ^ (r - 1) := Real.rpow_le_rpow_of_nonpos hlam (by linarith) (by linarith)
  have hpow : lam ^ r = lam * lam ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hlam, Real.rpow_one]
  rw [show regInvSqrt T lam (posOpPow T (r - 1 / 2) g_star) = S g_star by rw [← comp_apply, hS_eq]]
  calc lam * ‖S g_star‖ ≤ lam * (‖S‖ * ‖g_star‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm g_star) hlam.le
    _ ≤ lam * (lam ^ (r - 1) * ‖g_star‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg g_star)) hlam.le
    _ = lam ^ r * ‖g_star‖ := by rw [← mul_assoc, ← hpow]

end RegPowers

section PrecondAndDecomposition

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- Preconditioned RKHS feature map $\phi_\lambda(x) := \Sigma_\lambda^{-1/2} \phi(x)$. -/
def precondFeature (π : Measure X) (lam : ℝ) (x : X) : H :=
  regInvSqrt (RKHS.covOp H π) lam (rkhsFeature H x)

theorem precondFeature_def (π : Measure X) (lam : ℝ) (x : X) :
    precondFeature H π lam x = regInvSqrt (RKHS.covOp H π) lam (rkhsFeature H x) := by rfl

/-- Preconditioned rank-one covariance feature
$\Phi_\lambda(x) := \phi_\lambda(x) \otimes \phi_\lambda(x)$. -/
def precondCovFeature (π : Measure X) (lam : ℝ) (x : X) : TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.rankOne (precondFeature H π lam x) (precondFeature H π lam x)

theorem precondCovFeature_def (π : Measure X) (lam : ℝ) (x : X) : precondCovFeature H π lam x =
    TauCeti.HilbertSchmidtOp.rankOne (precondFeature H π lam x)
      (precondFeature H π lam x) := by rw [precondCovFeature]

theorem stronglyMeasurable_precondFeature (π : Measure X) (lam : ℝ)
    (hϕ : StronglyMeasurable (rkhsFeature H)) : StronglyMeasurable (precondFeature H π lam) :=
  (regInvSqrt (RKHS.covOp H π) lam).continuous.comp_stronglyMeasurable hϕ

theorem stronglyMeasurable_precondCovFeature (π : Measure X) (lam : ℝ)
    (hϕ : StronglyMeasurable (rkhsFeature H)) : StronglyMeasurable (precondCovFeature H π lam) :=
  TauCeti.HilbertSchmidtOp.continuous_rankOne.comp_stronglyMeasurable
    ((stronglyMeasurable_precondFeature H π lam hϕ).prodMk
      (stronglyMeasurable_precondFeature H π lam hϕ))

@[simp, grind =]
theorem norm_precondCovFeature (π : Measure X) (lam : ℝ) (x : X) :
    ‖precondCovFeature H π lam x‖ = ‖precondFeature H π lam x‖ ^ 2 := by
  rw [precondCovFeature_def, TauCeti.HilbertSchmidtOp.norm_rankOne, sq]

/-- Two-sided preconditioning operator
$A_\lambda(B) := \Sigma_\lambda^{-1/2} B \Sigma_\lambda^{-1/2}$. -/
def precondHSOp (π : Measure X) (lam : ℝ) :
    TauCeti.HilbertSchmidtOp ℝ H H →L[ℝ] TauCeti.HilbertSchmidtOp ℝ H H :=
  (TauCeti.HilbertSchmidtOp.postComp (regInvSqrt (RKHS.covOp H π) lam)).comp
    (TauCeti.HilbertSchmidtOp.preComp (regInvSqrt (RKHS.covOp H π) lam))

theorem precondHSOp_def (π : Measure X) (lam : ℝ) : precondHSOp H π lam =
    (TauCeti.HilbertSchmidtOp.postComp (regInvSqrt (RKHS.covOp H π) lam)).comp
      (TauCeti.HilbertSchmidtOp.preComp (regInvSqrt (RKHS.covOp H π) lam)) := by rfl

theorem toContinuousLinearMap_precondHSOp (π : Measure X) (lam : ℝ)
    (B : TauCeti.HilbertSchmidtOp ℝ H H) : (precondHSOp H π lam B).toContinuousLinearMap =
      (regInvSqrt (RKHS.covOp H π) lam).comp
        (B.toContinuousLinearMap.comp (regInvSqrt (RKHS.covOp H π) lam)) := by
  rw [precondHSOp_def, comp_apply, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp]

theorem norm_precondHSOp_le {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ}
    (hlam : 0 < lam) : ‖precondHSOp H π lam‖ ≤ lam⁻¹ := by
  rw [precondHSOp_def]; have h1 := (TauCeti.HilbertSchmidtOp.norm_postComp_le (E := H)
    (regInvSqrt (RKHS.covOp H π) lam)).trans (norm_regInvSqrt_le hcov hlam)
  have h2 := (TauCeti.HilbertSchmidtOp.norm_preComp_le (F := H)
    (regInvSqrt (RKHS.covOp H π) lam)).trans (norm_regInvSqrt_le hcov hlam)
  exact (opNorm_comp_le _ _).trans <|
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hlam.le, one_div]

theorem precondCovFeature_eq_precondHSOp {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    precondCovFeature H π lam x = precondHSOp H π lam (covFeature H x) := by
  ext1; rw [precondCovFeature_def, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    toContinuousLinearMap_precondHSOp, covFeature_def,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [comp_apply, smulRight_apply, innerSL_apply_apply, map_smul, precondFeature_def]
  congr 1; exact ((isSelfAdjoint_regInvSqrt hcov hlam).adjoint_eq ▸
    adjoint_inner_right (regInvSqrt (RKHS.covOp H π) lam) (rkhsFeature H x) v).symm

theorem mmd_precondCovFeature_le {π μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ} (hlam : 0 < lam)
    (hμ : Integrable (covFeature H) μ) (hν : Integrable (covFeature H) ν) :
    mmd (precondCovFeature H π lam) μ ν ≤ lam⁻¹ * mmd (covFeature H) μ ν := by
  have hfun : precondCovFeature H π lam = fun x ↦ precondHSOp H π lam (covFeature H x) + 0 :=
    funext fun x ↦ by rw [add_zero, precondCovFeature_eq_precondHSOp H hcov hlam x]
  rw [hfun]; exact (mmd_affine_le (precondHSOp H π lam) 0 hμ hν).trans
    (mul_le_mul_of_nonneg_right (norm_precondHSOp_le H hcov hlam) (mmd_nonneg _ μ ν))

theorem norm_precondCovFeature_le {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ}
    (hlam : 0 < lam) {κ : ℝ} (hκ : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) (x : X) :
    ‖precondCovFeature H π lam x‖ ≤ κ ^ 2 / lam := by
  rw [precondCovFeature_eq_precondHSOp H hcov hlam x]
  refine ((precondHSOp H π lam).le_opNorm _).trans ?_
  rw [norm_covFeature, div_eq_mul_inv, mul_comm (κ ^ 2) lam⁻¹]
  exact mul_le_mul (norm_precondHSOp_le H hcov hlam)
    (pow_le_pow_left₀ (norm_nonneg _) (hκ x) 2) (sq_nonneg _) (by positivity)

private lemma countable_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij; refine Metric.ball_disjoint_ball ?_; have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  exact ((sq_lt_sq₀ (by norm_num) dist_nonneg).mp (by rw [hsq]; norm_num)).le

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t)
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, ← ht_eq, ← integral_add ha_int ht_int]
    exact ⟨ha_int.add ht_int, rfl⟩

/-- **Effective dimension integral identity**:
$\int \|\Phi_\lambda(x)\|_{\mathrm{HS}}\,\pi(\mathrm{d}x) =
\int \|\phi_\lambda(x)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x) = \mathcal{N}(\lambda)$. -/
theorem integral_norm_precondCovFeature_eq_effectiveDim {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ x, ‖precondCovFeature H π lam x‖ ∂π) = (∫ x, ‖precondFeature H π lam x‖ ^ 2 ∂π) ∧
      (∫ x, ‖precondFeature H π lam x‖ ^ 2 ∂π) =
        (RKHS.covOp H π).effectiveDim
          (RKHS.isPositive_covOp H (integrable_kerFun_comp_eval H hϕ hϕ_l2)) hlam := by
  refine ⟨by simp_rw [norm_precondCovFeature], ?_⟩
  have hint := integrable_kerFun_comp_eval H hϕ hϕ_l2; set S_op := RKHS.covOp H π
  have hcov : S_op.IsPositive := RKHS.isPositive_covOp H hint; set R := regInvSqrt S_op lam
  have hRsa : IsSelfAdjoint R := isSelfAdjoint_regInvSqrt hcov hlam
  set A := S_op.comp (S_op.posAddSmulEquiv hcov hlam).symm.toContinuousLinearMap
  have hApos : A.IsPositive := isPositive_comp_posAddSmulEquiv_symm S_op hcov hlam
  set ψ := precondFeature H π lam
  have hψ_sm : StronglyMeasurable ψ := stronglyMeasurable_precondFeature H π lam hϕ
  have hψ_sq_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2) π :=
    (hϕ_l2.integrable_sq.const_mul (‖R‖ ^ 2)).mono' (hψ_sm.norm.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (rkhsFeature H x)) 2)
  have hA_eq : A = R.comp (S_op.comp R) := by
    have hcomm : S_op.comp R = R.comp S_op := by
      have hid := cfc_id ℝ S_op hcov.isSelfAdjoint
      have h1 : cfc (id : ℝ → ℝ) S_op * cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) S_op =
          cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) S_op * cfc (id : ℝ → ℝ) S_op := by
        rw [← cfc_mul _ _ S_op continuousOn_id (continuousOn_rpow_add_spectrum hcov hlam _),
          ← cfc_mul _ _ S_op (continuousOn_rpow_add_spectrum hcov hlam _) continuousOn_id]
        exact cfc_congr fun t _ ↦ mul_comm _ _
      rw [hid] at h1; change S_op * regInvSqrt S_op lam = regInvSqrt S_op lam * S_op
      rw [regInvSqrt_def]; exact h1
    have hR2 : (S_op.posAddSmulEquiv hcov hlam).symm.toContinuousLinearMap = R.comp R := by
      rw [← regInvSqrt_sq hcov hlam, sq]; rfl
    calc A = S_op.comp (R.comp R) := by dsimp only [A]; rw [hR2]
      _ = (S_op.comp R).comp R := rfl
      _ = (R.comp S_op).comp R := by rw [hcomm]
      _ = R.comp (S_op.comp R) := rfl
  have hadj (u w : H) : ⟪u, R w⟫_ℝ = ⟪R u, w⟫_ℝ := by rw [← adjoint_inner_left, hRsa.adjoint_eq]
  have hquad (v : H) : ⟪v, A v⟫_ℝ = ∫ x, ⟪v, ψ x⟫_ℝ ^ 2 ∂π := by
    rw [hA_eq, comp_apply, comp_apply, hadj, real_inner_comm,
      RKHS.inner_covOp_eq_integral H hint (R v) (R v)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hRv : (R v) x = ⟪v, ψ x⟫_ℝ := by rw [← inner_rkhsFeature_right (R v) x, ← hadj]; rfl
    simp [hRv, sq]
  have hproj_int (v : H) : Integrable (fun x ↦ ⟪v, ψ x⟫_ℝ ^ 2) π :=
    (hψ_sq_int.const_mul (‖v‖ ^ 2)).mono'
      ((((continuous_const.inner continuous_id).comp_stronglyMeasurable hψ_sm).pow
        2).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (ψ x)) 2)
  set I : ℝ := ∫ x, ‖ψ x‖ ^ 2 ∂π; suffices hnucl : A.nuclearENorm = ENNReal.ofReal I by
    rw [ContinuousLinearMap.effectiveDim_def, hnucl,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [A.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal
      ((ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hApos).mpr fun m _ v hv ↦ ?_)
    obtain ⟨hsum_int, hsum_eq⟩ :=
      integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hproj_int (v i)
    simp_rw [RCLike.re_to_real, hquad]; rw [← hsum_eq]
    refine integral_mono hsum_int hψ_sq_int fun x ↦ ?_
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (ψ x)] using
      hv.sum_inner_products_le (s := Finset.univ) (x := ψ x)
  · let K : Submodule ℝ H := (Submodule.span ℝ (Set.range ψ)).topologicalClosure
    have hK_sep : TopologicalSpace.IsSeparable (K : Set H) := by
      rw [Submodule.topologicalClosure_coe]; exact hψ_sm.isSeparable_range.span.closure
    have _ : TopologicalSpace.SeparableSpace K := hK_sep.separableSpace
    let bK := (exists_hilbertBasis ℝ K).choose_spec.choose
    have _ : Countable (exists_hilbertBasis ℝ K).choose := countable_of_orthonormal bK.orthonormal
    let ψK : X → K := fun x ↦
      ⟨ψ x, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩
    have hparseval (x : X) :
        ENNReal.ofReal (‖ψ x‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪(bK i : H), ψ x⟫_ℝ ^ 2) := by
      have hhas0 := bK.hasSum_inner_mul_inner (ψK x) (ψK x)
      rw [real_inner_self_eq_norm_sq] at hhas0
      have hhas' : HasSum (fun i ↦ ⟪(bK i : H), ψ x⟫_ℝ ^ 2) (‖ψ x‖ ^ 2) :=
        hhas0.congr_fun fun i ↦ by
          change ⟪(bK i : H), ψ x⟫_ℝ ^ 2 = ⟪ψ x, (bK i : H)⟫_ℝ * ⟪(bK i : H), ψ x⟫_ℝ
          rw [real_inner_comm (ψ x) (bK i : H), sq]
      rw [← hhas'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas'.summable]
    have hlint : ENNReal.ofReal I = ∑' i, ENNReal.ofReal ⟪(bK i : H), A (bK i : H)⟫_ℝ := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_sq_int (.of_forall fun _ ↦ sq_nonneg _),
        lintegral_congr hparseval,
        lintegral_tsum (f := fun i a ↦ ENNReal.ofReal (⟪(bK i : H), ψ a⟫_ℝ ^ 2)) fun i ↦
          (hproj_int (bK i : H)).1.aemeasurable.ennreal_ofReal]
      refine tsum_congr fun i ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hproj_int (bK i : H))
        (.of_forall fun _ ↦ sq_nonneg _), ← hquad (bK i : H)]
    rw [hlint, tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    let e : Fin s.card ≃ s := s.equivFin.symm; let v : Fin s.card → H := fun j ↦ (bK (e j).1 : H)
    have hv : Orthonormal ℝ v := (K.subtypeₗᵢ.orthonormal_comp_iff.mpr bK.orthonormal).comp _
      (Subtype.val_injective.comp e.injective)
    have hsum_le : ∑ i ∈ s, ⟪(bK i : H), A (bK i : H)⟫_ℝ ≤ (A.kyFanGauge s.card : ℝ) := by
      have hkf := (ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hApos).mp le_rfl s.card
        le_rfl v hv
      have hbij : ∑ j : Fin s.card, ⟪v j, A (v j)⟫_ℝ = ∑ i ∈ s, ⟪(bK i : H), A (bK i : H)⟫_ℝ := by
        rw [← Finset.sum_attach s]
        exact Equiv.sum_comp e fun i : s ↦ ⟪(bK i.1 : H), A (bK i.1 : H)⟫_ℝ
      simpa only [RCLike.re_to_real, hbij] using hkf
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
      rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _]
    exact (ENNReal.ofReal_le_ofReal hsum_le).trans <|
      by simpa only [ENNReal.ofReal_coe_nnreal] using A.kyFanGauge_le_nuclearENorm s.card

/-- Stationary $L^2(\pi)$ norm bound
$\int \|\Phi_\lambda(x)\|_{\mathrm{HS}}^2\,\pi(\mathrm{d}x) \le
\kappa^2 \mathcal{N}(\lambda)/\lambda$. -/
theorem integral_norm_precondCovFeature_sq_le {π : Measure X} [IsFiniteMeasure π]
    (hϕ : StronglyMeasurable (rkhsFeature H)) {κ : ℝ} (hκ : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ)
    {lam : ℝ} (hlam : 0 < lam) :
    have hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π :=
      MemLp.of_bound hϕ.norm.aestronglyMeasurable (max κ 0) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (hκ x).trans (le_max_left κ 0))
    (∫ x, ‖precondCovFeature H π lam x‖ ^ 2 ∂π) ≤
      κ ^ 2 *
        (RKHS.covOp H π).effectiveDim
          (RKHS.isPositive_covOp H (integrable_kerFun_comp_eval H hϕ hϕ_l2)) hlam / lam := by
  intro hϕ_l2; have hcov : (RKHS.covOp H π).IsPositive :=
    RKHS.isPositive_covOp H (integrable_kerFun_comp_eval H hϕ hϕ_l2)
  have hΦ_sm := stronglyMeasurable_precondCovFeature H π lam hϕ
  have hκ_max (y : X) : ‖rkhsFeature H y‖ ≤ max κ 0 := (hκ y).trans (le_max_left κ 0)
  have hΦ_int : Integrable (fun x ↦ ‖precondCovFeature H π lam x‖) π :=
    Integrable.of_bound hΦ_sm.norm.aestronglyMeasurable (max κ 0 ^ 2 / lam) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_precondCovFeature_le H hcov hlam hκ_max x)
  have hΦ_sq_int : Integrable (fun x ↦ ‖precondCovFeature H π lam x‖ ^ 2) π :=
    Integrable.of_bound (hΦ_sm.norm.pow 2).aestronglyMeasurable ((max κ 0 ^ 2 / lam) ^ 2)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_precondCovFeature_le H hcov hlam hκ_max x) 2)
  have hmono : (∫ x, ‖precondCovFeature H π lam x‖ ^ 2 ∂π) ≤
      ∫ x, (κ ^ 2 / lam) * ‖precondCovFeature H π lam x‖ ∂π :=
    integral_mono hΦ_sq_int (hΦ_int.const_mul (κ ^ 2 / lam)) fun x ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (norm_precondCovFeature_le H hcov hlam hκ x) (norm_nonneg _)
  have heff := integral_norm_precondCovFeature_eq_effectiveDim H hϕ hϕ_l2 hlam
  rw [integral_const_mul, heff.1, heff.2] at hmono; exact hmono.trans_eq (by ring)

/-- Preconditioned covariance fluctuation
$\Delta_\lambda := \Sigma_\lambda^{-1/2}(\hat{\Sigma} - \Sigma)\Sigma_\lambda^{-1/2}$. -/
def precondCovFluct (π : Measure X) (X_traj : ℕ → X) (T : ℕ) (lam : ℝ) : H →L[ℝ] H :=
  (regInvSqrt (RKHS.covOp H π) lam).comp
    ((trajEmpiricalCov H X_traj T - RKHS.covOp H π).comp (regInvSqrt (RKHS.covOp H π) lam))

theorem precondCovFluct_def (π : Measure X) (X_traj : ℕ → X) (T : ℕ) (lam : ℝ) :
    precondCovFluct H π X_traj T lam =
      (regInvSqrt (RKHS.covOp H π) lam).comp
        ((trajEmpiricalCov H X_traj T - RKHS.covOp H π).comp
          (regInvSqrt (RKHS.covOp H π) lam)) := by rfl

private lemma toContinuousLinearMap_meanEmbedding_precondCovFeature {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {lam : ℝ} (hlam : 0 < lam) (X_traj : ℕ → X) (T : ℕ) :
    Integrable (precondCovFeature H π lam) π ∧
      (meanEmbedding (precondCovFeature H π lam) (empiricalOccupationMeasure X_traj T) -
          meanEmbedding (precondCovFeature H π lam) π).toContinuousLinearMap =
        precondCovFluct H π X_traj T lam := by
  have hint := integrable_kerFun_comp_eval H hϕ hϕ_l2
  have hcov : (RKHS.covOp H π).IsPositive := RKHS.isPositive_covOp H hint
  have hΦ_int : Integrable (covFeature H) π :=
    hϕ_l2.integrable_sq.mono' (stronglyMeasurable_covFeature H hϕ).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [norm_covFeature])
  have hΦlam_int : Integrable (precondCovFeature H π lam) π := by
    rw [funext (precondCovFeature_eq_precondHSOp H hcov hlam)]
    exact (precondHSOp H π lam).integrable_comp hΦ_int
  refine ⟨hΦlam_int, ?_⟩
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)
  have hL (S : TauCeti.HilbertSchmidtOp ℝ H H) : L S = S.toContinuousLinearMap :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply S
  let C : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H H H (regInvSqrt (RKHS.covOp H π) lam)).comp
      ((ContinuousLinearMap.compL ℝ H H H).flip (regInvSqrt (RKHS.covOp H π) lam))
  have hC (M : H →L[ℝ] H) :
      C M = (regInvSqrt (RKHS.covOp H π) lam).comp (M.comp (regInvSqrt (RKHS.covOp H π) lam)) := rfl
  have hπ_clm : (meanEmbedding (precondCovFeature H π lam) π).toContinuousLinearMap =
      C (RKHS.covOp H π) := by
    rw [← hL, meanEmbedding_def, ← L.integral_comp_comm hΦlam_int]
    have hfun : (fun x ↦ L (precondCovFeature H π lam x)) =
        fun x ↦ C ((RKHS.kerFun H x).comp (RKHS.eval H x)) := funext fun x ↦ by
      rw [hL, precondCovFeature_eq_precondHSOp H hcov hlam x, toContinuousLinearMap_precondHSOp,
        toContinuousLinearMap_covFeature, hC]
    rw [hfun, C.integral_comp_comm hint, ← RKHS.covOp_def]
  have hemp_clm : (meanEmbedding (precondCovFeature H π lam)
      (empiricalOccupationMeasure X_traj T)).toContinuousLinearMap =
      C (trajEmpiricalCov H X_traj T) := by
    rw [meanEmbedding_empiricalOccupationMeasure_of_stronglyMeasurable
      (stronglyMeasurable_precondCovFeature H π lam hϕ) X_traj T, ← hL, map_smul, map_sum]
    simp_rw [hL, precondCovFeature_eq_precondHSOp H hcov hlam, toContinuousLinearMap_precondHSOp,
      toContinuousLinearMap_covFeature, ← hC]
    rw [← map_sum, ← map_smul, trajEmpiricalCov_def, RKHS.empiricalCovOp_def]
    simp only [trajInputs_apply]; rw [Fin.sum_univ_eq_sum_range
      (fun t ↦ (RKHS.kerFun H (X_traj t)).comp (RKHS.eval H (X_traj t)))]
  rw [← hL, map_sub, hL, hL, hemp_clm, hπ_clm, ← map_sub, hC, precondCovFluct_def]

theorem isHilbertSchmidt_precondCovFluct {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) {lam : ℝ} (hlam : 0 < lam)
    (X_traj : ℕ → X) (T : ℕ) : (precondCovFluct H π X_traj T lam).IsHilbertSchmidt := by
  rw [← (toContinuousLinearMap_meanEmbedding_precondCovFeature H hϕ hϕ_l2 hlam X_traj T).2]
  exact TauCeti.HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap _

theorem norm_precondCovFluct_le_hilbertSchmidtNorm {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {lam : ℝ} (hlam : 0 < lam) (X_traj : ℕ → X) (T : ℕ) :
    ‖precondCovFluct H π X_traj T lam‖ ≤ (precondCovFluct H π X_traj T lam).hilbertSchmidtNorm := by
  rw [← (toContinuousLinearMap_meanEmbedding_precondCovFeature H hϕ hϕ_l2 hlam X_traj T).2,
    ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
  exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le _

/-- **Key Hilbert--Schmidt MMD identity**:
$\|\Delta_\lambda\|_{\mathrm{HS}} = \mathrm{MMD}_{\Phi_\lambda}(\hat{\mu}_T, \pi)$. -/
theorem hilbertSchmidtNorm_precondCovFluct_eq_mmd {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {lam : ℝ} (hlam : 0 < lam) (X_traj : ℕ → X) (T : ℕ) :
    (precondCovFluct H π X_traj T lam).hilbertSchmidtNorm =
      mmd (precondCovFeature H π lam) (empiricalOccupationMeasure X_traj T) π := by
  obtain ⟨hπ_int, hclm⟩ :=
    toContinuousLinearMap_meanEmbedding_precondCovFeature H hϕ hϕ_l2 hlam X_traj T
  rw [← hclm, ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    mmd_eq_norm_meanEmbedding_sub (integrable_empiricalOccupationMeasure_of_stronglyMeasurable
      (stronglyMeasurable_precondCovFeature H π lam hϕ) X_traj T) hπ_int]

/-- Population $L^2(\pi)$ error identity
$\int (\hat{w}_\lambda(x) - w_\star(x))^2\,\pi(\mathrm{d}x) =
\|\Sigma^{1/2}(\hat{w}_\lambda - w_\star)\|_{\mathcal{H}}^2$. -/
theorem integral_trajKRREstimator_sub_sq {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (w_star : H) :
    (∫ x, (trajKRREstimator H X_traj resp T hlam x - w_star x) ^ 2 ∂π) =
      ‖CFC.sqrt (RKHS.covOp H π) (trajKRREstimator H X_traj resp T hlam - w_star)‖ ^ 2 := by
  have hint := integrable_kerFun_comp_eval H hϕ hϕ_l2; set S_op := RKHS.covOp H π
  have hnn : (0 : H →L[ℝ] H) ≤ S_op :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (RKHS.isPositive_covOp H hint)
  set d := trajKRREstimator H X_traj resp T hlam - w_star
  have hsq : CFC.sqrt S_op (CFC.sqrt S_op d) = S_op d :=
    congrArg (fun L : H →L[ℝ] H ↦ L d) (CFC.sqrt_mul_sqrt_self S_op hnn)
  have hsqrt_adj :
      ⟪CFC.sqrt S_op d, CFC.sqrt S_op d⟫_ℝ = ⟪CFC.sqrt S_op (CFC.sqrt S_op d), d⟫_ℝ := by
    have h := adjoint_inner_right (CFC.sqrt S_op) (CFC.sqrt S_op d) d
    rw [(CFC.sqrt_nonneg S_op).isSelfAdjoint.adjoint_eq] at h; exact h
  rw [← real_inner_self_eq_norm_sq, hsqrt_adj, hsq, RKHS.inner_covOp_eq_integral H hint d d]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hd : d x = trajKRREstimator H X_traj resp T hlam x - w_star x := by
    rw [← RKHS.eval_apply, map_sub, RKHS.eval_apply, RKHS.eval_apply]
  simp [hd, sq]

/-- **Well-specified KRR error decomposition**. -/
theorem norm_sqrt_covOp_trajKRREstimator_sub_le {π : Measure X}
    (hcov : (RKHS.covOp H π).IsPositive) (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (w_star : H) :
    ‖CFC.sqrt (RKHS.covOp H π) (trajKRREstimator H X_traj resp T hlam - w_star)‖ ≤
      ‖(CFC.sqrt (RKHS.covOp H π)).comp
          ((RKHS.empiricalResolvent H (trajInputs X_traj T) hlam).symm.toContinuousLinearMap.comp
            (regSqrt (RKHS.covOp H π) lam))‖ *
        (‖regInvSqrt (RKHS.covOp H π) lam
            (trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star)‖ +
          lam * ‖regInvSqrt (RKHS.covOp H π) lam w_star‖) := by
  set S_op := RKHS.covOp H π; set R_hat := RKHS.empiricalResolvent H (trajInputs X_traj T) hlam
  set w_hat := trajKRREstimator H X_traj resp T hlam; have hres : R_hat (w_hat - w_star) =
      (trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star) - lam • w_star := by
    rw [map_sub, RKHS.empiricalResolvent_apply, RKHS.empiricalResolvent_apply,
      ← trajEmpiricalCov_def, trajKRREstimator_normal_eq, sub_add_eq_sub_sub]
  have hdiff : w_hat - w_star = R_hat.symm
      ((trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star) - lam • w_star) :=
    R_hat.injective (by rw [R_hat.apply_symm_apply, hres])
  set K_stab := (CFC.sqrt S_op).comp (R_hat.symm.toContinuousLinearMap.comp (regSqrt S_op lam))
  set u := regInvSqrt S_op lam
    (trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star)
  set v := regInvSqrt S_op lam w_star
  have hid : CFC.sqrt S_op (w_hat - w_star) = K_stab (u - lam • v) := by
    have h1 := congrArg (fun L : H →L[ℝ] H ↦
      L ((trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star) - lam • w_star))
      (regSqrt_comp_regInvSqrt hcov hlam)
    dsimp only [comp_apply, id_apply] at h1; have h2 : regSqrt S_op lam (u - lam • v) =
        (trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star) - lam • w_star := by
      dsimp only [u, v]; rw [← map_smul, ← map_sub]; exact h1
    rw [hdiff, ← h2]; rfl
  rw [hid]; exact (K_stab.le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_left (norm_sub_le u (lam • v)) (norm_nonneg K_stab)).trans_eq <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]

/-- **Neumann stability bound**: whenever $\|\Delta_\lambda\| < 1$,
$\|\Sigma^{1/2} \hat{\Sigma}_\lambda^{-1} \Sigma_\lambda^{1/2}\| \le
(1 - \|\Delta_\lambda\|)^{-1}$. -/
theorem norm_krrStabilityOp_le_inv_one_sub {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive)
    (X_traj : ℕ → X) (T : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hΔ : ‖precondCovFluct H π X_traj T lam‖ < 1) : ‖(CFC.sqrt (RKHS.covOp H π)).comp
        ((RKHS.empiricalResolvent H (trajInputs X_traj T) hlam).symm.toContinuousLinearMap.comp
          (regSqrt (RKHS.covOp H π) lam))‖ ≤
      (1 - ‖precondCovFluct H π X_traj T lam‖)⁻¹ := by
  set S_op := RKHS.covOp H π; set Δ := precondCovFluct H π X_traj T lam
  set R_hat := RKHS.empiricalResolvent H (trajInputs X_traj T) hlam
  have hpow (k : ℕ) (f : H) : ‖((-Δ) ^ k) f‖ ≤ 1 * ‖Δ‖ ^ k * ‖f‖ := by
    rw [one_mul]; induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, neg_apply, norm_neg]
      calc ‖Δ (((-Δ) ^ n) f)‖ ≤ ‖Δ‖ * ‖((-Δ) ^ n) f‖ := Δ.le_opNorm _
        _ ≤ ‖Δ‖ * (‖Δ‖ ^ n * ‖f‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg Δ)
        _ = ‖Δ‖ ^ (n + 1) * ‖f‖ := by rw [pow_succ', mul_assoc]
  let E := poissonEquiv (-Δ) (norm_nonneg Δ) hΔ hpow
  have hR_hat_fac (u : H) : R_hat u = regSqrt S_op lam (E (regSqrt S_op lam u)) := by
    rw [poissonEquiv_apply, neg_apply, sub_neg_eq_add, map_add]
    have hsq_u : regSqrt S_op lam (regSqrt S_op lam u) = S_op u + lam • u := by
      simpa [sq, posAddSmulEquiv_apply] using
        congrArg (fun L : H →L[ℝ] H ↦ L u) (regSqrt_sq hcov hlam)
    have hΔ_u : regSqrt S_op lam (Δ (regSqrt S_op lam u)) =
        trajEmpiricalCov H X_traj T u - S_op u := by
      dsimp only [Δ]; rw [precondCovFluct_def, comp_apply, comp_apply]
      have h1 := congrArg (fun L : H →L[ℝ] H ↦ L u) (regInvSqrt_comp_regSqrt hcov hlam)
      have h2 := congrArg (fun L : H →L[ℝ] H ↦ L ((trajEmpiricalCov H X_traj T - S_op) u))
        (regSqrt_comp_regInvSqrt hcov hlam)
      dsimp only [comp_apply, id_apply] at h1 h2; rw [h1, h2, sub_apply]
    rw [hsq_u, hΔ_u, RKHS.empiricalResolvent_apply, ← trajEmpiricalCov_def]; abel
  have hsymm_eq : R_hat.symm.toContinuousLinearMap.comp (regSqrt S_op lam) =
      (regInvSqrt S_op lam).comp E.symm.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v ↦ R_hat.injective ?_
    dsimp only [comp_apply, ContinuousLinearEquiv.coe_coe]; rw [R_hat.apply_symm_apply, hR_hat_fac]
    have h1 := congrArg (fun L : H →L[ℝ] H ↦ L (E.symm v)) (regSqrt_comp_regInvSqrt hcov hlam)
    dsimp only [comp_apply, id_apply] at h1; rw [h1, E.apply_symm_apply]
  have hE_norm : ‖E.symm.toContinuousLinearMap‖ ≤ (1 - ‖Δ‖)⁻¹ :=
    opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hΔ.le)) fun g ↦ by
      change ‖(poissonEquiv (-Δ) (norm_nonneg Δ) hΔ hpow).symm g‖ ≤ _
      simpa only [one_div] using norm_poissonEquiv_symm_apply_le (-Δ) (norm_nonneg Δ) hΔ hpow g
  rw [hsymm_eq, ← comp_assoc]; exact (opNorm_comp_le _ _).trans <|
    (mul_le_mul (norm_sqrt_comp_regInvSqrt_le hcov hlam) hE_norm
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem norm_krrStabilityOp_le_two {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive)
    (X_traj : ℕ → X) (T : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hΔ : ‖precondCovFluct H π X_traj T lam‖ ≤ 1 / 2) : ‖(CFC.sqrt (RKHS.covOp H π)).comp
        ((RKHS.empiricalResolvent H (trajInputs X_traj T) hlam).symm.toContinuousLinearMap.comp
          (regSqrt (RKHS.covOp H π) lam))‖ ≤ 2 :=
  (norm_krrStabilityOp_le_inv_one_sub H hcov X_traj T hlam (by linarith)).trans <|
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by norm_num)

/-- **Preconditioned empirical residual partial-sum identity**. -/
theorem regInvSqrt_trajEmpiricalRHS_sub_trajEmpiricalCov (π : Measure X) (X_traj : ℕ → X)
    (resp : X → ℝ) (T : ℕ) (lam : ℝ) (w_star : H) : regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H X_traj resp T - trajEmpiricalCov H X_traj T w_star) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        (resp (X_traj (t + 1)) - w_star (X_traj t)) • precondFeature H π lam (X_traj t) := by
  rw [trajEmpiricalRHS_eq_sum, trajEmpiricalCov_apply_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← sub_smul, map_smul, precondFeature_def]

/-- Conditional mean-zero property of the one-step preconditioned regression residual. -/
theorem integral_sub_oneStepTarget_smul_precondFeature {P : Kernel X X} [IsMarkovKernel P]
    (π : Measure X) {resp : X → ℝ} (lam : ℝ) (x : X) (hresp : Integrable resp (P x)) :
    (∫ x', (resp x' - oneStepTarget P resp x) • precondFeature H π lam x ∂(P x)) = 0 := by
  rw [integral_smul_const, integral_sub hresp (integrable_const _), integral_const, probReal_univ,
    one_smul, oneStepTarget_apply, sub_self, zero_smul]

end PrecondAndDecomposition

end PreconditionedCovarianceAndError

/-! ### 4. Polynomial eigenvalue-decay effective dimension bound -/

section EffectiveDimensionDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contraction bound $\|T(T + \lambda I)^{-1}\| \le 1$ for positive `T` and `0 < lam`. -/
theorem norm_comp_posAddSmulEquiv_symm_le_one (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) : ‖T.comp (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap‖ ≤ 1 := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hcont_add : ContinuousOn (fun t : ℝ ↦ t + lam) (spectrum ℝ T) :=
    continuousOn_id.add continuousOn_const
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (t + lam)⁻¹) (spectrum ℝ T) :=
    continuousOn_inv₀.comp hcont_add fun t ht ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hnn ht) hlam)
  have hadd : (T.posAddSmulEquiv hT hlam : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) T := by
    rw [posAddSmulEquiv_toCLM, cfc_add_const lam (fun t : ℝ ↦ t) T continuousOn_id hT.isSelfAdjoint,
      cfc_id' ℝ T hT.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hinv : (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap =
      cfc (fun t : ℝ ↦ (t + lam)⁻¹) T := by
    refine ContinuousLinearMap.ext fun y ↦ (T.posAddSmulEquiv hT hlam).injective ?_
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]; have hmul :
        cfc (fun t : ℝ ↦ t + lam) T * cfc (fun t : ℝ ↦ (t + lam)⁻¹) T = (1 : H →L[ℝ] H) := by
      rw [← cfc_mul (fun t : ℝ ↦ t + lam) (fun t : ℝ ↦ (t + lam)⁻¹) T hcont_add hinv_cont,
        ← cfc_one ℝ T hT.isSelfAdjoint]
      exact cfc_congr fun t ht ↦ by
        simp [ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hnn ht) hlam)]
    have hmul_y := congrArg (fun L : H →L[ℝ] H ↦ L y) hmul
    rw [← hadd] at hmul_y; exact hmul_y.symm
  have hcfc : T.comp (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap =
      cfc (fun t : ℝ ↦ t * (t + lam)⁻¹) T := by
    change T * (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap = _
    rw [hinv]; nth_rw 1 [← cfc_id' ℝ T hT.isSelfAdjoint]
    exact (cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ (t + lam)⁻¹) T continuousOn_id hinv_cont).symm
  rw [hcfc]; refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  have htl : 0 < t + lam := add_pos_of_nonneg_of_pos ht0 hlam
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (inv_nonneg.mpr htl.le)),
    ← div_eq_mul_inv, div_le_one htl]; linarith

/-- Singular-value bound for $T(T + \lambda I)^{-1}$ under polynomial decay
$s_n(T) \le B (n + 1)^{-b}$. -/
theorem singularValue_comp_posAddSmulEquiv_symm_le (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam B b : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hdecay : ∀ n : ℕ, (T.singularValue n : ℝ) ≤ B * ((n + 1 : ℕ) : ℝ) ^ (-b)) (n : ℕ) :
    ((T.comp (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap).singularValue n : ℝ) ≤
      min 1 ((B / lam) * ((n + 1 : ℕ) : ℝ) ^ (-b)) := by
  refine le_min ((NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_le_nnnorm _ n)).trans
    (norm_comp_posAddSmulEquiv_symm_le_one T hT hlam)) ?_
  have hcomp :
      ((T.comp (T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap).singularValue n : ℝ) ≤
        (T.singularValue n : ℝ) * ‖(T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap‖ := by
    exact_mod_cast ContinuousLinearMap.singularValue_comp_le_right T _ n
  have hmul : (T.singularValue n : ℝ) *
      ‖(T.posAddSmulEquiv hT hlam).symm.toContinuousLinearMap‖ ≤
      (B * ((n + 1 : ℕ) : ℝ) ^ (-b)) * lam⁻¹ :=
    mul_le_mul (hdecay n) (ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le T hT hlam)
      (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact hcomp.trans (hmul.trans_eq (by ring))

/-- **Polynomial eigenvalue-decay effective dimension bound**
(`\label{eq:effective-dimension-polynomial}`): if `T` is positive with
$s_n(T) \le B (n + 1)^{-b}$ for $B > 0$ and $b > 1$, then for every $\lambda > 0$,
$\mathcal{N}(\lambda) \le 1 + \frac{b}{b - 1} (B / \lambda)^{1 / b}$. -/
theorem effectiveDim_le_of_singularValue_decay (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam B b : ℝ} (hlam : 0 < lam) (hB : 0 < B) (hb : 1 < b)
    (hdecay : ∀ n : ℕ, (T.singularValue n : ℝ) ≤ B * ((n + 1 : ℕ) : ℝ) ^ (-b)) :
    T.effectiveDim hT hlam ≤ 1 + (b / (b - 1)) * (B / lam) ^ (1 / b) := by
  let u : ℕ → ℝ := fun n ↦ min 1 ((B / lam) * ((n + 1 : ℕ) : ℝ) ^ (-b))
  have hu_nonneg (n : ℕ) : 0 ≤ u n := le_min zero_le_one
    (mul_nonneg (div_nonneg hB.le hlam.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have htail_sum : Summable fun n : ℕ ↦ (B / lam) * ((n + 1 : ℕ) : ℝ) ^ (-b) := by
    have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ (-b) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hb
    exact ((summable_nat_add_iff 1).mpr hs).mul_left (B / lam)
  have hu_sum : Summable u :=
    Summable.of_nonneg_of_le hu_nonneg (fun n ↦ min_le_right _ _) htail_sum
  have heff_le : T.effectiveDim hT hlam ≤ ∑' n : ℕ, u n := by
    rw [ContinuousLinearMap.effectiveDim_def]
    refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hu_nonneg) ?_
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.ofReal_tsum_of_nonneg hu_nonneg hu_sum]
    exact tsum_le_tsum fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal
        (singularValue_comp_posAddSmulEquiv_symm_le T hT hlam hB.le hdecay n)
  set K : ℕ := ⌊(B / lam) ^ (1 / b)⌋₊; have hsplit : (∑' n : ℕ, u n) =
      (∑ n ∈ Finset.range (K + 1), u n) + ∑' k : ℕ, u (k + (K + 1)) :=
    (hu_sum.sum_add_tsum_nat_add (K + 1)).symm
  have hhead_le : (∑ n ∈ Finset.range (K + 1), u n) ≤ 1 + (B / lam) ^ (1 / b) := by
    have hfl : (K : ℝ) ≤ (B / lam) ^ (1 / b) :=
      Nat.floor_le (Real.rpow_nonneg (div_nonneg hB.le hlam.le) _)
    calc ∑ n ∈ Finset.range (K + 1), u n
        ≤ ∑ _n ∈ Finset.range (K + 1), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ min_le_left _ _
      _ = (K : ℝ) + 1 := by simp [add_comm]
      _ ≤ 1 + (B / lam) ^ (1 / b) := by linarith
  have hK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hK_ge : (B / lam) ^ (1 / b) < (K + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one _
  have hint_step (m : ℕ) (hm : 1 ≤ m) :
      ((m + 1 : ℕ) : ℝ) ^ (-b) ≤ ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-b) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-b)) (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at hx
        exact ne_of_gt (hm_pos.trans_le hx.1)
    rw [show ((m + 1 : ℕ) : ℝ) ^ (-b) =
      ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-b) by simp]
    exact intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m)
      intervalIntegrable_const hcont.intervalIntegrable fun x hx ↦
      Real.rpow_le_rpow_of_nonpos (hm_pos.trans_le hx.1) hx.2 (by linarith)
  have htail_le : (∑' k : ℕ, u (k + (K + 1))) ≤ (1 / (b - 1)) * (B / lam) ^ (1 / b) := by
    have hsum_range (N : ℕ) : ∑ k ∈ Finset.range N, ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b) ≤
        (((K + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1) := by
      have hadj : (∑ k ∈ Finset.range N,
          ∫ x in (((k + (K + 1) : ℕ) : ℝ))..(((k + 1 + (K + 1) : ℕ) : ℝ)), x ^ (-b)) =
          ∫ x in ((K + 1 : ℕ) : ℝ)..((N + (K + 1) : ℕ) : ℝ), x ^ (-b) := by
        refine (intervalIntegral.sum_integral_adjacent_intervals
          (f := fun x : ℝ ↦ x ^ (-b)) (a := fun k : ℕ ↦ ((k + (K + 1) : ℕ) : ℝ))
          fun k _ ↦ ?_).trans (by simp)
        refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
        have hk_le : ((k + (K + 1) : ℕ) : ℝ) ≤ ((k + 1 + (K + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + (K + 1) ≤ k + 1 + (K + 1))
        rw [Set.uIcc_of_le hk_le] at hx; exact ne_of_gt (hK_pos.trans_le
          (le_trans (by exact_mod_cast Nat.le_add_left (K + 1) k) hx.1))
      have h0_notin : (0 : ℝ) ∉ Set.uIcc ((K + 1 : ℕ) : ℝ) ((N + (K + 1) : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_left (K + 1) N)]
        exact fun h ↦ by linarith [h.1]
      have hneg_rpow : 0 ≤ ((N + (K + 1) : ℕ) : ℝ) ^ (1 - b) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hne1 : (1 - b : ℝ) ≠ 0 := by linarith
      have hne2 : (b - 1 : ℝ) ≠ 0 := by linarith
      calc ∑ k ∈ Finset.range N, ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b)
          ≤ ∑ k ∈ Finset.range N,
              ∫ x in (((k + (K + 1) : ℕ) : ℝ))..(((k + 1 + (K + 1) : ℕ) : ℝ)), x ^ (-b) :=
            Finset.sum_le_sum fun k _ ↦ by
              simpa only [show k + (K + 1) + 1 = k + 1 + (K + 1) by omega] using
                hint_step (k + (K + 1)) (by omega)
        _ = ∫ x in ((K + 1 : ℕ) : ℝ)..((N + (K + 1) : ℕ) : ℝ), x ^ (-b) := hadj
        _ = (((N + (K + 1) : ℕ) : ℝ) ^ (1 - b) - ((K + 1 : ℕ) : ℝ) ^ (1 - b)) / (1 - b) := by
            rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩), show -b + 1 = 1 - b by ring]
        _ = (((K + 1 : ℕ) : ℝ) ^ (1 - b) - ((N + (K + 1) : ℕ) : ℝ) ^ (1 - b)) / (b - 1) := by
            field_simp; ring
        _ ≤ (((K + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
    have htsum_rpow : (∑' k : ℕ, ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b)) ≤
        (((K + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1) :=
      Real.tsum_le_of_sum_range_le (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum_range
    have hu_tail : Summable fun k : ℕ ↦ u (k + (K + 1)) := (summable_nat_add_iff (K + 1)).mpr hu_sum
    have hrhs_tail : Summable fun k : ℕ ↦ (B / lam) * ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b) :=
      (summable_nat_add_iff (K + 1)).mpr htail_sum
    have hK_rpow : ((K + 1 : ℕ) : ℝ) ^ (1 - b) ≤ ((B / lam) ^ (1 / b)) ^ (1 - b) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hB hlam) _) hK_ge.le (by linarith)
    have hpow_simp : (B / lam) * ((B / lam) ^ (1 / b)) ^ (1 - b) = (B / lam) ^ (1 / b) := by
      have hpos : 0 < B / lam := div_pos hB hlam
      have h1 : (1 : ℝ) + 1 / b * (1 - b) = 1 / b := by
        have hb0 : b ≠ 0 := by linarith
        field_simp; ring
      rw [← Real.rpow_mul hpos.le]; nth_rw 1 [← Real.rpow_one (B / lam)]
      rw [← Real.rpow_add hpos, h1]
    calc ∑' k : ℕ, u (k + (K + 1))
        ≤ ∑' k : ℕ, (B / lam) * ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b) :=
          hu_tail.tsum_le_tsum (fun k ↦ min_le_right _ _) hrhs_tail
      _ = (B / lam) * ∑' k : ℕ, ((k + (K + 1) + 1 : ℕ) : ℝ) ^ (-b) := tsum_mul_left
      _ ≤ (B / lam) * ((((K + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1)) :=
          mul_le_mul_of_nonneg_left htsum_rpow (div_nonneg hB.le hlam.le)
      _ ≤ (B / lam) * ((((B / lam) ^ (1 / b)) ^ (1 - b)) / (b - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK_rpow (by linarith))
            (div_nonneg hB.le hlam.le)
      _ = (1 / (b - 1)) * (B / lam) ^ (1 / b) := by rw [mul_div_assoc', hpow_simp]; ring
  have hcombine : 1 + (B / lam) ^ (1 / b) + (1 / (b - 1)) * (B / lam) ^ (1 / b) =
      1 + (b / (b - 1)) * (B / lam) ^ (1 / b) := by
    have hb1 : b - 1 ≠ 0 := by linarith
    field_simp; ring
  exact heff_le.trans ((hsplit.trans_le (add_le_add hhead_le htail_le)).trans_eq hcombine)

/-- Polynomial effective dimension rate $\mathcal{N}(\lambda) \le C_{B, b} \lambda^{-1/b}$
for $0 < \lambda \le B$. -/
theorem effectiveDim_le_of_singularValue_decay_mul_rpow (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam B b : ℝ} (hlam : 0 < lam) (hlam_le : lam ≤ B) (hb : 1 < b)
    (hdecay : ∀ n : ℕ, (T.singularValue n : ℝ) ≤ B * ((n + 1 : ℕ) : ℝ) ^ (-b)) :
    T.effectiveDim hT hlam ≤ ((2 * b - 1) / (b - 1)) * B ^ (1 / b) * lam ^ (-(1 / b)) := by
  have hB : 0 < B := hlam.trans_le hlam_le
  have hmain := effectiveDim_le_of_singularValue_decay T hT hlam hB hb hdecay
  have h1_le : (1 : ℝ) ≤ (B / lam) ^ (1 / b) :=
    Real.one_le_rpow ((one_le_div hlam).mpr hlam_le) (by positivity)
  have hdiv_rpow : (B / lam) ^ (1 / b) = B ^ (1 / b) * lam ^ (-(1 / b)) := by
    rw [Real.div_rpow hB.le hlam.le, Real.rpow_neg hlam.le, div_eq_mul_inv]
  have hb1 : b - 1 ≠ 0 := by linarith
  calc T.effectiveDim hT hlam
      ≤ 1 + (b / (b - 1)) * (B / lam) ^ (1 / b) := hmain
    _ ≤ (B / lam) ^ (1 / b) + (b / (b - 1)) * (B / lam) ^ (1 / b) := by linarith
    _ = ((2 * b - 1) / (b - 1)) * (B / lam) ^ (1 / b) := by field_simp; ring
    _ = ((2 * b - 1) / (b - 1)) * B ^ (1 / b) * lam ^ (-(1 / b)) := by rw [hdiv_rpow]; ring

end EffectiveDimensionDecay

end Papers.arxiv_2610_13916
