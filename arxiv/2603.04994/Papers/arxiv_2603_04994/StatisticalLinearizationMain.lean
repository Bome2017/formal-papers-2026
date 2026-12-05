module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04994.ClosedLoopStatLin

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Statistical Linearization Main Theorem and Deterministic Optimal Control Reduction

This module completes the formalization under standard Lean axioms of the main theorem and
deterministic optimal control reduction for partially observable nonlinear stochastic systems under
statistical linearization:

1. **Trace Integration by Parts and Matrix Completion of Squares**:
   Pointwise and integral identities relating `deltaJ`, the backward control Riccati solution $S$,
   and the estimator covariance $\Sigma_L$, proving
   $$\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L) - \mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}})
     = \int_0^T \mathrm{tr}\!\bigl((L(t) - L^{\mathrm{ol}}(t))^\top R(t)
       (L(t) - L^{\mathrm{ol}}(t)) \Sigma_L(t)\bigr)\,dt \ge 0$$
   with equality at $L^{\mathrm{ol}}(t) = R(t)^{-1} B(t)^\top S(t) \in \mathcal{L}_M^2([0, T])$,
   plus non-negativity $\mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}}) \ge 0$ in the homogeneous
   quadratic case ($q = 0$, $r = 0$, $q_\psi = 0$).
2. **Fiberwise and Global Feedforward-Feedback Minimization**:
   Full fiberwise optimality of $L^{\mathrm{ol}}$ along any open-loop control
   $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T])$ (connecting directly to the closed-loop statistical
   linearization differential equations from `ClosedLoopStatLin`), global joint minimization of
   $\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L)$ over $(u^{\mathrm{ol}}, L)$ via minimization of
   the deterministic optimal control functional $\mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}})$, and
   equality of infima over $(u^{\mathrm{ol}}, L)$ and over $u^{\mathrm{ol}}$.
3. **Non-Degenerate 2D Nonlinear Partially Observed Benchmark**:
   A concrete smooth 2-dimensional nonlinear partially observed controlled SDE with cubic-rational
   state drift and sinusoidal observation drift satisfying all standing hypotheses on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2603.04994».pointwise_trace_completionOfSquares`,
  `Papers.«arxiv-2603.04994».deltaJ_sub_lqgTrace_eq_completionOfSquares`,
  `Papers.«arxiv-2603.04994».statLinApproxCost_sub_approxOptimalCost_eq`,
  `Papers.«arxiv-2603.04994».approxOptimalCost_le_statLinApproxCost`,
  `Papers.«arxiv-2603.04994».statLinApproxCost_optimalControlGain_eq_approxOptimalCost`,
  `Papers.«arxiv-2603.04994».approxOptimalCost_nonneg_of_homogeneous`.
* `Papers.«arxiv-2603.04994».statLin_feedback_minimization_along_openLoop`,
  `Papers.«arxiv-2603.04994».statLin_global_joint_minimization`,
  `Papers.«arxiv-2603.04994».csInf_statLinApproxCost_eq_csInf_approxOptimalCost`,
  `Papers.«arxiv-2603.04994».csInf_statLinApproxCost_eq_of_homogeneous`.
* `Papers.«arxiv-2603.04994».nonlinearStatLinSDE`,
  `Papers.«arxiv-2603.04994».nonlinearStatLinCost`,
  `Papers.«arxiv-2603.04994».exists_nonlinear_statLin_benchmark_fin_two`.

## Source correspondence

* `draft_natcompsci.tex`:
  Main Theorem `\label{th:main}` (lines 147–188), deterministic optimal control corollary
  `\label{eq:deterministic+LQG}` (lines 189–205), and Methods completion-of-squares proof
  (lines 477–516).

## Formalization notes

None in the main theorem, completion-of-squares identity, or deterministic reduction formalized in
this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal Topology

/-! ### 1. Trace Completion of Squares and Fiberwise Cost Optimality -/

section CompletionOfSquaresAndCostOptimality

variable {n m p : ℕ}

private def clmTraceAux (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap ι ℝ ℝ
    cont := continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply i) }

private lemma trace_mul_posSemidef_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
    trace_transpose_mul_posSemidef_mul_posSemidef_nonneg hA hB (1 : Matrix ι ι ℝ)

private lemma obsPrecision_cont_and_psd {T : ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t)) :
    ContinuousOn (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) (Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t).PosSemidef := by
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  refine ⟨continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hCT_cont hHH_inv_cont) hC, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posDef_inv_mul_transpose_self_of_isUnit
      (hH_unit t ht)).posSemidef.conjTranspose_mul_mul_same (C t)

private lemma ae_posSemidef_self_mul_transpose {α β : Type*} [Finite α] [Fintype β]
    (G : ℝ → Matrix α β ℝ) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (G t * (G t)ᵀ).PosSemidef :=
  Eventually.of_forall fun t ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (G t)

/-- **Pointwise algebraic trace identity for LQG completion of squares:**
for symmetric matrices $S, \Sigma$ and positive definite $R$, with
$L^{\mathrm{ol}} = \mathrm{optimalControlGain}\,R\,B\,S = R^{-1} B^\top S$,
$$\mathrm{tr}(L^\top R L \Sigma) + \mathrm{tr}(Q \Sigma) -
  \mathrm{tr}\!\bigl((L - L^{\mathrm{ol}})^\top R (L - L^{\mathrm{ol}}) \Sigma\bigr)
  = \mathrm{tr}\!\bigl(\mathrm{riccatiControlRHS}(A, B R^{-1} B^\top, Q, S)\,\Sigma +
      S\,\mathrm{lyapunovRHS}(A + B L, \Omega_\Sigma, \Sigma)\bigr) -
    \mathrm{tr}(\Omega_\Sigma S).$$ -/
theorem pointwise_trace_completionOfSquares
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {L : Matrix (Fin m) (Fin n) ℝ} {S Sgm Ω_sgm : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hS : S.IsSymm) (hSgm : Sgm.IsSymm) :
    let L_ol := optimalControlGain R B S
    (Lᵀ * R * L * Sgm).trace + (Q * Sgm).trace -
        ((L - L_ol)ᵀ * R * (L - L_ol) * Sgm).trace =
      (riccatiControlRHS A (B * R⁻¹ * Bᵀ) Q S * Sgm +
          S * lyapunovRHS (A + B * L) Ω_sgm Sgm).trace -
        (Ω_sgm * S).trace := by
  intro L_ol
  have hRL : R * L_ol = Bᵀ * S := mul_optimalControlGain hR B S
  have hLR : L_olᵀ * R = S * B := by
    have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
    calc L_olᵀ * R = (Rᵀ * L_ol)ᵀ := by rw [transpose_mul, transpose_transpose]
      _ = (R * L_ol)ᵀ := by rw [hR_symm.eq]
      _ = (Bᵀ * S)ᵀ := by rw [hRL]
      _ = S * B := by rw [transpose_mul, transpose_transpose, hS.eq]
  have hLRL : L_olᵀ * R * L_ol = S * B * R⁻¹ * Bᵀ * S :=
    transpose_optimalControlGain_mul_mul hR B hS
  have hexp : (L - L_ol)ᵀ * R * (L - L_ol) =
      Lᵀ * R * L - Lᵀ * (Bᵀ * S) - S * B * L + S * B * R⁻¹ * Bᵀ * S := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [Matrix.mul_assoc Lᵀ R L_ol, hRL, hLRL, hLR]
    abel
  have htr_cross₁ : (Lᵀ * (Bᵀ * S) * Sgm).trace = (S * B * L * Sgm).trace := by
    have ht := Matrix.trace_transpose (Lᵀ * (Bᵀ * S) * Sgm)
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      hSgm.eq, hS.eq] at ht
    rw [← ht, Matrix.trace_mul_comm Sgm]
  have htr_cross₂ : (S * (Sgm * (Lᵀ * Bᵀ))).trace = (S * B * L * Sgm).trace := by
    rw [Matrix.trace_mul_comm S]
    simp only [← Matrix.mul_assoc]
    have ht := Matrix.trace_transpose (Sgm * Lᵀ * Bᵀ * S)
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      hS.eq, hSgm.eq] at ht
    rw [← ht]
    simp only [Matrix.mul_assoc]
  have htr_A : -(Aᵀ * S * Sgm).trace + (S * (Sgm * Aᵀ)).trace = 0 := by
    rw [Matrix.mul_assoc Aᵀ S Sgm, Matrix.trace_mul_comm Aᵀ (S * Sgm),
      Matrix.mul_assoc S Sgm Aᵀ, neg_add_cancel]
  have htr_Ω : (S * Ω_sgm).trace = (Ω_sgm * S).trace := Matrix.trace_mul_comm S Ω_sgm
  rw [hexp, riccatiControlRHS_def, lyapunovRHS_def]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
    transpose_add, transpose_mul]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
  simp only [← Matrix.mul_assoc] at htr_cross₁ htr_cross₂ htr_A ⊢
  linarith [htr_cross₁, htr_cross₂, htr_A, htr_Ω]

private lemma integrableOn_riccatiControlRHS_aux {n : ℕ}
    {A Φ Q S : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T) volume) (hΦ : IntegrableOn Φ (Icc 0 T) volume)
    (hQ : IntegrableOn Q (Icc 0 T) volume) (hS : ContinuousOn S (Icc 0 T)) :
    IntegrableOn (fun s ↦ riccatiControlRHS (A s) (Φ s) (Q s) (S s)) (Icc 0 T) volume := by
  have hAT : IntegrableOn (fun s ↦ -(A s)ᵀ) (Icc 0 T) volume :=
    (Integrable.norm hA).mono'
      (continuous_neg.comp_aestronglyMeasurable
        (aestronglyMeasurable_matrix_transpose_aux hA.aestronglyMeasurable))
      (Eventually.of_forall fun s ↦ by rw [norm_neg, Matrix.norm_transpose])
  have hSΦS := integrableOn_matrix_mul_continuousOn_aux
    (integrableOn_continuousOn_mul_matrix_aux hS hΦ) hS
  exact (((integrableOn_matrix_mul_continuousOn_aux hAT hS).sub
    (integrableOn_continuousOn_mul_matrix_aux hS hA)).sub hSΦS).add hQ

/-- **Integral identity relating `deltaJ` and the optimal LQG trace functional:**
for any $L \in \mathcal{L}_M^2([0, T])$,
$$\Delta J(L, P, \Sigma) - \Bigl(\mathrm{tr}(Q_\psi P(T)) +
    \int_0^T \mathrm{tr}\bigl(Q(t) P(t) -
      P(t) C(t)^\top (H(t) H(t)^\top)^{-1} C(t) P(t) S(t)\bigr)\,dt\Bigr)
  = \int_0^T \mathrm{tr}\!\bigl((L(t) - L^{\mathrm{ol}}(t))^\top R(t)
      (L(t) - L^{\mathrm{ol}}(t)) \Sigma(t)\bigr)\,dt.$$ -/
theorem deltaJ_sub_lqgTrace_eq_completionOfSquares
    {cost : QuadraticBolzaCost n m} {T : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hA : IntegrableOn A (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Icc 0 T) volume)
    (hG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).IsSymm)
    (hP₀ : P₀.IsSymm)
    (hL : MemGainL2 T L)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm) :
    deltaJ cost T L P Sgm -
        ((cost.Q_ψ * P T).trace + ∫ t in (0 : ℝ)..T,
          (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) =
      ∫ t in (0 : ℝ)..T,
        ((L t - optimalControlGain (cost.R t) (B t) (S t))ᵀ * cost.R t *
          (L t - optimalControlGain (cost.R t) (B t) (S t)) * Sgm t).trace := by
  let L_ol : ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun t ↦ optimalControlGain (cost.R t) (B t) (S t)
  have hR_unit : ∀ t ∈ Icc 0 T, IsUnit (cost.R t) :=
    fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
  have hR_inv_cont := continuousOn_R_inv hcost.1 hR_unit
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  have hΨ_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hCT_cont hHH_inv_cont) hC
  have hΨ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_inv_mul_transpose_self_of_isUnit (hH_unit t ht)).eq, Matrix.mul_assoc]
  have hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm :=
    hP.isSymm hT hA (hΨ_cont.integrableOn_compact isCompact_Icc) hG_int hP₀ hΨ_symm hG_symm
  have hP_cont : ContinuousOn P (Icc 0 T) := hP.continuousOn hT
  have hS_cont : ContinuousOn S (Icc 0 T) := hS.continuousOn hT
  have hSgm_cont : ContinuousOn Sgm (Icc 0 T) := hSgm.continuousOn hT
  have hΦ_int := integrableOn_B_R_inv_BT hB hR_inv_cont
  have hQ_int : IntegrableOn cost.Q (Icc 0 T) volume :=
    hcost.2.1.integrableOn_compact isCompact_Icc
  have hBL_int := integrableOn_B_mul_L hB hL
  have hK_cont := continuousOn_matrix_mul_aux
    (continuousOn_matrix_mul_aux hP_cont hCT_cont) hHH_inv_cont
  have hΩ_sgm_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hK_cont hC) hP_cont
  have hΩ_sgm_int : IntegrableOn
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) (Icc 0 T) volume :=
    hΩ_sgm_cont.integrableOn_compact isCompact_Icc
  have hΦ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (B t * (cost.R t)⁻¹ * (B t)ᵀ).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hR_symm : (cost.R t).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hcost.2.2.2.2.1 t ht).isHermitian
    have hRinv_symm : (cost.R t)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hRinv_symm.eq,
      Matrix.mul_assoc]
  have hQ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (cost.Q t).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hcost.2.2.2.2.2.1 t ht).isHermitian.isSymm
  have hS_symm : ∀ t ∈ Icc 0 T, (S t).IsSymm :=
    hS.isSymm hT hA hΦ_int hQ_int hcost.2.2.2.2.2.2.isHermitian.isSymm hΦ_symm hQ_symm
  have hΩ_sgm_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, (hP_symm t ht).eq,
      (isSymm_inv_mul_transpose_self_of_isUnit (hH_unit t ht)).eq]
    simp only [Matrix.mul_assoc]
  have hSgm_symm : ∀ t ∈ Icc 0 T, (Sgm t).IsSymm :=
    hSgm.isSymm hT (hA.add hBL_int) hΩ_sgm_int Matrix.isSymm_zero hΩ_sgm_symm
  have hLol_l2 : MemGainL2 T L_ol := memGainL2_optimalControlGain hR_inv_cont hB hS_cont
  have hdS_ae := hS.ae_hasDerivAt hT hA hΦ_int hQ_int
  have hdSgm_ae := hSgm.ae_hasDerivAt hT (hA.add hBL_int) hΩ_sgm_int
  have hibp := trace_mul_sub_eq_intervalIntegral hT hS.1 hSgm.1 hdS_ae hdSgm_ae
  rw [hS.2.1, hSgm.2.1, Matrix.mul_zero, Matrix.trace_zero, sub_zero, Matrix.neg_mul,
    Matrix.trace_neg] at hibp
  have hi_L := intervalIntegrable_trace_gain_quad hT hcost.1 hL hSgm_cont
  have hi_diff := intervalIntegrable_trace_gain_quad hT hcost.1 (hL.sub hLol_l2) hSgm_cont
  have hi_QSgm : IntervalIntegrable (fun t ↦ (cost.Q t * Sgm t).trace) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((clmTraceAux (Fin n)).continuous.comp_continuousOn
        (continuousOn_matrix_mul_aux hcost.2.1 hSgm_cont)).integrableOn_Icc
  have hi_QP : IntervalIntegrable (fun t ↦ (cost.Q t * P t).trace) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((clmTraceAux (Fin n)).continuous.comp_continuousOn
        (continuousOn_matrix_mul_aux hcost.2.1 hP_cont)).integrableOn_Icc
  have hi_ΩS : IntervalIntegrable
      (fun t ↦ (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((clmTraceAux (Fin n)).continuous.comp_continuousOn
        (continuousOn_matrix_mul_aux hΩ_sgm_cont hS_cont)).integrableOn_Icc
  have hdS_int := integrableOn_riccatiControlRHS_aux hA hΦ_int hQ_int hS_cont
  have hdSgm_int := integrableOn_lyapunovRHS_of_cont (hA.add hBL_int) hΩ_sgm_int hSgm_cont
  have hi_ibp : IntervalIntegrable
      (fun t ↦ (riccatiControlRHS (A t) (B t * (cost.R t)⁻¹ * (B t)ᵀ) (cost.Q t) (S t) * Sgm t +
        S t * lyapunovRHS (A t + B t * L t)
          (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) (Sgm t)).trace) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((clmTraceAux (Fin n)).integrable_comp
        ((integrableOn_matrix_mul_continuousOn_aux hdS_int hSgm_cont).add
          (integrableOn_continuousOn_mul_matrix_aux hS_cont hdSgm_int)))
  have hdelta_split : deltaJ cost T L P Sgm =
      (cost.Q_ψ * Sgm T).trace + (cost.Q_ψ * P T).trace +
        (∫ t in (0 : ℝ)..T, ((L t)ᵀ * cost.R t * L t * Sgm t).trace) +
        (∫ t in (0 : ℝ)..T, (cost.Q t * Sgm t).trace) +
        (∫ t in (0 : ℝ)..T, (cost.Q t * P t).trace) := by
    rw [deltaJ_def, Matrix.mul_add, Matrix.trace_add]
    have hsplit₁ : (∫ t in (0 : ℝ)..T,
          (((L t)ᵀ * cost.R t * L t * Sgm t).trace + (cost.Q t * (Sgm t + P t)).trace)) =
        (∫ t in (0 : ℝ)..T, ((L t)ᵀ * cost.R t * L t * Sgm t).trace) +
          ∫ t in (0 : ℝ)..T, ((cost.Q t * Sgm t).trace + (cost.Q t * P t).trace) := by
      have hc : (∫ t in (0 : ℝ)..T,
            (((L t)ᵀ * cost.R t * L t * Sgm t).trace + (cost.Q t * (Sgm t + P t)).trace)) =
          ∫ t in (0 : ℝ)..T, (((L t)ᵀ * cost.R t * L t * Sgm t).trace +
            ((cost.Q t * Sgm t).trace + (cost.Q t * P t).trace)) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      rw [hc, intervalIntegral.integral_add hi_L (hi_QSgm.add hi_QP)]
    rw [hsplit₁, intervalIntegral.integral_add hi_QSgm hi_QP]; ring
  have hlqg_split : (∫ t in (0 : ℝ)..T,
        (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) =
      (∫ t in (0 : ℝ)..T, (cost.Q t * P t).trace) -
        ∫ t in (0 : ℝ)..T, (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace := by
    have hc : (∫ t in (0 : ℝ)..T,
          (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) =
        ∫ t in (0 : ℝ)..T, ((cost.Q t * P t).trace -
          (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) :=
      intervalIntegral.integral_congr fun t _ ↦ Matrix.trace_sub _ _
    rw [hc, intervalIntegral.integral_sub hi_QP hi_ΩS]
  have hpt_int : (∫ t in (0 : ℝ)..T, ((L t)ᵀ * cost.R t * L t * Sgm t).trace) +
        (∫ t in (0 : ℝ)..T, (cost.Q t * Sgm t).trace) -
        (∫ t in (0 : ℝ)..T, ((L t - L_ol t)ᵀ * cost.R t * (L t - L_ol t) * Sgm t).trace) =
      (∫ t in (0 : ℝ)..T,
          (riccatiControlRHS (A t) (B t * (cost.R t)⁻¹ * (B t)ᵀ) (cost.Q t) (S t) * Sgm t +
            S t * lyapunovRHS (A t + B t * L t)
              (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) (Sgm t)).trace) -
        ∫ t in (0 : ℝ)..T, (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace := by
    have hi_diff' : IntervalIntegrable
        (fun t ↦ ((L t - L_ol t)ᵀ * cost.R t * (L t - L_ol t) * Sgm t).trace) volume 0 T :=
      hi_diff
    rw [← intervalIntegral.integral_add hi_L hi_QSgm,
      ← intervalIntegral.integral_sub (hi_L.add hi_QSgm) hi_diff',
      ← intervalIntegral.integral_sub hi_ibp hi_ΩS]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    exact pointwise_trace_completionOfSquares
      (hcost.2.2.2.2.1 t ht) (hS_symm t ht) (hSgm_symm t ht)
  rw [hdelta_split, hlqg_split]
  have hibp' : -(cost.Q_ψ * Sgm T).trace =
      ∫ t in (0 : ℝ)..T,
        (riccatiControlRHS (A t) (B t * (cost.R t)⁻¹ * (B t)ᵀ) (cost.Q t) (S t) * Sgm t +
          S t * lyapunovRHS (A t + B t * L t)
            (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) (Sgm t)).trace := hibp
  linarith [hibp', hpt_int]

/-- **Exact completion-of-squares formula for
$\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L) - \mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}})$:**
under Hypothesis $(H)$, for any $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T])$ and any
$L \in \mathcal{L}_M^2([0, T])$,
$$\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L) - \mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}})
  = \int_0^T \mathrm{tr}\!\bigl((L(t) - L^{\mathrm{ol}}(t))^\top R(t)
      (L(t) - L^{\mathrm{ol}}(t)) \Sigma(t)\bigr)\,dt.$$ -/
theorem statLinApproxCost_sub_approxOptimalCost_eq
    {cost : QuadraticBolzaCost n m} {T : ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : ContinuousOn m_ol (Icc 0 T))
    (hA : IntegrableOn A (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Icc 0 T) volume)
    (hG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).IsSymm)
    (hP₀ : P₀.IsSymm) (hL : MemGainL2 T L)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm) :
    statLinApproxCost cost T m_ol u_ol L P Sgm -
        approxOptimalCost cost T m_ol u_ol C H P S =
      ∫ t in (0 : ℝ)..T,
        ((L t - optimalControlGain (cost.R t) (B t) (S t))ᵀ * cost.R t *
          (L t - optimalControlGain (cost.R t) (B t) (S t)) * Sgm t).trace := by
  rw [statLinApproxCost_eq_pathCost_add_deltaJ hT hcost hu hL hm_ol
      (hP.continuousOn hT) (hSgm.continuousOn hT),
    approxOptimalCost_eq_pathCost_add hT hcost hu hm_ol hC hH hH_unit
      (hP.continuousOn hT) (hS.continuousOn hT),
    add_sub_add_left_eq_sub]
  exact deltaJ_sub_lqgTrace_eq_completionOfSquares hT hcost hA hB hC hH hH_unit
    hG_int hG_symm hP₀ hL hP hS hSgm

/-- **Lower bound $\mathcal{J}_{\mathrm{app}}^*(u^{\mathrm{ol}}) \le
\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L)$ for every feedback gain $L \in \mathcal{L}_M^2$:**
under Hypothesis $(H)$ and positive semidefinite initial and state-noise covariances, every
feedback gain $L \in \mathcal{L}_M^2([0, T])$ yields cost at least `approxOptimalCost`. -/
theorem approxOptimalCost_le_statLinApproxCost
    {cost : QuadraticBolzaCost n m} {T : ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : ContinuousOn m_ol (Icc 0 T))
    (hA : IntegrableOn A (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Icc 0 T) volume)
    (hG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).PosSemidef)
    (hP₀ : P₀.PosSemidef) (hL : MemGainL2 T L)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm) :
    approxOptimalCost cost T m_ol u_ol C H P S ≤
      statLinApproxCost cost T m_ol u_ol L P Sgm := by
  have hG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).IsSymm :=
    hG_psd.mono fun _ ht ↦ ht.isHermitian.isSymm
  have hsub := statLinApproxCost_sub_approxOptimalCost_eq hT hcost hu hm_ol hA hB hC hH hH_unit
    hG_int hG_symm hP₀.isHermitian.isSymm hL hP hS hSgm
  obtain ⟨hΨ_cont, hΨ_psd⟩ := obsPrecision_cont_and_psd hC hH hH_unit
  have hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef :=
    hP.posSemidef hT hA (hΨ_cont.integrableOn_compact isCompact_Icc) hG_int hP₀ hΨ_psd hG_psd
  have hP_cont : ContinuousOn P (Icc 0 T) := hP.continuousOn hT
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  have hK_cont := continuousOn_matrix_mul_aux
    (continuousOn_matrix_mul_aux hP_cont hCT_cont) hHH_inv_cont
  have hΩ_sgm_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hK_cont hC) hP_cont
  have hΩ_sgm_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t).PosSemidef := by
    filter_upwards [hΨ_psd, ae_restrict_mem measurableSet_Icc] with t htΨ ht
    have hps : P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t =
        (P t)ᵀ * ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) * P t := by
      rw [(hP_psd t ht).isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
    rw [hps]
    simpa only [conjTranspose_eq_transpose_of_trivial] using htΨ.conjTranspose_mul_mul_same (P t)
  have hSgm_psd : ∀ t ∈ Icc 0 T, (Sgm t).PosSemidef :=
    hSgm.posSemidef hT (hA.add (integrableOn_B_mul_L hB hL))
      (hΩ_sgm_cont.integrableOn_compact isCompact_Icc) Matrix.PosSemidef.zero hΩ_sgm_psd
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      ((L t - optimalControlGain (cost.R t) (B t) (S t))ᵀ * cost.R t *
        (L t - optimalControlGain (cost.R t) (B t) (S t)) * Sgm t).trace := by
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    exact trace_transpose_mul_posDef_mul_posSemidef_nonneg
      (hcost.2.2.2.2.1 t ht) (hSgm_psd t ht) _
  linarith

/-- **Attainment of `approxOptimalCost` at $L^{\mathrm{ol}}(t) = R(t)^{-1} B(t)^\top S(t)$:**
the optimal feedback gain $L^{\mathrm{ol}}$ lies in $\mathcal{L}_M^2([0, T])$ and achieves
`statLinApproxCost cost T m_ol u_ol L_ol P Sgm_opt = approxOptimalCost cost T m_ol u_ol C H P S`. -/
theorem statLinApproxCost_optimalControlGain_eq_approxOptimalCost
    {cost : QuadraticBolzaCost n m} {T : ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S Sgm_opt : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : ContinuousOn m_ol (Icc 0 T))
    (hA : IntegrableOn A (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Icc 0 T) volume)
    (hG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).IsSymm)
    (hP₀ : P₀.IsSymm)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S)
    (hSgm_opt : IsForwardLyapunovSolOn
      (fun t ↦ A t + B t * optimalControlGain (cost.R t) (B t) (S t))
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm_opt) :
    MemGainL2 T (fun t ↦ optimalControlGain (cost.R t) (B t) (S t)) ∧
      statLinApproxCost cost T m_ol u_ol
          (fun t ↦ optimalControlGain (cost.R t) (B t) (S t)) P Sgm_opt =
        approxOptimalCost cost T m_ol u_ol C H P S := by
  have hR_inv_cont := continuousOn_R_inv hcost.1 fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
  have hLol_l2 := memGainL2_optimalControlGain hR_inv_cont hB (hS.continuousOn hT)
  refine ⟨hLol_l2, ?_⟩
  have hsub := statLinApproxCost_sub_approxOptimalCost_eq hT hcost hu hm_ol hA hB hC hH hH_unit
    hG_int hG_symm hP₀ hLol_l2 hP hS hSgm_opt
  have hzero : (∫ t in (0 : ℝ)..T,
      ((optimalControlGain (cost.R t) (B t) (S t) -
          optimalControlGain (cost.R t) (B t) (S t))ᵀ * cost.R t *
        (optimalControlGain (cost.R t) (B t) (S t) -
          optimalControlGain (cost.R t) (B t) (S t)) * Sgm_opt t).trace) = 0 := by
    simp [sub_self]
  linarith

/-- **Non-negativity of `approxOptimalCost` in the homogeneous quadratic case ($q = 0$, $r = 0$,
$q_\psi = 0$):** since $R(t) \succ 0$, $Q(t) \succeq 0$, $Q_\psi \succeq 0$, $P(t) \succeq 0$, and
$-S(t) \succeq 0$, every term in `approxOptimalCost` is non-negative. -/
theorem approxOptimalCost_nonneg_of_homogeneous
    {cost : QuadraticBolzaCost n m} {T : ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hq : cost.q = 0) (hr : cost.r = 0) (hq_ψ : cost.q_ψ = 0)
    (hA : IntegrableOn A (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Icc 0 T) volume)
    (hG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G_cov t).PosSemidef)
    (hP₀ : P₀.PosSemidef)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S) :
    0 ≤ approxOptimalCost cost T m_ol u_ol C H P S := by
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨hΨ_cont, hΨ_psd⟩ := obsPrecision_cont_and_psd hC hH hH_unit
  have hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef :=
    hP.posSemidef hT hA (hΨ_cont.integrableOn_compact isCompact_Icc) hG_int hP₀ hΨ_psd hG_psd
  have hR_inv_cont := continuousOn_R_inv hcost.1 fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
  have hΦ_int := integrableOn_B_R_inv_BT hB hR_inv_cont
  have hΦ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (B t * (cost.R t)⁻¹ * (B t)ᵀ).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hcost.2.2.2.2.1 t ht).inv.posSemidef.mul_mul_conjTranspose_same (B t)
  have hQ_psd_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), (cost.Q t).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hcost.2.2.2.2.2.1 t ht
  have hnegS_psd : ∀ t ∈ Icc 0 T, (-S t).PosSemidef :=
    hS.neg_posSemidef hT hA hΦ_int (hcost.2.1.integrableOn_compact isCompact_Icc)
      hcost.2.2.2.2.2.2 hΦ_psd hQ_psd_ae
  rw [approxOptimalCost_def]
  have hterm₁ : 0 ≤ cost.terminalCost (m_ol T) := by
    rw [QuadraticBolzaCost.terminalCost_apply, hq_ψ, zero_dotProduct, add_zero]
    simpa only [star_trivial] using hcost.2.2.2.2.2.2.dotProduct_mulVec_nonneg (m_ol T)
  have hterm₂ : 0 ≤ (cost.Q_ψ * P T).trace :=
    trace_mul_posSemidef_nonneg hcost.2.2.2.2.2.2 (hP_psd T hT_mem)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (cost.runningCost t (m_ol t) (u_ol t) +
      (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) := by
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    have hrun : 0 ≤ cost.runningCost t (m_ol t) (u_ol t) := by
      rw [QuadraticBolzaCost.runningCost_apply, hq, hr, Pi.zero_apply, Pi.zero_apply,
        zero_dotProduct, zero_dotProduct, add_zero, add_zero]
      have huR : 0 ≤ u_ol t ⬝ᵥ (cost.R t *ᵥ u_ol t) := by
        simpa only [star_trivial] using
          (hcost.2.2.2.2.1 t ht).posSemidef.dotProduct_mulVec_nonneg (u_ol t)
      have hmQ : 0 ≤ m_ol t ⬝ᵥ (cost.Q t *ᵥ m_ol t) := by
        simpa only [star_trivial] using (hcost.2.2.2.2.2.1 t ht).dotProduct_mulVec_nonneg (m_ol t)
      linarith
    have hQP : 0 ≤ (cost.Q t * P t).trace :=
      trace_mul_posSemidef_nonneg (hcost.2.2.2.2.2.1 t ht) (hP_psd t ht)
    have hΩ_t_psd : (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t).PosSemidef := by
      have hC_psd : ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (posDef_inv_mul_transpose_self_of_isUnit
            (hH_unit t ht)).posSemidef.conjTranspose_mul_mul_same (C t)
      have hps : P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t =
          (P t)ᵀ * ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) * P t := by
        rw [(hP_psd t ht).isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
      rw [hps]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hC_psd.conjTranspose_mul_mul_same (P t)
    have hΩS : 0 ≤ (-(P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t)).trace := by
      have hneg_eq : -(P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t) =
          (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) * (-S t) := by
        rw [Matrix.mul_neg]
      rw [hneg_eq]
      exact trace_mul_posSemidef_nonneg hΩ_t_psd (hnegS_psd t ht)
    rw [Matrix.trace_sub]
    rw [Matrix.trace_neg] at hΩS
    linarith
  linarith

end CompletionOfSquaresAndCostOptimality

/-! ### 2. Main Optimization Theorems and Deterministic Optimal Control Reduction -/

section MainOptimizationTheorems

variable {n m p k : ℕ}

/-- **Main Theorem (Fiberwise Optimal Feedback along an Open-Loop Trajectory):**
given a partially observed nonlinear SDE `sde`, regular quadratic Bolza cost `cost`, open-loop
control $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T])$, and nominal trajectory $m^{\mathrm{ol}}$
solving `IsNominalMeanTrajOn sde m₀ u_ol T m_ol` such that the linearized matrices
$A(t), B(t), C(t), G(t), H(t)$ along $(m^{\mathrm{ol}}, u^{\mathrm{ol}})$ satisfy $A \in L^1$,
$B^\top \in \mathcal{L}_M^2$, $C, H$ continuous with $H(t)$ invertible, and $G G^\top \in L^1$:
1. Both the forward filtering Riccati ODE (`IsForwardRiccatiSolOn`) and the backward control Riccati
   ODE (`IsControlRiccatiSolOn`) admit global solutions $P \succeq 0$ and $S \preceq 0$ on $[0, T]$.
2. The optimal feedback gain $L^{\mathrm{ol}}(t) = R(t)^{-1} B(t)^\top S(t)$ lies in
   $\mathcal{L}_M^2([0, T])$, its estimator covariance ODE admits a global solution
   $\Sigma_{\mathrm{opt}} \succeq 0$, the closed-loop statistical linearization system admits
   synchronized mean $(m^{\mathrm{ol}}, m^{\mathrm{ol}})$ and assembled covariance
   `assembledAugmentedCov (P t) (Sgm_opt t)`, and achieves
   `statLinApproxCost cost T m_ol u_ol L_ol P Sgm_opt = approxOptimalCost cost T m_ol u_ol C H P S`.
3. For **every** competing feedback gain $L \in \mathcal{L}_M^2([0, T])$ and any estimator/block
   covariance solutions $(\Sigma_L, \mathbf{P}_L)$ of the closed-loop statistical linearization
   system, the quadratic moment cost on the synchronized mean and blocks $(P_{11}, P_{22})$
   of $\mathbf{P}_L$ equals `statLinApproxCost cost T m_ol u_ol L P Sgm_L` and satisfies
   `approxOptimalCost cost T m_ol u_ol C H P S ≤ quadraticMomentCost ...`. -/
theorem statLin_feedback_minimization_along_openLoop
    (sde : PartiallyObservedSDE n m p k) (cost : QuadraticBolzaCost n m)
    {m₀ : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    {u_ol : ℝ → Fin m → ℝ} {m_ol : ℝ → Fin n → ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T) (hP₀ : P₀.PosSemidef)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : IsNominalMeanTrajOn sde m₀ u_ol T m_ol)
    (hA : IntegrableOn (linStateMat sde m_ol u_ol) (Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (linControlMat sde m_ol u_ol t)ᵀ))
    (hC : ContinuousOn (linObsMat sde m_ol) (Icc 0 T))
    (hH : ContinuousOn (linObsDiff sde m_ol) (Icc 0 T))
    (hH_inv : sde.IsInvertibleObsDiff)
    (hGG : IntegrableOn
      (fun t ↦ linStateDiff sde m_ol u_ol t * (linStateDiff sde m_ol u_ol t)ᵀ) (Icc 0 T) volume) :
    let A := linStateMat sde m_ol u_ol
    let B := linControlMat sde m_ol u_ol
    let C := linObsMat sde m_ol
    let G := linStateDiff sde m_ol u_ol
    let H := linObsDiff sde m_ol
    ∃ (P S Sgm_opt : ℝ → Matrix (Fin n) (Fin n) ℝ),
      IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
        (fun t ↦ G t * (G t)ᵀ) P₀ T P ∧
      IsControlRiccatiSolOn A (fun t ↦ B t * (cost.R t)⁻¹ * (B t)ᵀ) cost.Q cost.Q_ψ T S ∧
      (∀ t ∈ Icc 0 T, (P t).PosSemidef ∧ (-S t).PosSemidef) ∧
      MemGainL2 T (fun t ↦ optimalControlGain (cost.R t) (B t) (S t)) ∧
      IsForwardLyapunovSolOn
        (fun t ↦ A t + B t * optimalControlGain (cost.R t) (B t) (S t))
        (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm_opt ∧
      IsClosedLoopMeanSolOn sde m₀ m_ol u_ol
        (fun t ↦ optimalControlGain (cost.R t) (B t) (S t))
        (fun t ↦ kalmanGain (P t) (C t) (H t)) T m_ol m_ol ∧
      IsForwardLyapunovSolOn
        (fun t ↦ augmentedJacobianBlock (A t) (B t) (C t)
          (optimalControlGain (cost.R t) (B t) (S t)) (kalmanGain (P t) (C t) (H t)))
        (fun t ↦ augmentedNoiseCovBlock (G t) (kalmanGain (P t) (C t) (H t)) (H t))
        (assembledAugmentedCov P₀ 0) T (fun t ↦ assembledAugmentedCov (P t) (Sgm_opt t)) ∧
      statLinApproxCost cost T m_ol u_ol
          (fun t ↦ optimalControlGain (cost.R t) (B t) (S t)) P Sgm_opt =
        approxOptimalCost cost T m_ol u_ol C H P S ∧
      (∀ (L : ℝ → Matrix (Fin m) (Fin n) ℝ), MemGainL2 T L →
        ∀ (Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ)
          (bf_P : ℝ → Matrix (Fin (n + n)) (Fin (n + n)) ℝ),
          IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
            (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm_L →
          IsForwardLyapunovSolOn
            (fun t ↦ augmentedJacobianBlock (A t) (B t) (C t) (L t) (kalmanGain (P t) (C t) (H t)))
            (fun t ↦ augmentedNoiseCovBlock (G t) (kalmanGain (P t) (C t) (H t)) (H t))
            (assembledAugmentedCov P₀ 0) T bf_P →
          quadraticMomentCost cost T u_ol L m_ol m_ol m_ol
              (fun t ↦ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₁)
              (fun t ↦
                (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₂) =
            statLinApproxCost cost T m_ol u_ol L P Sgm_L ∧
          approxOptimalCost cost T m_ol u_ol C H P S ≤
            statLinApproxCost cost T m_ol u_ol L P Sgm_L) := by
  intro A B C G H
  have hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t) := fun t _ ↦ hH_inv t (m_ol t)
  obtain ⟨hΨ_cont, hΨ_psd⟩ := obsPrecision_cont_and_psd hC hH hH_unit
  have hGG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G t * (G t)ᵀ).PosSemidef :=
    Eventually.of_forall fun t ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (G t)
  obtain ⟨P, hP_sol, hP_psd⟩ := exists_isForwardRiccatiSolOn hT hA
    (hΨ_cont.integrableOn_compact isCompact_Icc) hGG hP₀ hΨ_psd hGG_psd
  have hR_inv_cont := continuousOn_R_inv hcost.1 fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
  have hΦ_int := integrableOn_B_R_inv_BT hB hR_inv_cont
  have hΦ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (B t * (cost.R t)⁻¹ * (B t)ᵀ).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hcost.2.2.2.2.1 t ht).inv.posSemidef.mul_mul_conjTranspose_same (B t)
  have hQ_psd_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), (cost.Q t).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hcost.2.2.2.2.2.1 t ht
  obtain ⟨S, hS_sol, hnegS_psd⟩ := exists_isControlRiccatiSolOn hT hA hΦ_int
    (hcost.2.1.integrableOn_compact isCompact_Icc) hcost.2.2.2.2.2.2 hΦ_psd hQ_psd_ae
  have hLol_l2 := memGainL2_optimalControlGain hR_inv_cont hB (hS_sol.continuousOn hT)
  have hBL_opt := integrableOn_B_mul_L hB hLol_l2
  have hP_cont := hP_sol.continuousOn hT
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  have hK_cont := continuousOn_matrix_mul_aux
    (continuousOn_matrix_mul_aux hP_cont hCT_cont) hHH_inv_cont
  have hΩ_sgm_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hK_cont hC) hP_cont
  obtain ⟨Sgm_opt, hSgm_opt_sol⟩ := exists_isForwardLyapunovSolOn
    (0 : Matrix (Fin n) (Fin n) ℝ) hT (hA.add hBL_opt)
    (hΩ_sgm_cont.integrableOn_compact isCompact_Icc)
  have hm_ol_cont := hm_ol.continuousOn hT
  have hGG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G t * (G t)ᵀ).IsSymm :=
    hGG_psd.mono fun _ ht ↦ ht.isHermitian.isSymm
  have hopt_eq := (statLinApproxCost_optimalControlGain_eq_approxOptimalCost hT hcost hu hm_ol_cont
    hA hB hC hH hH_unit hGG hGG_symm hP₀.isHermitian.isSymm hP_sol hS_sol hSgm_opt_sol).2
  have h_ass_opt := isForwardLyapunovSolOn_assembledAugmentedCov hT hA hBL_opt hC hH hH_unit hGG
    hP₀.isHermitian.isSymm hP_sol hSgm_opt_sol
  refine ⟨P, S, Sgm_opt, hP_sol, hS_sol, fun t ht ↦ ⟨hP_psd t ht, hnegS_psd t ht⟩,
    hLol_l2, hSgm_opt_sol, hm_ol.isClosedLoopMeanSolOn_self _ _, h_ass_opt, hopt_eq, ?_⟩
  intro L hL Sgm_L bf_P hSgm_L hbf_P
  have hBL := integrableOn_B_mul_L hB hL
  have hblocks := (augmentedCov_blocks_eq_of_isForwardLyapunovSolOn hT hA hBL hC hH hH_unit hGG
    hP₀ hP_sol hSgm_L hbf_P).2.1
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hqm_eq : quadraticMomentCost cost T u_ol L m_ol m_ol m_ol
      (fun t ↦ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₁)
      (fun t ↦ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₂) =
      statLinApproxCost cost T m_ol u_ol L P Sgm_L := by
    rw [statLinApproxCost_def, quadraticMomentCost_def, quadraticMomentCost_def,
      (hblocks T hT_mem).1]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    rw [(hblocks t ht).1, (hblocks t ht).2.2.2.1]
  refine ⟨hqm_eq, approxOptimalCost_le_statLinApproxCost hT hcost hu hm_ol_cont hA hB hC hH
    hH_unit hGG hGG_psd hP₀ hL hP_sol hS_sol hSgm_L⟩

/-- Bundle of regularity and Riccati data along an open-loop pair `(u_ol, m_ol)` on `[0, T]`, used
to state joint feedforward-feedback minimization cleanly across an arbitrary family of open-loop
controls. -/
structure AdmissibleStatLinOpenLoop (sde : PartiallyObservedSDE n m p k)
    (cost : QuadraticBolzaCost n m) (m₀ : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (u_ol : ℝ → Fin m → ℝ) (m_ol : ℝ → Fin n → ℝ)
    (P S : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop where
  mem_openLoop : MemOpenLoopL2 T u_ol
  nominal_traj : IsNominalMeanTrajOn sde m₀ u_ol T m_ol
  integrable_A : IntegrableOn (linStateMat sde m_ol u_ol) (Icc 0 T) volume
  memGainL2_BT : MemGainL2 T (fun t ↦ (linControlMat sde m_ol u_ol t)ᵀ)
  continuousOn_C : ContinuousOn (linObsMat sde m_ol) (Icc 0 T)
  continuousOn_H : ContinuousOn (linObsDiff sde m_ol) (Icc 0 T)
  integrable_GG : IntegrableOn
    (fun t ↦ linStateDiff sde m_ol u_ol t * (linStateDiff sde m_ol u_ol t)ᵀ) (Icc 0 T) volume
  filter_riccati : IsForwardRiccatiSolOn (linStateMat sde m_ol u_ol)
    (fun t ↦ (linObsMat sde m_ol t)ᵀ *
      (linObsDiff sde m_ol t * (linObsDiff sde m_ol t)ᵀ)⁻¹ * linObsMat sde m_ol t)
    (fun t ↦ linStateDiff sde m_ol u_ol t * (linStateDiff sde m_ol u_ol t)ᵀ) P₀ T P
  control_riccati : IsControlRiccatiSolOn (linStateMat sde m_ol u_ol)
    (fun t ↦ linControlMat sde m_ol u_ol t * (cost.R t)⁻¹ * (linControlMat sde m_ol u_ol t)ᵀ)
    cost.Q cost.Q_ψ T S

/-- **Global Joint Feedforward-Feedback Minimization (Main Theorem & Deterministic Optimal Control
Reduction):** if `(u_star, m_star, P_star, S_star)` minimizes the deterministic functional
`approxOptimalCost` over an indexed family `ι` of admissible open-loop trajectories, then the
associated pair `(u_star, L_star)` with $L_*(t) = R(t)^{-1} B_*(t)^\top S_*(t)$ globally minimizes
`statLinApproxCost` over all `(i : ι)` and all $L \in \mathcal{L}_M^2([0, T])$. -/
theorem statLin_global_joint_minimization {ι : Type*}
    (sde : PartiallyObservedSDE n m p k) (cost : QuadraticBolzaCost n m)
    {m₀ : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T) (hP₀ : P₀.PosSemidef)
    (hH_inv : sde.IsInvertibleObsDiff)
    {u_fam : ι → ℝ → Fin m → ℝ} {m_fam : ι → ℝ → Fin n → ℝ}
    {P_fam S_fam : ι → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : ∀ i : ι, AdmissibleStatLinOpenLoop sde cost m₀ P₀ T
      (u_fam i) (m_fam i) (P_fam i) (S_fam i))
    (i_star : ι)
    (hmin : ∀ i : ι,
      approxOptimalCost cost T (m_fam i_star) (u_fam i_star)
          (linObsMat sde (m_fam i_star)) (linObsDiff sde (m_fam i_star))
          (P_fam i_star) (S_fam i_star) ≤
        approxOptimalCost cost T (m_fam i) (u_fam i)
          (linObsMat sde (m_fam i)) (linObsDiff sde (m_fam i)) (P_fam i) (S_fam i)) :
    let B_star := linControlMat sde (m_fam i_star) (u_fam i_star)
    let L_star := fun t ↦ optimalControlGain (cost.R t) (B_star t) (S_fam i_star t)
    ∃ Sgm_star : ℝ → Matrix (Fin n) (Fin n) ℝ,
      MemGainL2 T L_star ∧
      IsForwardLyapunovSolOn
        (fun t ↦ linStateMat sde (m_fam i_star) (u_fam i_star) t + B_star t * L_star t)
        (fun t ↦ P_fam i_star t * (linObsMat sde (m_fam i_star) t)ᵀ *
          (linObsDiff sde (m_fam i_star) t * (linObsDiff sde (m_fam i_star) t)ᵀ)⁻¹ *
          linObsMat sde (m_fam i_star) t * P_fam i_star t) 0 T Sgm_star ∧
      statLinApproxCost cost T (m_fam i_star) (u_fam i_star) L_star (P_fam i_star) Sgm_star =
        approxOptimalCost cost T (m_fam i_star) (u_fam i_star)
          (linObsMat sde (m_fam i_star)) (linObsDiff sde (m_fam i_star))
          (P_fam i_star) (S_fam i_star) ∧
      ∀ (i : ι) (L : ℝ → Matrix (Fin m) (Fin n) ℝ), MemGainL2 T L →
        ∀ (Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ),
          IsForwardLyapunovSolOn
            (fun t ↦ linStateMat sde (m_fam i) (u_fam i) t +
              linControlMat sde (m_fam i) (u_fam i) t * L t)
            (fun t ↦ P_fam i t * (linObsMat sde (m_fam i) t)ᵀ *
              (linObsDiff sde (m_fam i) t * (linObsDiff sde (m_fam i) t)ᵀ)⁻¹ *
              linObsMat sde (m_fam i) t * P_fam i t) 0 T Sgm_L →
          statLinApproxCost cost T (m_fam i_star) (u_fam i_star) L_star (P_fam i_star) Sgm_star ≤
            statLinApproxCost cost T (m_fam i) (u_fam i) L (P_fam i) Sgm_L := by
  intro B_star L_star
  have hadm_s := hadm i_star
  have hH_unit_s : ∀ t ∈ Icc 0 T, IsUnit (linObsDiff sde (m_fam i_star) t) :=
    fun t _ ↦ hH_inv t (m_fam i_star t)
  have hR_inv_cont := continuousOn_R_inv hcost.1 fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
  have hL_star_l2 : MemGainL2 T L_star :=
    memGainL2_optimalControlGain hR_inv_cont hadm_s.memGainL2_BT
      (hadm_s.control_riccati.continuousOn hT)
  have hBL_s := integrableOn_B_mul_L hadm_s.memGainL2_BT hL_star_l2
  have hHH_inv_s := continuousOn_mul_transpose_inv hadm_s.continuousOn_H hH_unit_s
  have hK_s := continuousOn_matrix_mul_aux
    (continuousOn_matrix_mul_aux (hadm_s.filter_riccati.continuousOn hT)
      (continuousOn_matrix_transpose_aux hadm_s.continuousOn_C)) hHH_inv_s
  have hΩ_s := continuousOn_matrix_mul_aux
    (continuousOn_matrix_mul_aux hK_s hadm_s.continuousOn_C)
    (hadm_s.filter_riccati.continuousOn hT)
  obtain ⟨Sgm_star, hSgm_star⟩ := exists_isForwardLyapunovSolOn 0 hT
    (hadm_s.integrable_A.add hBL_s) (hΩ_s.integrableOn_compact isCompact_Icc)
  have hGG_symm_s : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (linStateDiff sde (m_fam i_star) (u_fam i_star) t *
        (linStateDiff sde (m_fam i_star) (u_fam i_star) t)ᵀ).IsSymm :=
    Eventually.of_forall fun t ↦ by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have heq_star := (statLinApproxCost_optimalControlGain_eq_approxOptimalCost hT hcost
    hadm_s.mem_openLoop (hadm_s.nominal_traj.continuousOn hT) hadm_s.integrable_A
    hadm_s.memGainL2_BT hadm_s.continuousOn_C hadm_s.continuousOn_H hH_unit_s
    hadm_s.integrable_GG hGG_symm_s hP₀.isHermitian.isSymm
    hadm_s.filter_riccati hadm_s.control_riccati hSgm_star).2
  refine ⟨Sgm_star, hL_star_l2, hSgm_star, heq_star, fun i L hL Sgm_L hSgm_L ↦ ?_⟩
  have hadm_i := hadm i
  have hfib := approxOptimalCost_le_statLinApproxCost hT hcost
    hadm_i.mem_openLoop (hadm_i.nominal_traj.continuousOn hT) hadm_i.integrable_A
    hadm_i.memGainL2_BT hadm_i.continuousOn_C hadm_i.continuousOn_H
    (fun t _ ↦ hH_inv t (m_fam i t)) hadm_i.integrable_GG
    (ae_posSemidef_self_mul_transpose (linStateDiff sde (m_fam i) (u_fam i)) T) hP₀ hL
    hadm_i.filter_riccati hadm_i.control_riccati hSgm_L
  linarith [hmin i]

/-- **Infimum reduction identity:** for any nonempty family `ι` of admissible open-loop trajectories
whose deterministic reduced costs `approxOptimalCost` are bounded below, the joint infimum of
`statLinApproxCost` over `(i, L)` equals the deterministic infimum of `approxOptimalCost` over
`i`. -/
theorem csInf_statLinApproxCost_eq_csInf_approxOptimalCost {ι : Type*} [Nonempty ι]
    (sde : PartiallyObservedSDE n m p k) (cost : QuadraticBolzaCost n m)
    {m₀ : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T) (hP₀ : P₀.PosSemidef)
    (hH_inv : sde.IsInvertibleObsDiff)
    {u_fam : ι → ℝ → Fin m → ℝ} {m_fam : ι → ℝ → Fin n → ℝ}
    {P_fam S_fam : ι → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : ∀ i : ι, AdmissibleStatLinOpenLoop sde cost m₀ P₀ T
      (u_fam i) (m_fam i) (P_fam i) (S_fam i))
    (hbdd : BddBelow (Set.range fun i : ι ↦
      approxOptimalCost cost T (m_fam i) (u_fam i)
        (linObsMat sde (m_fam i)) (linObsDiff sde (m_fam i)) (P_fam i) (S_fam i))) :
    sInf {v : ℝ | ∃ (i : ι) (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
        (Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ),
      MemGainL2 T L ∧
      IsForwardLyapunovSolOn
        (fun t ↦ linStateMat sde (m_fam i) (u_fam i) t +
          linControlMat sde (m_fam i) (u_fam i) t * L t)
        (fun t ↦ P_fam i t * (linObsMat sde (m_fam i) t)ᵀ *
          (linObsDiff sde (m_fam i) t * (linObsDiff sde (m_fam i) t)ᵀ)⁻¹ *
          linObsMat sde (m_fam i) t * P_fam i t) 0 T Sgm_L ∧
      v = statLinApproxCost cost T (m_fam i) (u_fam i) L (P_fam i) Sgm_L} =
    sInf (Set.range fun i : ι ↦
      approxOptimalCost cost T (m_fam i) (u_fam i)
        (linObsMat sde (m_fam i)) (linObsDiff sde (m_fam i)) (P_fam i) (S_fam i)) := by
  let S_det := Set.range fun i : ι ↦
    approxOptimalCost cost T (m_fam i) (u_fam i)
      (linObsMat sde (m_fam i)) (linObsDiff sde (m_fam i)) (P_fam i) (S_fam i)
  let S_joint := {v : ℝ | ∃ (i : ι) (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
      (Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ),
    MemGainL2 T L ∧
    IsForwardLyapunovSolOn
      (fun t ↦ linStateMat sde (m_fam i) (u_fam i) t +
        linControlMat sde (m_fam i) (u_fam i) t * L t)
      (fun t ↦ P_fam i t * (linObsMat sde (m_fam i) t)ᵀ *
        (linObsDiff sde (m_fam i) t * (linObsDiff sde (m_fam i) t)ᵀ)⁻¹ *
        linObsMat sde (m_fam i) t * P_fam i t) 0 T Sgm_L ∧
    v = statLinApproxCost cost T (m_fam i) (u_fam i) L (P_fam i) Sgm_L}
  have hsub_set : S_det ⊆ S_joint := by
    rintro v ⟨i, rfl⟩
    have hi := hadm i
    have hH_unit : ∀ t ∈ Icc 0 T, IsUnit (linObsDiff sde (m_fam i) t) :=
      fun t _ ↦ hH_inv t (m_fam i t)
    have hR_inv_cont := continuousOn_R_inv hcost.1 fun t ht ↦ (hcost.2.2.2.2.1 t ht).isUnit
    let L_i := fun t ↦ optimalControlGain (cost.R t)
      (linControlMat sde (m_fam i) (u_fam i) t) (S_fam i t)
    have hL_i : MemGainL2 T L_i :=
      memGainL2_optimalControlGain hR_inv_cont hi.memGainL2_BT (hi.control_riccati.continuousOn hT)
    have hBL_i := integrableOn_B_mul_L hi.memGainL2_BT hL_i
    have hHH_inv := continuousOn_mul_transpose_inv hi.continuousOn_H hH_unit
    have hK_i := continuousOn_matrix_mul_aux
      (continuousOn_matrix_mul_aux (hi.filter_riccati.continuousOn hT)
        (continuousOn_matrix_transpose_aux hi.continuousOn_C)) hHH_inv
    have hΩ_i := continuousOn_matrix_mul_aux
      (continuousOn_matrix_mul_aux hK_i hi.continuousOn_C) (hi.filter_riccati.continuousOn hT)
    obtain ⟨Sgm_i, hSgm_i⟩ := exists_isForwardLyapunovSolOn 0 hT
      (hi.integrable_A.add hBL_i) (hΩ_i.integrableOn_compact isCompact_Icc)
    have hGG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (linStateDiff sde (m_fam i) (u_fam i) t *
          (linStateDiff sde (m_fam i) (u_fam i) t)ᵀ).IsSymm :=
      Eventually.of_forall fun t ↦ by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    have heq := (statLinApproxCost_optimalControlGain_eq_approxOptimalCost hT hcost
      hi.mem_openLoop (hi.nominal_traj.continuousOn hT) hi.integrable_A hi.memGainL2_BT
      hi.continuousOn_C hi.continuousOn_H hH_unit hi.integrable_GG hGG_symm
      hP₀.isHermitian.isSymm hi.filter_riccati hi.control_riccati hSgm_i).2
    exact ⟨i, L_i, Sgm_i, hL_i, hSgm_i, heq.symm⟩
  have hdet_ne : S_det.Nonempty := Set.range_nonempty _
  have hjoint_ne : S_joint.Nonempty := hdet_ne.mono hsub_set
  obtain ⟨b, hb⟩ := hbdd
  have hjoint_lb : ∀ v ∈ S_joint, sInf S_det ≤ v := by
    rintro v ⟨i, L, Sgm_L, hL, hSgm_L, rfl⟩
    have hi := hadm i
    have hfib := approxOptimalCost_le_statLinApproxCost hT hcost
      hi.mem_openLoop (hi.nominal_traj.continuousOn hT) hi.integrable_A hi.memGainL2_BT
      hi.continuousOn_C hi.continuousOn_H (fun t _ ↦ hH_inv t (m_fam i t))
      hi.integrable_GG
      (ae_posSemidef_self_mul_transpose (linStateDiff sde (m_fam i) (u_fam i)) T)
      hP₀ hL hi.filter_riccati hi.control_riccati hSgm_L
    exact (csInf_le ⟨b, hb⟩ (Set.mem_range_self i)).trans hfib
  have hjoint_bdd : BddBelow S_joint := ⟨sInf S_det, hjoint_lb⟩
  exact le_antisymm (csInf_le_csInf hjoint_bdd hdet_ne hsub_set) (le_csInf hjoint_ne hjoint_lb)

/-- **Unconditional infimum reduction in the homogeneous quadratic case ($q = 0$, $r = 0$,
$q_\psi = 0$):** boundedness below holds automatically by `0 ≤ approxOptimalCost`. -/
theorem csInf_statLinApproxCost_eq_of_homogeneous {ι : Type*} [Nonempty ι]
    (sde : PartiallyObservedSDE n m p k) (cost : QuadraticBolzaCost n m)
    {m₀ : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hq : cost.q = 0) (hr : cost.r = 0) (hq_ψ : cost.q_ψ = 0)
    (hP₀ : P₀.PosSemidef) (hH_inv : sde.IsInvertibleObsDiff)
    {u_fam : ι → ℝ → Fin m → ℝ} {m_fam : ι → ℝ → Fin n → ℝ}
    {P_fam S_fam : ι → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : ∀ i : ι, AdmissibleStatLinOpenLoop sde cost m₀ P₀ T
      (u_fam i) (m_fam i) (P_fam i) (S_fam i)) :
    sInf {v : ℝ | ∃ (i : ι) (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
        (Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ),
      MemGainL2 T L ∧
      IsForwardLyapunovSolOn
        (fun t ↦ linStateMat sde (m_fam i) (u_fam i) t +
          linControlMat sde (m_fam i) (u_fam i) t * L t)
        (fun t ↦ P_fam i t * (linObsMat sde (m_fam i) t)ᵀ *
          (linObsDiff sde (m_fam i) t * (linObsDiff sde (m_fam i) t)ᵀ)⁻¹ *
          linObsMat sde (m_fam i) t * P_fam i t) 0 T Sgm_L ∧
      v = statLinApproxCost cost T (m_fam i) (u_fam i) L (P_fam i) Sgm_L} =
    sInf (Set.range fun i : ι ↦
      approxOptimalCost cost T (m_fam i) (u_fam i)
        (linObsMat sde (m_fam i)) (linObsDiff sde (m_fam i)) (P_fam i) (S_fam i)) := by
  refine csInf_statLinApproxCost_eq_csInf_approxOptimalCost sde cost hT hcost hP₀ hH_inv hadm
    ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hi := hadm i
  exact approxOptimalCost_nonneg_of_homogeneous hT hcost hq hr hq_ψ hi.integrable_A
    hi.memGainL2_BT hi.continuousOn_C hi.continuousOn_H (fun t _ ↦ hH_inv t (m_fam i t))
    hi.integrable_GG
    (ae_posSemidef_self_mul_transpose (linStateDiff sde (m_fam i) (u_fam i)) T)
    hP₀ hi.filter_riccati hi.control_riccati

end MainOptimizationTheorems

/-! ### 3. Non-Degenerate 2D Nonlinear Partially Observed Benchmark -/

section NonlinearBenchmarkInstantiation

/-- Concrete genuinely nonlinear 2D partially observed controlled SDE with bounded-derivative
sinusoidal nonlinearities in both state and observation drifts:
$$f(t, x, u)_i = -x_i + \sin(x_i) + u_i, \qquad g(t, x)_i = x_i + \tfrac{1}{2}\sin(x_i),
  \qquad G = I_2, \qquad H = I_2.$$ -/
def nonlinearStatLinSDE : PartiallyObservedSDE 2 2 2 2 where
  drift := fun _ x u i ↦ -x i + Real.sin (x i) + u i
  diff := fun _ _ _ ↦ 1
  obsDrift := fun _ x i ↦ x i + (1 / 2 : ℝ) * Real.sin (x i)
  obsDiff := fun _ _ ↦ 1

/-- Homogeneous regular quadratic Bolza cost on $(\mathbb{R}^2, \mathbb{R}^2)$ with $R = I_2$,
$Q = I_2$, $Q_\psi = I_2$, and zero linear weights. -/
def nonlinearStatLinCost : QuadraticBolzaCost 2 2 where
  R := fun _ ↦ 1
  Q := fun _ ↦ 1
  q := 0
  r := 0
  Q_ψ := 1
  q_ψ := 0

private lemma hasFDerivAt_nonlinear_obs_zero :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ nonlinearStatLinSDE.obsDrift 0 z)
      ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hproj := hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin 2 → ℝ)
  have hsin := (Real.hasDerivAt_sin 0).hasFDerivAt.comp (0 : Fin 2 → ℝ) hproj
  have hsum := hproj.add (hsin.const_smul (1 / 2 : ℝ))
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_id', id_eq, Real.cos_zero, smul_eq_mul]
  ring

/-- **Joint non-vacuity of the main theorem on a genuinely nonlinear 2D partially observed SDE:**
on `[0, 1]` with initial mean $m_0 = 0$, positive definite initial covariance $P_0 = I_2$, and zero
open-loop baseline $u^{\mathrm{ol}} = 0$, the nonlinear system `nonlinearStatLinSDE` (whose state
and observation drifts are non-affine due to $\sin(x_i)$) and `nonlinearStatLinCost` satisfy all
hypotheses of `AdmissibleStatLinOpenLoop` and `statLin_feedback_minimization_along_openLoop`. -/
theorem exists_nonlinear_statLin_benchmark_fin_two :
    (∃ x : Fin 2 → ℝ,
      nonlinearStatLinSDE.drift 0 ((2 : ℝ) • x) 0 ≠
        (2 : ℝ) • nonlinearStatLinSDE.drift 0 x 0) ∧
    nonlinearStatLinSDE.IsInvertibleObsDiff ∧
    nonlinearStatLinCost.IsRegularOn 1 ∧
    ∃ (P S Sgm_opt : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      AdmissibleStatLinOpenLoop nonlinearStatLinSDE nonlinearStatLinCost 0 1 1 0 0 P S ∧
      statLinApproxCost nonlinearStatLinCost 1 0 0
          (fun t ↦ optimalControlGain (nonlinearStatLinCost.R t)
            (linControlMat nonlinearStatLinSDE 0 0 t) (S t)) P Sgm_opt =
        approxOptimalCost nonlinearStatLinCost 1 0 0
          (linObsMat nonlinearStatLinSDE 0) (linObsDiff nonlinearStatLinSDE 0) P S ∧
      0 ≤ approxOptimalCost nonlinearStatLinCost 1 0 0
        (linObsMat nonlinearStatLinSDE 0) (linObsDiff nonlinearStatLinSDE 0) P S := by
  have hnonlin : ∃ x : Fin 2 → ℝ,
      nonlinearStatLinSDE.drift 0 ((2 : ℝ) • x) 0 ≠
        (2 : ℝ) • nonlinearStatLinSDE.drift 0 x 0 := by
    refine ⟨fun _ ↦ Real.pi / 2, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [nonlinearStatLinSDE, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero] at h0
    have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [h2pi, Real.sin_pi, Real.sin_pi_div_two] at h0
    linarith
  have hH_inv : nonlinearStatLinSDE.IsInvertibleObsDiff := fun _ _ ↦ isUnit_one
  have hcost_reg : nonlinearStatLinCost.IsRegularOn 1 := by
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ Matrix.PosDef.one, fun _ _ ↦ Matrix.PosDef.one.posSemidef,
      Matrix.PosDef.one.posSemidef⟩
  have hT01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hm_ol : IsNominalMeanTrajOn nonlinearStatLinSDE 0 0 1 0 := by
    rw [isNominalMeanTrajOn_iff]
    have hac0 : AbsolutelyContinuousOnInterval (0 : ℝ → Fin 2 → ℝ) 0 1 :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT01 (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) (Icc 0 1) volume)).mpr
        fun _ _ ↦ by simp).1
    refine ⟨hac0, rfl, fun t _ ↦ ?_⟩
    have h0 : ∀ s : ℝ, nonlinearStatLinSDE.drift s 0 0 = 0 := fun s ↦ by
      ext i; simp [nonlinearStatLinSDE]
    simp [h0]
  have hA_eq : linStateMat nonlinearStatLinSDE 0 0 = fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext t i j
    have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ nonlinearStatLinSDE.drift t x 0)
        (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
      refine hasFDerivAt_pi'' fun r ↦ ?_
      have hproj := hasFDerivAt_apply (𝕜 := ℝ) r (0 : Fin 2 → ℝ)
      have hsin := (Real.hasDerivAt_sin 0).hasFDerivAt.comp (0 : Fin 2 → ℝ) hproj
      have hsum := (hproj.neg.add hsin).add (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Fin 2 → ℝ))
      refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [Real.cos_zero]
    have hcol := congrFun (linStateMat_mulVec_of_hasFDerivAt
      nonlinearStatLinSDE 0 0 t hf (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, zero_apply, Pi.zero_apply,
      Matrix.zero_apply] using hcol
  have hB_eq : linControlMat nonlinearStatLinSDE 0 0 = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext t i j
    have hf : HasFDerivAt (fun u : Fin 2 → ℝ ↦ nonlinearStatLinSDE.drift t 0 u)
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
      have hid := hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 2 → ℝ)
      refine hid.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      ext r; simp [nonlinearStatLinSDE]
    have hcol := congrFun (linControlMat_mulVec_of_hasFDerivAt
      nonlinearStatLinSDE 0 0 t hf (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, ContinuousLinearMap.coe_id', id_eq]
      at hcol
    rw [hcol, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hC_eq : linObsMat nonlinearStatLinSDE 0 =
      fun _ ↦ ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext t i j
    have hf := hasFDerivAt_nonlinear_obs_zero
    have hcol := congrFun (linObsMat_mulVec_of_hasFDerivAt
      nonlinearStatLinSDE 0 t hf (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_id', id_eq, smul_eq_mul] at hcol
    rw [hcol, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hA_int : IntegrableOn (linStateMat nonlinearStatLinSDE 0 0) (Icc 0 1) volume := by
    rw [hA_eq]; exact integrableOn_zero
  have hB_l2 : MemGainL2 1 (fun t ↦ (linControlMat nonlinearStatLinSDE 0 0 t)ᵀ) := by
    rw [hB_eq, memGainL2_iff]
    intro i j; simp only [transpose_one]; exact memLp_const _
  have hC_cont : ContinuousOn (linObsMat nonlinearStatLinSDE 0) (Icc 0 1) := by
    rw [hC_eq]; exact continuousOn_const
  have hH_cont : ContinuousOn (linObsDiff nonlinearStatLinSDE 0) (Icc 0 1) := continuousOn_const
  have hGG_cont : ContinuousOn
      (fun t ↦ linStateDiff nonlinearStatLinSDE 0 0 t *
        (linStateDiff nonlinearStatLinSDE 0 0 t)ᵀ) (Icc 0 1) :=
    continuousOn_matrix_mul_aux continuousOn_const
      (continuousOn_matrix_transpose_aux continuousOn_const)
  have hGG_int : IntegrableOn
      (fun t ↦ linStateDiff nonlinearStatLinSDE 0 0 t *
        (linStateDiff nonlinearStatLinSDE 0 0 t)ᵀ) (Icc 0 1) volume :=
    hGG_cont.integrableOn_compact isCompact_Icc
  have hu_l2 : MemOpenLoopL2 1 (0 : ℝ → Fin 2 → ℝ) := fun _ ↦ memLp_const 0
  have hP₀_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  obtain ⟨P, S, Sgm_opt, hP, hS, -, -, -, -, -, hopt_eq, -⟩ :=
    statLin_feedback_minimization_along_openLoop nonlinearStatLinSDE nonlinearStatLinCost
      hT01 hcost_reg hP₀_psd hu_l2 hm_ol hA_int hB_l2 hC_cont hH_cont hH_inv hGG_int
  have hadm : AdmissibleStatLinOpenLoop nonlinearStatLinSDE nonlinearStatLinCost 0 1 1 0 0 P S :=
    ⟨hu_l2, hm_ol, hA_int, hB_l2, hC_cont, hH_cont, hGG_int, hP, hS⟩
  have hGG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      (linStateDiff nonlinearStatLinSDE 0 0 t *
        (linStateDiff nonlinearStatLinSDE 0 0 t)ᵀ).PosSemidef :=
    Eventually.of_forall fun t ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (linStateDiff nonlinearStatLinSDE 0 0 t)
  have hnonneg := approxOptimalCost_nonneg_of_homogeneous (m_ol := 0) (u_ol := 0)
    hT01 hcost_reg rfl rfl rfl hA_int hB_l2 hC_cont hH_cont (fun t _ ↦ hH_inv t 0)
    hGG_int hGG_psd hP₀_psd hP hS
  exact ⟨hnonlin, hH_inv, hcost_reg, P, S, Sgm_opt, hadm, hopt_eq, hnonneg⟩

end NonlinearBenchmarkInstantiation

end Papers.arxiv_2603_04994
