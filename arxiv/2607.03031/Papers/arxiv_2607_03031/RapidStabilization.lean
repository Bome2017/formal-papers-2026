module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LowFrequencyEstimates
public import Papers.arxiv_2607_03031.LinearHeat
public import Papers.arxiv_2607_03031.WellPosednessL2
public import Papers.arxiv_2607_03031.WellPosednessL2Existence
public import Papers.arxiv_2607_03031.WellPosednessH1
public import Papers.arxiv_2607_03031.WellPosednessH1Strong
public import Papers.arxiv_2607_03031.ModalODEs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Rapid Boundary Stabilization for the Allen–Cahn Equation

This module formalizes Section 4 (Steps 1–3), Theorem 1.1, and
Remark 4.1 of the paper under standard Lean axioms:

1. **Agmon–cubic $L^2$ bound** (`norm_cubicNemytskiiL2_shifted_sq_le`):
   `‖(\mathcal{D} a + w)^3‖_{L^2(0,1)}^2 ≤ 32 (a^2 + ‖w_x‖_{L^2}^2) (a^2 + ‖w‖_{L^2}^2)^2`
   for every `w ∈ H^1_0(0, 1)` and `a ∈ ℝ`.
2. **Step 1: Frequency Lyapunov dissipation and a priori rapid decay**
   (`exists_frequencyLyapunov_dissipation`, `exists_controlledStrongSol_apriori_decay`):
   explicit exponential-in-`√λ ln λ` weights `(γ, α)` yielding the differential inequality
   `V'(t) + 2 λ V(t) ≤ (-1/2 + 32 α (a^2 + ‖w‖_{L^2}^2)^2) (a^2 + ‖w_x‖_{L^2}^2)`
   along strong solutions, and a shortest-time (`sInf`) continuity bootstrap proving
   `‖(w(t), a(t))‖_{\mathcal{H}} ≤ κ` and `O(M₀ e^{-λ(t-s)})` rapid decay on `[s, s + T_H)`.
3. **Step 2: Global $H^1$ continuation**
   (`eq_top_of_maximal_controlledStrongSolOn_bounded_stateSpaceH`,
   `exists_global_controlledStrongSol_of_compatible`):
   a Duhamel $H^1_0$ bound on `[t₀, t_*]` linear in `‖(w, a)‖_{\mathcal{H}^1}` rules out finite-time
   blow-up of maximal strong solutions whenever `‖(w(t), a(t))‖_{\mathcal{H}}` stays bounded,
   extending strong solutions to `[s, +∞)`.
4. **Step 3: Quantitative rapid stabilization in $\mathcal{H}$**
   (`modalFeedbackLaw_quantitative_stabilization`, `exists_quantitative_rapid_stabilization`,
   `exists_quantitative_rapid_stabilization_rpow`):
   local $L^2$ mild existence/regularization to an $H^1_0$-compatible point
   `T̃ ∈ (s, s + min T₁ λ^{-1/2})`, concatenation with the global strong solution on `[T̃, +∞)`,
   global uniqueness, Theorem 1.1 with factor `exp(D √λ ln λ)`, and Remark 4.1 with sub-exponential
   factor `exp(D_p λ^{p/(p+1)})` for any `p > 1`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 4, Step 1 (`\eqref{AG610}`–`\eqref{y-est-l222}`):
  `norm_cubicNemytskiiL2_shifted_sq_le`, `exists_frequencyLyapunov_dissipation`,
  `exists_controlledStrongSol_apriori_decay`.
- Section 4, Step 2 (`T_H = +∞` continuation):
  `eq_top_of_maximal_controlledStrongSolOn_bounded_stateSpaceH`,
  `exists_global_controlledStrongSol_of_compatible`.
- Section 4, Step 3 & Section 1.1:
  `modalFeedbackLaw_quantitative_stabilization`, `exists_quantitative_rapid_stabilization`,
  `exists_quantitative_rapid_stabilization_rpow`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Agmon–Cubic $L^2$ Estimate -/

private lemma norm_gradient_boundaryProfileH1_sq_le :
    ‖TauCeti.W1p.gradient boundaryProfileH1‖ ^ 2 ≤ (5 / 2 : ℝ) := by
  have hval_ae : (TauCeti.W1p.value boundaryProfileH1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      boundaryProfileFun := by
    rw [value_boundaryProfileH1, boundaryProfileL2_def]
    exact memLp_boundaryProfileFun.coeFn_toLp
  have hgrad_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn zero_lt_one boundaryProfileH1
    contDiff_boundaryProfileFun.continuous.continuousOn hval_ae
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpt : ∀ x : ℝ, (deriv boundaryProfileFun x) ^ 2 ≤ (5 / 2 : ℝ) := fun x ↦ by
    rw [(hasDerivAt_boundaryProfileFun x).deriv, mul_pow, neg_sq,
      show (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 by ring]
    have hsin2 : Real.sin (Real.pi / 2 * x) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [Real.abs_sin_le_one (Real.pi / 2 * x),
        abs_nonneg (Real.sin (Real.pi / 2 * x))]
    nlinarith [sq_nonneg Real.pi]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h_le_int : ∫ x in Ioo (0 : ℝ) 1,
      ⟪(TauCeti.W1p.gradient boundaryProfileH1 : ℝ → ℝ) x,
        (TauCeti.W1p.gradient boundaryProfileH1 : ℝ → ℝ) x⟫_ℝ ≤
      ∫ _x in Ioo (0 : ℝ) 1, (5 / 2 : ℝ) := by
    have hi_lhs : Integrable (fun x ↦
        ⟪(TauCeti.W1p.gradient boundaryProfileH1 : ℝ → ℝ) x,
          (TauCeti.W1p.gradient boundaryProfileH1 : ℝ → ℝ) x⟫_ℝ)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((Lp.memLp (TauCeti.W1p.gradient boundaryProfileH1)).integrable_sq).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq])
    have hi_rhs : Integrable (fun _ : ℝ ↦ (5 / 2 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      exact integrable_const _
    refine integral_mono_ae hi_lhs hi_rhs ?_
    filter_upwards [hgrad_ae] with x hx
    rw [RCLike.inner_apply, conj_trivial, ← hx, ← sq]
    exact hpt x
  refine h_le_int.trans_eq ?_
  rw [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]

/-- **Agmon–cubic `L^2` bound (Section 4 Step 1, `\eqref{AG610}`–line 437)**:
`‖(\mathcal{D} a + w)^3‖_{L^2(0,1)}^2 ≤ 32 (a^2 + ‖w_x‖_{L^2}^2) (a^2 + ‖w‖_{L^2}^2)^2`
for every `w ∈ H^1_0(0, 1)` and `a ∈ ℝ`. -/
theorem norm_cubicNemytskiiL2_shifted_sq_le (w : UnitIntervalH10) (a : ℝ) :
    ‖cubicNemytskiiL2 (boundaryLiftOp a + TauCeti.W1p.value (w : UnitIntervalH1))‖ ^ 2 ≤
      32 * (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) *
        (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) ^ 2 := by
  let φ : UnitIntervalH1 := a • boundaryProfileH1 + (w : UnitIntervalH1)
  have hφ_val : TauCeti.W1p.value φ =
      boundaryLiftOp a + TauCeti.W1p.value (w : UnitIntervalH1) := by
    dsimp only [φ]
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, value_boundaryProfileH1, boundaryLiftOp_apply]
  have hφ_tr : (TauCeti.W1p.intervalTraceL zero_lt_one φ).2 = 0 := by
    dsimp only [φ]
    rw [map_add, map_smul, intervalTraceL_boundaryProfileH1, intervalTraceL_unitIntervalH10_eq_zero]
    simp
  let M : ℝ := Real.sqrt (2 * ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.gradient φ‖)
  have hM_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.value φ x| ≤ M := by
    filter_upwards [agmon_unitInterval_of_trace_one_zero φ hφ_tr] with x hx
    exact Real.le_sqrt_of_sq_le hx
  have hcubic_lin : ‖cubicNemytskiiL2 (TauCeti.W1p.value φ)‖ ≤ M ^ 2 * ‖TauCeti.W1p.value φ‖ :=
    norm_cubicNemytskiiL2_le_of_ae_abs_le hM_ae
  have hM_sq : M ^ 2 = 2 * ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.gradient φ‖ :=
    Real.sq_sqrt (by positivity)
  have hcubic_sq : ‖cubicNemytskiiL2 (TauCeti.W1p.value φ)‖ ^ 2 ≤
      4 * ‖TauCeti.W1p.gradient φ‖ ^ 2 * ‖TauCeti.W1p.value φ‖ ^ 4 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hcubic_lin 2
    rw [mul_pow, hM_sq] at hpow
    nlinarith [sq_nonneg ‖TauCeti.W1p.value φ‖, sq_nonneg ‖TauCeti.W1p.gradient φ‖]
  have hval_sq : ‖TauCeti.W1p.value φ‖ ^ 2 ≤
      (3 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) := by
    have htri : ‖TauCeti.W1p.value φ‖ ≤
        |a| / Real.sqrt 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ := by
      rw [hφ_val]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_boundaryLiftOp_apply]
    have htri_sq : ‖TauCeti.W1p.value φ‖ ^ 2 ≤
        (|a| / Real.sqrt 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (|a| / Real.sqrt 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖) ^ 2 ≤
        (3 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hdiv : (|a| / Real.sqrt 2) ^ 2 = a ^ 2 / 2 := by rw [div_pow, sq_abs, hsq2]
      have hs := sq_nonneg (|a| - ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ / Real.sqrt 2)
      rw [sub_sq, sq_abs, div_pow, hsq2] at hs
      have hrew : 2 * (|a| / Real.sqrt 2) * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ =
          2 * |a| * (‖TauCeti.W1p.value (w : UnitIntervalH1)‖ / Real.sqrt 2) := by ring
      rw [add_sq, hdiv, hrew]; linarith
    exact htri_sq.trans hcs
  have hval_fourth : ‖TauCeti.W1p.value φ‖ ^ 4 ≤
      (9 / 4 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) ^ 2 := by
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hval_sq 2; rw [← pow_mul] at hpow; linarith [hpow]
  have hgrad_sq : ‖TauCeti.W1p.gradient φ‖ ^ 2 ≤
      (7 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) := by
    have hgrad_eq : TauCeti.W1p.gradient φ =
        a • TauCeti.W1p.gradient boundaryProfileH1 + TauCeti.W1p.gradient (w : UnitIntervalH1) := by
      dsimp only [φ]
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    have htri : ‖TauCeti.W1p.gradient φ‖ ≤
        |a| * ‖TauCeti.W1p.gradient boundaryProfileH1‖ +
          ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ := by
      rw [hgrad_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_eq_abs]
    have htri_sq : ‖TauCeti.W1p.gradient φ‖ ^ 2 ≤
        (|a| * ‖TauCeti.W1p.gradient boundaryProfileH1‖ +
          ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (|a| * ‖TauCeti.W1p.gradient boundaryProfileH1‖ +
          ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖) ^ 2 ≤
        (‖TauCeti.W1p.gradient boundaryProfileH1‖ ^ 2 + 1) *
          (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) := by
      have hs := sq_nonneg (|a| - ‖TauCeti.W1p.gradient boundaryProfileH1‖ *
        ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖)
      nlinarith [sq_abs a]
    have hpsi := norm_gradient_boundaryProfileH1_sq_le
    have hle : (‖TauCeti.W1p.gradient boundaryProfileH1‖ ^ 2 + 1) *
          (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) ≤
        (7 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact htri_sq.trans (hcs.trans hle)
  rw [← hφ_val]
  calc ‖cubicNemytskiiL2 (TauCeti.W1p.value φ)‖ ^ 2
      ≤ 4 * ‖TauCeti.W1p.gradient φ‖ ^ 2 * ‖TauCeti.W1p.value φ‖ ^ 4 := hcubic_sq
    _ ≤ 4 * ((7 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2)) *
          ((9 / 4 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgrad_sq (by norm_num)) hval_fourth
          (by positivity) (by positivity)
    _ ≤ 32 * (a ^ 2 + ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2) *
          (a ^ 2 + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖,
          sq_nonneg ‖TauCeti.W1p.value (w : UnitIntervalH1)‖]

/-! ### Section 2: Step 1 — Frequency Lyapunov Dissipation and A Priori Rapid Decay -/

private lemma one_lt_log_of_two_pi_sq_lt {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    1 < Real.log lam := by
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by nlinarith [Real.pi_gt_three])

private lemma lam_le_exp_sqrt_mul_log {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    lam ≤ Real.exp (Real.sqrt lam * Real.log lam) := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
  have hsqrt_ge : 1 ≤ Real.sqrt lam := by
    nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
  calc lam = Real.exp (Real.log lam) := (Real.exp_log hlam_pos).symm
    _ ≤ Real.exp (Real.sqrt lam * Real.log lam) := Real.exp_le_exp.mpr (by nlinarith)

private lemma sqrt_mul_log_pos {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    0 < Real.sqrt lam * Real.log lam := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  exact mul_pos (Real.sqrt_pos.mpr hlam_pos) (zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam))

private lemma modalInputCoeff_tail_summable_and_bound (N : ℕ) :
    Summable (fun k : ℕ ↦ modalInputCoeff (N + k) ^ 2) ∧
      0 < ∑' k : ℕ, modalInputCoeff (N + k) ^ 2 ∧
      ∑' k : ℕ, modalInputCoeff (N + k) ^ 2 ≤ 1 / 2 := by
  have hparseval := norm_sq_eq_lowFreq_sum_add_highFreq_tsum N boundaryProfileL2
  have hsum : Summable (fun k : ℕ ↦ modalInputCoeff (N + k) ^ 2) :=
    ((summable_nat_add_iff N).mpr hparseval.1).congr fun k ↦ by
      rw [modalInputCoeff_def, neg_sq, add_comm k N]
  have htsum_eq : ∑' k : ℕ, modalInputCoeff (N + k) ^ 2 =
      ∑' k : ℕ, ⟪boundaryProfileL2, dirichletSineL2 (N + k)⟫_ℝ ^ 2 :=
    tsum_congr fun k ↦ by rw [modalInputCoeff_def, neg_sq]
  have hpos : 0 < ∑' k : ℕ, modalInputCoeff (N + k) ^ 2 :=
    (sq_pos_of_ne_zero (modalInputCoeff_ne_zero N)).trans_le (hsum.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  have hle : ∑' k : ℕ, modalInputCoeff (N + k) ^ 2 ≤ 1 / 2 := by
    rw [htsum_eq]
    have hfin : 0 ≤ ∑ j : Fin N, ⟪boundaryProfileL2, dirichletSineL2 j.1⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hparseval.2, norm_boundaryProfileL2_sq]
  exact ⟨hsum, hpos, hle⟩

private lemma abs_shiftedModalFeedbackLaw_le (lam : ℝ) (wa : StateSpaceH) :
    |shiftedModalFeedbackLaw lam wa| ≤
      ‖(WithLp.toLp 2 (ackermannGainVec lam) :
        EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ * ‖wa‖ := by
  rw [shiftedModalFeedbackLaw_apply_eq_dotProduct]
  have hdot : ackermannGainVec lam ⬝ᵥ (shiftedLowFreqMap (modalCutoffN lam) wa).ofLp =
      ⟪(WithLp.toLp 2 (ackermannGainVec lam) :
          EuclideanSpace ℝ (Fin (modalCutoffN lam + 1))),
        shiftedLowFreqMap (modalCutoffN lam) wa⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hdot]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_shiftedLowFreqMap_le (modalCutoffN lam) wa) (norm_nonneg _))

private lemma young_two_mul_le {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    2 * x * y ≤ (1 / c) * x ^ 2 + c * y ^ 2 := by
  have h : 0 ≤ (x - c * y) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have heq : (1 / c) * x ^ 2 + c * y ^ 2 - 2 * x * y = (x - c * y) ^ 2 / c := by
    field_simp [hc.ne']; ring
  linarith

private lemma norm_sq_ackermannGainVec_pos {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    0 < ‖(WithLp.toLp 2 (ackermannGainVec lam) :
      EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ ^ 2 := by
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ ackermannGainVec_ne_zero hlam ?_)
  ext i
  have h0i := congrArg (fun v : EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)) ↦ v.ofLp i) h0
  simpa only [WithLp.ofLp_zero, Pi.zero_apply] using h0i

private lemma frequencyLyapunov_dissipation_along_sol {lam γ α σ₁ : ℝ}
    (hlam : 2 * Real.pi ^ 2 < lam) (hγ_ge1 : 1 ≤ γ) (hα_pos : 0 < α)
    (hP_max : lyapunovMaxEig lam ≤ σ₁)
    (hγ_gt_SN : 8 * ((∑' k : ℕ, modalInputCoeff (modalCutoffN lam + k) ^ 2) *
      ‖(WithLp.toLp 2 (ackermannGainVec lam) :
        EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ ^ 2) + 4 < γ)
    (hγ_ge_eig : dirichletEigenvalue (modalCutoffN lam - 1) ≤ γ)
    (hα_ge : 4 * γ * σ₁ ^ 2 + γ / 2 ≤ α)
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H) {t : ℝ} (ht : t ∈ openHorizon s T_H) :
    let w := (stateSpaceH1ToH (wa₁ t)).fst
    let a := (wa₁ t).snd
    deriv (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) t +
        2 * lam * frequencyLyapunov lam γ w a ≤
      (-1 / 2 + 32 * α * (a ^ 2 + ‖w‖ ^ 2) ^ 2) *
        (a ^ 2 + ‖TauCeti.W1p.gradient ((wa₁ t).fst : UnitIntervalH1)‖ ^ 2) := by
  set N := modalCutoffN lam
  set Kvec : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (ackermannGainVec lam)
  obtain ⟨hb_sum, hb_pos, _⟩ := modalInputCoeff_tail_summable_and_bound N
  let b_sum : ℝ := ∑' k : ℕ, modalInputCoeff (N + k) ^ 2
  let S_N : ℝ := b_sum * ‖Kvec‖ ^ 2
  have hSN_pos : 0 < S_N := mul_pos hb_pos (norm_sq_ackermannGainVec_pos hlam)
  set wH1 : UnitIntervalH10 := (wa₁ t).fst
  set w : UnitIntervalL2 := (stateSpaceH1ToH (wa₁ t)).fst
  set a : ℝ := (wa₁ t).snd
  set Y : EuclideanSpace ℝ (Fin (N + 1)) := shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))
  set R : EuclideanSpace ℝ (Fin (N + 1)) := modalForcingVec N w a
  set f : UnitIntervalL2 := cubicNemytskiiL2 (boundaryLiftOp a + w)
  set u : ℝ := shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t))
  let β : ℝ := γ / (4 * S_N)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ_ge1
  have hβ_pos : 0 < β := div_pos hγ_pos (mul_pos (by norm_num) hSN_pos)
  have h1_le_lam : 1 ≤ lam := by nlinarith only [hlam, Real.pi_gt_three]
  have hlam_pos : 0 < lam := by linarith only [h1_le_lam]
  have hw_eq : w = TauCeti.W1p.value (wH1 : UnitIntervalH1) := stateSpaceH1ToH_fst (wa₁ t)
  have hV_deriv := hstrong.deriv_frequencyLyapunov_add_two_mul hlam γ hT ht
  let w_k : ℕ → ℝ := fun k ↦ ⟪w, dirichletSineL2 (N + k)⟫_ℝ
  let f_k : ℕ → ℝ := fun k ↦ -⟪f, dirichletSineL2 (N + k)⟫_ℝ
  let b_k : ℕ → ℝ := fun k ↦ modalInputCoeff (N + k)
  let lam_k : ℕ → ℝ := fun k ↦ dirichletEigenvalue (N + k)
  have hw_sum : Summable (fun k : ℕ ↦ w_k k ^ 2) :=
    ((summable_nat_add_iff N).mpr (norm_sq_eq_lowFreq_sum_add_highFreq_tsum N w).1).congr
      fun k ↦ by dsimp only [w_k]; rw [add_comm k N]
  have hlamw_sum : Summable (fun k : ℕ ↦ lam_k k * w_k k ^ 2) :=
    ((summable_nat_add_iff N).mpr (summable_eigenvalue_mul_inner_sq wH1)).congr
      fun k ↦ by dsimp only [lam_k, w_k]; rw [← hw_eq, add_comm k N]
  have hf_sum : Summable (fun k : ℕ ↦ f_k k ^ 2) :=
    ((summable_nat_add_iff N).mpr (norm_sq_eq_lowFreq_sum_add_highFreq_tsum N f).1).congr
      fun k ↦ by dsimp only [f_k]; rw [neg_sq, add_comm k N]
  have hode_sum : Summable (fun k ↦
      2 * w_k k * ((1 + lam - lam_k k) * w_k k + b_k k * u - ⟪f, dirichletSineL2 (N + k)⟫_ℝ)) := by
    have h_abs_two_mul : ∀ x y : ℝ, |2 * x * y| ≤ x ^ 2 + y ^ 2 := fun x y ↦ by
      have hsq := sq_nonneg (|x| - |y|); rw [sub_sq, sq_abs, sq_abs] at hsq
      rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith only [hsq]
    have h1 : Summable (fun k ↦ (2 + 2 * lam) * w_k k ^ 2 - 2 * (lam_k k * w_k k ^ 2)) :=
      (hw_sum.mul_left (2 + 2 * lam)).sub (hlamw_sum.mul_left 2)
    have h2 : Summable (fun k ↦ 2 * w_k k * (b_k k * u)) :=
      Summable.of_norm_bounded (hw_sum.add (hb_sum.mul_left (u ^ 2))) fun k ↦ by
        rw [Real.norm_eq_abs]; exact (h_abs_two_mul _ _).trans_eq (by dsimp only [b_k]; ring)
    have h3 : Summable (fun k ↦ 2 * w_k k * f_k k) := Summable.of_norm_bounded (hw_sum.add hf_sum)
      fun k ↦ by rw [Real.norm_eq_abs]; exact h_abs_two_mul _ _
    exact ((h1.add h2).add h3).congr fun k ↦ by dsimp only [f_k]; ring
  have hrhs_sum : Summable (fun k ↦
      (-(1 / 2 : ℝ)) * (lam_k k * w_k k ^ 2) + β * u ^ 2 * b_k k ^ 2 + α * f_k k ^ 2) :=
    ((hlamw_sum.mul_left (-(1 / 2 : ℝ))).add (hb_sum.mul_left (β * u ^ 2))).add
      (hf_sum.mul_left α)
  have hinv_le : 1 / β + 1 / α ≤ 1 / 2 := by
    have hβ_inv : 1 / β = 4 * S_N / γ := one_div_div γ (4 * S_N)
    have hγ_div2 : γ / 2 ≤ α := by
      have h4gs : 0 ≤ 4 * γ * σ₁ ^ 2 := mul_nonneg (mul_nonneg zero_le_four hγ_pos.le) (sq_nonneg _)
      linarith only [hα_ge, h4gs]
    have hα_inv : 1 / α ≤ 2 / γ := by
      rw [div_le_div_iff₀ hα_pos hγ_pos]; linarith only [hγ_div2]
    have h4SN : (4 * S_N + 2) / γ < 1 / 2 := by
      rw [div_lt_div_iff₀ hγ_pos zero_lt_two]; linarith only [hγ_gt_SN]
    linarith only [hβ_inv, hα_inv, h4SN, show 4 * S_N / γ + 2 / γ = (4 * S_N + 2) / γ by ring]
  have hterm_le : ∀ k : ℕ,
      2 * w_k k * ((1 + lam - lam_k k) * w_k k + b_k k * u - ⟪f, dirichletSineL2 (N + k)⟫_ℝ) ≤
        (-(1 / 2 : ℝ)) * (lam_k k * w_k k ^ 2) + β * u ^ 2 * b_k k ^ 2 + α * f_k k ^ 2 := by
    intro k
    have hy1 : 2 * w_k k * (b_k k * u) ≤ (1 / β) * w_k k ^ 2 + β * u ^ 2 * b_k k ^ 2 :=
      (young_two_mul_le hβ_pos (w_k k) (b_k k * u)).trans_eq (by ring)
    have hy2 : 2 * w_k k * f_k k ≤ (1 / α) * w_k k ^ 2 + α * f_k k ^ 2 :=
      young_two_mul_le hα_pos (w_k k) (f_k k)
    have heig_gap : 1 + 2 * lam < lam_k k :=
      lt_dirichletEigenvalue_of_modalCutoffN_le (by linarith only [hlam_pos]) (Nat.le_add_right N k)
    have hψ_le : (2 + 2 * lam - 2 * lam_k k + (1 / β + 1 / α)) * w_k k ^ 2 ≤
        (-(1 / 2 : ℝ)) * (lam_k k * w_k k ^ 2) :=
      (mul_le_mul_of_nonneg_right (by linarith only [heig_gap, hinv_le, h1_le_lam] :
        2 + 2 * lam - 2 * lam_k k + (1 / β + 1 / α) ≤ -(1 / 2 : ℝ) * lam_k k)
        (sq_nonneg (w_k k))).trans_eq (mul_assoc _ _ _)
    calc 2 * w_k k * ((1 + lam - lam_k k) * w_k k + b_k k * u - ⟪f, dirichletSineL2 (N + k)⟫_ℝ)
        = (2 + 2 * lam - 2 * lam_k k) * w_k k ^ 2 + 2 * w_k k * (b_k k * u) +
            2 * w_k k * f_k k := by dsimp only [f_k]; ring
      _ ≤ (2 + 2 * lam - 2 * lam_k k) * w_k k ^ 2 +
            ((1 / β) * w_k k ^ 2 + β * u ^ 2 * b_k k ^ 2) +
            ((1 / α) * w_k k ^ 2 + α * f_k k ^ 2) := add_le_add (add_le_add le_rfl hy1) hy2
      _ = (2 + 2 * lam - 2 * lam_k k + (1 / β + 1 / α)) * w_k k ^ 2 +
            β * u ^ 2 * b_k k ^ 2 + α * f_k k ^ 2 := by ring
      _ ≤ (-(1 / 2 : ℝ)) * (lam_k k * w_k k ^ 2) + β * u ^ 2 * b_k k ^ 2 + α * f_k k ^ 2 :=
            add_le_add (add_le_add hψ_le le_rfl) le_rfl
  have htsum_le : 2 * ∑' k : ℕ, w_k k *
        ((1 + lam - lam_k k) * w_k k + b_k k * u - ⟪f, dirichletSineL2 (N + k)⟫_ℝ) ≤
      -(1 / 2 : ℝ) * ∑' k : ℕ, lam_k k * w_k k ^ 2 + β * u ^ 2 * b_sum +
        α * ∑' k : ℕ, f_k k ^ 2 := by
    have hsum_le := Summable.tsum_le_tsum hterm_le hode_sum hrhs_sum
    have h12 : Summable (fun k ↦ (-(1 / 2 : ℝ)) * (lam_k k * w_k k ^ 2) + β * u ^ 2 * b_k k ^ 2) :=
      (hlamw_sum.mul_left _).add (hb_sum.mul_left _)
    rw [h12.tsum_add (hf_sum.mul_left α), (hlamw_sum.mul_left _).tsum_add (hb_sum.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum_le
    rw [← tsum_mul_left]
    refine (tsum_congr fun k ↦ (mul_assoc _ _ _).symm).trans_le ?_
    simpa only [b_sum, b_k] using hsum_le
  have hu_sq : β * u ^ 2 * b_sum ≤ (γ / 4) * ‖Y‖ ^ 2 := by
    have hu_bd : |u| ≤ ‖Kvec‖ * ‖Y‖ := by
      dsimp only [u, Kvec, Y]
      have h1 := abs_shiftedModalFeedbackLaw_le lam (stateSpaceH1ToH (wa₁ t))
      rw [shiftedModalFeedbackLaw_apply_eq_dotProduct] at h1 ⊢
      have hdot : ackermannGainVec lam ⬝ᵥ (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))).ofLp =
          ⟪(WithLp.toLp 2 (ackermannGainVec lam) : EuclideanSpace ℝ (Fin (N + 1))),
            shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ t))⟫_ℝ := by
        rw [PiLp.inner_apply, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [hdot]; exact abs_real_inner_le_norm _ _
    have hu2 : u ^ 2 ≤ ‖Kvec‖ ^ 2 * ‖Y‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg u) hu_bd 2; rwa [sq_abs, mul_pow] at hsq
    calc β * u ^ 2 * b_sum ≤ β * (‖Kvec‖ ^ 2 * ‖Y‖ ^ 2) * b_sum :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hβ_pos.le)
            (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ = (β * S_N) * ‖Y‖ ^ 2 := by dsimp only [S_N]; ring
      _ = (γ / 4) * ‖Y‖ ^ 2 := by
          dsimp only [β]; rw [div_mul_eq_div_div, div_mul_cancel₀ _ hSN_pos.ne']
  have hf_parseval : ∑' k : ℕ, f_k k ^ 2 = ‖f‖ ^ 2 - ‖R‖ ^ 2 := by
    linarith only [norm_modalForcingVec_sq_add_tsum N w a]
  have hlow_quad : -γ * ‖Y‖ ^ 2 + 2 * γ * ⟪Y, (lyapunovMatrix lam).toEuclideanLin R⟫_ℝ +
      (γ / 4) * ‖Y‖ ^ 2 - α * ‖R‖ ^ 2 ≤ -(γ / 2) * ‖Y‖ ^ 2 := by
    have hPR : ‖(lyapunovMatrix lam).toEuclideanLin R‖ ≤ σ₁ * ‖R‖ := by
      have hpsd :=
        (posSemidef_lyapunovMatrix lam).norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm R
      rw [← lyapunovMaxEig_def] at hpsd
      exact hpsd.trans (mul_le_mul_of_nonneg_right hP_max (norm_nonneg R))
    have hinner : ⟪Y, (lyapunovMatrix lam).toEuclideanLin R⟫_ℝ ≤ σ₁ * ‖Y‖ * ‖R‖ :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hPR (norm_nonneg Y)).trans_eq (by ring))
    have hquad1 : 2 * γ * ⟪Y, (lyapunovMatrix lam).toEuclideanLin R⟫_ℝ ≤
        (γ / 4) * ‖Y‖ ^ 2 + 4 * γ * σ₁ ^ 2 * ‖R‖ ^ 2 := by
      have hsq : 0 ≤ γ * (‖Y‖ / 2 - 2 * σ₁ * ‖R‖) ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg _)
      have hid : 2 * γ * (σ₁ * ‖Y‖ * ‖R‖) = (γ / 4) * ‖Y‖ ^ 2 +
          4 * γ * σ₁ ^ 2 * ‖R‖ ^ 2 - γ * (‖Y‖ / 2 - 2 * σ₁ * ‖R‖) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hγ_pos.le)
      linarith only [hsq, hid, hmul]
    have hR_le : 4 * γ * σ₁ ^ 2 * ‖R‖ ^ 2 ≤ α * ‖R‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hα_ge, hγ_pos]) (sq_nonneg _)
    linarith only [hquad1, hR_le]
  have hgrad_split : a ^ 2 + ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2 ≤
      γ * ‖Y‖ ^ 2 + ∑' k : ℕ, lam_k k * w_k k ^ 2 := by
    have hY_sq : ‖Y‖ ^ 2 = a ^ 2 + ∑ j : Fin N, ⟪w, dirichletSineL2 j.1⟫_ℝ ^ 2 := by
      dsimp only [Y]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      simp only [shiftedLowFreqMap_apply, shiftedLowFreqVec_zero, shiftedLowFreqVec_succ,
        stateSpaceH1ToH_snd, Real.norm_eq_abs, sq_abs]; rfl
    have hgrad_eq : ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2 =
        (∑ j : Fin N, dirichletEigenvalue j.1 * ⟪w, dirichletSineL2 j.1⟫_ℝ ^ 2) +
          ∑' k : ℕ, lam_k k * w_k k ^ 2 := by
      have hsum_w := (summable_eigenvalue_mul_inner_sq wH1).sum_add_tsum_nat_add N
      rw [← hw_eq] at hsum_w
      rw [norm_gradient_sq_eq_tsum wH1, ← hw_eq, ← hsum_w,
        Fin.sum_univ_eq_sum_range (fun j ↦ dirichletEigenvalue j * ⟪w, dirichletSineL2 j⟫_ℝ ^ 2)]
      congr 1; exact tsum_congr fun k ↦ by dsimp only [lam_k, w_k]; rw [add_comm k N]
    have hlow_sum_le : ∑ j : Fin N, dirichletEigenvalue j.1 * ⟪w, dirichletSineL2 j.1⟫_ℝ ^ 2 ≤
        ∑ j : Fin N, γ * ⟪w, dirichletSineL2 j.1⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        ((dirichletEigenvalue_strictMono.monotone (Nat.le_sub_one_of_lt j.2)).trans hγ_ge_eig)
        (sq_nonneg _)
    have ha_le : a ^ 2 ≤ γ * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) hγ_ge1
    rw [hY_sq, hgrad_eq, mul_add, Finset.mul_sum]; linarith only [hlow_sum_le, ha_le]
  have hcubic_sq : ‖f‖ ^ 2 ≤ 32 * (a ^ 2 + ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2) *
      (a ^ 2 + ‖w‖ ^ 2) ^ 2 := by
    dsimp only [f]; rw [hw_eq]; exact norm_cubicNemytskiiL2_shifted_sq_le wH1 a
  have htsum_le' := htsum_le; rw [hf_parseval] at htsum_le'
  calc deriv (fun τ ↦
          frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) t +
        2 * lam * frequencyLyapunov lam γ w a
      ≤ (-γ * ‖Y‖ ^ 2 + 2 * γ * ⟪Y, (lyapunovMatrix lam).toEuclideanLin R⟫_ℝ +
          (γ / 4) * ‖Y‖ ^ 2 - α * ‖R‖ ^ 2) -
          (1 / 2 : ℝ) * ∑' k : ℕ, lam_k k * w_k k ^ 2 + α * ‖f‖ ^ 2 := by
        rw [hV_deriv]; linarith only [htsum_le', hu_sq]
    _ ≤ -(1 / 2 : ℝ) * (γ * ‖Y‖ ^ 2 + ∑' k : ℕ, lam_k k * w_k k ^ 2) + α * ‖f‖ ^ 2 := by
        linarith only [hlow_quad]
    _ ≤ -(1 / 2 : ℝ) * (a ^ 2 + ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2) +
          α * (32 * (a ^ 2 + ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2) *
            (a ^ 2 + ‖w‖ ^ 2) ^ 2) := by
        linarith only [hgrad_split, mul_le_mul_of_nonneg_left hcubic_sq hα_pos.le]
    _ = (-1 / 2 + 32 * α * (a ^ 2 + ‖w‖ ^ 2) ^ 2) *
          (a ^ 2 + ‖TauCeti.W1p.gradient (wH1 : UnitIntervalH1)‖ ^ 2) := by ring

/-- **Step 1 frequency Lyapunov dissipation inequality** (Section 4 Step 1, `\eqref{V-nes}`–487):
there exist universal constants `D₁, D₂ > 1` and `D₃, D₄ ≥ 1` such that for `λ > 2 π^2`,
`γ = exp(D₃ √λ ln λ)` (`1 ≤ γ`), and `α = exp(D₄ √λ ln λ)`, along any strong solution `(w, a)`
under `shiftedModalFeedbackLaw lam` on `(s, s + T_H)`,
`V'(t) + 2 λ V(t) ≤ (-1 / 2 + 32 α (a(t)^2 + ‖w(t)‖_{L^2}^2)^2) (a(t)^2 + ‖w_x(t)‖_{L^2}^2)`. -/
theorem exists_frequencyLyapunov_dissipation :
    ∃ D₁ D₂ D₃ D₄ : ℝ, 1 < D₁ ∧ 1 < D₂ ∧ 1 ≤ D₃ ∧ 1 ≤ D₄ ∧
      ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
        let γ := Real.exp (D₃ * Real.sqrt lam * Real.log lam)
        let α := Real.exp (D₄ * Real.sqrt lam * Real.log lam)
        1 ≤ γ ∧
        Real.exp (-D₂ * Real.sqrt lam * Real.log lam) ≤ lyapunovMinEig lam ∧
        lyapunovMaxEig lam ≤ Real.exp (D₁ * Real.sqrt lam * Real.log lam) ∧
        ∀ {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1},
          IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁ →
          0 < T_H →
          ∀ {t : ℝ}, t ∈ openHorizon s T_H →
            let w := (stateSpaceH1ToH (wa₁ t)).fst
            let a := (wa₁ t).snd
            deriv (fun τ ↦
                frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) t +
                2 * lam * frequencyLyapunov lam γ w a ≤
              (-1 / 2 + 32 * α * (a ^ 2 + ‖w‖ ^ 2) ^ 2) *
                (a ^ 2 + ‖TauCeti.W1p.gradient ((wa₁ t).fst : UnitIntervalH1)‖ ^ 2) := by
  obtain ⟨D_K, hDK_ge, hK_bd⟩ := exists_norm_ackermannGainVec_le_exp
  obtain ⟨D₁, D₂, hD₁_gt, hD₂_gt, hP_bd⟩ := exists_lyapunov_eigenvalue_bounds
  let D₃ : ℝ := 2 * D_K + 2
  let D₄ : ℝ := D₃ + 2 * D₁ + 1
  refine ⟨D₁, D₂, D₃, D₄, hD₁_gt, hD₂_gt, by dsimp [D₃]; linarith only [hDK_ge],
    by dsimp [D₄, D₃]; linarith only [hDK_ge, hD₁_gt], fun {lam} hlam ↦ ?_⟩
  set N := modalCutoffN lam
  set E : ℝ := Real.sqrt lam * Real.log lam
  have hE_pos : 0 < E := sqrt_mul_log_pos hlam
  set γ : ℝ := Real.exp (D₃ * Real.sqrt lam * Real.log lam)
  set α : ℝ := Real.exp (D₄ * Real.sqrt lam * Real.log lam)
  set σ₁ : ℝ := Real.exp (D₁ * Real.sqrt lam * Real.log lam)
  have hlam_gt18 : (18 : ℝ) < lam := by nlinarith only [hlam, Real.pi_gt_three]
  have hE_ge : lam ≤ Real.exp E := lam_le_exp_sqrt_mul_log hlam
  have hγ_ge1 : 1 ≤ γ := Real.one_le_exp (by
    rw [mul_assoc]; exact mul_nonneg (by dsimp only [D₃]; linarith only [hDK_ge]) hE_pos.le)
  have hP_lam := hP_bd hlam
  have hP_min : Real.exp (-D₂ * Real.sqrt lam * Real.log lam) ≤ lyapunovMinEig lam := by
    rw [lyapunovMinEig_def]; exact hP_lam.2
  have hP_max : lyapunovMaxEig lam ≤ σ₁ := by rw [lyapunovMaxEig_def]; exact hP_lam.1
  have hσ₁_ge1 : 1 ≤ σ₁ := Real.one_le_exp (by
    rw [mul_assoc]; exact mul_nonneg (by linarith only [hD₁_gt]) hE_pos.le)
  let Kvec : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (ackermannGainVec lam)
  have hK_norm : ‖Kvec‖ ≤ Real.exp (D_K * E) := by
    simpa only [Kvec, mul_assoc] using hK_bd hlam
  obtain ⟨_, _, hb_le⟩ := modalInputCoeff_tail_summable_and_bound N
  let b_sum : ℝ := ∑' k : ℕ, modalInputCoeff (N + k) ^ 2
  let S_N : ℝ := b_sum * ‖Kvec‖ ^ 2
  have hSN_le : S_N ≤ (1 / 2 : ℝ) * Real.exp (2 * D_K * E) := by
    have hK2 : ‖Kvec‖ ^ 2 ≤ Real.exp (2 * D_K * E) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hK_norm 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (D_K * E) = 2 * D_K * E by push_cast; ring] at hsq
    exact mul_le_mul hb_le hK2 (sq_nonneg _) (by norm_num)
  have hγ_gt_SN : 8 * S_N + 4 < γ := by
    have hexp_ge1 : 1 ≤ Real.exp (2 * D_K * E) := Real.one_le_exp (by positivity)
    have h12 : 8 * S_N + 4 ≤ 8 * Real.exp (2 * D_K * E) := by linarith only [hSN_le, hexp_ge1]
    have h3 : (8 : ℝ) < Real.exp (2 * E) :=
      (by linarith only [hlam_gt18] : (8 : ℝ) < lam).trans_le
        (hE_ge.trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])))
    calc 8 * S_N + 4 ≤ 8 * Real.exp (2 * D_K * E) := h12
      _ < Real.exp (2 * E) * Real.exp (2 * D_K * E) := mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
      _ = γ := by rw [← Real.exp_add]; dsimp only [γ, D₃, E]; congr 1; ring
  have hγ_ge_eig : dirichletEigenvalue (N - 1) ≤ γ := by
    have hlam_pos : 0 < lam := by linarith only [hlam_gt18]
    have heig : dirichletEigenvalue (N - 1) ≤ 1 + 2 * lam :=
      dirichletEigenvalue_le_of_lt_modalCutoffN (by linarith only [hlam_pos])
        (Nat.sub_lt (by have := one_lt_modalCutoffN hlam; omega) Nat.one_pos)
    have hlam2 : 1 + 2 * lam ≤ lam ^ 2 := by nlinarith only [hlam_gt18]
    have hexp2 : lam ^ 2 ≤ Real.exp (2 * E) := by
      have hsq := pow_le_pow_left₀ hlam_pos.le hE_ge 2
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * E = 2 * E by push_cast; ring] at hsq
    have h2_le_D3 : 2 * E ≤ D₃ * Real.sqrt lam * Real.log lam := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [D₃]; linarith only [hDK_ge]) hE_pos.le
    exact heig.trans (hlam2.trans (hexp2.trans (Real.exp_le_exp.mpr h2_le_D3)))
  have hα_ge : 4 * γ * σ₁ ^ 2 + γ / 2 ≤ α := by
    have hγ_pos : 0 < γ := Real.exp_pos _
    have h1 : 4 * γ * σ₁ ^ 2 + γ / 2 ≤ 5 * γ * σ₁ ^ 2 :=
      by nlinarith only [hγ_pos, one_le_pow₀ hσ₁_ge1 (n := 2)]
    have h5_le : (5 : ℝ) ≤ Real.exp E := (by linarith only [hlam_gt18] : (5 : ℝ) ≤ lam).trans hE_ge
    calc 4 * γ * σ₁ ^ 2 + γ / 2 ≤ 5 * γ * σ₁ ^ 2 := h1
      _ ≤ Real.exp E * γ * σ₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5_le hγ_pos.le) (sq_nonneg _)
      _ = α := by
          have hσ2 : σ₁ ^ 2 = Real.exp (2 * D₁ * E) := by
            dsimp only [σ₁, E]; rw [sq, ← Real.exp_add]; congr 1; ring
          rw [hσ2, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          dsimp only [α, D₄, E]; congr 1; ring
  exact ⟨hγ_ge1, hP_min, hP_max, fun {s T_H wa₀ wa₁} hstrong hT {t} ht ↦
    frequencyLyapunov_dissipation_along_sol hlam hγ_ge1 (Real.exp_pos _) hP_max
      hγ_gt_SN hγ_ge_eig hα_ge hstrong hT ht⟩

private lemma mem_halfOpenHorizon_iff' {s : ℝ} {T_H : ℝ≥0∞} (hT : 0 < T_H) {t : ℝ} :
    t ∈ halfOpenHorizon s T_H ↔ s ≤ t ∧ ENNReal.ofReal (t - s) < T_H := by
  rcases eq_top_or_lt_top T_H with rfl | hT_lt
  · simp [halfOpenHorizon_top, ENNReal.ofReal_lt_top]
  · have hp : 0 < T_H.toReal := ENNReal.toReal_pos hT.ne' hT_lt.ne
    rw [← ENNReal.ofReal_toReal hT_lt.ne, halfOpenHorizon_ofReal s hp, mem_Ico,
      ENNReal.ofReal_lt_ofReal_iff hp]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_openHorizon_iff' {s : ℝ} {T_H : ℝ≥0∞} (hT : 0 < T_H) {t : ℝ} :
    t ∈ openHorizon s T_H ↔ s < t ∧ ENNReal.ofReal (t - s) < T_H := by
  rcases eq_top_or_lt_top T_H with rfl | hT_lt
  · simp [openHorizon_top, ENNReal.ofReal_lt_top]
  · have hp : 0 < T_H.toReal := ENNReal.toReal_pos hT.ne' hT_lt.ne
    rw [← ENNReal.ofReal_toReal hT_lt.ne, openHorizon_ofReal s hp, mem_Ioo,
      ENNReal.ofReal_lt_ofReal_iff hp]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_frequencyLyapunov {lam γ s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1}
    {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁) :
    ContinuousOn (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd)
      (halfOpenHorizon s T_H) := by
  obtain ⟨_, hcont, _, _, _⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hstrong
  set N := modalCutoffN lam; set P := lyapunovMatrix lam
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hH_cont : ContinuousOn (fun τ ↦ stateSpaceH1ToH (wa₁ τ)) (halfOpenHorizon s T_H) :=
    stateSpaceH1ToH.continuous.comp_continuousOn hcont
  have hw_cont : ContinuousOn (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) (halfOpenHorizon s T_H) :=
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hH_cont)
  have hY_cont : ContinuousOn (fun τ ↦ shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)))
      (halfOpenHorizon s T_H) := (shiftedLowFreqMap N).continuous.comp_continuousOn hH_cont
  have hP_cont : ContinuousOn (fun τ ↦
      P.toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ))))
      (halfOpenHorizon s T_H) :=
    ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) P).continuous.comp_continuousOn
      hY_cont).congr fun τ _ ↦ by rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
  have hlow : ContinuousOn (fun τ ↦ γ * ⟪shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)),
      P.toEuclideanLin (shiftedLowFreqMap N (stateSpaceH1ToH (wa₁ τ)))⟫_ℝ)
      (halfOpenHorizon s T_H) := continuousOn_const.mul (hY_cont.inner hP_cont)
  have hsum : ContinuousOn (fun τ ↦ ∑ j : Fin N,
      ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ ^ 2) (halfOpenHorizon s T_H) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_inner_dirichletSineL2 hw_cont j.1).pow 2
  have hhigh : ContinuousOn (fun τ ↦
      ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2 -
        ∑ j : Fin N, ⟪(stateSpaceH1ToH (wa₁ τ)).fst, dirichletSineL2 j.1⟫_ℝ ^ 2)
      (halfOpenHorizon s T_H) := (hw_cont.norm.pow 2).sub hsum
  refine (hlow.add hhigh).congr fun τ _ ↦ ?_
  rw [frequencyLyapunov_def]
  have htoLp : WithLp.toLp 1 ((stateSpaceH1ToH (wa₁ τ)).fst, (wa₁ τ).snd) =
      stateSpaceH1ToH (wa₁ τ) :=
    (WithLp.ofLp_injective 1) (Prod.ext rfl (stateSpaceH1ToH_snd (wa₁ τ)).symm)
  rw [htoLp]; congr 1
  linarith [(norm_sq_eq_lowFreq_sum_add_highFreq_tsum N (stateSpaceH1ToH (wa₁ τ)).fst).2]

private lemma stateSpaceH_decay_on_Icc {lam γ α D₁ D₂ E M₀ κ : ℝ}
    (hlam : 2 * Real.pi ^ 2 < lam) (hγ_nn : 0 ≤ γ) (hα_pos : 0 < α) (hM₀_gt1 : 1 < M₀)
    (hκ_pow4 : κ ^ 4 = 1 / (64 * α))
    (hM₀_sq_ge : 2 * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E) ≤ M₀ ^ 2)
    {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁)
    (hT : 0 < T_H)
    (hV_ineq : ∀ {t : ℝ}, t ∈ openHorizon s T_H →
      deriv (fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd) t +
          2 * lam * frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ t)).fst (wa₁ t).snd ≤
        (-1 / 2 + 32 * α * ((wa₁ t).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ t)).fst‖ ^ 2) ^ 2) *
          ((wa₁ t).snd ^ 2 + ‖TauCeti.W1p.gradient ((wa₁ t).fst : UnitIntervalH1)‖ ^ 2))
    (hV_sandwich : ∀ τ : ℝ,
      Real.exp (-D₂ * E) * ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2) ≤
        frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd ∧
      frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd ≤
        γ * Real.exp (D₁ * E) * ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2))
    {b : ℝ} (hb : b ∈ halfOpenHorizon s T_H) (hsb : s < b)
    (hκ_on : ∀ τ ∈ Ico s b, ‖stateSpaceH1ToH (wa₁ τ)‖ ≤ κ) :
    ‖stateSpaceH1ToH (wa₁ b)‖ ≤ M₀ * Real.exp (-lam * (b - s)) * ‖stateSpaceH1ToH (wa₁ s)‖ := by
  let V : ℝ → ℝ := fun τ ↦ frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd
  have hV_cont : ContinuousOn V (halfOpenHorizon s T_H) := continuousOn_frequencyLyapunov hstrong
  have hIcc_sub : Icc s b ⊆ halfOpenHorizon s T_H := fun τ hτ ↦
    (mem_halfOpenHorizon_iff' hT).mpr ⟨hτ.1, (ENNReal.ofReal_le_ofReal
      (sub_le_sub_right hτ.2 s)).trans_lt ((mem_halfOpenHorizon_iff' hT).mp hb).2⟩
  let g : ℝ → ℝ := fun τ ↦ Real.exp (2 * lam * τ) * V τ
  have hg_cont : ContinuousOn g (Icc s b) :=
    (Continuous.continuousOn (by fun_prop)).mul (hV_cont.mono hIcc_sub)
  have hg_hasDeriv : ∀ τ ∈ Ioo s b, HasDerivAt g
      (2 * lam * Real.exp (2 * lam * τ) * V τ + Real.exp (2 * lam * τ) * deriv V τ) τ := by
    intro τ hτ
    have hτ_open : τ ∈ openHorizon s T_H := (mem_openHorizon_iff' hT).mpr
      ⟨hτ.1, (ENNReal.ofReal_le_ofReal (sub_le_sub_right hτ.2.le s)).trans_lt
        ((mem_halfOpenHorizon_iff' hT).mp hb).2⟩
    have hdV := hstrong.hasDerivAt_frequencyLyapunov hlam γ hT hτ_open
    have hde : HasDerivAt (fun x ↦ Real.exp (2 * lam * x)) (2 * lam * Real.exp (2 * lam * τ)) τ :=
      (((hasDerivAt_id' τ).const_mul (2 * lam)).exp).congr_deriv (by ring)
    exact (hde.mul (hdV.congr_deriv hdV.deriv.symm)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hg_diff : DifferentiableOn ℝ g (interior (Icc s b)) := by
    rw [interior_Icc]
    exact fun τ hτ ↦ (hg_hasDeriv τ hτ).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ τ ∈ interior (Icc s b), deriv g τ ≤ 0 := by
    rw [interior_Icc]
    intro τ hτ
    have hτ_open : τ ∈ openHorizon s T_H := (mem_openHorizon_iff' hT).mpr
      ⟨hτ.1, (ENNReal.ofReal_le_ofReal (sub_le_sub_right hτ.2.le s)).trans_lt
        ((mem_halfOpenHorizon_iff' hT).mp hb).2⟩
    have hdg := hg_hasDeriv τ hτ
    have hdV_eq := hV_ineq hτ_open
    have hnorm_τ := hκ_on τ ⟨hτ.1.le, hτ.2⟩
    have hsq_τ : (wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2 ≤ κ ^ 2 := by
      have hns : ‖stateSpaceH1ToH (wa₁ τ)‖ = ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ + |(wa₁ τ).snd| := by
        rw [norm_stateSpaceH, stateSpaceH1ToH_snd]
      have h1 : (wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2 ≤
          (‖(stateSpaceH1ToH (wa₁ τ)).fst‖ + |(wa₁ τ).snd|) ^ 2 := by
        have h2ab : 0 ≤ 2 * ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ * |(wa₁ τ).snd| := by positivity
        rw [add_sq, sq_abs]; linarith only [h2ab]
      exact h1.trans (hns ▸ pow_le_pow_left₀ (norm_nonneg _) hnorm_τ 2)
    have h4_τ : ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2) ^ 2 ≤ 1 / (64 * α) :=
      (pow_le_pow_left₀ (by positivity) hsq_τ 2).trans_eq (by rw [← pow_mul]; exact hκ_pow4)
    have hcoef_nonpos : -1 / 2 +
        32 * α * ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2) ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left h4_τ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hα_pos.le)
      have h32_pos : (0 : ℝ) < 32 * α := mul_pos (by norm_num) hα_pos
      have hcancel : 32 * α * (1 / (64 * α)) = 1 / 2 := by
        rw [mul_one_div, show (64 : ℝ) * α = (32 * α) * 2 by ring,
          div_mul_cancel_left₀ h32_pos.ne', ← one_div]
      linarith only [hmul, hcancel]
    have hmul_eq : 2 * lam * Real.exp (2 * lam * τ) * V τ + Real.exp (2 * lam * τ) *
        deriv V τ = Real.exp (2 * lam * τ) * (deriv V τ + 2 * lam * V τ) := by ring
    rw [hdg.deriv, hmul_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (hdV_eq.trans (mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos (by positivity)))
  have hgb_le_gs : g b ≤ g s := (antitoneOn_of_deriv_nonpos (convex_Icc s b) hg_cont hg_diff
    hg_deriv_nonpos) (left_mem_Icc.mpr hsb.le) (right_mem_Icc.mpr hsb.le) hsb.le
  have hVb_le : V b ≤ Real.exp (-2 * lam * (b - s)) * V s := by
    dsimp only [g] at hgb_le_gs
    have hmul := mul_le_mul_of_nonneg_left hgb_le_gs (Real.exp_pos (-2 * lam * b)).le
    rwa [← mul_assoc, ← Real.exp_add, show -2 * lam * b + 2 * lam * b = 0 by ring, Real.exp_zero,
      one_mul, ← mul_assoc, ← Real.exp_add,
      show -2 * lam * b + 2 * lam * s = -2 * lam * (b - s) by ring] at hmul
  have hnorm_b_sq : ‖stateSpaceH1ToH (wa₁ b)‖ ^ 2 ≤
      2 * ((wa₁ b).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ b)).fst‖ ^ 2) := by
    rw [norm_stateSpaceH, stateSpaceH1ToH_snd, add_sq, sq_abs]
    have hsq := sq_nonneg (‖(stateSpaceH1ToH (wa₁ b)).fst‖ - |(wa₁ b).snd|)
    rw [sub_sq, sq_abs] at hsq; linarith only [hsq]
  have hnorm_s_sq : (wa₁ s).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ s)).fst‖ ^ 2 ≤
      ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2 := by
    rw [norm_stateSpaceH, stateSpaceH1ToH_snd]
    have h2ab : 0 ≤ 2 * ‖(stateSpaceH1ToH (wa₁ s)).fst‖ * |(wa₁ s).snd| := by positivity
    rw [add_sq, sq_abs]; linarith only [h2ab]
  have hexp_sq : Real.exp (-2 * lam * (b - s)) = (Real.exp (-lam * (b - s))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq_final : ‖stateSpaceH1ToH (wa₁ b)‖ ^ 2 ≤
      (M₀ * Real.exp (-lam * (b - s)) * ‖stateSpaceH1ToH (wa₁ s)‖) ^ 2 := by
    have hVb_div : (wa₁ b).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ b)).fst‖ ^ 2 ≤
        V b / Real.exp (-D₂ * E) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact (hV_sandwich b).1)
    have hVs_mul : Real.exp (-2 * lam * (b - s)) * V s ≤
        Real.exp (-2 * lam * (b - s)) * (γ * Real.exp (D₁ * E)) *
          ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2 := by
      have h1 : Real.exp (-2 * lam * (b - s)) * V s ≤ Real.exp (-2 * lam * (b - s)) *
          (γ * Real.exp (D₁ * E) * ((wa₁ s).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ s)).fst‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hV_sandwich s).2 (Real.exp_pos _).le
      have h2 : Real.exp (-2 * lam * (b - s)) * (γ * Real.exp (D₁ * E)) *
            ((wa₁ s).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ s)).fst‖ ^ 2) ≤
          Real.exp (-2 * lam * (b - s)) * (γ * Real.exp (D₁ * E)) *
            ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_s_sq
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg hγ_nn (Real.exp_pos _).le))
      exact (h1.trans_eq (mul_assoc _ _ _).symm).trans h2
    calc ‖stateSpaceH1ToH (wa₁ b)‖ ^ 2
        ≤ 2 * (V b / Real.exp (-D₂ * E)) :=
          hnorm_b_sq.trans (mul_le_mul_of_nonneg_left hVb_div zero_le_two)
      _ ≤ 2 * ((Real.exp (-2 * lam * (b - s)) * V s) / Real.exp (-D₂ * E)) := by gcongr
      _ ≤ 2 * ((Real.exp (-2 * lam * (b - s)) * (γ * Real.exp (D₁ * E)) *
            ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2) / Real.exp (-D₂ * E)) := by gcongr
      _ = (2 * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E)) *
            (Real.exp (-lam * (b - s))) ^ 2 * ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2 := by
          rw [hexp_sq]; ring
      _ ≤ M₀ ^ 2 * (Real.exp (-lam * (b - s))) ^ 2 * ‖stateSpaceH1ToH (wa₁ s)‖ ^ 2 := by gcongr
      _ = (M₀ * Real.exp (-lam * (b - s)) * ‖stateSpaceH1ToH (wa₁ s)‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg
    (mul_nonneg (zero_le_one.trans hM₀_gt1.le) (Real.exp_pos _).le) (norm_nonneg _)) hsq_final

/-- **Step 1 a priori decay (`\eqref{pri}`, `\eqref{y-est-l2}`, `\eqref{y-est-l222}`)**:
there exist universal constants `D_K, D₁, D₂, D₃, D₄ ≥ 1` such that for any `λ > 2 π^2`, setting
`M₀ = exp((D₃ + D₁ + D₂ / 2) √λ ln λ)`, `κ = 2^(-(3/2)) exp(-(D₄ / 4) √λ ln λ)`, and
`ρ₀ = κ / M₀`, any strong solution `(w, a)` under `shiftedModalFeedbackLaw lam` on `[s, s + T_H)`
with `‖stateSpaceH1ToH wa₀‖ ≤ ρ₀` satisfies `‖stateSpaceH1ToH (wa₁ t)‖ ≤ κ`,
`‖stateSpaceH1ToH (wa₁ t)‖ ≤ M₀ exp(-λ (t - s)) ‖stateSpaceH1ToH wa₀‖`, and
`|shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t))| ≤
exp(D_K √λ ln λ) M₀ exp(-λ (t - s)) ‖stateSpaceH1ToH wa₀‖` for all `t ∈ halfOpenHorizon s T_H`.
-/
theorem exists_controlledStrongSol_apriori_decay :
    ∃ D_K D₁ D₂ D₃ D₄ : ℝ,
      1 ≤ D_K ∧ 1 < D₁ ∧ 1 < D₂ ∧ 1 ≤ D₃ ∧ 1 ≤ D₄ ∧
      ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
        ‖(WithLp.toLp 2 (ackermannGainVec lam) :
          EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ ≤
          Real.exp (D_K * Real.sqrt lam * Real.log lam) ∧
        let M₀ := Real.exp ((D₃ + D₁ + D₂ / 2) * Real.sqrt lam * Real.log lam)
        let κ := (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(D₄ / 4) * Real.sqrt lam * Real.log lam)
        let ρ₀ := κ / M₀
        ∀ {s : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1},
          IsControlledStrongSolOn s T_H wa₀ (shiftedModalFeedbackLaw lam) wa₁ →
          0 < T_H →
          ‖stateSpaceH1ToH wa₀‖ ≤ ρ₀ →
          ∀ t ∈ halfOpenHorizon s T_H,
            ‖stateSpaceH1ToH (wa₁ t)‖ ≤ κ ∧
            ‖stateSpaceH1ToH (wa₁ t)‖ ≤
              M₀ * Real.exp (-lam * (t - s)) * ‖stateSpaceH1ToH wa₀‖ ∧
            |shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t))| ≤
              Real.exp (D_K * Real.sqrt lam * Real.log lam) * M₀ *
                Real.exp (-lam * (t - s)) * ‖stateSpaceH1ToH wa₀‖ := by
  obtain ⟨D_K, hDK_ge, hK_bd⟩ := exists_norm_ackermannGainVec_le_exp
  obtain ⟨D₁, D₂, D₃, D₄, hD₁, hD₂, hD₃, hD₄, hdiss⟩ := exists_frequencyLyapunov_dissipation
  refine ⟨D_K, D₁, D₂, D₃, D₄, hDK_ge, hD₁, hD₂, hD₃, hD₄, fun {lam} hlam ↦ ?_⟩
  refine ⟨hK_bd hlam, ?_⟩
  set E : ℝ := Real.sqrt lam * Real.log lam
  have hE_pos : 0 < E := sqrt_mul_log_pos hlam
  have hlam_pos : 0 < lam := by nlinarith only [hlam, Real.pi_gt_three]
  set γ : ℝ := Real.exp (D₃ * Real.sqrt lam * Real.log lam)
  set α : ℝ := Real.exp (D₄ * Real.sqrt lam * Real.log lam)
  have hγ_eq : γ = Real.exp (D₃ * E) := by dsimp only [γ, E]; rw [mul_assoc]
  have hα_eq : α = Real.exp (D₄ * E) := by dsimp only [α, E]; rw [mul_assoc]
  set M₀ : ℝ := Real.exp ((D₃ + D₁ + D₂ / 2) * E)
  set κ : ℝ := (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(D₄ / 4) * E)
  set ρ₀ : ℝ := κ / M₀
  have hκ_pos : 0 < κ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _)
  have hM₀_gt1 : 1 < M₀ :=
    Real.one_lt_exp_iff.mpr (mul_pos (by linarith only [hD₁, hD₂, hD₃]) hE_pos)
  have hρ₀_lt_κ : ρ₀ < κ := div_lt_self hκ_pos hM₀_gt1
  have hκ_pow4 : κ ^ 4 = 1 / (64 * α) := by
    have hpow2 : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 4 = 1 / 64 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 2 : ℝ))) 4, ← Real.rpow_mul zero_le_two,
        show -(3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -(6 : ℕ) by push_cast; ring,
        Real.rpow_neg zero_le_two, Real.rpow_natCast]
      norm_num
    have hpowe : (Real.exp (-(D₄ / 4) * E)) ^ 4 = α⁻¹ := by
      rw [hα_eq, ← Real.exp_nat_mul,
        show ((4 : ℕ) : ℝ) * (-(D₄ / 4) * E) = -(D₄ * E) by push_cast; ring, Real.exp_neg]
    rw [mul_pow, hpow2, hpowe, one_div, one_div, ← mul_inv]
  obtain ⟨hγ_ge1, hP_min, hP_max, hV_ineq⟩ := hdiss hlam
  have hM₀_sq_ge : 2 * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E) ≤ M₀ ^ 2 := by
    have h2_le : (2 : ℝ) ≤ Real.exp E :=
      (by nlinarith only [hlam, Real.pi_gt_three] : (2 : ℝ) ≤ lam).trans
        (lam_le_exp_sqrt_mul_log hlam)
    have h_eq : Real.exp E * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E) =
        Real.exp ((D₃ + D₁ + D₂ + 1) * E) := by
      rw [hγ_eq, show -D₂ * E = -(D₂ * E) by ring, Real.exp_neg, div_inv_eq_mul,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hM2_eq : M₀ ^ 2 = Real.exp ((2 * D₃ + 2 * D₁ + D₂) * E) := by
      dsimp only [M₀]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp ((D₃ + D₁ + D₂ + 1) * E) ≤ Real.exp ((2 * D₃ + 2 * D₁ + D₂) * E) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hD₁, hD₃]) hE_pos.le)
    calc 2 * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E)
        ≤ Real.exp E * γ * Real.exp (D₁ * E) / Real.exp (-D₂ * E) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ ≤ M₀ ^ 2 := h_eq ▸ hM2_eq ▸ hexp_le
  dsimp only
  intro s T_H wa₀ wa₁ hstrong hT hwa₀_raw
  have hwa₀ : ‖stateSpaceH1ToH wa₀‖ ≤ ρ₀ := by
    simpa only [ρ₀, κ, M₀, E, mul_assoc] using hwa₀_raw
  have hV_sandwich : ∀ τ : ℝ,
      Real.exp (-D₂ * E) * ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2) ≤
        frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd ∧
      frequencyLyapunov lam γ (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd ≤
        γ * Real.exp (D₁ * E) * ((wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2) := by
    intro τ
    have hs := frequencyLyapunov_sandwich lam hγ_ge1 (stateSpaceH1ToH (wa₁ τ)).fst (wa₁ τ).snd
    have hmin : Real.exp (-D₂ * E) ≤ min (lyapunovMinEig lam) 1 :=
      le_min (by simpa only [E, mul_assoc] using hP_min) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hD₂]) hE_pos.le))
    have hmax : max (γ * lyapunovMaxEig lam) 1 ≤ γ * Real.exp (D₁ * E) :=
      max_le (mul_le_mul_of_nonneg_left (by simpa only [E, mul_assoc] using hP_max)
          (Real.exp_pos _).le)
        (one_le_mul_of_one_le_of_one_le hγ_ge1
          (Real.one_le_exp (mul_nonneg (by linarith only [hD₁]) hE_pos.le)))
    have hnn : 0 ≤ (wa₁ τ).snd ^ 2 + ‖(stateSpaceH1ToH (wa₁ τ)).fst‖ ^ 2 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right hmin hnn).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right hmax hnn)⟩
  have hV_decay_on : ∀ b ∈ halfOpenHorizon s T_H, s < b →
      (∀ τ ∈ Ico s b, ‖stateSpaceH1ToH (wa₁ τ)‖ ≤ κ) →
      ‖stateSpaceH1ToH (wa₁ b)‖ ≤ M₀ * Real.exp (-lam * (b - s)) * ‖stateSpaceH1ToH (wa₁ s)‖ :=
    fun _ hb hsb hκ_on ↦ stateSpaceH_decay_on_Icc hlam (Real.exp_pos _).le (Real.exp_pos _) hM₀_gt1
      hκ_pow4 hM₀_sq_ge hstrong hT (fun {_} ht ↦ hV_ineq hstrong hT ht) hV_sandwich hb hsb hκ_on
  have hκ_all : ∀ t ∈ halfOpenHorizon s T_H, ‖stateSpaceH1ToH (wa₁ t)‖ ≤ κ := by
    by_contra hnot; push Not at hnot
    obtain ⟨t_tilde, ht_mem, ht_gt⟩ := hnot
    have hst_tilde : s ≤ t_tilde := ((mem_halfOpenHorizon_iff' hT).mp ht_mem).1
    let S : Set ℝ := { τ ∈ Icc s t_tilde | κ ≤ ‖stateSpaceH1ToH (wa₁ τ)‖ }
    have hS_ne : S.Nonempty := ⟨t_tilde, right_mem_Icc.mpr hst_tilde, ht_gt.le⟩
    have hS_bdd : BddBelow S := ⟨s, fun _ hτ ↦ hτ.1.1⟩
    have hIcc_tilde : Icc s t_tilde ⊆ halfOpenHorizon s T_H := fun τ hτ ↦
      (mem_halfOpenHorizon_iff' hT).mpr ⟨hτ.1, (ENNReal.ofReal_le_ofReal
        (sub_le_sub_right hτ.2 s)).trans_lt ((mem_halfOpenHorizon_iff' hT).mp ht_mem).2⟩
    have hnorm_cont : ContinuousOn (fun τ ↦ ‖stateSpaceH1ToH (wa₁ τ)‖) (Icc s t_tilde) :=
      ((stateSpaceH1ToH.continuous.comp_continuousOn
        (((isControlledStrongSolOn_def _ _ _ _ _).mp hstrong).2.1)).mono hIcc_tilde).norm
    have hS_closed : IsClosed S :=
      hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t_star : ℝ := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hwa_init : wa₁ s = wa₀ := ((isControlledStrongSolOn_def _ _ _ _ _).mp hstrong).1
    have hne_s : t_star ≠ s := fun heq ↦ by
      have h1 : κ ≤ ‖stateSpaceH1ToH (wa₁ s)‖ := heq ▸ ht_star_mem.2
      rw [hwa_init] at h1; linarith only [hρ₀_lt_κ, hwa₀, h1]
    have hlt_s : s < t_star := lt_of_le_of_ne ht_star_mem.1.1 (Ne.symm hne_s)
    have hκ_before : ∀ τ ∈ Ico s t_star, ‖stateSpaceH1ToH (wa₁ τ)‖ ≤ κ := by
      intro τ hτ; by_contra hcontra; push Not at hcontra
      exact hτ.2.not_ge (csInf_le hS_bdd ⟨⟨hτ.1, hτ.2.le.trans ht_star_mem.1.2⟩, hcontra.le⟩)
    have hdecay := hV_decay_on t_star (hIcc_tilde ht_star_mem.1) hlt_s hκ_before
    have hnorm_s : ‖stateSpaceH1ToH (wa₁ s)‖ = ‖stateSpaceH1ToH wa₀‖ := by rw [hwa_init]
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀_gt1
    have hexp_lt1 : Real.exp (-lam * (t_star - s)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam_pos) (sub_pos.mpr hlt_s))
    have hκ_contra : ‖stateSpaceH1ToH (wa₁ t_star)‖ < κ := calc
      ‖stateSpaceH1ToH (wa₁ t_star)‖
          ≤ M₀ * Real.exp (-lam * (t_star - s)) * ‖stateSpaceH1ToH (wa₁ s)‖ := hdecay
      _ ≤ M₀ * Real.exp (-lam * (t_star - s)) * ‖stateSpaceH1ToH wa₀‖ :=
          mul_le_mul_of_nonneg_left hnorm_s.le (mul_nonneg hM₀_pos.le (Real.exp_pos _).le)
      _ ≤ M₀ * Real.exp (-lam * (t_star - s)) * ρ₀ :=
          mul_le_mul_of_nonneg_left hwa₀ (mul_nonneg hM₀_pos.le (Real.exp_pos _).le)
      _ = Real.exp (-lam * (t_star - s)) * κ := by
          dsimp only [ρ₀]; rw [mul_comm M₀, mul_assoc, mul_div_cancel₀ _ hM₀_pos.ne']
      _ < 1 * κ := mul_lt_mul_of_pos_right hexp_lt1 hκ_pos
      _ = κ := one_mul κ
    exact hκ_contra.not_ge ht_star_mem.2
  intro t ht
  have hwa_init : wa₁ s = wa₀ := ((isControlledStrongSolOn_def _ _ _ _ _).mp hstrong).1
  have hst : s ≤ t := ((mem_halfOpenHorizon_iff' hT).mp ht).1
  have hdecay : ‖stateSpaceH1ToH (wa₁ t)‖ ≤
      M₀ * Real.exp (-lam * (t - s)) * ‖stateSpaceH1ToH wa₀‖ := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [sub_self, mul_zero, Real.exp_zero, mul_one, hwa_init]
      exact le_mul_of_one_le_left (norm_nonneg (stateSpaceH1ToH wa₀)) hM₀_gt1.le
    · rw [← hwa_init]
      refine hV_decay_on t ht hlt fun τ hτ ↦ hκ_all τ ?_
      exact (mem_halfOpenHorizon_iff' hT).mpr ⟨hτ.1, (ENNReal.ofReal_le_ofReal
        (sub_le_sub_right hτ.2.le s)).trans_lt ((mem_halfOpenHorizon_iff' hT).mp ht).2⟩
  have hu_bd : |shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t))| ≤
      Real.exp (D_K * Real.sqrt lam * Real.log lam) * M₀ * Real.exp (-lam * (t - s)) *
        ‖stateSpaceH1ToH wa₀‖ :=
    ((abs_shiftedModalFeedbackLaw_le lam (stateSpaceH1ToH (wa₁ t))).trans
      (mul_le_mul (hK_bd hlam) hdecay (norm_nonneg _) (Real.exp_pos _).le)).trans_eq (by ring)
  exact ⟨by simpa only [κ, E, mul_assoc] using hκ_all t ht,
    by simpa only [M₀, E, mul_assoc] using hdecay,
    by simpa only [M₀, E, mul_assoc] using hu_bd⟩

/-! ### Section 3: Step 2 — Global $H^1$ Continuation (`T_H = ⊤`) -/

/-- **Step 2 global `H^1` continuation (Section 4 Step 2)**:
for any continuous linear feedback `G : StateSpaceH →L[ℝ] ℝ`, any maximal strong solution `wa₁` on
`[s, s + T_H)` that stays uniformly bounded in `StateSpaceH` (`L^2 × ℝ`) cannot blow up in
`StateSpaceH1` (`H^1_0 × ℝ`), forcing `T_H = ⊤`. -/
theorem eq_top_of_maximal_controlledStrongSolOn_bounded_stateSpaceH
    (G : StateSpaceH →L[ℝ] ℝ) {s : ℝ} {T_H : ℝ≥0∞} (hT : 0 < T_H)
    {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hstrong : IsControlledStrongSolOn s T_H wa₀ G wa₁)
    (hblow : T_H ≠ ⊤ → Tendsto (fun t ↦ ‖wa₁ t‖) (𝓝[<] (s + T_H.toReal)) atTop)
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (hbd : ∀ t ∈ halfOpenHorizon s T_H, ‖stateSpaceH1ToH (wa₁ t)‖ ≤ C_H) :
    T_H = ⊤ := by
  by_contra hne_top
  have hd_pos : 0 < T_H.toReal := ENNReal.toReal_pos hT.ne' hne_top
  set T : ℝ := s + T_H.toReal
  have hsT : s < T := by dsimp only [T]; linarith
  have hT_eq : T_H = ENNReal.ofReal T_H.toReal := (ENNReal.ofReal_toReal hne_top).symm
  have hhalf_eq : halfOpenHorizon s T_H = Ico s T := by rw [hT_eq, halfOpenHorizon_ofReal s hd_pos]
  let A : ℝ := C_H + ‖G‖ * C_H + 2 * C_H ^ 3
  let B : ℝ := 4 * C_H ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℝ := 1 / (4 * (B + 1) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let t₀ : ℝ := max s (T - δ)
  have hst₀ : s ≤ t₀ := le_max_left _ _
  have ht₀_lt_T : t₀ < T := max_lt hsT (by linarith)
  have ht₀_mem : t₀ ∈ halfOpenHorizon s T_H := by rw [hhalf_eq]; exact ⟨hst₀, ht₀_lt_T⟩
  have hT_sub_le : T - t₀ ≤ δ := by linarith [le_max_right s (T - δ)]
  have hsqrt_T_le : Real.sqrt (T - t₀) ≤ 1 / (2 * (B + 1)) := by
    refine (Real.sqrt_le_sqrt hT_sub_le).trans_eq ?_
    dsimp only [δ]
    have hsq_eq : 1 / (4 * (B + 1) ^ 2) = (1 / (2 * (B + 1))) ^ 2 := by field_simp; ring
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
  have hnonlin_bd : ∀ τ ∈ halfOpenHorizon s T_H,
      ‖shiftedNonlin (fun z ↦ G z) (wa₁ τ)‖ ≤ A + B * ‖wa₁ τ‖ := by
    intro τ hτ
    rw [shiftedNonlin_def]
    set z := stateSpaceH1ToH (wa₁ τ)
    have hz_le : ‖z‖ ≤ C_H := hbd τ hτ
    have h1 : ‖z.fst‖ ≤ C_H := (norm_stateSpaceH_fst_le z).trans hz_le
    have h2 : ‖boundaryLiftOp (G z)‖ ≤ ‖G‖ * C_H :=
      (norm_boundaryLiftOp_apply_le _).trans
        ((Real.norm_eq_abs _ ▸ G.le_opNorm z).trans
          (mul_le_mul_of_nonneg_left hz_le (norm_nonneg G)))
    have h3 : ‖cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst)‖ ≤
        2 * C_H ^ 3 + B * ‖wa₁ τ‖ := by
      have hcb := norm_cubicNemytskiiL2_shifted_le (wa₁ τ).fst (wa₁ τ).snd
      rw [← stateSpaceH1ToH_fst (wa₁ τ), ← stateSpaceH1ToH_snd (wa₁ τ)] at hcb
      change ‖cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst)‖ ≤
          (2 * z.snd ^ 2 + 4 * ‖z.fst‖ * ‖TauCeti.W1p.gradient ((wa₁ τ).fst : UnitIntervalH1)‖) *
            (|z.snd| + ‖z.fst‖) at hcb
      have ha_le : |z.snd| ≤ C_H := by
        have := hz_le; rw [norm_stateSpaceH] at this; linarith [norm_nonneg z.fst]
      have ha_sq : z.snd ^ 2 ≤ C_H ^ 2 := by
        rw [← sq_abs z.snd]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2
      have hsum_le : |z.snd| + ‖z.fst‖ ≤ C_H := by rwa [add_comm, ← norm_stateSpaceH]
      have hgrad_le : ‖TauCeti.W1p.gradient ((wa₁ τ).fst : UnitIntervalH1)‖ ≤ ‖wa₁ τ‖ :=
        (norm_gradient_le_norm_unitIntervalH10 (wa₁ τ).fst).trans
          (by rw [norm_stateSpaceH1]; exact le_add_of_nonneg_right (abs_nonneg _))
      have hfac1 : 2 * z.snd ^ 2 +
            4 * ‖z.fst‖ * ‖TauCeti.W1p.gradient ((wa₁ τ).fst : UnitIntervalH1)‖ ≤
          2 * C_H ^ 2 + 4 * C_H * ‖wa₁ τ‖ := by
        have hmul := mul_le_mul h1 hgrad_le (norm_nonneg _) hCH; linarith
      refine hcb.trans ((mul_le_mul hfac1 hsum_le (by positivity) (by positivity)).trans_eq ?_)
      dsimp only [B]; ring
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
      h3)).trans_eq (by dsimp only [A]; ring)
  set K_bd : ℝ := 2 * (‖(wa₁ t₀).fst‖ + C_H + Real.sqrt (T - t₀) * A)
  have h_unif_bd : ∀ t_star ∈ Ico t₀ T, ‖wa₁ t_star‖ ≤ K_bd := by
    intro t_star ht_star
    have ht_lt : ENNReal.ofReal (t_star - s) < T_H := by
      rw [hT_eq, ENNReal.ofReal_lt_ofReal_iff hd_pos]; linarith [ht_star.2]
    have hs_star : s ≤ t_star := hst₀.trans ht_star.1
    have hIcc_sub : Icc t₀ t_star ⊆ halfOpenHorizon s T_H := fun τ hτ ↦ by
      rw [hhalf_eq]; exact ⟨hst₀.trans hτ.1, hτ.2.trans_lt ht_star.2⟩
    have hmild := (hstrong.isShiftedMildSolOn G.continuous hs_star ht_lt).mono_Icc hst₀
      ht_star.1 le_rfl
    obtain ⟨_, _, _, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hmild
    have hmild_eq := ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat).2.1
    have hcont_Icc : ContinuousOn wa₁ (Icc t₀ t_star) :=
      (((isControlledStrongSolOn_def _ _ _ _ _).mp hstrong).2.1).mono hIcc_sub
    obtain ⟨t_max, ht_max_mem, ht_max_isMax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨t₀, left_mem_Icc.mpr ht_star.1⟩ : (Icc t₀ t_star).Nonempty) hcont_Icc.norm
    set M_star : ℝ := ‖wa₁ t_max‖
    have hM_nn : 0 ≤ M_star := norm_nonneg _
    let f : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)
    have hf_cont : ContinuousOn f (Icc t₀ t_star) :=
      (continuous_shiftedNonlin G.continuous).comp_continuousOn hcont_Icc
    have hf_bd : ∀ τ ∈ Icc t₀ t_star, ‖f τ‖ ≤ A + B * M_star := fun τ hτ ↦
      (hnonlin_bd τ (hIcc_sub hτ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht_max_isMax hτ) hB_nn))
    have hval_eq : TauCeti.W1p.value (mildHeatH10 t₀ (wa₁ t₀).fst f t_max : UnitIntervalH1) =
        TauCeti.W1p.value ((wa₁ t_max).fst : UnitIntervalH1) := by
      have hf_eq : f = fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst -
          boundaryLiftOp (G (stateSpaceH1ToH (wa₁ τ))) -
          cubicNemytskiiL2 (boundaryLiftOp (stateSpaceH1ToH (wa₁ τ)).snd +
            (stateSpaceH1ToH (wa₁ τ)).fst) := funext fun τ ↦ by
        dsimp only [f]; rw [shiftedNonlin_def]
      rw [value_mildHeatH10 (wa₁ t₀).fst hf_cont ht_max_mem, ← stateSpaceH1ToH_fst (wa₁ t₀),
        ← stateSpaceH1ToH_fst (wa₁ t_max), hmild_eq t_max ht_max_mem, mildHeatCurve_def, hf_eq]
    have hfst_eq : (wa₁ t_max).fst = mildHeatH10 t₀ (wa₁ t₀).fst f t_max :=
      (Subtype.ext (TauCeti.W1p.ext_value hval_eq)).symm
    have hfst_bd : ‖(wa₁ t_max).fst‖ ≤
        ‖(wa₁ t₀).fst‖ + Real.sqrt (t_max - t₀) * (A + B * M_star) := by
      rw [hfst_eq, mildHeatH10_split_eq (wa₁ t₀).fst hf_cont ht_max_mem]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_mildHeatH10_zero_forcing_le (wa₁ t₀).fst ht_max_mem.1)
        (norm_mildHeatH10_zero_init_le hf_cont (by positivity) hf_bd ht_max_mem))
    have hsnd_bd : |(wa₁ t_max).snd| ≤ C_H := by
      rw [← stateSpaceH1ToH_snd (wa₁ t_max)]
      have hz := hbd t_max (hIcc_sub ht_max_mem)
      rw [norm_stateSpaceH] at hz; linarith [norm_nonneg (stateSpaceH1ToH (wa₁ t_max)).fst]
    have hsqrt_le_T : Real.sqrt (t_max - t₀) ≤ Real.sqrt (T - t₀) :=
      Real.sqrt_le_sqrt (by linarith [ht_max_mem.2, ht_star.2])
    have hB_half : Real.sqrt (t_max - t₀) * B ≤ 1 / 2 := calc
      Real.sqrt (t_max - t₀) * B ≤ Real.sqrt (T - t₀) * B :=
        mul_le_mul_of_nonneg_right hsqrt_le_T hB_nn
      _ ≤ (1 / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right hsqrt_T_le hB_nn
      _ ≤ 1 / 2 := by rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    have hM_le : M_star ≤ ‖(wa₁ t₀).fst‖ + Real.sqrt (T - t₀) * A + (1 / 2) * M_star + C_H := by
      change ‖wa₁ t_max‖ ≤ _; rw [norm_stateSpaceH1]
      have hA_mul : Real.sqrt (t_max - t₀) * A ≤ Real.sqrt (T - t₀) * A :=
        mul_le_mul_of_nonneg_right hsqrt_le_T hA_nn
      have hB_mul : Real.sqrt (t_max - t₀) * B * M_star ≤ (1 / 2) * M_star :=
        mul_le_mul_of_nonneg_right hB_half hM_nn
      nlinarith
    have hM_final : M_star ≤ K_bd := by dsimp only [K_bd]; linarith
    exact (ht_max_isMax (right_mem_Icc.mpr ht_star.1)).trans hM_final
  obtain ⟨t_star, ht_gt, ht_ico⟩ := ((hblow hne_top).eventually (eventually_gt_atTop K_bd)).and
    (Ico_mem_nhdsLT ht₀_lt_T) |>.exists
  exact ht_gt.not_ge (h_unif_bd t_star ht_ico)

/-- **Steps 1–2 combined global strong well-posedness and exponential decay**:
there exist `D_K, D₃, D₄ ≥ 1` and `D₁, D₂ > 1` such that for any `λ > 2 π^2`, any `s : ℝ`, and any
compatible initial state `ya₀` satisfying `‖toShiftedStateH ya₀‖ ≤ ρ₀(λ)`, the shifted closed-loop
system admits a global strong solution `wa₁` on `[s, +∞)` (`T_H = ⊤`) satisfying the quantitative
exponential decay estimate `‖(w(t), a(t))‖_{\mathcal{H}} ≤ M₀ e^{-λ(t-s)} ‖toShiftedStateH ya₀‖`. -/
theorem exists_global_controlledStrongSol_of_compatible :
    ∃ D_K D₁ D₂ D₃ D₄ : ℝ,
      1 ≤ D_K ∧ 1 < D₁ ∧ 1 < D₂ ∧ 1 ≤ D₃ ∧ 1 ≤ D₄ ∧
      ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
        ‖(WithLp.toLp 2 (ackermannGainVec lam) :
          EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ ≤
          Real.exp (D_K * Real.sqrt lam * Real.log lam) ∧
        let M₀ := Real.exp ((D₃ + D₁ + D₂ / 2) * Real.sqrt lam * Real.log lam)
        let κ := (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(D₄ / 4) * Real.sqrt lam * Real.log lam)
        let ρ₀ := κ / M₀
        ∀ (s : ℝ) {ya₀ : StateSpaceH},
          SatisfiesCompatibility ya₀ →
          ‖toShiftedStateH ya₀‖ ≤ ρ₀ →
          ∃ (wa₀ : StateSpaceH1) (wa₁ : ℝ → StateSpaceH1),
            stateSpaceH1ToH wa₀ = toShiftedStateH ya₀ ∧
            IsControlledStrongSolOn s ⊤ wa₀ (shiftedModalFeedbackLaw lam) wa₁ ∧
            ∀ t ≥ s,
              ‖stateSpaceH1ToH (wa₁ t)‖ ≤
                M₀ * Real.exp (-lam * (t - s)) * ‖toShiftedStateH ya₀‖ ∧
              |shiftedModalFeedbackLaw lam (stateSpaceH1ToH (wa₁ t))| ≤
                Real.exp (D_K * Real.sqrt lam * Real.log lam) * M₀ *
                  Real.exp (-lam * (t - s)) * ‖toShiftedStateH ya₀‖ := by
  obtain ⟨D_K, D₁, D₂, D₃, D₄, hDK, hD₁, hD₂, hD₃, hD₄, hdecay⟩ :=
    exists_controlledStrongSol_apriori_decay
  refine ⟨D_K, D₁, D₂, D₃, D₄, hDK, hD₁, hD₂, hD₃, hD₄, fun {lam} hlam ↦ ?_⟩
  obtain ⟨hK_bd, hstep1⟩ := hdecay hlam
  refine ⟨hK_bd, fun s {ya₀} hcomp hrho ↦ ?_⟩
  obtain ⟨wa₀, hwa₀, T_H, hT_pos, wa₁, hstrong, _, hblow⟩ :=
    existsUnique_maximal_controlledStrongSolOn_shiftedModalFeedbackLaw lam s hcomp
  have hwa₀_le : ‖stateSpaceH1ToH wa₀‖ ≤
      ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(D₄ / 4) * Real.sqrt lam * Real.log lam)) /
        Real.exp ((D₃ + D₁ + D₂ / 2) * Real.sqrt lam * Real.log lam) := by
    rwa [hwa₀]
  have hbound_all := hstep1 hstrong hT_pos hwa₀_le
  have hT_top : T_H = ⊤ :=
    eq_top_of_maximal_controlledStrongSolOn_bounded_stateSpaceH (shiftedModalFeedbackLaw lam)
      hT_pos hstrong hblow (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _)).le
      fun t ht ↦ (hbound_all t ht).1
  subst hT_top
  refine ⟨wa₀, wa₁, hwa₀, hstrong, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ halfOpenHorizon s ⊤ := by rwa [halfOpenHorizon_top, mem_Ici]
  have hres := hbound_all t ht_mem
  rw [hwa₀] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-! ### Section 4: Step 3 — Quantitative Rapid Stabilization (Theorem 1.1 & Remark 4.1) -/

private lemma modalFeedbackLaw_opNorm_le_of_ackermann (lam : ℝ) :
    ‖modalFeedbackLaw lam‖ ≤
      2 * ‖(WithLp.toLp 2 (ackermannGainVec lam) :
        EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ya ↦ ?_
  rw [← shiftedModalFeedbackLaw_toShiftedStateH]
  exact (abs_shiftedModalFeedbackLaw_le lam (toShiftedStateH ya)).trans
    ((mul_le_mul_of_nonneg_left (norm_toShiftedStateH_le ya) (norm_nonneg _)).trans_eq (by ring))

private lemma isAllenCahnMildSolFrom_zero (lam s : ℝ) :
    IsAllenCahnMildSolFrom s 0 (fun _ ↦ modalFeedbackLaw lam ((0 : StateSpaceH)))
      (fun _ ↦ 0) := by
  rw [isAllenCahnMildSolFrom_def]
  intro T hT
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn hT, map_zero]
  simp only [map_zero]
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨continuousOn_const, IntervalIntegrable.zero,
    fun t _ ↦ by simp, (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
      ⟨continuousOn_const, fun t _ ↦ ?_, ⟨fun _ ↦ 0, MemLp.zero, Eventually.of_forall fun _ ↦ ?_⟩⟩⟩
  · have harg : (0 : StateSpaceH).fst - boundaryLiftOp 0 -
        cubicNemytskiiL2 (boundaryLiftOp (0 : StateSpaceH).snd + (0 : StateSpaceH).fst) = 0 := by
      change (0 : UnitIntervalL2) - boundaryLiftOp 0 - cubicNemytskiiL2 (boundaryLiftOp 0 + 0) = 0
      rw [map_zero, add_zero, cubicNemytskiiL2_zero, sub_zero, sub_zero]
    have hzero : (fun τ : ℝ ↦ TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal
        ((0 : StateSpaceH).fst - boundaryLiftOp 0 - cubicNemytskiiL2
          (boundaryLiftOp (0 : StateSpaceH).snd + (0 : StateSpaceH).fst))) = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [harg, map_zero]
    rw [hzero, intervalIntegral.integral_zero, add_zero]
    change _ =
      TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - s).toNNReal (0 : UnitIntervalL2)
    rw [map_zero]; rfl
  · rw [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]; rfl

/-- **Section 4 Step 3 (Quantitative rapid stabilization with explicit modal feedback)**:
there exists a universal constant `D ≥ 1` such that for every `λ > 2 π^2`,
`‖modalFeedbackLaw lam‖ ≤ exp(D √λ ln λ)` and for every `s : ℝ` and initial state
`ya₀ ∈ \mathcal{H}` with `‖ya₀‖ ≤ exp(-D √λ ln λ)`, the closed-loop system under
`modalFeedbackLaw lam` admits a unique global mild solution `ya` on `[s, +∞)` satisfying
`|modalFeedbackLaw lam (ya t)| + ‖ya t‖ ≤ exp(D √λ ln λ) exp(-λ (t - s)) ‖ya₀‖` for all `t ≥ s`. -/
theorem modalFeedbackLaw_quantitative_stabilization :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      ‖modalFeedbackLaw lam‖ ≤ Real.exp (D * Real.sqrt lam * Real.log lam) ∧
      ∀ (s : ℝ) (ya₀ : StateSpaceH),
        ‖ya₀‖ ≤ Real.exp (-D * Real.sqrt lam * Real.log lam) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya t)) ya ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya' t)) ya' →
            Set.EqOn ya' ya (Ici s)) ∧
          ∀ t ≥ s,
            |modalFeedbackLaw lam (ya t)| + ‖ya t‖ ≤
              Real.exp (D * Real.sqrt lam * Real.log lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
  obtain ⟨D_K, D₁, D₂, D₃, D₄, hDK, hD₁, hD₂, hD₃, hD₄, hglobal⟩ :=
    exists_global_controlledStrongSol_of_compatible
  let D : ℝ := D_K + D₃ + D₁ + D₂ / 2 + D₄ / 4 + 3
  refine ⟨D, by dsimp only [D]; linarith, fun {lam} hlam ↦ ?_⟩
  obtain ⟨hK_bd, hsol_compat⟩ := hglobal hlam
  set E : ℝ := Real.sqrt lam * Real.log lam
  have hE_pos : 0 < E := sqrt_mul_log_pos hlam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hlam_gt18 : (18 : ℝ) < lam := by nlinarith [Real.pi_gt_three]
  have hE_ge : lam ≤ Real.exp E := lam_le_exp_sqrt_mul_log hlam
  have hsqrt_le_E : Real.sqrt lam ≤ E := by
    have hlog := one_lt_log_of_two_pi_sq_lt hlam; nlinarith [Real.sqrt_nonneg lam]
  set M₀ : ℝ := Real.exp ((D₃ + D₁ + D₂ / 2) * E)
  set κ : ℝ := (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(D₄ / 4) * E)
  set ρ₀ : ℝ := κ / M₀
  have hM₀_ge1 : 1 ≤ M₀ := Real.one_le_exp (by positivity)
  have hK_opNorm : ‖modalFeedbackLaw lam‖ ≤ Real.exp (D * E) := by
    have h2 : (2 : ℝ) ≤ Real.exp E := (by linarith : (2 : ℝ) ≤ lam).trans hE_ge
    calc ‖modalFeedbackLaw lam‖
        ≤ 2 * Real.exp (D_K * E) := (modalFeedbackLaw_opNorm_le_of_ackermann lam).trans
            (mul_le_mul_of_nonneg_left (by simpa only [E, mul_assoc] using hK_bd) zero_le_two)
      _ ≤ Real.exp E * Real.exp (D_K * E) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp ((D_K + 1) * E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (D * E) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hE_pos.le)
  refine ⟨by simpa only [E, mul_assoc] using hK_opNorm, fun s ya₀ hya₀ ↦ ?_⟩
  have huniq : ∀ (ya₁ ya₂ : ℝ → StateSpaceH),
      IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya₁ t)) ya₁ →
      IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya₂ t)) ya₂ →
      Set.EqOn ya₁ ya₂ (Ici s) := fun ya₁ ya₂ hy₁ hy₂ t ht ↦
    eqOn_allenCahnMildSolOn_lipschitzFeedback ht (norm_nonneg (modalFeedbackLaw lam))
      (modalFeedbackLaw lam)
      (fun x y ↦ by rw [← Real.norm_eq_abs, ← map_sub]; exact (modalFeedbackLaw lam).le_opNorm _)
      ((isAllenCahnMildSolFrom_def _ _ _ _).mp hy₁ t ht)
      ((isAllenCahnMildSolFrom_def _ _ _ _).mp hy₂ t ht) (right_mem_Icc.mpr ht)
  by_cases hzero : ya₀ = 0
  · subst hzero
    refine ⟨fun _ ↦ 0, isAllenCahnMildSolFrom_zero lam s, fun ya' hy' ↦ huniq ya' _ hy'
      (isAllenCahnMildSolFrom_zero lam s), fun t ht ↦ by simp⟩
  have h4ya₀_le_ρ₀ : 4 * ‖ya₀‖ ≤ ρ₀ := by
    have hpow2 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (7 / 2 : ℝ) ≤ 4)).trans_eq
        (by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
    have h4_le : 4 * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ Real.exp E := by
      have hmul : (4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (7 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num,
          ← Real.rpow_add zero_lt_two]; congr 1; norm_num
      exact hmul ▸ hpow2.trans ((by linarith : (16 : ℝ) ≤ lam).trans hE_ge)
    have hinv_le : Real.exp (-E) ≤ 1 / (4 * (2 : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h4_le
    have hρ₀_eq : ρ₀ = (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) *
        Real.exp (-(D₃ + D₁ + D₂ / 2 + D₄ / 4) * E) := by
      dsimp only [ρ₀, κ, M₀]
      rw [Real.rpow_neg zero_le_two, ← one_div, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    have hD_ge : D₃ + D₁ + D₂ / 2 + D₄ / 4 + 1 ≤ D := by dsimp only [D]; linarith
    calc 4 * ‖ya₀‖ ≤ 4 * Real.exp (-D * E) :=
          mul_le_mul_of_nonneg_left (by simpa only [E, mul_assoc] using hya₀) zero_le_four
      _ ≤ 4 * Real.exp (-(D₃ + D₁ + D₂ / 2 + D₄ / 4 + 1) * E) := by gcongr
      _ = 4 * (Real.exp (-E) * Real.exp (-(D₃ + D₁ + D₂ / 2 + D₄ / 4) * E)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ 4 * ((1 / (4 * (2 : ℝ) ^ (3 / 2 : ℝ))) *
            Real.exp (-(D₃ + D₁ + D₂ / 2 + D₄ / 4) * E)) := by gcongr
      _ = ρ₀ := by rw [hρ₀_eq]; ring
  set G : StateSpaceH →L[ℝ] ℝ := shiftedModalFeedbackLaw lam
  set r : ℝ := ‖toShiftedStateH ya₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr ((map_ne_zero_iff _ toShiftedStateH.injective).mpr hzero)
  have hr_le : r ≤ 2 * ‖ya₀‖ := norm_toShiftedStateH_le ya₀
  obtain ⟨T₁, hT₁, hloc⟩ :=
    existsUnique_local_shiftedMildSol_lipschitzFeedback (norm_nonneg G) hr_pos
  set δ_loc : ℝ := min T₁ (1 / Real.sqrt lam)
  have hδ_pos : 0 < δ_loc := lt_min hT₁ (div_pos one_pos (Real.sqrt_pos.mpr hlam_pos))
  set t₂ : ℝ := s + δ_loc
  have hst₂ : s < t₂ := by dsimp only [t₂]; linarith
  have ht₂_le : t₂ ≤ s + T₁ := by
    dsimp only [t₂, δ_loc]; linarith [min_le_left T₁ (1 / Real.sqrt lam)]
  have hδ_le_inv_sqrt : δ_loc ≤ 1 / Real.sqrt lam := min_le_right T₁ (1 / Real.sqrt lam)
  obtain ⟨wa_loc, hloc_sol, hloc_bd, _⟩ := hloc G (map_zero G)
    (fun wa₁ wa₂ ↦ by rw [← Real.norm_eq_abs, ← map_sub]; exact G.le_opNorm _)
    hst₂.le ht₂_le le_rfl
  obtain ⟨_, _, _, hloc_heat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hloc_sol
  obtain ⟨_, _, wH1_loc, _, hw_val_loc⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hloc_heat
  have hae_mem : ∀ᵐ τ ∂volume.restrict (Ioo s t₂),
      τ ∈ Ioo s t₂ ∧ TauCeti.W1p.value (wH1_loc τ : UnitIntervalH1) = (wa_loc τ).fst :=
    (ae_restrict_mem measurableSet_Ioo).and hw_val_loc
  have hne : (ae (volume.restrict (Ioo s t₂))).NeBot := by
    rw [ae_neBot]; intro hzero_meas
    have hvol : volume (Ioo s t₂) = 0 := by
      rw [← univ_inter (Ioo s t₂), ← Measure.restrict_apply MeasurableSet.univ, hzero_meas]; simp
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith [hst₂]
  obtain ⟨T_tilde, hT_tilde_ioo, hT_tilde_val⟩ := @Filter.Eventually.exists _ _ _ hne hae_mem
  let y_tilde : StateSpaceH := toShiftedStateH.symm (wa_loc T_tilde)
  have hcompat_tilde : SatisfiesCompatibility y_tilde := by
    rw [satisfiesCompatibility_def]; refine ⟨wH1_loc T_tilde, ?_⟩; rw [hT_tilde_val]
    change (wa_loc T_tilde).fst = (toShiftedStateH.symm (wa_loc T_tilde)).fst -
      boundaryLiftOp (toShiftedStateH.symm (wa_loc T_tilde)).snd
    rw [toShiftedStateH_symm_apply]; simp [add_sub_cancel_right]
  have htilde_norm : ‖toShiftedStateH y_tilde‖ ≤ ρ₀ := by
    dsimp only [y_tilde]; rw [toShiftedStateH.apply_symm_apply]
    exact (hloc_bd T_tilde (Ioo_subset_Icc_self hT_tilde_ioo)).trans (by linarith)
  obtain ⟨wa₀_H1, wa₁_glob, hwa₀_eq, hstrong_glob, hglob_decay⟩ :=
    hsol_compat T_tilde hcompat_tilde (by simpa only [E, mul_assoc] using htilde_norm)
  let wa : ℝ → StateSpaceH := fun t ↦ if t ≤ T_tilde then wa_loc t else stateSpaceH1ToH (wa₁_glob t)
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have hwa_Ttilde : wa T_tilde = wa_loc T_tilde := by simp [wa]
  have hwa₁_Ttilde : stateSpaceH1ToH (wa₁_glob T_tilde) = wa_loc T_tilde := by
    have hinit := ((isControlledStrongSolOn_def _ _ _ _ _).mp hstrong_glob).1
    rw [hinit, hwa₀_eq]; dsimp only [y_tilde]; exact toShiftedStateH.apply_symm_apply _
  have hwa_sol_on : ∀ T ≥ s, IsShiftedMildSolOn s T (toShiftedStateH ya₀)
      (fun τ ↦ G (wa τ)) wa := by
    intro T hT
    have hloc_sub : ∀ T' ∈ Icc s T_tilde,
        IsShiftedMildSolOn s T' (toShiftedStateH ya₀) (fun τ ↦ G (wa τ)) wa := by
      intro T' hT'
      have hsub := hloc_sol.mono_Icc le_rfl hT'.1 (hT'.2.trans hT_tilde_ioo.2.le)
      rw [hloc_sol.init hst₂.le] at hsub
      have heq : Set.EqOn wa_loc wa (Icc s T') := fun τ hτ ↦ by
        dsimp only [wa]; rw [ite_eq_left (hτ.2.trans hT'.2)]
      have heq_ctrl : (fun τ ↦ G (wa_loc τ)) =ᵐ[volume.restrict (Ioo s T')] fun τ ↦ G (wa τ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [heq (Ioo_subset_Icc_self hτ)]
      exact ((IsShiftedMildSolOn.congr_control hT'.1 heq_ctrl).mp hsub).congr_sol heq
    rcases le_or_gt T T_tilde with hle | hgt
    · exact hloc_sub T ⟨hT, hle⟩
    · have h1 := hloc_sub T_tilde ⟨hT_tilde_ioo.1.le, le_rfl⟩
      have h2_raw := hstrong_glob.isShiftedMildSolOn G.continuous hgt.le ENNReal.ofReal_lt_top
      have heq2 : Set.EqOn (fun τ ↦ stateSpaceH1ToH (wa₁_glob τ)) wa (Icc T_tilde T) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
        · dsimp only; rw [hwa₁_Ttilde, hwa_Ttilde]
        · dsimp only [wa]; rw [ite_eq_right hτ_gt.not_ge]
      have heq2_ctrl :
          (fun τ ↦ G (stateSpaceH1ToH (wa₁_glob τ))) =ᵐ[volume.restrict (Ioo T_tilde T)]
            fun τ ↦ G (wa τ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [show stateSpaceH1ToH (wa₁_glob τ) = wa τ from heq2 (Ioo_subset_Icc_self hτ)]
      have h2 : IsShiftedMildSolOn T_tilde T (wa T_tilde) (fun τ ↦ G (wa τ)) wa := by
        have h2' := ((IsShiftedMildSolOn.congr_control hgt.le heq2_ctrl).mp h2_raw).congr_sol heq2
        rwa [hwa₀_eq, show toShiftedStateH y_tilde = wa T_tilde by
          dsimp only [y_tilde]; rw [toShiftedStateH.apply_symm_apply, hwa_Ttilde]] at h2'
      exact h1.trans hT_tilde_ioo.1.le hgt.le h2
  have hya_sol : IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya t)) ya := by
    rw [isAllenCahnMildSolFrom_def]
    intro T hT
    rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn hT]
    have hyw : (fun t ↦ toShiftedStateH (ya t)) = wa :=
      funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
    have hctrl : (fun t ↦ modalFeedbackLaw lam (ya t)) = fun t ↦ G (wa t) := by
      ext t; dsimp only [G, ya]
      rw [← shiftedModalFeedbackLaw_toShiftedStateH, toShiftedStateH.apply_symm_apply]
    rw [hyw, hctrl]; exact hwa_sol_on T hT
  refine ⟨ya, hya_sol, fun ya' hy' ↦ huniq ya' ya hy' hya_sol, fun t ht ↦ ?_⟩
  have htau_sqrt : ∀ {τ : ℝ}, τ ≤ t₂ → lam * (τ - s) ≤ Real.sqrt lam := fun {τ} hτ ↦ by
    have hts_le : τ - s ≤ 1 / Real.sqrt lam :=
      (show τ - s ≤ δ_loc by dsimp only [t₂] at hτ; linarith).trans hδ_le_inv_sqrt
    calc lam * (τ - s) ≤ lam * (1 / Real.sqrt lam) := mul_le_mul_of_nonneg_left hts_le hlam_pos.le
      _ = Real.sqrt lam := by
          rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hlam_pos).ne',
            Real.mul_self_sqrt hlam_pos.le]
  have hwa_decay :
      ‖wa t‖ ≤ 4 * M₀ * Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
    rcases le_or_gt t T_tilde with hle | hgt
    · have ht_icc : t ∈ Icc s t₂ := ⟨ht, hle.trans hT_tilde_ioo.2.le⟩
      have h1 : ‖wa t‖ ≤ 4 * ‖ya₀‖ := by
        dsimp only [wa]; rw [ite_eq_left hle]; exact (hloc_bd t ht_icc).trans (by linarith)
      have hexp_ge1 : 1 ≤ Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [htau_sqrt ht_icc.2])
      calc ‖wa t‖ ≤ 4 * ‖ya₀‖ := h1
        _ ≤ 4 * (M₀ * (Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)))) * ‖ya₀‖ := by
            have := one_le_mul_of_one_le_of_one_le hM₀_ge1 hexp_ge1
            nlinarith [norm_nonneg ya₀]
        _ = 4 * M₀ * Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by ring
    · have h1 : ‖stateSpaceH1ToH (wa₁_glob t)‖ ≤
          M₀ * Real.exp (-lam * (t - T_tilde)) * ‖toShiftedStateH y_tilde‖ := by
        simpa only [M₀, E, mul_assoc] using (hglob_decay t hgt.le).1
      have hnorm_tilde : ‖toShiftedStateH y_tilde‖ ≤ 4 * ‖ya₀‖ := by
        dsimp only [y_tilde]; rw [toShiftedStateH.apply_symm_apply]
        exact (hloc_bd T_tilde (Ioo_subset_Icc_self hT_tilde_ioo)).trans (by linarith)
      have hexp_split : Real.exp (-lam * (t - T_tilde)) ≤
          Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [htau_sqrt hT_tilde_ioo.2.le])
      dsimp only [wa]; rw [ite_eq_right hgt.not_ge]
      calc ‖stateSpaceH1ToH (wa₁_glob t)‖
          ≤ M₀ * Real.exp (-lam * (t - T_tilde)) * ‖toShiftedStateH y_tilde‖ := h1
        _ ≤ M₀ * (Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s))) * (4 * ‖ya₀‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (by positivity)) hnorm_tilde
              (norm_nonneg _) (by positivity)
        _ = 4 * M₀ * Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by ring
  have hya_bd :
      ‖ya t‖ ≤ 8 * M₀ * Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ :=
    (norm_toShiftedStateH_symm_le (wa t)).trans
      ((mul_le_mul_of_nonneg_left hwa_decay zero_le_two).trans_eq (by ring))
  have hu_bd : |modalFeedbackLaw lam (ya t)| ≤ 4 * Real.exp (D_K * E) * M₀ *
      Real.exp (Real.sqrt lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
    have hctrl_eq : modalFeedbackLaw lam (ya t) = G (wa t) := by
      dsimp only [G, ya]
      rw [← shiftedModalFeedbackLaw_toShiftedStateH, toShiftedStateH.apply_symm_apply]
    rw [hctrl_eq]
    exact ((abs_shiftedModalFeedbackLaw_le lam (wa t)).trans (mul_le_mul
      (by simpa only [E, mul_assoc] using hK_bd) hwa_decay (norm_nonneg _)
      (Real.exp_pos _).le)).trans_eq (by ring)
  have hcoeff_le : (4 * Real.exp (D_K * E) + 8) * M₀ * Real.exp (Real.sqrt lam) ≤
      Real.exp (D * E) := by
    have hDK_ge1 : 1 ≤ Real.exp (D_K * E) := Real.one_le_exp (by positivity)
    have h12 : 4 * Real.exp (D_K * E) + 8 ≤ 12 * Real.exp (D_K * E) := by linarith
    have h12_le : (12 : ℝ) ≤ Real.exp E := (by linarith : (12 : ℝ) ≤ lam).trans hE_ge
    have hexp_sqrt : Real.exp (Real.sqrt lam) ≤ Real.exp E := Real.exp_le_exp.mpr hsqrt_le_E
    calc (4 * Real.exp (D_K * E) + 8) * M₀ * Real.exp (Real.sqrt lam)
        ≤ (Real.exp E * Real.exp (D_K * E)) * M₀ * Real.exp E := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (h12.trans (mul_le_mul_of_nonneg_right h12_le (Real.exp_pos _).le)) (by positivity))
            hexp_sqrt (Real.exp_pos _).le (by positivity)
      _ = Real.exp ((D_K + D₃ + D₁ + D₂ / 2 + 2) * E) := by
          dsimp only [M₀]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (D * E) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hE_pos.le)
  calc |modalFeedbackLaw lam (ya t)| + ‖ya t‖
      ≤ (4 * Real.exp (D_K * E) + 8) * M₀ * Real.exp (Real.sqrt lam) *
          Real.exp (-lam * (t - s)) * ‖ya₀‖ := by linarith
    _ ≤ Real.exp (D * Real.sqrt lam * Real.log lam) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
        simpa only [E, mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le)
            (norm_nonneg ya₀)

/-- **Theorem 1.1 (`\label{qu-ra-sta}`, Quantitative rapid stabilization)**:
there exists a universal constant `D ≥ 1` such that for every `λ > 2 π^2`, there exists a
continuous linear feedback law `K : \mathcal{H} →L[ℝ] ℝ` factoring through the finite-dimensional
low-frequency modes `lowFreqModeMap N` (with `‖K‖ ≤ exp(D √λ ln λ)`) such that for every `s : ℝ`
(in particular `s ≥ 0`) and every initial datum `ya₀ ∈ \mathcal{H}` with
`‖ya₀‖ ≤ exp(-D √λ ln λ)`, the closed-loop system with `u(t) = K (ya(t))` admits a unique global
mild solution `ya` on `[s, +∞)` satisfying
`|K (ya t)| + ‖ya t‖ ≤ exp(D √λ ln λ) exp(-λ (t - s)) ‖ya₀‖` for all `t ≥ s`. -/
theorem exists_quantitative_rapid_stabilization :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      ∃ (N : ℕ) (K_low : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ),
        let K : StateSpaceH →L[ℝ] ℝ := K_low.comp (lowFreqModeMap N)
        ‖K‖ ≤ Real.exp (D * Real.sqrt lam * Real.log lam) ∧
        ∀ (s : ℝ) (ya₀ : StateSpaceH),
          ‖ya₀‖ ≤ Real.exp (-D * Real.sqrt lam * Real.log lam) →
          ∃ ya : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ K (ya t)) ya ∧
            (∀ ya' : ℝ → StateSpaceH,
              IsAllenCahnMildSolFrom s ya₀ (fun t ↦ K (ya' t)) ya' →
              Set.EqOn ya' ya (Ici s)) ∧
            ∀ t ≥ s,
              |K (ya t)| + ‖ya t‖ ≤
                Real.exp (D * Real.sqrt lam * Real.log lam) * Real.exp (-lam * (t - s)) *
                  ‖ya₀‖ := by
  obtain ⟨D, hD, hmain⟩ := modalFeedbackLaw_quantitative_stabilization
  refine ⟨D, hD, fun {lam} hlam ↦ ?_⟩
  exact ⟨modalCutoffN lam, innerSL ℝ (WithLp.toLp 2 (ackermannGainVec lam)), by
    simpa only [← modalFeedbackLaw_def] using hmain hlam⟩

/-- **Remark 4.1 (`\label{quant-re}`, Sub-exponential `λ^{p/(p+1)}` cost bound)**:
for every `p > 1`, there exists `D_p ≥ 1` such that for every `λ > 2 π^2`, the bound
`D √λ ln λ ≤ D_p λ^{p/(p+1)}` holds and hence Theorem 1.1 holds with `exp(±D_p λ^{p/(p+1)})`
in place of `exp(±D √λ ln λ)`. -/
theorem exists_quantitative_rapid_stabilization_rpow {p : ℝ} (hp : 1 < p) :
    ∃ D_p : ℝ, 1 ≤ D_p ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      ‖modalFeedbackLaw lam‖ ≤ Real.exp (D_p * lam ^ (p / (p + 1))) ∧
      ∀ (s : ℝ) (ya₀ : StateSpaceH),
        ‖ya₀‖ ≤ Real.exp (-D_p * lam ^ (p / (p + 1))) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya t)) ya ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya' t)) ya' →
            Set.EqOn ya' ya (Ici s)) ∧
          ∀ t ≥ s,
            |modalFeedbackLaw lam (ya t)| + ‖ya t‖ ≤
              Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
  obtain ⟨D, hD, hmain⟩ := modalFeedbackLaw_quantitative_stabilization
  let ε : ℝ := (p - 1) / (2 * (p + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
  let D_p : ℝ := D / ε
  have hDp_ge : 1 ≤ D_p := by dsimp only [D_p]; rw [one_le_div hε_pos]; linarith
  refine ⟨D_p, hDp_ge, fun {lam} hlam ↦ ?_⟩
  obtain ⟨hK_bd, hstab⟩ := hmain hlam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hexp_sum : 1 / 2 + ε = p / (p + 1) := by
    dsimp only [ε]; field_simp [show p + 1 ≠ 0 by linarith]; ring
  have hlog_le : Real.sqrt lam * Real.log lam ≤ lam ^ (p / (p + 1)) / ε := by
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hlam_pos.le hε_pos)
      (Real.sqrt_nonneg lam)
    calc Real.sqrt lam * Real.log lam ≤ Real.sqrt lam * (lam ^ ε / ε) := hmul
      _ = (lam ^ (1 / (2 : ℝ)) * lam ^ ε) / ε := by rw [Real.sqrt_eq_rpow, mul_div_assoc']
      _ = lam ^ (p / (p + 1)) / ε := by rw [← Real.rpow_add hlam_pos, hexp_sum]
  have hcost_le : D * Real.sqrt lam * Real.log lam ≤ D_p * lam ^ (p / (p + 1)) := by
    calc D * Real.sqrt lam * Real.log lam = D * (Real.sqrt lam * Real.log lam) := by ring
      _ ≤ D * (lam ^ (p / (p + 1)) / ε) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = D_p * lam ^ (p / (p + 1)) := by dsimp only [D_p]; ring
  have hexp_pos_le :
      Real.exp (D * Real.sqrt lam * Real.log lam) ≤ Real.exp (D_p * lam ^ (p / (p + 1))) :=
    Real.exp_le_exp.mpr hcost_le
  have hexp_neg_le :
      Real.exp (-D_p * lam ^ (p / (p + 1))) ≤ Real.exp (-D * Real.sqrt lam * Real.log lam) :=
    Real.exp_le_exp.mpr (by linarith)
  refine ⟨hK_bd.trans hexp_pos_le, fun s ya₀ hya₀ ↦ ?_⟩
  obtain ⟨ya, hsol, huniq, hdec⟩ := hstab s ya₀ (hya₀.trans hexp_neg_le)
  exact ⟨ya, hsol, huniq, fun t ht ↦ (hdec t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_pos_le (Real.exp_pos _).le)
      (norm_nonneg ya₀))⟩

end Papers.arxiv_2607_03031
end
