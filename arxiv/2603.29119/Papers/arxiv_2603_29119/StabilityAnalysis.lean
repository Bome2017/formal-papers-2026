module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.TransportBackstepping
public import Papers.arxiv_2603_29119.DeepONetApprox

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Semi-Global Practical Stability Analysis (Theorem 1) and DeepONet Closed-Loop Bridges

Formalization of Section 4, Theorem 1 (`\label{thm:main-result}`,
`eq:epstar`, `Ω(ε, R)`), and Appendix A.2 Part (c) of
`arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi, 2026), together with the
end-to-end DeepONet closed-loop instantiation and approximation bridges:

- **Error amplification, error thresholds, and initial domain radii**:
  `case1Error`, `case2Error`, `barAlpha`, `epsStarCase1`, `epsStarCase2`, `initRegionRadius`.
- **Single-step prediction error propagation (Appendix A.2 Part (c))**:
  `predictorOp_eval_zero_eq_state`, `case1_step_error_bound`, `case2_step_error_bound`.
- **Theorem 1**:
  `thm_main_result_case1` (uniform sampling, multi-step operator approximation with
  $\delta_1(\varepsilon) = \varepsilon$) and `thm_main_result_case2` (bounded non-uniform
  sampling, endpoint predictor approximation with
  $\delta_2(\varepsilon) = \varepsilon \, e^{h C_f (1 + C_\kappa)}$).
- **DeepONet closed-loop and approximation bridges**:
  `StateHistoryDeepONet.evalHistory`, `exists_case1ClosedLoop_of_deepONet`,
  `exists_case2ClosedLoop_of_deepONet`, `case1_approx_of_deepONet`, `case2_approx_of_deepONet`.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec:stability}`, Eqs. (18)–(22),
  Theorem 1 `\label{thm:main-result}`) and Appendix A.2 Part (c).

## Formalization Notes

- Appendix A.2 Part (c)(i) in `main.tex` claims the pointwise prediction mismatch satisfies
  $|\hat{Z}(t) - X(t+D)| \le \varepsilon$ on $[T_i, T_{i+1})$ in Case 1; because the delayed plant
  receives the approximate control $U(\tau) = \kappa(\hat{Z}(\tau))$, the true trajectory deviates
  from the exact nominal predictor rollout by up to $C_\kappa (e^{C_f h} - 1)\varepsilon$, yielding
  `(1 + Cκ * (Real.exp (Cf * h) - 1)) * ε`. Theorem 1 remains valid with
  $\delta_1(\varepsilon) = \varepsilon$ by absorbing the constant factor
  `G₁ := 1 + Cκ * (Real.exp (Cf * h) - 1)` into `αStar`. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Error Constants, Thresholds, and Admissible Initial-State Radii -/

section StabilityConstants

/-- Case 1 single-interval prediction mismatch amplification `(1 + Cκ * (exp (Cf * h) - 1)) * ε`,
combining the operator approximation error `ε` with plant-divergence growth over
`[T_i, T_{i+1})`. -/
@[expose] noncomputable def case1Error (h Cf Cκ ε : ℝ) : ℝ :=
  (1 + Cκ * (Real.exp (Cf * h) - 1)) * ε

/-- Defining formula for `case1Error`. -/
theorem case1Error_def (h Cf Cκ ε : ℝ) :
    case1Error h Cf Cκ ε = (1 + Cκ * (Real.exp (Cf * h) - 1)) * ε := rfl

theorem case1Error_nonneg {h Cf Cκ ε : ℝ} (hh : 0 ≤ h) (hCf : 0 ≤ Cf) (hCκ : 0 ≤ Cκ)
    (hε : 0 ≤ ε) : 0 ≤ case1Error h Cf Cκ ε := by
  have hexp : 1 ≤ Real.exp (Cf * h) := Real.one_le_exp (mul_nonneg hCf hh)
  dsimp only [case1Error]
  exact mul_nonneg (by nlinarith) hε

/-- Case 2 propagated error function `δ₂(ε) = ε * flowLipConst h Cf Cκ` (`Eq. (22)`). -/
@[expose] noncomputable def case2Error (h Cf Cκ ε : ℝ) : ℝ :=
  ε * flowLipConst h Cf Cκ

/-- Defining formula for `case2Error`. -/
theorem case2Error_def (h Cf Cκ ε : ℝ) :
    case2Error h Cf Cκ ε = ε * flowLipConst h Cf Cκ := rfl

theorem case2Error_nonneg {h Cf Cκ ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ case2Error h Cf Cκ ε :=
  mul_nonneg hε (flowLipConst_pos h Cf Cκ).le

/-- Diagonal slice `barAlpha βStar r := βStar r 0` of a class-$\mathcal{KL}$ gain. -/
@[expose] def barAlpha (βStar : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  βStar r 0

/-- Defining formula for `barAlpha`. -/
theorem barAlpha_def (βStar : ℝ → ℝ → ℝ) (r : ℝ) : barAlpha βStar r = βStar r 0 := rfl

/-- `barAlpha βStar` belongs to class $\mathcal{K}_\infty$ whenever `βStar ∈ \mathcal{KL}` and
`r ≤ βStar r 0` for `r ≥ 0`. -/
theorem isClassKInf_barAlpha {βStar : ℝ → ℝ → ℝ} (hβStar : ODE.IsClassKL βStar)
    (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0) : ODE.IsClassKInf (barAlpha βStar) :=
  ⟨hβStar.isClassK_left le_rfl,
    Filter.tendsto_atTop_mono' atTop (f₁ := fun r ↦ r)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact hβ_ge r hr)
      tendsto_id⟩

/-- Case 1 maximal tolerable approximation error `ε*(R) = (α*)⁻¹(R)`. -/
@[expose] noncomputable def epsStarCase1 (αStar : ℝ → ℝ) (hαStar : ODE.IsClassKInf αStar)
    (R : ℝ) : ℝ :=
  classKInfInv αStar hαStar R

/-- Defining formula for `epsStarCase1`. -/
theorem epsStarCase1_def (αStar : ℝ → ℝ) (hαStar : ODE.IsClassKInf αStar) (R : ℝ) :
    epsStarCase1 αStar hαStar R = classKInfInv αStar hαStar R := rfl

theorem epsStarCase1_pos {αStar : ℝ → ℝ} (hαStar : ODE.IsClassKInf αStar) {R : ℝ} (hR : 0 < R) :
    0 < epsStarCase1 αStar hαStar R :=
  classKInfInv_pos hαStar hR

/-- Case 2 maximal tolerable approximation error `ε*(R) = (α*)⁻¹(R) / flowLipConst h Cf Cκ`. -/
@[expose] noncomputable def epsStarCase2 (αStar : ℝ → ℝ) (hαStar : ODE.IsClassKInf αStar)
    (h Cf Cκ R : ℝ) : ℝ :=
  classKInfInv αStar hαStar R / flowLipConst h Cf Cκ

/-- Defining formula for `epsStarCase2`. -/
theorem epsStarCase2_def (αStar : ℝ → ℝ) (hαStar : ODE.IsClassKInf αStar) (h Cf Cκ R : ℝ) :
    epsStarCase2 αStar hαStar h Cf Cκ R = classKInfInv αStar hαStar R / flowLipConst h Cf Cκ := rfl

theorem epsStarCase2_pos {αStar : ℝ → ℝ} (hαStar : ODE.IsClassKInf αStar)
    (h Cf Cκ : ℝ) {R : ℝ} (hR : 0 < R) : 0 < epsStarCase2 αStar hαStar h Cf Cκ R :=
  div_pos (classKInfInv_pos hαStar hR) (flowLipConst_pos h Cf Cκ)

/-- Region-of-attraction radius `Ω(ε, R) := \bar{\alpha}⁻¹(R - α*(δ(ε)))` from Theorem 1. -/
@[expose] noncomputable def initRegionRadius (βStar : ℝ → ℝ → ℝ) (hβStar : ODE.IsClassKL βStar)
    (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0) (αStar : ℝ → ℝ) (δ : ℝ → ℝ) (R ε : ℝ) : ℝ :=
  classKInfInv (barAlpha βStar) (isClassKInf_barAlpha hβStar hβ_ge) (R - αStar (δ ε))

/-- Defining formula for `initRegionRadius`. -/
theorem initRegionRadius_def (βStar : ℝ → ℝ → ℝ) (hβStar : ODE.IsClassKL βStar)
    (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0) (αStar : ℝ → ℝ) (δ : ℝ → ℝ) (R ε : ℝ) :
    initRegionRadius βStar hβStar hβ_ge αStar δ R ε =
      classKInfInv (barAlpha βStar) (isClassKInf_barAlpha hβStar hβ_ge) (R - αStar (δ ε)) := rfl

theorem initRegionRadius_pos {βStar : ℝ → ℝ → ℝ} (hβStar : ODE.IsClassKL βStar)
    (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0) {αStar : ℝ → ℝ} (hαStar : ODE.IsClassKInf αStar)
    {δ : ℝ → ℝ} {R ε : ℝ} (hδ_nn : 0 ≤ δ ε) (hδ_lt : δ ε < classKInfInv αStar hαStar R) :
    0 < initRegionRadius βStar hβStar hβ_ge αStar δ R ε := by
  have hα_lt : αStar (δ ε) < R := by
    have h1 := hαStar.isClassK.strictMonoOn hδ_nn
      (classKInfInv_nonneg hαStar R) hδ_lt
    have hR0 : 0 ≤ R := by
      have := hδ_nn.trans_lt hδ_lt
      by_contra hlt; push Not at hlt
      rw [classKInfInv_def, dite_eq_right (not_le.mpr hlt)] at this
      exact lt_irrefl 0 this
    rwa [apply_classKInfInv hαStar hR0] at h1
  exact classKInfInv_pos (isClassKInf_barAlpha hβStar hβ_ge) (sub_pos.mpr hα_lt)

theorem barAlpha_add_le_of_le_initRegionRadius {βStar : ℝ → ℝ → ℝ} (hβStar : ODE.IsClassKL βStar)
    (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0) {αStar : ℝ → ℝ} (hαStar : ODE.IsClassKInf αStar)
    {δ : ℝ → ℝ} {R ε r : ℝ} (hr0 : 0 ≤ r) (hδ_nn : 0 ≤ δ ε)
    (hδ_lt : δ ε < classKInfInv αStar hαStar R)
    (hr : r ≤ initRegionRadius βStar hβStar hβ_ge αStar δ R ε) :
    barAlpha βStar r + αStar (δ ε) ≤ R := by
  have hR0 : 0 ≤ R := by
    have := hδ_nn.trans_lt hδ_lt
    by_contra hlt; push Not at hlt
    rw [classKInfInv_def, dite_eq_right (not_le.mpr hlt)] at this
    exact lt_irrefl 0 this
  have hα_lt : αStar (δ ε) < R := by
    have h1 := hαStar.isClassK.strictMonoOn hδ_nn (classKInfInv_nonneg hαStar R) hδ_lt
    rwa [apply_classKInfInv hαStar hR0] at h1
  have hbar := isClassKInf_barAlpha hβStar hβ_ge
  have hsub : 0 ≤ R - αStar (δ ε) := sub_nonneg.mpr hα_lt.le
  have hle := hbar.isClassK.monotoneOn hr0 (classKInfInv_nonneg hbar (R - αStar (δ ε))) hr
  rw [apply_classKInfInv hbar hsub] at hle
  linarith

end StabilityConstants

/-! ### 2. Single-Step Prediction and Trajectory Error Bounds (Appendix A.2 Part (c)) -/

section OneStepErrorEstimates

variable {n m : ℕ}

/-- Exact predictor identity `X (t + D) = predictorOp hf hfc hD (X t) (causalHistory U t) 0` for
any forward Carathéodory trajectory of the delayed plant on `[t, t + D]`. -/
theorem predictorOp_eval_zero_eq_state {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D t M : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {X : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc t (t + D)))
    (hU_meas : MeasureTheory.AEStronglyMeasurable U
      (MeasureTheory.volume.restrict (Set.Icc (-D) t)))
    (hU_bnd : ∀ θ ∈ Set.Ico (t - D) t, ‖U θ‖ ≤ M)
    (hsol : ∀ s ∈ Set.Icc t (t + D), X s = X t + ∫ q in t..s, f (X q) (U (q - D))) :
    X (t + D) = predictorOp hf hfc hD (X t) (causalHistory U t) 0 := by
  let P : ℝ → State n := fun θ ↦ X (t + D + θ)
  have hP_cont : ContinuousOn P (Set.Icc (-D) 0) :=
    hX.comp (continuous_const.add continuous_id).continuousOn
      fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hV : IsValidInputHistory D (causalHistory U t) :=
    isValidInputHistory_causalHistory ht hM hU_meas hU_bnd
  have hae_ne : ∀ᵐ q ∂MeasureTheory.volume, q ≠ (0 : ℝ) := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
    have hset : ({q : ℝ | q ≠ 0}ᶜ) = {(0 : ℝ)} := by ext q; simp
    rw [hset, Real.volume_singleton]
  have hP_sol : ∀ s ∈ Set.Icc (-D) 0,
      P s = X t + ∫ θ in (-D)..s, f (P θ) (causalHistory U t θ) := by
    intro s hs
    dsimp only [P]
    rw [hsol (t + D + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun q ↦ f (X q) (U (q - D))) (t + D) (a := -D) (b := s)
    have hlo : -D + (t + D) = t := by ring
    have hhi : s + (t + D) = t + D + s := by ring
    rw [hlo, hhi] at hshift
    have heq_sub : (∫ θ in (-D)..s, f (X (t + D + θ)) (U (t + D + θ - D))) =
        ∫ q in t..(t + D + s), f (X q) (U (q - D)) := by
      rw [← hshift]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [add_comm θ (t + D)]
    rw [← heq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with θ hθ_ne hθ_mem
    rw [Set.uIoc_of_le hs.1] at hθ_mem
    have hθ_neg : θ < 0 := lt_of_le_of_ne (hθ_mem.2.trans hs.2) hθ_ne
    rw [causalHistory_apply_of_neg U t hθ_neg]
    have harg : t + D + θ - D = t + θ := by ring
    rw [harg]
  have heq := predictorOp_unique hf hfc hD (X t) hV hP_cont hP_sol
    (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  simpa only [P, add_zero] using heq

/-- **Appendix A.2 Part (c)(i) corrected Case 1 single-interval bound**: if `M_hat` approximates
`samplingHorizonOp` within `ε` on `Set.Ico 0 h`, and the true state `X (T_i + D + s)` and exact
nominal rollout `M_exact s` remain in `closedBall 0 R_max` with controls in `closedBall 0 M_max`,
then `‖Z_hat (T_i + s) - X (T_i + D + s)‖ ≤ case1Error h Cf Cκ ε` on `[0, h)`. -/
theorem case1_step_error_bound {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h Ti R_max M_max Cf Cκ ε : ℝ}
    (hD : 0 < D) (hh : 0 < h) (hCκ : 0 < Cκ) (hε : 0 ≤ ε)
    (hlip : IsLipschitzOnProd f (Metric.closedBall 0 R_max) (Metric.closedBall 0 M_max) Cf)
    (hκ_lip : ∀ x₁ ∈ Metric.closedBall 0 R_max, ∀ x₂ ∈ Metric.closedBall 0 R_max,
      ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    {X Z_hat : ℝ → State n} {U : ℝ → Input m}
    (hX_cont : ContinuousOn X (Set.Icc (Ti + D) (Ti + D + h)))
    (hX_init : X (Ti + D) = predictorOp hf hfc hD (X Ti) (causalHistory U Ti) 0)
    (hX_sol : ∀ s ∈ Set.Icc 0 h,
      X (Ti + D + s) = X (Ti + D) + ∫ τ in (0 : ℝ)..s, f (X (Ti + D + τ)) (U (Ti + τ)))
    (hU_meas : MeasureTheory.AEStronglyMeasurable U
      (MeasureTheory.volume.restrict (Set.Icc Ti (Ti + h))))
    (hU_ctrl : ∀ s ∈ Set.Ico 0 h, U (Ti + s) = κ (Z_hat (Ti + s)))
    (hZ_approx : ∀ s ∈ Set.Ico 0 h,
      ‖Z_hat (Ti + s) - samplingHorizonOp hf hfc hgas hD hh (X Ti) (causalHistory U Ti) s‖ ≤ ε)
    (hX_mem : ∀ s ∈ Set.Ico 0 h, X (Ti + D + s) ∈ Metric.closedBall 0 R_max)
    (hZ_mem : ∀ s ∈ Set.Ico 0 h, Z_hat (Ti + s) ∈ Metric.closedBall 0 R_max)
    (hM_mem : ∀ s ∈ Set.Icc 0 h,
      samplingHorizonOp hf hfc hgas hD hh (X Ti) (causalHistory U Ti) s ∈
        Metric.closedBall 0 R_max)
    (hκZ_mem : ∀ s ∈ Set.Ico 0 h, κ (Z_hat (Ti + s)) ∈ Metric.closedBall 0 M_max)
    (hκM_mem : ∀ s ∈ Set.Icc 0 h,
      κ (samplingHorizonOp hf hfc hgas hD hh (X Ti) (causalHistory U Ti) s) ∈
        Metric.closedBall 0 M_max) :
    ∀ s ∈ Set.Ico 0 h, ‖Z_hat (Ti + s) - X (Ti + D + s)‖ ≤ case1Error h Cf Cκ ε := by
  let M_exact : ℝ → State n := samplingHorizonOp hf hfc hgas hD hh (X Ti) (causalHistory U Ti)
  have hM_cont : ContinuousOn M_exact (Set.Icc 0 h) :=
    (samplingHorizonOp_contDiffOn_one hf hfc hgas hD hh _ _).continuousOn
  have hM_sol : ∀ s ∈ Set.Icc 0 h,
      M_exact s = X (Ti + D) + ∫ τ in (0 : ℝ)..s, f (M_exact τ) (κ (M_exact τ)) := by
    intro s hs
    dsimp only [M_exact]
    rw [samplingHorizonOp_apply, hX_init]
    exact sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh _ s hs
  have hXM_cont : ContinuousOn (fun s ↦ X (Ti + D + s)) (Set.Icc 0 h) :=
    hX_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hMmax : 0 ≤ M_max := by
    have := hκM_mem 0 (left_mem_Icc.mpr hh.le)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  have hU_shift_meas : MeasureTheory.AEStronglyMeasurable (fun τ ↦ U (Ti + τ))
      (MeasureTheory.volume.restrict (Set.Icc 0 h)) :=
    aestronglyMeasurable_comp_add_left (a := 0) (b := h) (s := Ti)
      (by simpa only [add_zero] using hU_meas)
  let v : ℝ → ℝ := fun τ ↦ ‖X (Ti + D + τ) - M_exact τ‖ + Cκ * ε
  have hv_cont : ContinuousOn v (Set.Icc 0 h) :=
    ((hXM_cont.sub hM_cont).norm).add continuousOn_const
  intro s hs
  have hgron_le : ∀ t ∈ Set.Icc 0 s, v t ≤ Cκ * ε + Cf * ∫ τ in (0 : ℝ)..t, v τ := by
    intro t ht
    have ht_lt : t < h := ht.2.trans_lt hs.2
    have hU_t_meas : MeasureTheory.AEStronglyMeasurable (fun τ ↦ U (Ti + τ))
        (MeasureTheory.volume.restrict (Set.Icc 0 t)) :=
      hU_shift_meas.mono_measure (MeasureTheory.Measure.restrict_mono
        (Set.Icc_subset_Icc_right ht_lt.le) le_rfl)
    have hU_t_bnd : ∀ τ ∈ Set.Icc 0 t, ‖U (Ti + τ)‖ ≤ M_max := by
      intro τ hτ
      have hτ_mem : τ ∈ Set.Ico 0 h := ⟨hτ.1, hτ.2.trans_lt ht_lt⟩
      rw [hU_ctrl τ hτ_mem]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hκZ_mem τ hτ_mem
    have hg1_int : IntervalIntegrable (fun τ ↦ f (X (Ti + D + τ)) (U (Ti + τ))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_comp_of_locallyLipschitzProd' hf hMmax
          (hXM_cont.mono (Set.Icc_subset_Icc_right ht_lt.le)) hU_t_meas hU_t_bnd)
    have hg2_int : IntervalIntegrable (fun τ ↦ f (M_exact τ) (κ (M_exact τ))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_autonomous_of_continuousOn hf hgas.1
          (hM_cont.mono (Set.Icc_subset_Icc_right ht_lt.le)))
    have hsub_eq : X (Ti + D + t) - M_exact t =
        ∫ τ in (0 : ℝ)..t, (f (X (Ti + D + τ)) (U (Ti + τ)) - f (M_exact τ) (κ (M_exact τ))) := by
      rw [hX_sol t ⟨ht.1, ht_lt.le⟩, hM_sol t ⟨ht.1, ht_lt.le⟩, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hg1_int hg2_int]
    have hnorm_i : IntervalIntegrable
        (fun τ ↦ ‖f (X (Ti + D + τ)) (U (Ti + τ)) - f (M_exact τ) (κ (M_exact τ))‖)
        volume 0 t := (hg1_int.sub hg2_int).norm
    have hv_i : IntervalIntegrable (fun τ ↦ Cf * v τ) volume 0 t :=
      ((hv_cont.mono (Set.Icc_subset_Icc_right ht_lt.le)).intervalIntegrable_of_Icc ht.1).const_mul
        Cf
    have hint_le : (∫ τ in (0 : ℝ)..t,
        ‖f (X (Ti + D + τ)) (U (Ti + τ)) - f (M_exact τ) (κ (M_exact τ))‖) ≤
        Cf * ∫ τ in (0 : ℝ)..t, v τ := by
      have hm := intervalIntegral.integral_mono_on ht.1 hnorm_i hv_i fun τ hτ ↦ by
        have hτ_mem : τ ∈ Set.Ico 0 h := ⟨hτ.1, hτ.2.trans_lt ht_lt⟩
        have hτ_Icc : τ ∈ Set.Icc 0 h := ⟨hτ.1, hτ_mem.2.le⟩
        rw [hU_ctrl τ hτ_mem]
        calc ‖f (X (Ti + D + τ)) (κ (Z_hat (Ti + τ))) - f (M_exact τ) (κ (M_exact τ))‖
          _ ≤ Cf * (‖X (Ti + D + τ) - M_exact τ‖ +
                ‖κ (Z_hat (Ti + τ)) - κ (M_exact τ)‖) :=
              hlip.2 _ (hX_mem τ hτ_mem) _ (hM_mem τ hτ_Icc)
                _ (hκZ_mem τ hτ_mem) _ (hκM_mem τ hτ_Icc)
          _ ≤ Cf * (‖X (Ti + D + τ) - M_exact τ‖ + Cκ * ‖Z_hat (Ti + τ) - M_exact τ‖) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hlip.1.le
              exact hκ_lip (Z_hat (Ti + τ)) (hZ_mem τ hτ_mem) (M_exact τ) (hM_mem τ hτ_Icc)
          _ ≤ Cf * v τ := by
              have hz : ‖Z_hat (Ti + τ) - M_exact τ‖ ≤ ε := hZ_approx τ hτ_mem
              have hCκ_le : Cκ * ‖Z_hat (Ti + τ) - M_exact τ‖ ≤ Cκ * ε :=
                mul_le_mul_of_nonneg_left hz hCκ.le
              have hv_le : ‖X (Ti + D + τ) - M_exact τ‖ + Cκ * ‖Z_hat (Ti + τ) - M_exact τ‖ ≤
                  v τ := by dsimp only [v]; linarith
              exact mul_le_mul_of_nonneg_left hv_le hlip.1.le
      rwa [intervalIntegral.integral_const_mul] at hm
    calc v t
      _ = ‖∫ τ in (0 : ℝ)..t,
            (f (X (Ti + D + τ)) (U (Ti + τ)) - f (M_exact τ) (κ (M_exact τ)))‖ + Cκ * ε := by
          dsimp only [v]; rw [hsub_eq]
      _ ≤ (∫ τ in (0 : ℝ)..t,
            ‖f (X (Ti + D + τ)) (U (Ti + τ)) - f (M_exact τ) (κ (M_exact τ))‖) + Cκ * ε := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ Cκ * ε + Cf * ∫ τ in (0 : ℝ)..t, v τ := by linarith
  have hgron := le_mul_exp_of_le_add_const_mul_integral hlip.1.le
    (hv_cont.mono (Set.Icc_subset_Icc_right hs.2.le)) hgron_le s (right_mem_Icc.mpr hs.1)
  rw [sub_zero] at hgron
  have hexp : Real.exp (Cf * s) ≤ Real.exp (Cf * h) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hlip.1.le)
  have hXM_bnd : ‖X (Ti + D + s) - M_exact s‖ ≤ Cκ * (Real.exp (Cf * h) - 1) * ε := by
    have hmul : Cκ * ε * Real.exp (Cf * s) ≤ Cκ * ε * Real.exp (Cf * h) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hCκ.le hε)
    dsimp only [v] at hgron
    linarith
  calc ‖Z_hat (Ti + s) - X (Ti + D + s)‖
    _ = ‖(Z_hat (Ti + s) - M_exact s) + (M_exact s - X (Ti + D + s))‖ := by abel_nf
    _ ≤ ‖Z_hat (Ti + s) - M_exact s‖ + ‖M_exact s - X (Ti + D + s)‖ := norm_add_le _ _
    _ = ‖Z_hat (Ti + s) - M_exact s‖ + ‖X (Ti + D + s) - M_exact s‖ := by
        rw [norm_sub_rev (M_exact s) (X (Ti + D + s))]
    _ ≤ ε + Cκ * (Real.exp (Cf * h) - 1) * ε := add_le_add (hZ_approx s hs) hXM_bnd
    _ = case1Error h Cf Cκ ε := by dsimp only [case1Error]; ring

/-- **Appendix A.2 Part (c)(ii) Case 2 single-interval bound**: on `[T_i, T_{i+1})` with
`T_{i+1} - T_i ≤ h`, since both `Z_hat` and `X (· + D)` see the same closed-loop input
`U τ = κ (Z_hat τ)`, direct Grönwall estimation gives
`‖Z_hat t - X (t + D)‖ ≤ ε * exp (Cf * (t - T_i)) ≤ case2Error h Cf Cκ ε`. -/
theorem case2_step_error_bound {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hκ : ContDiff ℝ 1 κ)
    {D h Ti Ti1 R_max M_max Cf Cκ ε : ℝ}
    (hstep : Ti1 - Ti ≤ h) (hCκ : 0 < Cκ) (hε : 0 ≤ ε)
    (hlip : IsLipschitzOnProd f (Metric.closedBall 0 R_max) (Metric.closedBall 0 M_max) Cf)
    {X Z_hat : ℝ → State n} {U : ℝ → Input m}
    (hZ_cont : ContinuousOn Z_hat (Set.Ico Ti Ti1))
    (hX_cont : ContinuousOn X (Set.Icc (Ti + D) (Ti1 + D)))
    (hZ_init : ‖Z_hat Ti - X (Ti + D)‖ ≤ ε)
    (hZ_sol : ∀ s ∈ Set.Ico Ti Ti1,
      Z_hat s = Z_hat Ti + ∫ τ in Ti..s, f (Z_hat τ) (κ (Z_hat τ)))
    (hX_sol : ∀ s ∈ Set.Ico Ti Ti1,
      X (s + D) = X (Ti + D) + ∫ τ in Ti..s, f (X (τ + D)) (U τ))
    (hU_ctrl : ∀ s ∈ Set.Ico Ti Ti1, U s = κ (Z_hat s))
    (hZ_mem : ∀ s ∈ Set.Ico Ti Ti1, Z_hat s ∈ Metric.closedBall 0 R_max)
    (hX_mem : ∀ s ∈ Set.Ico Ti Ti1, X (s + D) ∈ Metric.closedBall 0 R_max)
    (hκZ_mem : ∀ s ∈ Set.Ico Ti Ti1, κ (Z_hat s) ∈ Metric.closedBall 0 M_max) :
    ∀ t ∈ Set.Ico Ti Ti1, ‖Z_hat t - X (t + D)‖ ≤ case2Error h Cf Cκ ε := by
  intro t ht
  have hZ_t_cont : ContinuousOn Z_hat (Set.Icc Ti t) :=
    hZ_cont.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hX_t_cont : ContinuousOn (fun τ ↦ X (τ + D)) (Set.Icc Ti t) :=
    hX_cont.comp (continuous_id.add continuous_const).continuousOn
      fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2.trans_lt ht.2]⟩
  have hκ_cont : ContinuousOn (fun τ ↦ κ (Z_hat τ)) (Set.Icc Ti t) :=
    hκ.continuous.comp_continuousOn hZ_t_cont
  have hMmax : 0 ≤ M_max := by
    have := hκZ_mem Ti ⟨le_rfl, ht.1.trans_lt ht.2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  have hX_int : MeasureTheory.IntegrableOn (fun τ ↦ f (X (τ + D)) (κ (Z_hat τ))) (Set.Icc Ti t) :=
    integrableOn_comp_of_locallyLipschitzProd' hf hMmax hX_t_cont
      (hκ_cont.aestronglyMeasurable measurableSet_Icc)
      fun τ hτ ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          hκZ_mem τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hgron := norm_sub_le_exp_of_eq_add_intervalIntegral (L := Cf) (B := 0)
    hlip.1.le le_rfl hZ_t_cont hX_t_cont
    (integrableOn_autonomous_of_continuousOn hf hκ hZ_t_cont) hX_int
    (fun s hs ↦ hZ_sol s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (fun s hs ↦ by
      rw [hX_sol s ⟨hs.1, hs.2.trans_lt ht.2⟩]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hτ
      rw [hU_ctrl τ ⟨hτ.1, (hτ.2.trans hs.2).trans_lt ht.2⟩])
    (fun s hs ↦ by
      have hs_mem : s ∈ Set.Ico Ti Ti1 := ⟨hs.1, hs.2.trans_lt ht.2⟩
      calc ‖f (Z_hat s) (κ (Z_hat s)) - f (X (s + D)) (κ (Z_hat s))‖
        _ ≤ Cf * (‖Z_hat s - X (s + D)‖ + ‖κ (Z_hat s) - κ (Z_hat s)‖) :=
            hlip.2 _ (hZ_mem s hs_mem) _ (hX_mem s hs_mem)
              _ (hκZ_mem s hs_mem) _ (hκZ_mem s hs_mem)
        _ = Cf * ‖Z_hat s - X (s + D)‖ + 0 := by simp only [sub_self, norm_zero, add_zero])
    t (right_mem_Icc.mpr ht.1)
  rw [zero_mul, add_zero] at hgron
  have hexp : Real.exp (Cf * (t - Ti)) ≤ flowLipConst h Cf Cκ := by
    rw [flowLipConst_def]
    refine Real.exp_le_exp.mpr ?_
    have ht_le : t - Ti ≤ h := (sub_le_sub_right ht.2.le Ti).trans hstep
    have hh0 : 0 ≤ h := (sub_nonneg.mpr ht.1).trans ht_le
    have hCfCκ : 0 ≤ h * Cf * Cκ := mul_nonneg (mul_nonneg hh0 hlip.1.le) hCκ.le
    calc Cf * (t - Ti)
      _ ≤ Cf * h := mul_le_mul_of_nonneg_left ht_le hlip.1.le
      _ ≤ h * Cf * (1 + Cκ) := by linarith
  calc ‖Z_hat t - X (t + D)‖
    _ ≤ ‖Z_hat Ti - X (Ti + D)‖ * Real.exp (Cf * (t - Ti)) := hgron
    _ ≤ ε * flowLipConst h Cf Cκ := mul_le_mul hZ_init hexp (Real.exp_pos _).le hε
    _ = case2Error h Cf Cκ ε := rfl

end OneStepErrorEstimates

/-! ### 3. Semi-Global Practical Stability Theorem (Theorem 1) -/

section MainStabilityTheorem

variable {n m : ℕ}

private lemma isClassKInf_forwardBound_diag {f : State n → Input m → State n}
    (hfc : IsStronglyForwardComplete f) {D : ℝ} (hD : 0 < D) :
    ODE.IsClassKInf (fun r ↦ forwardBound hfc r r D) := by
  let α₁ := hfc.choose_spec.choose
  let α₂ := hfc.choose_spec.choose_spec.choose
  let α₃ := hfc.choose_spec.choose_spec.choose_spec.choose
  let c : ℝ := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨_, hα₁, hα₂, hα₃, hc, _, _⟩ :=
    hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let α₁_inv := classKInfInv α₁ hα₁
  have hα₁_inv : ODE.IsClassKInf α₁_inv := isClassKInf_classKInfInv hα₁
  have hfb_eq : ∀ r ≥ 0,
      forwardBound hfc r r D = α₁_inv (Real.exp (c * D) * (α₂ r + D * α₃ r)) := by
    intro r hr
    rw [forwardBound_def, max_eq_left hD.le, max_eq_left hr]
  let g_in : ℝ → ℝ := fun r ↦ Real.exp (c * D) * (α₂ r + D * α₃ r)
  have hg_in : ODE.IsClassKInf g_in := by
    refine ⟨(hα₂.isClassK.add (hα₃.isClassK.const_mul hD)).const_mul (Real.exp_pos _),
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hα₂.tendsto_atTop (b / Real.exp (c * D))
    refine ⟨max B 0, fun r hr ↦ ?_⟩
    have h1 := hB r ((le_max_left B 0).trans hr)
    have h3 : 0 ≤ D * α₃ r := mul_nonneg hD.le (hα₃.isClassK.nonneg ((le_max_right B 0).trans hr))
    have hdiv : b / Real.exp (c * D) ≤ α₂ r + D * α₃ r := by linarith
    exact (div_le_iff₀ (Real.exp_pos (c * D))).mp hdiv |>.trans_eq (mul_comm _ _)
  have hcomp := hα₁_inv.comp hg_in
  refine ⟨⟨hcomp.isClassK.continuousOn.congr (fun r hr ↦ hfb_eq r hr),
    by dsimp only; rw [hfb_eq 0 le_rfl]; exact hcomp.isClassK.map_zero,
    fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only; rw [hfb_eq r₁ hr₁, hfb_eq r₂ hr₂]; exact hcomp.isClassK.strictMonoOn hr₁ hr₂ hlt⟩,
    Filter.tendsto_atTop_mono' atTop (f₁ := α₁_inv ∘ g_in)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact (hfb_eq r hr).ge)
      hcomp.tendsto_atTop⟩

private lemma inductive_stability_of_interval_error
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D h R R_Z R_X R_max M_U M_max Cκ G_err : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hR_le : R ≤ M_U)
    (hR_Z_le : R_Z ≤ R_max) (hR_X_le : R_X ≤ R_max) (hM_U_le : M_U ≤ M_max) (hCκ : 0 < Cκ)
    (hκ_Z_bnd : ∀ z ∈ Metric.closedBall (0 : State n) R_Z, ‖κ z‖ ≤ M_U)
    (hX_fb : forwardBound hfc R M_U (h + D) ≤ R_X)
    (hκ_lip : ∀ x₁ ∈ Metric.closedBall (0 : State n) R_max,
      ∀ x₂ ∈ Metric.closedBall (0 : State n) R_max, ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    {ακ : ℝ → ℝ} (hακ : ODE.IsClassKInf ακ) (hκ_glob : ∀ x, ‖κ x‖ ≤ ακ ‖x‖)
    {βStar : ℝ → ℝ → ℝ} {αStar : ℝ → ℝ}
    (hβStar : ODE.IsClassKL βStar)
    (hISS_gain : ∀ (X : ℝ → State n) (U : ℝ → Input m) (t M E_err : ℝ),
      0 ≤ t → 0 ≤ M → 0 ≤ E_err →
      ContinuousOn X (Set.Icc 0 (t + D)) →
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) t)) →
      (∀ θ ∈ Set.Icc (-D) t, ‖U θ‖ ≤ M) →
      (∀ s ∈ Set.Icc 0 (t + D), X s = X 0 + ∫ q in (0 : ℝ)..s, f (X q) (U (q - D))) →
      (∀ τ ∈ Set.Icc 0 t, ‖transportState κ D X U D τ‖ ≤ Cκ * (G_err * E_err)) →
      ‖X t‖ + supNormOn U (t - D) t ≤ βStar (‖X 0‖ + supNormOn U (-D) 0) t + αStar E_err)
    {T : ℕ → ℝ} (hT : IsBoundedSchedule T h)
    {E_err : ℝ} (hE0 : 0 ≤ E_err)
    {X₀ : State n} {U₀ : ℝ → Input m} {X Z_hat : ℝ → State n} {U : ℝ → Input m}
    (hU₀ : IsValidInputHistory D U₀)
    (hX_cont : ContinuousOn X (Set.Ici 0)) (hX_0 : X 0 = X₀)
    (hU_neg : ∀ θ < 0, U θ = U₀ θ)
    (hU_meas : ∀ b ≥ 0,
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) b)))
    (hU_ctrl : ∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s))
    (hX_sol : ∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))
    (hZ0 : ‖Z_hat 0‖ ≤ forwardBound hfc (‖X₀‖ + supNormOn U₀ (-D) 0)
      (‖X₀‖ + supNormOn U₀ (-D) 0) D + E_err)
    (hstep : ∀ i : ℕ, ‖X (T i)‖ ≤ R → (∀ θ ∈ Set.Ico (T i - D) (T i), ‖U θ‖ ≤ R) →
      (∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) ∧
      ((∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) →
        (∀ q ∈ Set.Icc (T i) (T (i + 1) + D), ‖X q‖ ≤ R_X) →
        ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s - X (s + D)‖ ≤ G_err * E_err))
    {β_fin : ℝ → ℝ → ℝ} {α_fin : ℝ → ℝ}
    (hβ_fin_eq : ∀ r t, β_fin r t =
      βStar (2 * (r + ακ (2 * forwardBound hfc r r D))) t)
    (hα_fin_eq : ∀ s, α_fin s = βStar (2 * ακ (2 * s)) 0 + αStar s)
    (hβ_fin : ODE.IsClassKL β_fin) (hα_fin : ODE.IsClassKInf α_fin)
    (hβ_fin_ge : ∀ r ≥ 0, r ≤ β_fin r 0)
    (hE_lt : E_err < classKInfInv α_fin hα_fin R)
    (hinit_rad : ‖X₀‖ + supNormOn U₀ (-D) 0 ≤
      initRegionRadius β_fin hβ_fin hβ_fin_ge α_fin id R E_err) :
    ∀ t ≥ 0, ‖X t‖ + supNormOn U (t - D) t ≤
      β_fin (‖X₀‖ + supNormOn U₀ (-D) 0) t + α_fin E_err := by
  let r₀_init : ℝ := ‖X₀‖ + supNormOn U₀ (-D) 0
  have hr₀_init : 0 ≤ r₀_init := add_nonneg (norm_nonneg _) (supNormOn_nonneg _ (-D) 0)
  have hfin_le_R : β_fin r₀_init 0 + α_fin E_err ≤ R :=
    barAlpha_add_le_of_le_initRegionRadius hβ_fin hβ_fin_ge hα_fin hr₀_init hE0 hE_lt hinit_rad
  have hα_fin_nn : 0 ≤ α_fin E_err := hα_fin.isClassK.nonneg hE0
  have hr₀_le_R : r₀_init ≤ R := (hβ_fin_ge r₀_init hr₀_init).trans (by linarith)
  have hMU_nn : 0 ≤ M_U := hR.le.trans hR_le
  have hMmax_nn : 0 ≤ M_max := hMU_nn.trans hM_U_le
  have hU₀_bnd_sup : ∀ θ ∈ Set.Icc (-D) 0, ‖U₀ θ‖ ≤ supNormOn U₀ (-D) 0 := by
    obtain ⟨M₀, _, hM₀⟩ := hU₀.2
    exact fun θ hθ ↦ norm_le_supNormOn (bddAbove_norm_image_Icc_of_le hM₀) hθ
  have hU₀_mem_le : ∀ θ ∈ Set.Ico (-D) 0, ‖U θ‖ ≤ R := by
    intro θ hθ
    rw [hU_neg θ hθ.2]
    exact (hU₀_bnd_sup θ ⟨hθ.1, hθ.2.le⟩).trans
      ((le_add_of_nonneg_left (norm_nonneg X₀)).trans hr₀_le_R)
  have hU0_ctrl_norm : ‖U 0‖ ≤ ακ (2 * forwardBound hfc r₀_init r₀_init D) + ακ (2 * E_err) := by
    have h0_mem : (0 : ℝ) ∈ Set.Ico (T 0) (T (0 + 1)) := by
      rw [hT.1.zero_eq]; exact ⟨le_rfl, hT.1.zero_eq ▸ hT.1.lt_succ 0⟩
    rw [hU_ctrl 0 0 h0_mem]
    have hfb_nn : 0 ≤ forwardBound hfc r₀_init r₀_init D :=
      forwardBound_nonneg hfc r₀_init r₀_init D
    calc ‖κ (Z_hat 0)‖
      _ ≤ ακ ‖Z_hat 0‖ := hκ_glob (Z_hat 0)
      _ ≤ ακ (forwardBound hfc r₀_init r₀_init D + E_err) :=
          hακ.isClassK.monotoneOn (norm_nonneg _) (add_nonneg hfb_nn hE0) hZ0
      _ ≤ ακ (2 * forwardBound hfc r₀_init r₀_init D) + ακ (2 * E_err) :=
          isClassKInf_le_add_two_mul hακ hfb_nn hE0
  have hU_neg_sup : supNormOn U (-D) 0 ≤ supNormOn U₀ (-D) 0 + ‖U 0‖ := by
    refine supNormOn_le (neg_nonpos.mpr hD.le) fun θ hθ ↦ ?_
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · rw [hU_neg θ hlt]
      exact (hU₀_bnd_sup θ hθ).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left (supNormOn_nonneg U₀ (-D) 0)
  let Inv (k : ℕ) : Prop :=
    ‖X (T k)‖ ≤ R ∧
    (∀ θ ∈ Set.Ico (T k - D) (T k), ‖U θ‖ ≤ R) ∧
    (∀ θ ∈ Set.Ico (-D) (T k), ‖U θ‖ ≤ M_U) ∧
    (∀ j < k, ∀ s ∈ Set.Ico (T j) (T (j + 1)),
      ‖Z_hat s‖ ≤ R_Z ∧ ‖X (s + D)‖ ≤ R_X ∧ ‖Z_hat s - X (s + D)‖ ≤ G_err * E_err) ∧
    (∀ t ∈ Set.Ico 0 (T k), ‖X t‖ + supNormOn U (t - D) t ≤ β_fin r₀_init t + α_fin E_err)
  have hInv : ∀ k : ℕ, Inv k := by
    intro k
    induction k with
    | zero =>
      dsimp only [Inv]
      rw [hT.1.zero_eq]
      refine ⟨by
        rw [hX_0]
        exact (le_add_of_nonneg_right (supNormOn_nonneg _ (-D) 0)).trans hr₀_le_R,
        fun θ hθ ↦ hU₀_mem_le θ (by simpa only [zero_sub] using hθ),
        fun θ hθ ↦ (hU₀_mem_le θ hθ).trans hR_le,
        fun j hj ↦ False.elim (Nat.not_lt_zero j hj),
        fun t ht ↦ False.elim (by linarith [ht.1, ht.2])⟩
    | succ k ih =>
      rcases ih with ⟨hXTk, hUTk_R, hUTk_MU, hprev_j, hprev_t⟩
      obtain ⟨hZ_step, hstep_err⟩ := hstep k hXTk hUTk_R
      have hUk_MU : ∀ s ∈ Set.Ico (T k) (T (k + 1)), ‖U s‖ ≤ M_U := by
        intro s hs
        rw [hU_ctrl k s hs]
        exact hκ_Z_bnd (Z_hat s)
          (by rw [Metric.mem_closedBall, dist_zero_right]; exact hZ_step s hs)
      have hUTk1_MU : ∀ θ ∈ Set.Ico (-D) (T (k + 1)), ‖U θ‖ ≤ M_U := by
        intro θ hθ
        rcases lt_or_ge θ (T k) with hlt | hge
        · exact hUTk_MU θ ⟨hθ.1, hlt⟩
        · exact hUk_MU θ ⟨hge, hθ.2⟩
      have hX_step_RX : ∀ q ∈ Set.Icc (T k) (T (k + 1) + D), ‖X q‖ ≤ R_X := by
        let U_trunc : ℝ → Input m := fun θ ↦ by classical exact if θ < T (k + 1) then U θ else 0
        have hTk1_nn : 0 ≤ T (k + 1) := hT.1.nonneg (k + 1)
        have hae_ne : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ T (k + 1) := by
          rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
          have hset : ({θ : ℝ | θ ≠ T (k + 1)}ᶜ) = {T (k + 1)} := by ext θ; simp
          rw [hset, Real.volume_singleton]
        have hUt_meas : MeasureTheory.AEStronglyMeasurable U_trunc
            (MeasureTheory.volume.restrict (Set.Icc (-D) (T (k + 1)))) := by
          refine (hU_meas (T (k + 1)) hTk1_nn).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae hae_ne] with θ hθ hne
          have hlt : θ < T (k + 1) := lt_of_le_of_ne hθ.2 hne
          dsimp only [U_trunc]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
        have hUt_shift_meas : MeasureTheory.AEStronglyMeasurable (fun q ↦ U_trunc (q - D))
            (MeasureTheory.volume.restrict (Set.Icc (T k) (T (k + 1) + D))) := by
          have hsub : Set.Icc (-D + T k) (-D + (T (k + 1) + D)) ⊆ Set.Icc (-D) (T (k + 1)) :=
            fun θ hθ ↦ ⟨by linarith [hθ.1, hT.1.nonneg k], by linarith [hθ.2]⟩
          exact (aestronglyMeasurable_comp_add_left
            (hUt_meas.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))).congr
            (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [neg_add_eq_sub])
        have hUt_shift_bnd : ∀ q ∈ Set.Icc (T k) (T (k + 1) + D), ‖U_trunc (q - D)‖ ≤ M_U := by
          intro q hq
          dsimp only [U_trunc]
          split_ifs with hlt
          · exact hUTk1_MU (q - D) ⟨by linarith [hq.1, hT.1.nonneg k], hlt⟩
          · rw [norm_zero]; exact hMU_nn
        have hae_neD : ∀ᵐ q ∂MeasureTheory.volume, q ≠ T (k + 1) + D := by
          rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
          have hset : ({q : ℝ | q ≠ T (k + 1) + D}ᶜ) = {T (k + 1) + D} := by ext q; simp
          rw [hset, Real.volume_singleton]
        have hX_trunc_sol : ∀ s ∈ Set.Icc (T k) (T (k + 1) + D),
            X s = X (T k) + ∫ q in (T k)..s, f (X q) (U_trunc (q - D)) := by
          intro s hs
          have hTk_nn : 0 ≤ T k := hT.1.nonneg k
          have hsub_u : Set.Icc (-D + 0) (-D + (T (k + 1) + D)) ⊆ Set.Icc (-D) (T (k + 1)) :=
            fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hUs_meas : MeasureTheory.AEStronglyMeasurable (fun q ↦ U (q - D))
              (MeasureTheory.volume.restrict (Set.Icc 0 (T (k + 1) + D))) :=
            (aestronglyMeasurable_comp_add_left
              ((hU_meas (T (k + 1)) hTk1_nn).mono_measure
                (MeasureTheory.Measure.restrict_mono hsub_u le_rfl))).congr
              (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [neg_add_eq_sub])
          have hU_at_Tk1 : ∃ M1 ≥ 0, ∀ q ∈ Set.Icc 0 (T (k + 1) + D), ‖U (q - D)‖ ≤ M1 := by
            refine ⟨max M_U ‖U (T (k + 1))‖, le_trans hMU_nn (le_max_left _ _), fun q hq ↦ ?_⟩
            rcases lt_or_eq_of_le (by linarith [hq.2] : q - D ≤ T (k + 1)) with hlt | heq
            · exact (hUTk1_MU (q - D) ⟨by linarith [hq.1], hlt⟩).trans (le_max_left _ _)
            · rw [heq]; exact le_max_right _ _
          obtain ⟨M1, hM1, hM1_bnd⟩ := hU_at_Tk1
          have hg_int := integrableOn_comp_of_locallyLipschitzProd' hf hM1
            (hX_cont.mono (Set.Icc_subset_Ici_self)) hUs_meas hM1_bnd
          have h1 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume 0 (T k) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hTk_nn).mpr
              (hg_int.mono_set (Set.Icc_subset_Icc_right (by linarith [hT.1.lt_succ k, hD.le])))
          have h2 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume (T k) s :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              (hg_int.mono_set (Set.Icc_subset_Icc hTk_nn hs.2))
          have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
          have hs_eq := hX_sol s (hTk_nn.trans hs.1)
          have hTk_eq := hX_sol (T k) hTk_nn
          have hX_orig : X s = X (T k) + ∫ q in (T k)..s, f (X q) (U (q - D)) := by
            rw [hs_eq, hTk_eq, ← hadj]; abel
          rw [hX_orig]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_neD] with q hq_ne hq_mem
          rw [Set.uIoc_of_le hs.1] at hq_mem
          have hq_lt : q < T (k + 1) + D := lt_of_le_of_ne (hq_mem.2.trans hs.2) hq_ne
          dsimp only [U_trunc]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : q - D < T (k + 1)) h]
        have hlen : (T (k + 1) + D) - T k ≤ h + D := by linarith [hT.2 k]
        have hfb := norm_le_forwardBound_of_eq_add_intervalIntegral hf hfc
          (by linarith [hT.1.lt_succ k, hD.le] : T k ≤ T (k + 1) + D) hlen hXTk
          (hX_cont.mono (fun q hq ↦ (hT.1.nonneg k).trans hq.1)) hUt_shift_meas hUt_shift_bnd
          hX_trunc_sol
        exact fun q hq ↦ (hfb q hq).trans hX_fb
      have hZk_err := hstep_err hZ_step hX_step_RX
      have hj_all : ∀ j < k + 1, ∀ s ∈ Set.Ico (T j) (T (j + 1)),
          ‖Z_hat s‖ ≤ R_Z ∧ ‖X (s + D)‖ ≤ R_X ∧ ‖Z_hat s - X (s + D)‖ ≤ G_err * E_err := by
        intro j hj s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hilt | rfl
        · exact hprev_j j hilt s hs
        · exact ⟨hZ_step s hs, hX_step_RX (s + D)
            ⟨by linarith [hs.1, hD.le], by linarith [hs.2]⟩, hZk_err s hs⟩
      have ht_all : ∀ t ∈ Set.Ico 0 (T (k + 1)),
          ‖X t‖ + supNormOn U (t - D) t ≤ β_fin r₀_init t + α_fin E_err := by
        intro t ht
        have hU_t_bnd : ∀ θ ∈ Set.Icc (-D) t, ‖U θ‖ ≤ M_max := fun θ hθ ↦
          (hUTk1_MU θ ⟨hθ.1, hθ.2.trans_lt ht.2⟩).trans hM_U_le
        have hbdry : ∀ τ ∈ Set.Icc 0 t, ‖transportState κ D X U D τ‖ ≤ Cκ * (G_err * E_err) := by
          intro τ hτ
          have hτ_lt : τ < T (k + 1) := hτ.2.trans_lt ht.2
          obtain ⟨j, hj_mem, _⟩ := hT.1.existsUnique_mem_Ico hτ.1
          have hj_lt : j < k + 1 := by
            by_contra hge
            have hle : T (k + 1) ≤ T j := hT.1.le_of_le (not_lt.mp hge)
            linarith [hj_mem.1, hτ_lt]
          obtain ⟨hZj, hXj, hEj⟩ := hj_all j hj_lt τ hj_mem
          rw [transportState_apply, add_sub_cancel_right, hU_ctrl j τ hj_mem]
          calc ‖κ (Z_hat τ) - κ (X (τ + D))‖
            _ ≤ Cκ * ‖Z_hat τ - X (τ + D)‖ :=
                hκ_lip _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hZj.trans hR_Z_le)
                  _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hXj.trans hR_X_le)
            _ ≤ Cκ * (G_err * E_err) := mul_le_mul_of_nonneg_left hEj hCκ.le
        have hiss_t := hISS_gain X U t M_max E_err ht.1 hMmax_nn hE0
          (hX_cont.mono (fun q hq ↦ hq.1)) (hU_meas t ht.1) hU_t_bnd
          (fun s hs ↦ by rw [hX_0]; exact hX_sol s hs.1) hbdry
        have hinit_sum : ‖X 0‖ + supNormOn U (-D) 0 ≤
            (r₀_init + ακ (2 * forwardBound hfc r₀_init r₀_init D)) + ακ (2 * E_err) := by
          rw [hX_0]; dsimp only [r₀_init]; linarith
        have hfb_nn : 0 ≤ forwardBound hfc r₀_init r₀_init D :=
          forwardBound_nonneg hfc r₀_init r₀_init D
        have ha_nn : 0 ≤ r₀_init + ακ (2 * forwardBound hfc r₀_init r₀_init D) :=
          add_nonneg hr₀_init (hακ.isClassK.nonneg (by positivity))
        have hb_nn : 0 ≤ ακ (2 * E_err) := hακ.isClassK.nonneg (by positivity)
        have hβ_mono := (hβStar.isClassK_left ht.1).monotoneOn
          (add_nonneg (norm_nonneg (X 0)) (supNormOn_nonneg U (-D) 0))
          (add_nonneg ha_nn hb_nn) hinit_sum
        have hβ_split := isClassK_le_add_two_mul (hβStar.isClassK_left ht.1) ha_nn hb_nn
        have hβ_decay : βStar (2 * ακ (2 * E_err)) t ≤ βStar (2 * ακ (2 * E_err)) 0 :=
          hβStar.antitoneOn_right (by positivity) le_rfl ht.1 ht.1
        calc ‖X t‖ + supNormOn U (t - D) t
          _ ≤ βStar (‖X 0‖ + supNormOn U (-D) 0) t + αStar E_err := hiss_t
          _ ≤ (βStar (2 * (r₀_init + ακ (2 * forwardBound hfc r₀_init r₀_init D))) t +
                βStar (2 * ακ (2 * E_err)) t) + αStar E_err := by linarith
          _ ≤ β_fin r₀_init t + (βStar (2 * ακ (2 * E_err)) 0 + αStar E_err) := by
              rw [hβ_fin_eq]; linarith
          _ = β_fin r₀_init t + α_fin E_err := by rw [hα_fin_eq]
      have ht_le_R : ∀ t ∈ Set.Ico 0 (T (k + 1)), ‖X t‖ + supNormOn U (t - D) t ≤ R := by
        intro t ht
        have h1 := ht_all t ht
        have h2 : β_fin r₀_init t ≤ β_fin r₀_init 0 :=
          hβ_fin.antitoneOn_right hr₀_init le_rfl ht.1 ht.1
        linarith
      have hX_Tk1 : ‖X (T (k + 1))‖ ≤ R := by
        have hnhds : 𝓝[<] (T (k + 1)) ≤ 𝓝[Set.Ici 0] (T (k + 1)) :=
          nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT (hT.1.lt_succ k))
            fun s hs ↦ (hT.1.nonneg k).trans hs.1)
        refine le_of_tendsto
          ((hX_cont.norm (T (k + 1)) (hT.1.nonneg (k + 1))).tendsto.mono_left hnhds)
          (Filter.eventually_of_mem (Ico_mem_nhdsLT (hT.1.lt_succ k)) fun s hs ↦ ?_)
        have hs0 : s ∈ Set.Ico 0 (T (k + 1)) := ⟨(hT.1.nonneg k).trans hs.1, hs.2⟩
        linarith [ht_le_R s hs0, supNormOn_nonneg U (s - D) s]
      have hU_Tk1 : ∀ θ ∈ Set.Ico (T (k + 1) - D) (T (k + 1)), ‖U θ‖ ≤ R := by
        intro θ hθ
        let t : ℝ := max θ (T k)
        have ht_mem : t ∈ Set.Ico 0 (T (k + 1)) :=
          ⟨(hT.1.nonneg k).trans (le_max_right θ (T k)), max_lt hθ.2 (hT.1.lt_succ k)⟩
        have hθ_in : θ ∈ Set.Icc (t - D) t := by
          refine ⟨?_, le_max_left θ (T k)⟩
          dsimp only [t]
          rcases le_total θ (T k) with hle | hge
          · rw [max_eq_right hle]; linarith [hθ.1, hT.1.lt_succ k]
          · rw [max_eq_left hge]; linarith [hD.le]
        have hU_bdd : BddAbove ((fun s ↦ ‖U s‖) '' Set.Icc (t - D) t) :=
          bddAbove_norm_image_Icc_of_le fun s hs ↦
            hUTk1_MU s ⟨by linarith [hs.1, ht_mem.1], hs.2.trans_lt ht_mem.2⟩
        exact (norm_le_supNormOn hU_bdd hθ_in).trans
          ((le_add_of_nonneg_left (norm_nonneg (X t))).trans (ht_le_R t ht_mem))
      exact ⟨hX_Tk1, hU_Tk1, hUTk1_MU, hj_all, ht_all⟩
  intro t ht
  obtain ⟨N, hN⟩ := hT.1.exists_gt t
  exact (hInv N).2.2.2.2 t ⟨ht, hN⟩

private lemma delayedSol_increment {n m : ℕ} {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) {D : ℝ} (hD : 0 < D)
    {X₀ : State n} {X : ℝ → State n} {U : ℝ → Input m}
    (hX_cont : ContinuousOn X (Set.Ici 0))
    (hU_meas : ∀ b ≥ 0,
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) b)))
    (hU_bnd : ∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M)
    (hX_sol : ∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ s ∈ Set.Icc a b, X s = X a + ∫ q in a..s, f (X q) (U (q - D)) := by
  intro s hs
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨M, hM, hMb⟩ := hU_bnd b hb
  have hsub : Set.Icc (-D + 0) (-D + b) ⊆ Set.Icc (-D) b :=
    fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hU_shift_meas : MeasureTheory.AEStronglyMeasurable (fun q ↦ U (q - D))
      (MeasureTheory.volume.restrict (Set.Icc 0 b)) :=
    (aestronglyMeasurable_comp_add_left
      ((hU_meas b hb).mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))).congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [neg_add_eq_sub])
  have hU_shift_bnd : ∀ q ∈ Set.Icc 0 b, ‖U (q - D)‖ ≤ M := fun q hq ↦
    hMb (q - D) ⟨by linarith [hq.1], by linarith [hq.2, hD.le]⟩
  have hg_int := integrableOn_comp_of_locallyLipschitzProd' hf hM
    (hX_cont.mono Set.Icc_subset_Ici_self) hU_shift_meas hU_shift_bnd
  have h1 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hg_int.mono_set (Set.Icc_subset_Icc_right hab))
  have h2 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume a s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hg_int.mono_set (Set.Icc_subset_Icc ha hs.2))
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [hX_sol s (ha.trans hs.1), hX_sol a ha, ← hadj]
  abel

/-- **Theorem 1 (`\label{thm:main-result}`, Case 1 — uniform sampling, multi-step operator
approximation)**: under Assumptions 1–4 (`LocallyLipschitzProd f`, `IsStronglyForwardComplete f`,
`IsGASFeedback f κ`, `IsISSClosedLoop f κ`) and any target domain radius `R > 0`, there exist
`βStar ∈ \mathcal{KL}`, `αStar ∈ \mathcal{K}_\infty`, and a positive threshold
`ε*(R) = epsStarCase1 αStar hαStar R > 0` such that whenever `T` is uniform with step `h`,
`0 ≤ ε < ε*(R)`, initial condition `‖X₀‖ + supNormOn U₀ (-D) 0 ≤ Ω(ε, R)`, and `M_hat`
approximates `samplingHorizonOp` to within `ε` on radius-`R` states and histories, the Case 1
closed-loop trajectory satisfies
`‖X t‖ + supNormOn U (t - D) t ≤ βStar (‖X₀‖ + supNormOn U₀ (-D) 0) t + αStar ε` for all `t ≥ 0`.
Here the interval divergence amplification `G₁ = 1 + Cκ * (exp (Cf * h) - 1)` is absorbed into
`αStar`, leaving `δ₁(ε) = ε`. -/
theorem thm_main_result_case1
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) (hiss : IsISSClosedLoop f κ)
    {D h R : ℝ} (hD : 0 < D) (hh : 0 < h) (hR : 0 < R) :
    ∃ (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ)
      (hβStar : ODE.IsClassKL βStar) (hαStar : ODE.IsClassKInf αStar)
      (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0),
      0 < epsStarCase1 αStar hαStar R ∧
      ∀ {T : ℕ → ℝ}, IsUniformSchedule T h → ∀ {ε : ℝ}, 0 ≤ ε →
        ε < epsStarCase1 αStar hαStar R →
        ∀ {M_hat : State n → (ℝ → Input m) → ℝ → State n}
        {X₀ : State n} {U₀ : ℝ → Input m} {X Z_hat : ℝ → State n} {U : ℝ → Input m},
        IsValidInputHistory D U₀ →
        IsCase1ClosedLoop (f := f) κ D h T M_hat X₀ U₀ X Z_hat U →
        ‖X₀‖ + supNormOn U₀ (-D) 0 ≤ initRegionRadius βStar hβStar hβ_ge αStar id R ε →
        (∀ i : ℕ, ‖X (T i)‖ ≤ R → (∀ θ ∈ Set.Ico (T i - D) (T i), ‖U θ‖ ≤ R) →
          ∀ s ∈ Set.Ico 0 h,
            ‖M_hat (X (T i)) (causalHistory U (T i)) s -
              samplingHorizonOp hf hfc hgas hD hh (X (T i)) (causalHistory U (T i)) s‖ ≤ ε) →
        ∀ t ≥ 0, ‖X t‖ + supNormOn U (t - D) t ≤
          βStar (‖X₀‖ + supNormOn U₀ (-D) 0) t + αStar ε := by
  let fb : ℝ → ℝ := fun r ↦ forwardBound hfc r r D
  have hfb_kinf : ODE.IsClassKInf fb := isClassKInf_forwardBound_diag hfc hD
  obtain ⟨ακ, hακ, hκ_glob⟩ := exists_norm_le_classKInf_of_contDiff hgas.1 hgas.2.1
  let R_P : ℝ := fb R
  let β_gas := hgas.2.2.choose
  have hβ_gas : ODE.IsClassKL β_gas := hgas.2.2.choose_spec.1
  let R_Z : ℝ := max (β_gas R_P 0 + R) (β_gas (R_P + R) 0)
  have hRZ_nn : 0 ≤ R_Z :=
    (add_nonneg (hβ_gas.nonneg (forwardBound_nonneg hfc R R D) le_rfl) hR.le).trans
      (le_max_left _ _)
  obtain ⟨RκZ, hRκZ⟩ := (isCompact_closedBall (0 : State n) R_Z).exists_bound_of_continuousOn
    hgas.1.continuous.continuousOn
  let M_U : ℝ := max R (max RκZ 0)
  have hR_le_MU : R ≤ M_U := le_max_left _ _
  let R_X : ℝ := forwardBound hfc R M_U (h + D)
  let R_max : ℝ := max R_X R_Z
  obtain ⟨RκM, hRκM⟩ := (isCompact_closedBall (0 : State n) R_max).exists_bound_of_continuousOn
    hgas.1.continuous.continuousOn
  let M_max : ℝ := max M_U (max RκM 0)
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R_max M_max
  obtain ⟨Cκ, hCκ, hκ_lip⟩ := lipschitzOn_of_contDiff_closedBall hgas.1 R_max
  let G₁ : ℝ := 1 + Cκ * (Real.exp (Cf * h) - 1)
  have hexp_ge : 1 ≤ Real.exp (Cf * h) := Real.one_le_exp (mul_nonneg hCf.le hh.le)
  have hG₁ : 1 ≤ G₁ := by dsimp only [G₁]; nlinarith [hCκ.le]
  obtain ⟨β0, α0, hβ0, hα0, hβ0_ge, hα0_ge, hISS⟩ :=
    exists_transport_iss_gains hf hfc hgas.1 hgas.2.1 hiss hD hCκ hG₁
  let g_in : ℝ → ℝ := fun r ↦ 2 * (r + ακ (2 * fb r))
  have hg_in : ODE.IsClassKInf g_in :=
    (ODE.isClassKInf_mul_left two_pos).comp
      (isClassKInf_of_isClassK_add_isClassKInf ODE.isClassKInf_id.isClassK
        (hακ.comp ((ODE.isClassKInf_mul_left two_pos).comp hfb_kinf)))
  let βStar : ℝ → ℝ → ℝ := fun r t ↦ β0 (g_in r) t
  let αStar : ℝ → ℝ := fun s ↦ β0 (2 * ακ (2 * s)) 0 + α0 s
  have hβStar : ODE.IsClassKL βStar := hβ0.comp_left hg_in.isClassK
  have hαStar : ODE.IsClassKInf αStar :=
    isClassKInf_of_isClassK_add_isClassKInf
      ((hβ0.isClassK_left le_rfl).comp
        ((ODE.isClassKInf_mul_left two_pos).comp
          (hακ.comp (ODE.isClassKInf_mul_left two_pos))).isClassK)
      hα0
  have hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0 := fun r hr ↦ by
    have hg_nn : 0 ≤ g_in r := hg_in.isClassK.nonneg hr
    have h1 : r ≤ g_in r := by
      have hα_nn : 0 ≤ ακ (2 * fb r) := (hακ.comp ((ODE.isClassKInf_mul_left two_pos).comp
        hfb_kinf)).isClassK.nonneg hr
      dsimp only [g_in]; linarith
    exact h1.trans (hβ0_ge (g_in r) hg_nn)
  have hα_ge : ∀ s ≥ 0, s ≤ αStar s := fun s hs ↦ by
    have h1 : 0 ≤ β0 (2 * ακ (2 * s)) 0 :=
      hβ0.nonneg (mul_nonneg two_pos.le (hακ.isClassK.nonneg (mul_nonneg two_pos.le hs))) le_rfl
    dsimp only [αStar]; linarith [hα0_ge s hs]
  refine ⟨βStar, αStar, hβStar, hαStar, hβ_ge, epsStarCase1_pos hαStar hR, ?_⟩
  intro T hT ε hε0 hε M_hat X₀ U₀ X Z_hat U hU₀ hcl hinit_rad happrox
  have hTb : IsBoundedSchedule T h := isBoundedSchedule_of_isUniformSchedule hh hT
  have hε_lt_R : ε < R := by
    have h1 : αStar ε < R := by
      have h2 := hαStar.isClassK.strictMonoOn hε0 (classKInfInv_nonneg hαStar R) hε
      rwa [apply_classKInfInv hαStar hR.le] at h2
    exact (hα_ge ε hε0).trans_lt h1
  rcases hcl with ⟨hX_cont, hX_0, hU_neg, hU_meas, hU_bnd, hZ_eq, hU_ctrl, hX_sol⟩
  have hU_ctrl_T : ∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s) := by
    intro i s hs
    have hdiff := hT.2 i
    have hs_sub : s - T i ∈ Set.Ico 0 h := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    simpa only [add_sub_cancel] using hU_ctrl i (s - T i) hs_sub
  have hZ0 : ‖Z_hat 0‖ ≤ fb (‖X₀‖ + supNormOn U₀ (-D) 0) + ε := by
    let r₀ := ‖X₀‖ + supNormOn U₀ (-D) 0
    have hr₀ : 0 ≤ r₀ := add_nonneg (norm_nonneg _) (supNormOn_nonneg _ (-D) 0)
    have hfin_le_R : βStar r₀ 0 + αStar ε ≤ R :=
      barAlpha_add_le_of_le_initRegionRadius hβStar hβ_ge hαStar hr₀ hε0 hε hinit_rad
    have hr₀_le_R : r₀ ≤ R := (hβ_ge r₀ hr₀).trans (by linarith [hαStar.isClassK.nonneg hε0])
    have hU₀_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖U₀ θ‖ ≤ r₀ := by
      obtain ⟨M₀, _, hM₀⟩ := hU₀.2
      exact fun θ hθ ↦ (norm_le_supNormOn (bddAbove_norm_image_Icc_of_le hM₀) hθ).trans
        (le_add_of_nonneg_left (norm_nonneg X₀))
    have hU_neg_bnd : ∀ θ ∈ Set.Ico (T 0 - D) (T 0), ‖U θ‖ ≤ R := by
      intro θ hθ; rw [hT.1, zero_sub] at hθ
      rw [hU_neg θ hθ.2]
      exact (hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩).trans hr₀_le_R
    have hX_T0_le : ‖X (T 0)‖ ≤ r₀ := by
      rw [hT.1, hX_0]
      exact le_add_of_nonneg_right (supNormOn_nonneg _ (-D) 0)
    have hap0 := happrox 0 (hX_T0_le.trans hr₀_le_R) hU_neg_bnd 0 ⟨le_rfl, hh⟩
    have hZ0_eq : Z_hat 0 = M_hat (X (T 0)) (causalHistory U (T 0)) 0 := by
      calc Z_hat 0 = Z_hat (T 0) := by rw [hT.1]
        _ = M_hat (X (T 0)) (causalHistory U (T 0)) 0 := by
          have h1 := hZ_eq 0 0 ⟨le_rfl, hh⟩
          rwa [add_zero] at h1
    have hU0_meas : MeasureTheory.AEStronglyMeasurable (causalHistory U (T 0))
        (MeasureTheory.volume.restrict (Set.Icc (-D) 0)) :=
      (isValidInputHistory_causalHistory (hTb.1.nonneg 0) hr₀
        (hU_meas (T 0) (hTb.1.nonneg 0)) fun θ hθ ↦ by
          rw [hT.1, zero_sub] at hθ
          rw [hU_neg θ hθ.2]; exact hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩).1
    have hU0_c_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖causalHistory U (T 0) θ‖ ≤ r₀ :=
      norm_causalHistory_le hr₀ fun θ hθ ↦ by
        rw [hT.1, zero_sub] at hθ
        rw [hU_neg θ hθ.2]; exact hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩
    have hP0_le : ‖predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0‖ ≤ fb r₀ :=
      predictorOp_norm_le hf hfc hD hr₀ hX_T0_le hU0_meas hU0_c_bnd 0
        (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
    have hM0_norm : ‖samplingHorizonOp hf hfc hgas hD hh (X (T 0)) (causalHistory U (T 0)) 0‖ ≤
        fb r₀ := by
      rw [samplingHorizonOp_apply]
      have hinit : sampleHorizonFlowOp hf hgas hh
          (predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0) 0 =
          predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0 := by
        simpa only [intervalIntegral.integral_same, add_zero] using
          sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh
            (predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0) 0 (left_mem_Icc.mpr hh.le)
      rwa [hinit]
    calc ‖Z_hat 0‖
      _ ≤ ‖Z_hat 0 - samplingHorizonOp hf hfc hgas hD hh (X (T 0)) (causalHistory U (T 0)) 0‖ +
            ‖samplingHorizonOp hf hfc hgas hD hh (X (T 0)) (causalHistory U (T 0)) 0‖ := by
          have := norm_add_le (Z_hat 0 - samplingHorizonOp hf hfc hgas hD hh (X (T 0))
            (causalHistory U (T 0)) 0) (samplingHorizonOp hf hfc hgas hD hh (X (T 0))
            (causalHistory U (T 0)) 0)
          simpa only [sub_add_cancel] using this
      _ ≤ ε + fb r₀ := add_le_add (by rwa [hZ0_eq]) hM0_norm
      _ = fb r₀ + ε := add_comm _ _
  have hstep : ∀ i : ℕ, ‖X (T i)‖ ≤ R → (∀ θ ∈ Set.Ico (T i - D) (T i), ‖U θ‖ ≤ R) →
      (∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) ∧
      ((∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) →
        (∀ q ∈ Set.Icc (T i) (T (i + 1) + D), ‖X q‖ ≤ R_X) →
        ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s - X (s + D)‖ ≤ G₁ * ε) := by
    intro i hXi hUi
    have hV_valid : IsValidInputHistory D (causalHistory U (T i)) :=
      isValidInputHistory_causalHistory (hTb.1.nonneg i) hR.le
        (hU_meas (T i) (hTb.1.nonneg i)) fun θ hθ ↦ hUi θ hθ
    have hV_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖causalHistory U (T i) θ‖ ≤ R :=
      norm_causalHistory_le hR.le hUi
    have hP_bnd : ‖predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ ≤ R_P :=
      predictorOp_norm_le hf hfc hD hR.le hXi hV_valid.1 hV_bnd 0
        (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
    let M_exact := samplingHorizonOp hf hfc hgas hD hh (X (T i)) (causalHistory U (T i))
    have hM_RZ : ∀ τ ∈ Set.Icc 0 h, ‖M_exact τ‖ ≤ β_gas R_P 0 := by
      intro τ hτ
      calc ‖M_exact τ‖
        _ ≤ β_gas ‖predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ τ :=
            sampleHorizonFlowOp_norm_le hf hgas hh _ τ hτ
        _ ≤ β_gas R_P τ := (hβ_gas.isClassK_left hτ.1).monotoneOn (norm_nonneg _)
            (forwardBound_nonneg hfc R R D) hP_bnd
        _ ≤ β_gas R_P 0 := hβ_gas.antitoneOn_right (forwardBound_nonneg hfc R R D) le_rfl hτ.1 hτ.1
    have hZ_step : ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z := by
      intro s hs
      have hdiff := hT.2 i
      have hs_sub : s - T i ∈ Set.Ico 0 h := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hZs := hZ_eq i (s - T i) hs_sub
      rw [add_sub_cancel] at hZs
      have hap := happrox i hXi hUi (s - T i) hs_sub
      rw [← hZs] at hap
      calc ‖Z_hat s‖
        _ ≤ ‖Z_hat s - M_exact (s - T i)‖ + ‖M_exact (s - T i)‖ := by
            have := norm_add_le (Z_hat s - M_exact (s - T i)) (M_exact (s - T i))
            simpa only [sub_add_cancel] using this
        _ ≤ ε + β_gas R_P 0 := add_le_add hap (hM_RZ (s - T i) ⟨hs_sub.1, hs_sub.2.le⟩)
        _ ≤ β_gas R_P 0 + R := by linarith
        _ ≤ R_Z := le_max_left _ _
    refine ⟨hZ_step, fun hZ_mem_i hX_mem_i s hs ↦ ?_⟩
    have hdiff := hT.2 i
    have hTi1_eq : T (i + 1) = T i + h := by linarith
    have hs_sub : s - T i ∈ Set.Ico 0 h := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hTi_nn : 0 ≤ T i := hTb.1.nonneg i
    have hTiD : X (T i + D) = predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0 :=
      predictorOp_eval_zero_eq_state hf hfc hD hTi_nn hR.le
        (hX_cont.mono fun q hq ↦ hTi_nn.trans hq.1)
        (hU_meas (T i) hTi_nn) hUi
        (delayedSol_increment hf hD hX_cont hU_meas hU_bnd hX_sol hTi_nn (by linarith [hD.le]))
    have hX_shift_sol : ∀ τ ∈ Set.Icc 0 h,
        X (T i + D + τ) = X (T i + D) +
          ∫ q in (0 : ℝ)..τ, f (X (T i + D + q)) (U (T i + q)) := by
      intro τ hτ
      have hinc := delayedSol_increment hf hD hX_cont hU_meas hU_bnd hX_sol
        (by linarith [hD.le] : 0 ≤ T i + D) (by linarith [hh.le] : T i + D ≤ T i + D + h)
        (T i + D + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [hinc]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun q ↦ f (X q) (U (q - D))) (T i + D) (a := 0) (b := τ)
      rw [zero_add, add_comm τ (T i + D)] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      have ha1 : q + (T i + D) = T i + D + q := by ring
      have ha2 : q + (T i + D) - D = T i + q := by ring
      rw [ha2, ha1]
    have hU_i_meas : MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (T i) (T i + h))) :=
      (hU_meas (T i + h) (by linarith [hTi_nn, hh.le])).mono_measure
        (MeasureTheory.Measure.restrict_mono
          (Set.Icc_subset_Icc_left (by linarith [hTi_nn, hD.le])) le_rfl)
    have hap_sub : ∀ τ ∈ Set.Ico 0 h,
        ‖Z_hat (T i + τ) - M_exact τ‖ ≤ ε := by
      intro τ hτ
      have hZ_eq_τ := hZ_eq i τ hτ
      have h := happrox i hXi hUi τ hτ
      rwa [← hZ_eq_τ] at h
    have hM_mem_i : ∀ τ ∈ Set.Icc 0 h, M_exact τ ∈ Metric.closedBall 0 R_max := fun τ hτ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM_RZ τ hτ).trans ((le_add_of_nonneg_right hR.le).trans
        ((le_max_left _ _).trans (le_max_right R_X R_Z)))
    have hcb := case1_step_error_bound hf hfc hgas hD hh hCκ hε0 hlip hκ_lip
      (hX_cont.mono fun q hq ↦ (add_nonneg hTi_nn hD.le).trans hq.1)
      hTiD hX_shift_sol hU_i_meas (fun τ hτ ↦ hU_ctrl i τ hτ) hap_sub
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hX_mem_i (T i + D + τ)
          ⟨by linarith [hτ.1, hD.le], by linarith [hτ.2, hTi1_eq]⟩).trans
          (le_max_left R_X R_Z))
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hZ_mem_i (T i + τ) ⟨by linarith [hτ.1], by linarith [hτ.2, hTi1_eq]⟩).trans
          (le_max_right R_X R_Z))
      hM_mem_i
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := hRκZ (Z_hat (T i + τ))
          (by rw [Metric.mem_closedBall, dist_zero_right]
              exact hZ_mem_i (T i + τ) ⟨by linarith [hτ.1], by linarith [hτ.2, hTi1_eq]⟩)
        exact h1.trans ((le_max_left RκZ 0).trans
          ((le_max_right R _).trans (le_max_left M_U _))))
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hRκM (M_exact τ) (hM_mem_i τ hτ)).trans
          ((le_max_left RκM 0).trans (le_max_right M_U _)))
      (s - T i) hs_sub
    have h1 : T i + (s - T i) = s := by ring
    have h2 : T i + D + (s - T i) = s + D := by ring
    rw [h1, h2] at hcb
    dsimp only [case1Error] at hcb
    exact hcb
  exact inductive_stability_of_interval_error hf hfc hD hR hR_le_MU (le_max_right R_X R_Z)
    (le_max_left R_X R_Z) (le_max_left M_U (max RκM 0)) hCκ
    (fun z hz ↦ (hRκZ z hz).trans ((le_max_left RκZ 0).trans (le_max_right R _)))
    le_rfl hκ_lip hακ hκ_glob hβ0 hISS hTb hε0 hU₀ hX_cont hX_0 hU_neg hU_meas hU_ctrl_T
    hX_sol hZ0 hstep (β_fin := βStar) (α_fin := αStar) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    hβStar hαStar hβ_ge hε hinit_rad

/-- **Theorem 1 (`\label{thm:main-result}`, Case 2 — bounded non-uniform sampling, endpoint
predictor approximation)**: under Assumptions 1–4 and any `R > 0`, there exist Lipschitz bounds
`Cf, Cκ > 0`, gains `βStar ∈ \mathcal{KL}`, `αStar ∈ \mathcal{K}_\infty`, and a positive
threshold `ε*(R) = epsStarCase2 αStar hαStar h Cf Cκ R > 0` such that for any bounded schedule `T`
(`T (i + 1) - T i ≤ h`), any `0 ≤ ε < ε*(R)`, initial data in `Ω(ε, R)`, and predictor endpoint
approximator `P_hat_end` accurate to within `ε` on radius-`R` states and histories, the Case 2
closed-loop trajectory satisfies
`‖X t‖ + supNormOn U (t - D) t ≤`
`  βStar (‖X₀‖ + supNormOn U₀ (-D) 0) t + αStar (case2Error h Cf Cκ ε)`
for all `t ≥ 0`. -/
theorem thm_main_result_case2
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) (hiss : IsISSClosedLoop f κ)
    {D h R : ℝ} (hD : 0 < D) (hh : 0 < h) (hR : 0 < R) :
    ∃ (Cf Cκ : ℝ) (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ)
      (hβStar : ODE.IsClassKL βStar) (hαStar : ODE.IsClassKInf αStar)
      (hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0),
      0 < Cf ∧ 0 < Cκ ∧ 0 < epsStarCase2 αStar hαStar h Cf Cκ R ∧
      ∀ {T : ℕ → ℝ}, IsBoundedSchedule T h → ∀ {ε : ℝ}, 0 ≤ ε →
        ε < epsStarCase2 αStar hαStar h Cf Cκ R →
        ∀ {P_hat_end : State n → (ℝ → Input m) → State n}
        {X₀ : State n} {U₀ : ℝ → Input m} {X Z_hat : ℝ → State n} {U : ℝ → Input m},
        IsValidInputHistory D U₀ →
        IsCase2ClosedLoop (f := f) κ D T P_hat_end X₀ U₀ X Z_hat U →
        ‖X₀‖ + supNormOn U₀ (-D) 0 ≤
          initRegionRadius βStar hβStar hβ_ge αStar (case2Error h Cf Cκ) R ε →
        (∀ i : ℕ, ‖X (T i)‖ ≤ R → (∀ θ ∈ Set.Ico (T i - D) (T i), ‖U θ‖ ≤ R) →
          ‖P_hat_end (X (T i)) (causalHistory U (T i)) -
            predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ ≤ ε) →
        ∀ t ≥ 0, ‖X t‖ + supNormOn U (t - D) t ≤
          βStar (‖X₀‖ + supNormOn U₀ (-D) 0) t + αStar (case2Error h Cf Cκ ε) := by
  let fb : ℝ → ℝ := fun r ↦ forwardBound hfc r r D
  have hfb_kinf : ODE.IsClassKInf fb := isClassKInf_forwardBound_diag hfc hD
  obtain ⟨ακ, hακ, hκ_glob⟩ := exists_norm_le_classKInf_of_contDiff hgas.1 hgas.2.1
  let R_P : ℝ := fb R
  let β_gas := hgas.2.2.choose
  have hβ_gas : ODE.IsClassKL β_gas := hgas.2.2.choose_spec.1
  let R_Z : ℝ := max (β_gas R_P 0 + R) (β_gas (R_P + R) 0)
  obtain ⟨RκZ, hRκZ⟩ := (isCompact_closedBall (0 : State n) R_Z).exists_bound_of_continuousOn
    hgas.1.continuous.continuousOn
  let M_U : ℝ := max R (max RκZ 0)
  have hR_le_MU : R ≤ M_U := le_max_left _ _
  let R_X : ℝ := forwardBound hfc R M_U (h + D)
  let R_max : ℝ := max R_X R_Z
  obtain ⟨RκM, hRκM⟩ := (isCompact_closedBall (0 : State n) R_max).exists_bound_of_continuousOn
    hgas.1.continuous.continuousOn
  let M_max : ℝ := max M_U (max RκM 0)
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R_max M_max
  obtain ⟨Cκ, hCκ, hκ_lip⟩ := lipschitzOn_of_contDiff_closedBall hgas.1 R_max
  obtain ⟨β0, α0, hβ0, hα0, hβ0_ge, hα0_ge, hISS⟩ :=
    exists_transport_iss_gains hf hfc hgas.1 hgas.2.1 hiss hD hCκ le_rfl
  let g_in : ℝ → ℝ := fun r ↦ 2 * (r + ακ (2 * fb r))
  have hg_in : ODE.IsClassKInf g_in :=
    (ODE.isClassKInf_mul_left two_pos).comp
      (isClassKInf_of_isClassK_add_isClassKInf ODE.isClassKInf_id.isClassK
        (hακ.comp ((ODE.isClassKInf_mul_left two_pos).comp hfb_kinf)))
  let βStar : ℝ → ℝ → ℝ := fun r t ↦ β0 (g_in r) t
  let αStar : ℝ → ℝ := fun s ↦ β0 (2 * ακ (2 * s)) 0 + α0 s
  have hβStar : ODE.IsClassKL βStar := hβ0.comp_left hg_in.isClassK
  have hαStar : ODE.IsClassKInf αStar :=
    isClassKInf_of_isClassK_add_isClassKInf
      ((hβ0.isClassK_left le_rfl).comp
        ((ODE.isClassKInf_mul_left two_pos).comp
          (hακ.comp (ODE.isClassKInf_mul_left two_pos))).isClassK)
      hα0
  have hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0 := fun r hr ↦ by
    have hg_nn : 0 ≤ g_in r := hg_in.isClassK.nonneg hr
    have h1 : r ≤ g_in r := by
      have hα_nn : 0 ≤ ακ (2 * fb r) := (hακ.comp ((ODE.isClassKInf_mul_left two_pos).comp
        hfb_kinf)).isClassK.nonneg hr
      dsimp only [g_in]; linarith
    exact h1.trans (hβ0_ge (g_in r) hg_nn)
  have hα_ge : ∀ s ≥ 0, s ≤ αStar s := fun s hs ↦ by
    have h1 : 0 ≤ β0 (2 * ακ (2 * s)) 0 :=
      hβ0.nonneg (mul_nonneg two_pos.le (hακ.isClassK.nonneg (mul_nonneg two_pos.le hs))) le_rfl
    dsimp only [αStar]; linarith [hα0_ge s hs]
  refine ⟨Cf, Cκ, βStar, αStar, hβStar, hαStar, hβ_ge, hCf, hCκ,
    epsStarCase2_pos hαStar h Cf Cκ hR, ?_⟩
  intro T hT ε hε0 hε P_hat_end X₀ U₀ X Z_hat U hU₀ hcl hinit_rad happrox
  let E_err : ℝ := case2Error h Cf Cκ ε
  have hE0 : 0 ≤ E_err := case2Error_nonneg hε0
  have hflow_ge : 1 ≤ flowLipConst h Cf Cκ := by
    rw [flowLipConst_def]; exact Real.one_le_exp (by positivity)
  have hε_le_E : ε ≤ E_err := by
    dsimp only [E_err, case2Error]
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ ε * flowLipConst h Cf Cκ := mul_le_mul_of_nonneg_left hflow_ge hε0
  have hE_lt : E_err < classKInfInv αStar hαStar R := by
    dsimp only [E_err, case2Error]
    rw [epsStarCase2_def] at hε
    exact (lt_div_iff₀ (flowLipConst_pos h Cf Cκ)).mp hε
  have hE_lt_R : E_err < R := by
    have h1 : αStar E_err < R := by
      have h2 := hαStar.isClassK.strictMonoOn hE0 (classKInfInv_nonneg hαStar R) hE_lt
      rwa [apply_classKInfInv hαStar hR.le] at h2
    exact (hα_ge E_err hE0).trans_lt h1
  have hε_lt_R : ε < R := hε_le_E.trans_lt hE_lt_R
  rcases hcl with ⟨hX_cont, hX_0, hU_neg, hU_meas, hU_bnd, hZ_cont,
    hZ_init, hZ_sol, hU_ctrl, hX_sol⟩
  have hZ0 : ‖Z_hat 0‖ ≤ fb (‖X₀‖ + supNormOn U₀ (-D) 0) + E_err := by
    let r₀ := ‖X₀‖ + supNormOn U₀ (-D) 0
    have hr₀ : 0 ≤ r₀ := add_nonneg (norm_nonneg _) (supNormOn_nonneg _ (-D) 0)
    have hfin_le_R : βStar r₀ 0 + αStar E_err ≤ R :=
      barAlpha_add_le_of_le_initRegionRadius hβStar hβ_ge hαStar hr₀ hE0 hE_lt hinit_rad
    have hr₀_le_R : r₀ ≤ R := (hβ_ge r₀ hr₀).trans (by linarith [hαStar.isClassK.nonneg hE0])
    have hU₀_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖U₀ θ‖ ≤ r₀ := by
      obtain ⟨M₀, _, hM₀⟩ := hU₀.2
      exact fun θ hθ ↦ (norm_le_supNormOn (bddAbove_norm_image_Icc_of_le hM₀) hθ).trans
        (le_add_of_nonneg_left (norm_nonneg X₀))
    have hU_neg_bnd : ∀ θ ∈ Set.Ico (T 0 - D) (T 0), ‖U θ‖ ≤ R := by
      intro θ hθ; rw [hT.1.zero_eq, zero_sub] at hθ
      rw [hU_neg θ hθ.2]
      exact (hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩).trans hr₀_le_R
    have hX_T0_le : ‖X (T 0)‖ ≤ r₀ := by
      rw [hT.1.zero_eq, hX_0]
      exact le_add_of_nonneg_right (supNormOn_nonneg _ (-D) 0)
    have hap0 := happrox 0 (hX_T0_le.trans hr₀_le_R) hU_neg_bnd
    have hZ0_eq : Z_hat 0 = P_hat_end (X (T 0)) (causalHistory U (T 0)) := by
      calc Z_hat 0 = Z_hat (T 0) := by rw [hT.1.zero_eq]
        _ = P_hat_end (X (T 0)) (causalHistory U (T 0)) := hZ_init 0
    have hU0_meas : MeasureTheory.AEStronglyMeasurable (causalHistory U (T 0))
        (MeasureTheory.volume.restrict (Set.Icc (-D) 0)) :=
      (isValidInputHistory_causalHistory (hT.1.nonneg 0) hr₀
        (hU_meas (T 0) (hT.1.nonneg 0)) fun θ hθ ↦ by
          rw [hT.1.zero_eq, zero_sub] at hθ
          rw [hU_neg θ hθ.2]; exact hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩).1
    have hU0_c_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖causalHistory U (T 0) θ‖ ≤ r₀ :=
      norm_causalHistory_le hr₀ fun θ hθ ↦ by
        rw [hT.1.zero_eq, zero_sub] at hθ
        rw [hU_neg θ hθ.2]; exact hU₀_bnd θ ⟨hθ.1, hθ.2.le⟩
    have hP0_le : ‖predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0‖ ≤ fb r₀ :=
      predictorOp_norm_le hf hfc hD hr₀ hX_T0_le hU0_meas hU0_c_bnd 0
        (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
    calc ‖Z_hat 0‖
      _ ≤ ‖Z_hat 0 - predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0‖ +
            ‖predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0‖ := by
          have := norm_add_le (Z_hat 0 - predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0)
            (predictorOp hf hfc hD (X (T 0)) (causalHistory U (T 0)) 0)
          simpa only [sub_add_cancel] using this
      _ ≤ ε + fb r₀ := add_le_add (by rwa [hZ0_eq]) hP0_le
      _ ≤ fb r₀ + E_err := by linarith
  have hstep : ∀ i : ℕ, ‖X (T i)‖ ≤ R → (∀ θ ∈ Set.Ico (T i - D) (T i), ‖U θ‖ ≤ R) →
      (∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) ∧
      ((∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z) →
        (∀ q ∈ Set.Icc (T i) (T (i + 1) + D), ‖X q‖ ≤ R_X) →
        ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s - X (s + D)‖ ≤ 1 * E_err) := by
    intro i hXi hUi
    have hV_valid : IsValidInputHistory D (causalHistory U (T i)) :=
      isValidInputHistory_causalHistory (hT.1.nonneg i) hR.le
        (hU_meas (T i) (hT.1.nonneg i)) fun θ hθ ↦ hUi θ hθ
    have hV_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖causalHistory U (T i) θ‖ ≤ R :=
      norm_causalHistory_le hR.le hUi
    have hP_bnd : ‖predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ ≤ R_P :=
      predictorOp_norm_le hf hfc hD hR.le hXi hV_valid.1 hV_bnd 0
        (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
    have hZ_Ti_bnd : ‖Z_hat (T i)‖ ≤ R_P + R := by
      have hap := happrox i hXi hUi
      rw [← hZ_init i] at hap
      calc ‖Z_hat (T i)‖
        _ ≤ ‖Z_hat (T i) - predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ +
              ‖predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0‖ := by
            have := norm_add_le
              (Z_hat (T i) - predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0)
              (predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0)
            simpa only [sub_add_cancel] using this
        _ ≤ ε + R_P := add_le_add hap hP_bnd
        _ ≤ R_P + R := by linarith
    have hZ_step : ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖Z_hat s‖ ≤ R_Z := by
      intro s hs
      let τ : ℝ := s - T i
      have hτ0 : 0 ≤ τ := sub_nonneg.mpr hs.1
      have hτh : τ ≤ h := (sub_le_sub_right hs.2.le (T i)).trans (hT.2 i)
      let Y : ℝ → State n := fun q ↦ Z_hat (T i + q)
      have hY_cont : ContinuousOn Y (Set.Icc 0 τ) :=
        (hZ_cont i).comp (continuous_const.add continuous_id).continuousOn
          fun q hq ↦ ⟨by linarith [hq.1], by dsimp only [τ] at hq; linarith [hq.2, hs.2]⟩
      have hY_sol : ∀ q ∈ Set.Icc 0 τ,
          Y q = Z_hat (T i) + ∫ r in (0 : ℝ)..q, f (Y r) (κ (Y r)) := by
        intro q hq
        have hmem : T i + q ∈ Set.Ico (T i) (T (i + 1)) :=
          ⟨by linarith [hq.1], by dsimp only [τ] at hq; linarith [hq.2, hs.2]⟩
        dsimp only [Y]
        rw [hZ_sol i (T i + q) hmem]
        congr 1
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun r ↦ f (Z_hat r) (κ (Z_hat r))) (T i) (a := 0) (b := q)
        rw [zero_add, add_comm q (T i)] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [add_comm r (T i)]
      have hY_eq := sampleHorizonFlowOp_unique_Icc hf hgas hh hτ0 hτh (Z_hat (T i)) hY_cont hY_sol
        (right_mem_Icc.mpr hτ0)
      have hflow_bnd := sampleHorizonFlowOp_norm_le hf hgas hh (Z_hat (T i)) τ ⟨hτ0, hτh⟩
      have hZs_eq : Z_hat s = Y τ := by dsimp only [Y, τ]; rw [add_sub_cancel]
      rw [hZs_eq, hY_eq]
      calc ‖sampleHorizonFlowOp hf hgas hh (Z_hat (T i)) τ‖
        _ ≤ β_gas ‖Z_hat (T i)‖ τ := hflow_bnd
        _ ≤ β_gas (R_P + R) τ := (hβ_gas.isClassK_left hτ0).monotoneOn (norm_nonneg _)
            (add_nonneg (forwardBound_nonneg hfc R R D) hR.le) hZ_Ti_bnd
        _ ≤ β_gas (R_P + R) 0 := hβ_gas.antitoneOn_right
            (add_nonneg (forwardBound_nonneg hfc R R D) hR.le) le_rfl hτ0 hτ0
        _ ≤ R_Z := le_max_right _ _
    refine ⟨hZ_step, fun hZ_mem_i hX_mem_i s hs ↦ ?_⟩
    have hTi_nn : 0 ≤ T i := hT.1.nonneg i
    have hTiD_bnd : ‖Z_hat (T i) - X (T i + D)‖ ≤ ε := by
      have hTiD : X (T i + D) = predictorOp hf hfc hD (X (T i)) (causalHistory U (T i)) 0 :=
        predictorOp_eval_zero_eq_state hf hfc hD hTi_nn hR.le
          (hX_cont.mono fun q hq ↦ hTi_nn.trans hq.1)
          (hU_meas (T i) hTi_nn) hUi
          (delayedSol_increment hf hD hX_cont hU_meas hU_bnd hX_sol hTi_nn (by linarith [hD.le]))
      rw [hTiD, hZ_init i]
      exact happrox i hXi hUi
    have hX_shift_sol : ∀ t ∈ Set.Ico (T i) (T (i + 1)),
        X (t + D) = X (T i + D) + ∫ τ in (T i)..t, f (X (τ + D)) (U τ) := by
      intro t ht
      have hinc := delayedSol_increment hf hD hX_cont hU_meas hU_bnd hX_sol
        (by linarith [hTi_nn, hD.le] : 0 ≤ T i + D)
        (by linarith [hT.1.lt_succ i, hD.le] : T i + D ≤ T (i + 1) + D)
        (t + D) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hinc]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun q ↦ f (X q) (U (q - D))) D (a := T i) (b := t)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      rw [add_sub_cancel_right]
    have hcb := case2_step_error_bound hf hgas.1 (hT.2 i) hCκ hε0 hlip (hZ_cont i)
      (hX_cont.mono fun q hq ↦ (add_nonneg hTi_nn hD.le).trans hq.1)
      hTiD_bnd (fun t ht ↦ hZ_sol i t ht) hX_shift_sol (fun t ht ↦ hU_ctrl i t ht)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hZ_mem_i t ht).trans (le_max_right R_X R_Z))
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hX_mem_i (t + D) ⟨by linarith [ht.1, hD.le], by linarith [ht.2]⟩).trans
          (le_max_left R_X R_Z))
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := hRκZ (Z_hat t)
          (by rw [Metric.mem_closedBall, dist_zero_right]; exact hZ_mem_i t ht)
        exact h1.trans ((le_max_left RκZ 0).trans ((le_max_right R _).trans (le_max_left M_U _))))
      s hs
    dsimp only [E_err]; rwa [one_mul]
  exact inductive_stability_of_interval_error hf hfc hD hR hR_le_MU (le_max_right R_X R_Z)
    (le_max_left R_X R_Z) (le_max_left M_U (max RκM 0)) hCκ
    (fun z hz ↦ (hRκZ z hz).trans ((le_max_left RκZ 0).trans (le_max_right R _)))
    le_rfl hκ_lip hακ hκ_glob hβ0 hISS hT hE0 hU₀ hX_cont hX_0 hU_neg hU_meas hU_ctrl
    hX_sol hZ0 hstep (β_fin := βStar) (α_fin := αStar) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    hβStar hαStar hβ_ge hE_lt hinit_rad

end MainStabilityTheorem

/-! ### 4. DeepONet Closed-Loop Realization and Approximation Bridges -/

section DeepONetClosedLoop

variable {n m : ℕ}

/-- Sensor-encoded evaluation of a `StateHistoryDeepONet` on an arbitrary input history
`V : ℝ → Input m` (reading `V` strictly at the branch sensor nodes `D_net.sensors`). -/
@[expose] noncomputable def StateHistoryDeepONet.encodeHistory {a₀ b₀ : ℝ}
    (D_net : StateHistoryDeepONet n m a₀ b₀) (X : State n) (V : ℝ → Input m) :
    Fin (n + D_net.numSensors * m) → ℝ :=
  Fin.addCases (fun i ↦ X.ofLp i)
    (fun q ↦ V (D_net.sensors (finProdFinEquiv.symm q).1).1 (finProdFinEquiv.symm q).2)

/-- Realization of a `StateHistoryDeepONet` on an arbitrary state-history pair
`(X, V : ℝ → Input m)` at query time `s : ℝ`. -/
@[expose] noncomputable def StateHistoryDeepONet.evalHistory {a₀ b₀ : ℝ}
    (D_net : StateHistoryDeepONet n m a₀ b₀) (X : State n) (V : ℝ → Input m) (s : ℝ) : State n :=
  D_net.net.eval Real.sigmoid (D_net.encodeHistory X V) (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))

/-- Defining formula for `StateHistoryDeepONet.evalHistory`. -/
theorem StateHistoryDeepONet.evalHistory_def {a₀ b₀ : ℝ}
    (D_net : StateHistoryDeepONet n m a₀ b₀) (X : State n) (V : ℝ → Input m) (s : ℝ) :
    D_net.evalHistory X V s =
      D_net.net.eval Real.sigmoid (D_net.encodeHistory X V) (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) :=
  rfl

/-- Agreement between `D_net.evalHistory X (extendOnIcc U)` and `D_net.eval X U` for any
continuous input history `U : C(Set.Icc a₀ b₀, Input m)`. -/
@[simp]
theorem StateHistoryDeepONet.evalHistory_extendOnIcc {a₀ b₀ : ℝ}
    (D_net : StateHistoryDeepONet n m a₀ b₀) (X : State n)
    (U : C(Set.Icc a₀ b₀, Input m)) (s : ℝ) :
    D_net.evalHistory X (extendOnIcc U) s = D_net.eval X U s := by
  have henc : D_net.encodeHistory X (extendOnIcc U) = D_net.encode X U := by
    funext r
    refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
    · change D_net.encodeHistory X (extendOnIcc U) (Fin.castAdd (D_net.numSensors * m) i) =
        Fin.addCases (fun i ↦ X.ofLp i)
          (fun q ↦ U (D_net.sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
          (Fin.castAdd (D_net.numSensors * m) i)
      dsimp only [StateHistoryDeepONet.encodeHistory]
      simp only [Fin.addCases_left]
    · change D_net.encodeHistory X (extendOnIcc U) (Fin.natAdd n q) =
        Fin.addCases (fun i ↦ X.ofLp i)
          (fun q ↦ U (D_net.sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
          (Fin.natAdd n q)
      dsimp only [StateHistoryDeepONet.encodeHistory]
      simp only [Fin.addCases_right]
      rw [extendOnIcc_of_mem U (D_net.sensors (finProdFinEquiv.symm q).1).2]
  change D_net.net.eval Real.sigmoid (D_net.encodeHistory X (extendOnIcc U))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) =
    D_net.net.eval Real.sigmoid (D_net.encode X U) (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))
  rw [henc]

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`) of `s ↦ D_net.evalHistory X V s`. -/
theorem StateHistoryDeepONet.contDiff_evalHistory {a₀ b₀ : ℝ}
    (D_net : StateHistoryDeepONet n m a₀ b₀) (X : State n) (V : ℝ → Input m)
    (k : WithTop ℕ∞) : ContDiff ℝ k (D_net.evalHistory X V) := by
  have hquery : ContDiff ℝ k (fun s : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ s) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  exact (D_net.net.contDiff_eval NeuralNetwork.contDiff_sigmoid'
    (D_net.encodeHistory X V)).comp hquery

/-- **Case 1 DeepONet Closed-Loop Well-Posedness**: every `StateHistoryDeepONet` induces a global
Case 1 closed-loop trajectory for any uniform schedule `T` and valid initial input `U₀`. -/
theorem exists_case1ClosedLoop_of_deepONet {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hκ : ContDiff ℝ 1 κ)
    {D h : ℝ} (hD : 0 < D) (hh : 0 < h) {T : ℕ → ℝ} (hT : IsUniformSchedule T h)
    (M_hat_net : StateHistoryDeepONet n m (-D) 0) (X₀ : State n)
    {U₀ : ℝ → Input m} (hU₀ : IsValidInputHistory D U₀) :
    ∃ (X Z_hat : ℝ → State n) (U : ℝ → Input m),
      IsCase1ClosedLoop (f := f) κ D h T M_hat_net.evalHistory X₀ U₀ X Z_hat U :=
  exists_case1ClosedLoop hf hfc hκ hD hh hT M_hat_net.evalHistory
    (fun Xi V _ ↦ ((M_hat_net.contDiff_evalHistory Xi V 0).continuous.continuousOn.mono
      Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico)
    (fun Xi V _ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) h)).exists_bound_of_continuousOn
        (M_hat_net.contDiff_evalHistory Xi V 0).continuous.continuousOn
      exact ⟨max M 0, le_max_right M 0, fun s hs ↦
        (hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left M 0)⟩)
    X₀ hU₀

/-- **Case 2 DeepONet Closed-Loop Well-Posedness**: every `StateHistoryDeepONet` induces a global
Case 2 closed-loop trajectory for any bounded schedule `T` and valid initial input `U₀`. -/
theorem exists_case2ClosedLoop_of_deepONet {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hgas : IsGASFeedback f κ)
    {D h : ℝ} (hD : 0 < D) (hh : 0 < h) {T : ℕ → ℝ} (hT : IsBoundedSchedule T h)
    (P_hat_net : StateHistoryDeepONet n m (-D) 0) (X₀ : State n)
    {U₀ : ℝ → Input m} (hU₀ : IsValidInputHistory D U₀) :
    ∃ (X Z_hat : ℝ → State n) (U : ℝ → Input m),
      IsCase2ClosedLoop (f := f) κ D T (fun Xi V ↦ P_hat_net.evalHistory Xi V 0)
        X₀ U₀ X Z_hat U :=
  exists_case2ClosedLoop hf hfc hgas hD hh hT (fun Xi V ↦ P_hat_net.evalHistory Xi V 0) X₀ hU₀

/-- **Case 1 DeepONet Approximation Bridge**: for any compact set `K ⊆ ℝ^n × C([-D, 0], ℝ^m)` and
`ε > 0`, there exists a `StateHistoryDeepONet` approximating `samplingHorizonOp` strictly within
`ε` on `K × [0, h]` via `evalHistory`. -/
theorem case1_approx_of_deepONet {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h ε : ℝ} (hD : 0 < D) (hh : 0 < h) (hε : 0 < ε)
    {K : Set (State n × C(Set.Icc (-D) 0, Input m))} (hK : IsCompact K) :
    ∃ M_hat_net : StateHistoryDeepONet n m (-D) 0,
      ∀ p ∈ K, ∀ s ∈ Set.Icc 0 h,
        ‖M_hat_net.evalHistory p.1 (extendOnIcc p.2) s -
          samplingHorizonOp hf hfc hgas hD hh p.1 (extendOnIcc p.2) s‖ < ε := by
  obtain ⟨M_net, _, happrox⟩ := exists_deepONet_approx_samplingHorizonOp hf hfc hgas hD hh hε hK
  refine ⟨M_net, fun p hp s hs ↦ ?_⟩
  rw [M_net.evalHistory_extendOnIcc, norm_sub_rev]
  exact happrox p hp s hs

/-- **Case 2 DeepONet Approximation Bridge**: for any compact set `K₁ ⊆ ℝ^n × C([-D, 0], ℝ^m)` and
`ε > 0`, there exists a `StateHistoryDeepONet` whose endpoint map
`P_hat_end Xi V := P_hat_net.evalHistory Xi V 0` approximates `predictorOp ... 0` strictly within
`ε` on `K₁`. -/
theorem case2_approx_of_deepONet {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {K₁ : Set (State n × C(Set.Icc (-D) 0, Input m))} (hK₁ : IsCompact K₁) :
    ∃ P_hat_net : StateHistoryDeepONet n m (-D) 0,
      ∀ p ∈ K₁,
        ‖P_hat_net.evalHistory p.1 (extendOnIcc p.2) 0 -
          predictorOp hf hfc hD p.1 (extendOnIcc p.2) 0‖ < ε := by
  obtain ⟨P_net, _, happrox⟩ := exists_deepONet_approx_predictorOp hf hfc hD hε hK₁
  refine ⟨P_net, fun p hp ↦ ?_⟩
  rw [P_net.evalHistory_extendOnIcc, norm_sub_rev]
  exact happrox p hp 0 (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))

end DeepONetClosedLoop

end Papers.arxiv_2603_29119
