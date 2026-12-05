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

public import Papers.arxiv_2603_29119.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Predictor, Sample-Horizon Flow, and Sampling-Horizon Operators

Formalization of the control-theoretic operators and Lipschitz / error-propagation estimates in
Section 3 and Appendix A.1 of `arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator
Predictors for Nonlinear Control under Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav
Krstic, Yuanyuan Shi, 2026):

- **Definition 1 (`\label{label}`, Eq. (9))**: delay-compensating predictor operator
  `predictorOp` ($\mathcal{P}$).
- **Lemma 1 (`\label{lemma:operator-continuity}`, Eqs. (10)–(11))**: Lipschitz continuity of
  $\mathcal{P}$ with constant `predictorLipConst D Cf = max 1 (D * Cf) * Real.exp (D * Cf)`.
- **Definition 2 (`\label{def:sample-horizon-prediction-operator}`, Eq. (12))**:
  sample-horizon flow operator `sampleHorizonFlowOp` ($\mathcal{Z}$).
- **Lemma 2 (`\label{lemma:chunked-operator-lipschitz}`, Eqs. (13)–(14))**: Lipschitz continuity
  of $\mathcal{Z}$ with constant `flowLipConst h Cf Cκ = Real.exp (h * Cf * (1 + Cκ))`.
- **Definition 3 (`Sampling-horizon prediction operator`)**: composed multi-step operator
  `samplingHorizonOp` ($\mathcal{M}(X, U) = \mathcal{Z}(\mathcal{P}(X, U)(0))$), with
  `samplingHorizonOp_def` and `samplingHorizonOp_apply`, together with global continuity of
  $\mathcal{P}$, $\mathcal{Z}$, and $\mathcal{M}$ on `ContinuousMap` spaces.
- **Corollary 1 (`\label{corr:one}`, Eqs. (16)–(17))**: sample-horizon error propagation bound
  `‖Z_hat s - Z s‖ ≤ ε * Real.exp (h * Cf * (1 + Cκ))` for `T_{i+1} - T_i ≤ h`.

## Source correspondence

- `main.tex`, Section 3
  and Appendix A.1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Constant-Rate Integral Grönwall Bounds -/

section GronwallHelpers

variable {n m : ℕ}

/-- Constant-rate linear integral Grönwall inequality on `[a, b]`. -/
theorem le_mul_exp_of_le_add_const_mul_integral {u : ℝ → ℝ} {a b A L : ℝ}
    (hL : 0 ≤ L) (hu : ContinuousOn u (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b, u t ≤ A + L * ∫ s in a..t, u s) :
    ∀ t ∈ Set.Icc a b, u t ≤ A * Real.exp (L * (t - a)) := by
  intro t ht
  have hk_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ L) (Set.Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hle' : ∀ s ∈ Set.Icc a b, u s ≤ A + ∫ τ in a..s, L * u τ := by
    intro s hs
    simpa only [intervalIntegral.integral_const_mul] using hle s hs
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu hk_int
    (Eventually.of_forall fun _ ↦ hL) hle' t ht
  have hint_const : (∫ _ in a..t, L) = L * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rwa [hint_const] at hgron

/-- Quantitative difference bound for two continuous Carathéodory integral curves on `[a, b]`. -/
theorem norm_sub_le_exp_of_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X₁ X₂ g₁ g₂ : ℝ → E} {a b L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hX₁ : ContinuousOn X₁ (Set.Icc a b)) (hX₂ : ContinuousOn X₂ (Set.Icc a b))
    (hg₁ : MeasureTheory.IntegrableOn g₁ (Set.Icc a b))
    (hg₂ : MeasureTheory.IntegrableOn g₂ (Set.Icc a b))
    (hsol₁ : ∀ t ∈ Set.Icc a b, X₁ t = X₁ a + ∫ s in a..t, g₁ s)
    (hsol₂ : ∀ t ∈ Set.Icc a b, X₂ t = X₂ a + ∫ s in a..t, g₂ s)
    (hdiff : ∀ s ∈ Set.Icc a b, ‖g₁ s - g₂ s‖ ≤ L * ‖X₁ s - X₂ s‖ + B) :
    ∀ t ∈ Set.Icc a b, ‖X₁ t - X₂ t‖ ≤ (‖X₁ a - X₂ a‖ + B * (t - a)) * Real.exp (L * (t - a)) := by
  have hsub_cont : ContinuousOn (fun s ↦ ‖X₁ s - X₂ s‖) (Set.Icc a b) := (hX₁.sub hX₂).norm
  intro t ht
  have hgron_t : ∀ s ∈ Set.Icc a t,
      ‖X₁ s - X₂ s‖ ≤ (‖X₁ a - X₂ a‖ + B * (t - a)) + L * ∫ τ in a..s, ‖X₁ τ - X₂ τ‖ := by
    intro s hs
    have hg₁_i : IntervalIntegrable g₁ volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hg₁.mono_set (Icc_subset_Icc_right (hs.2.trans ht.2)))
    have hg₂_i : IntervalIntegrable g₂ volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hg₂.mono_set (Icc_subset_Icc_right (hs.2.trans ht.2)))
    have hnorm_i : IntervalIntegrable (fun τ ↦ ‖g₁ τ - g₂ τ‖) volume a s :=
      (hg₁_i.sub hg₂_i).norm
    have hsub_i : IntervalIntegrable (fun τ ↦ ‖X₁ τ - X₂ τ‖) volume a s :=
      (hsub_cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1
    have hrhs_i : IntervalIntegrable (fun τ ↦ L * ‖X₁ τ - X₂ τ‖ + B) volume a s :=
      (hsub_i.const_mul L).add intervalIntegrable_const
    have h1' : X₁ s - X₂ s = (X₁ a - X₂ a) + ∫ τ in a..s, (g₁ τ - g₂ τ) := by
      rw [hsol₁ s ⟨hs.1, hs.2.trans ht.2⟩, hsol₂ s ⟨hs.1, hs.2.trans ht.2⟩,
        add_sub_add_comm, ← intervalIntegral.integral_sub hg₁_i hg₂_i]
    have hint_le :
        (∫ τ in a..s, ‖g₁ τ - g₂ τ‖) ≤ L * (∫ τ in a..s, ‖X₁ τ - X₂ τ‖) + B * (s - a) := by
      have hm := intervalIntegral.integral_mono_on hs.1 hnorm_i hrhs_i
        fun τ hτ ↦ hdiff τ ⟨hτ.1, hτ.2.trans (hs.2.trans ht.2)⟩
      have hadd := intervalIntegral.integral_add (hsub_i.const_mul L)
        (intervalIntegrable_const (c := B) (a := a) (b := s))
      rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm (s - a) B] at hm
      exact hm
    have hBs : B * (s - a) ≤ B * (t - a) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hB
    calc ‖X₁ s - X₂ s‖
      _ ≤ ‖X₁ a - X₂ a‖ + ‖∫ τ in a..s, (g₁ τ - g₂ τ)‖ := by rw [h1']; exact norm_add_le _ _
      _ ≤ ‖X₁ a - X₂ a‖ + ∫ τ in a..s, ‖g₁ τ - g₂ τ‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ (‖X₁ a - X₂ a‖ + B * (t - a)) + L * ∫ τ in a..s, ‖X₁ τ - X₂ τ‖ := by linarith
  exact le_mul_exp_of_le_add_const_mul_integral hL
    (hsub_cont.mono (Icc_subset_Icc_right ht.2)) hgron_t t (right_mem_Icc.mpr ht.1)

/-- Joint continuity of `Function.uncurry f` under `LocallyLipschitzProd f`. -/
theorem continuous_uncurry_of_locallyLipschitzProd {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) : Continuous (Function.uncurry f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, u₀⟩
  obtain ⟨C, _, _, hc⟩ := hf (Metric.closedBall x₀ 1) (Metric.closedBall u₀ 1)
    (isCompact_closedBall x₀ 1) (isCompact_closedBall u₀ 1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨x, u⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist; rw [dist_eq_norm]
  calc ‖f x u - f x₀ u₀‖
    _ ≤ C * (‖x - x₀‖ + ‖u - u₀‖) := hc x
        (Metric.mem_closedBall.mpr (hdist.1.trans_le (min_le_left _ _)).le) x₀
        (Metric.mem_closedBall_self zero_le_one) u
        (Metric.mem_closedBall.mpr (hdist.2.trans_le (min_le_left _ _)).le) u₀
        (Metric.mem_closedBall_self zero_le_one)
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left
        (add_lt_add ((dist_eq_norm x x₀).symm.trans_lt (hdist.1.trans_le (min_le_right _ _)))
          ((dist_eq_norm u u₀).symm.trans_lt (hdist.2.trans_le (min_le_right _ _)))) ‹0 < C›
    _ = ε := by field_simp; ring

/-- Interval integrability of `θ ↦ f (X θ) (U θ)` on `[a, b]` for continuous `X` and bounded
measurable `U`. -/
theorem integrableOn_comp_of_locallyLipschitzProd' {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) {X : ℝ → State n} {U : ℝ → Input m} {a b M : ℝ}
    (hM : 0 ≤ M) (hX : ContinuousOn X (Set.Icc a b))
    (hU_meas : MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hU_bnd : ∀ θ ∈ Set.Icc a b, ‖U θ‖ ≤ M) :
    MeasureTheory.IntegrableOn (fun θ ↦ f (X θ) (U θ)) (Set.Icc a b) := by
  obtain ⟨RX, hRX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  obtain ⟨C, _, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf (max RX 0) M
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun θ ↦ f (X θ) (U θ))
      (MeasureTheory.volume.restrict (Set.Icc a b)) :=
    (continuous_uncurry_of_locallyLipschitzProd hf).comp_aestronglyMeasurable
      ((hX.aestronglyMeasurable measurableSet_Icc).prodMk hU_meas)
  refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hmeas
    (C * (max RX 0 + M) + ‖f 0 0‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  have hX_mem : X θ ∈ Metric.closedBall 0 (max RX 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hRX θ hθ).trans (le_max_left RX 0)
  have hU_mem : U θ ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hU_bnd θ hθ
  calc ‖f (X θ) (U θ)‖
    _ = ‖(f (X θ) (U θ) - f 0 0) + f 0 0‖ := by abel_nf
    _ ≤ ‖f (X θ) (U θ) - f 0 0‖ + ‖f 0 0‖ := norm_add_le _ _
    _ ≤ C * (‖X θ - 0‖ + ‖U θ - 0‖) + ‖f 0 0‖ := by
        gcongr; exact hlip.2 (X θ) hX_mem 0 (Metric.mem_closedBall_self (le_max_right RX 0))
          (U θ) hU_mem 0 (Metric.mem_closedBall_self hM)
    _ ≤ C * (max RX 0 + M) + ‖f 0 0‖ := by
        simp only [sub_zero]; gcongr
        · exact (hRX θ hθ).trans (le_max_left RX 0)
        · exact hU_bnd θ hθ

/-- Interval integrability of autonomous `s ↦ f (Z s) (κ (Z s))` on `[a, b]` for continuous `Z`. -/
theorem integrableOn_autonomous_of_continuousOn
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hκ : ContDiff ℝ 1 κ)
    {Z : ℝ → State n} {a b : ℝ} (hZ : ContinuousOn Z (Set.Icc a b)) :
    MeasureTheory.IntegrableOn (fun s ↦ f (Z s) (κ (Z s))) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s ↦ f (Z s) (κ (Z s))) (Set.Icc a b) :=
    (continuous_uncurry_of_locallyLipschitzProd hf).comp_continuousOn
      (hZ.prodMk (hκ.continuous.comp_continuousOn hZ))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
    (hcont.aestronglyMeasurable measurableSet_Icc) (max M 0)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hM s hs).trans (le_max_left M 0))

end GronwallHelpers

/-! ### 2. Predictor Operator $\mathcal{P}$ (Definition 1 & Lemma 1) -/

section PredictorOperator

variable {n m : ℕ}

/-- Admissibility predicate for an input history `U : ℝ → Input m` on `[-D, 0]`: measurable and
pointwise bounded on `Set.Icc (-D) 0`. Holds automatically for continuous (`C^0`/`C^1`) histories
as well as piecewise-continuous sampled-and-held control histories. -/
@[expose] def IsValidInputHistory (D : ℝ) (U : ℝ → Input m) : Prop :=
  MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) 0)) ∧
    ∃ M ≥ 0, ∀ θ ∈ Set.Icc (-D) 0, ‖U θ‖ ≤ M

/-- Any function continuous on `Set.Icc (-D) 0` is an admissible input history. -/
theorem isValidInputHistory_of_continuousOn {D : ℝ} {U : ℝ → Input m}
    (hU : ContinuousOn U (Set.Icc (-D) 0)) : IsValidInputHistory D U := by
  refine ⟨hU.aestronglyMeasurable measurableSet_Icc, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  exact ⟨max M 0, le_max_right M 0, fun θ hθ ↦ (hM θ hθ).trans (le_max_left M 0)⟩

/-- **Definition 1 (`\label{label}`, Eq. (9))**: Delay-compensating predictor operator
$\mathcal{P}(X, U)$ on `[-D, 0]`, solving `P s = X + ∫ θ in (-D)..s, f (P θ) (U θ)`. -/
@[expose] noncomputable def predictorOp {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) (U : ℝ → Input m) : ℝ → State n := by
  classical
  exact if hU : IsValidInputHistory D U then
    Classical.choose (existsUnique_forwardCaratheodorySol hf hfc X (neg_nonpos.mpr hD.le)
      hU.2.choose_spec.1 hU.1 hU.2.choose_spec.2)
  else
    fun _ ↦ X

/-- `predictorOp hf hfc hD X U` is continuous on `Set.Icc (-D) 0` for any admissible `U`. -/
theorem predictorOp_continuousOn {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U : ℝ → Input m} (hU : IsValidInputHistory D U) :
    ContinuousOn (predictorOp hf hfc hD X U) (Set.Icc (-D) 0) := by
  classical
  unfold predictorOp; split_ifs
  exact (Classical.choose_spec (existsUnique_forwardCaratheodorySol hf hfc X (neg_nonpos.mpr hD.le)
    hU.2.choose_spec.1 hU.1 hU.2.choose_spec.2)).1

/-- Integral equation (9) satisfied by `predictorOp hf hfc hD X U` for all `s ∈ Set.Icc (-D) 0`. -/
theorem predictorOp_eq_add_intervalIntegral {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U : ℝ → Input m} (hU : IsValidInputHistory D U) :
    ∀ s ∈ Set.Icc (-D) 0,
      predictorOp hf hfc hD X U s = X + ∫ θ in (-D)..s, f (predictorOp hf hfc hD X U θ) (U θ) := by
  classical
  unfold predictorOp; split_ifs
  exact (Classical.choose_spec (existsUnique_forwardCaratheodorySol hf hfc X (neg_nonpos.mpr hD.le)
    hU.2.choose_spec.1 hU.1 hU.2.choose_spec.2)).2.1

/-- Uniqueness of continuous integral solutions to (9) on `Set.Icc (-D) 0`. -/
theorem predictorOp_unique {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U : ℝ → Input m} (hU : IsValidInputHistory D U)
    {P : ℝ → State n} (hP : ContinuousOn P (Set.Icc (-D) 0))
    (hsol : ∀ s ∈ Set.Icc (-D) 0, P s = X + ∫ θ in (-D)..s, f (P θ) (U θ)) :
    Set.EqOn P (predictorOp hf hfc hD X U) (Set.Icc (-D) 0) := by
  classical
  unfold predictorOp; split_ifs
  exact (Classical.choose_spec (existsUnique_forwardCaratheodorySol hf hfc X (neg_nonpos.mpr hD.le)
    hU.2.choose_spec.1 hU.1 hU.2.choose_spec.2)).2.2 P hP hsol

/-- When `U` is continuous (in particular `C^1`) on `Set.Icc (-D) 0`, `predictorOp hf hfc hD X U`
is `C^1` (`ContDiffOn ℝ 1`) on `Set.Icc (-D) 0`. -/
theorem predictorOp_contDiffOn_one {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U : ℝ → Input m}
    (hU : ContinuousOn U (Set.Icc (-D) 0)) :
    ContDiffOn ℝ 1 (predictorOp hf hfc hD X U) (Set.Icc (-D) 0) := by
  have hU' := isValidInputHistory_of_continuousOn hU
  have hsol := predictorOp_eq_add_intervalIntegral hf hfc hD X hU'
  have hinit : predictorOp hf hfc hD X U (-D) = X := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hsol (-D) (left_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  exact contDiffOn_one_of_eq_add_intervalIntegral hf (neg_lt_zero.mpr hD)
    (predictorOp_continuousOn hf hfc hD X hU') hU
    fun t ht ↦ by rw [hinit]; exact hsol t ht

/-- Reachable-ball norm bound `‖predictorOp hf hfc hD X U s‖ ≤ forwardBound hfc r₀ M D` on
`Set.Icc (-D) 0` whenever `‖X‖ ≤ r₀` and `‖U θ‖ ≤ M`. -/
theorem predictorOp_norm_le {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D r₀ M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) {X : State n} (hX : ‖X‖ ≤ r₀)
    {U : ℝ → Input m}
    (hU_meas :
      MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) 0)))
    (hU_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖U θ‖ ≤ M) :
    ∀ s ∈ Set.Icc (-D) 0, ‖predictorOp hf hfc hD X U s‖ ≤ forwardBound hfc r₀ M D := by
  have hU : IsValidInputHistory D U := ⟨hU_meas, M, hM, hU_bnd⟩
  have hsol := predictorOp_eq_add_intervalIntegral hf hfc hD X hU
  have h0' : predictorOp hf hfc hD X U (-D) = X := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hsol (-D) (left_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  have hinit : ‖predictorOp hf hfc hD X U (-D)‖ ≤ r₀ := by rwa [h0']
  exact norm_le_forwardBound_of_eq_add_intervalIntegral hf hfc (neg_nonpos.mpr hD.le)
    (by linarith) hinit (predictorOp_continuousOn hf hfc hD X hU) hU_meas hU_bnd
    fun s hs ↦ by rw [h0']; exact hsol s hs

/-- Explicit Lipschitz constant $C_{\mathcal{P}}(D, C_f) = \max(1, D C_f) e^{D C_f}$ of the
predictor operator $\mathcal{P}$ (Eq. (11)). -/
@[expose] noncomputable def predictorLipConst (D Cf : ℝ) : ℝ :=
  max 1 (D * Cf) * Real.exp (D * Cf)

/-- Defining formula for `predictorLipConst`. -/
theorem predictorLipConst_def (D Cf : ℝ) :
    predictorLipConst D Cf = max 1 (D * Cf) * Real.exp (D * Cf) := rfl

/-- Positivity of `predictorLipConst D Cf`. -/
theorem predictorLipConst_pos (D Cf : ℝ) : 0 < predictorLipConst D Cf :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (D * Cf))) (Real.exp_pos (D * Cf))

/-- **Lemma 1 (`\label{lemma:operator-continuity}`, Eqs. (10)–(11))**: Lipschitz continuity of
$\mathcal{P}$ on bounded sets $\mathcal{X} \times \mathcal{U}$ containing the predictor trajectories
and input histories. -/
theorem predictorOp_lipschitzOn {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {D Cf : ℝ}
    (hD : 0 < D) (hlip : IsLipschitzOnProd f 𝒳 𝒰 Cf)
    {X₁ X₂ : State n} {U₁ U₂ : ℝ → Input m}
    (hU₁ : IsValidInputHistory D U₁) (hU₂ : IsValidInputHistory D U₂)
    (hP₁_mem : ∀ s ∈ Set.Icc (-D) 0, predictorOp hf hfc hD X₁ U₁ s ∈ 𝒳)
    (hP₂_mem : ∀ s ∈ Set.Icc (-D) 0, predictorOp hf hfc hD X₂ U₂ s ∈ 𝒳)
    (hU₁_mem : ∀ θ ∈ Set.Icc (-D) 0, U₁ θ ∈ 𝒰)
    (hU₂_mem : ∀ θ ∈ Set.Icc (-D) 0, U₂ θ ∈ 𝒰) :
    supNormOn (fun s ↦ predictorOp hf hfc hD X₁ U₁ s - predictorOp hf hfc hD X₂ U₂ s) (-D) 0 ≤
      predictorLipConst D Cf *
        (‖X₁ - X₂‖ + supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-D) 0) := by
  let P₁ := predictorOp hf hfc hD X₁ U₁
  let P₂ := predictorOp hf hfc hD X₂ U₂
  have hP₁_cont : ContinuousOn P₁ (Set.Icc (-D) 0) := predictorOp_continuousOn hf hfc hD X₁ hU₁
  have hP₂_cont : ContinuousOn P₂ (Set.Icc (-D) 0) := predictorOp_continuousOn hf hfc hD X₂ hU₂
  have hP₁_sol := predictorOp_eq_add_intervalIntegral hf hfc hD X₁ hU₁
  have hP₂_sol := predictorOp_eq_add_intervalIntegral hf hfc hD X₂ hU₂
  have hP₁_init : P₁ (-D) = X₁ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hP₁_sol (-D) (left_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  have hP₂_init : P₂ (-D) = X₂ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hP₂_sol (-D) (left_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  obtain ⟨M₁, hM₁, hU₁_bnd⟩ := hU₁.2
  obtain ⟨M₂, hM₂, hU₂_bnd⟩ := hU₂.2
  have hU_bdd : BddAbove ((fun θ ↦ ‖U₁ θ - U₂ θ‖) '' Set.Icc (-D) 0) :=
    bddAbove_norm_image_Icc_of_le fun θ hθ ↦
      (norm_sub_le _ _).trans (add_le_add (hU₁_bnd θ hθ) (hU₂_bnd θ hθ))
  let dU : ℝ := supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-D) 0
  have hdU : 0 ≤ dU := supNormOn_nonneg _ (-D) 0
  have hCf0 : 0 ≤ Cf := hlip.1.le
  have hg₁_int := integrableOn_comp_of_locallyLipschitzProd' hf hM₁ hP₁_cont hU₁.1 hU₁_bnd
  have hg₂_int := integrableOn_comp_of_locallyLipschitzProd' hf hM₂ hP₂_cont hU₂.1 hU₂_bnd
  have hgron := norm_sub_le_exp_of_eq_add_intervalIntegral (L := Cf) (B := Cf * dU)
    hCf0 (mul_nonneg hCf0 hdU) hP₁_cont hP₂_cont hg₁_int hg₂_int
    (fun s hs ↦ by rw [hP₁_init]; exact hP₁_sol s hs)
    (fun s hs ↦ by rw [hP₂_init]; exact hP₂_sol s hs)
    (fun θ hθ ↦ by
      calc ‖f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)‖
        _ ≤ Cf * (‖P₁ θ - P₂ θ‖ + ‖U₁ θ - U₂ θ‖) :=
            hlip.2 (P₁ θ) (hP₁_mem θ hθ) (P₂ θ) (hP₂_mem θ hθ)
              (U₁ θ) (hU₁_mem θ hθ) (U₂ θ) (hU₂_mem θ hθ)
        _ ≤ Cf * (‖P₁ θ - P₂ θ‖ + dU) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_le_supNormOn hU_bdd hθ)) hCf0
        _ = Cf * ‖P₁ θ - P₂ θ‖ + Cf * dU := by ring)
  refine supNormOn_le (neg_nonpos.mpr hD.le) fun s hs ↦ ?_
  have hs_le : s - (-D) ≤ D := by linarith [hs.2]
  have h1 : ‖P₁ s - P₂ s‖ ≤
      (‖X₁ - X₂‖ + (Cf * dU) * D) * Real.exp (Cf * D) := by
    have h0 := hgron s hs
    rw [hP₁_init, hP₂_init] at h0
    refine h0.trans (mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs_le (mul_nonneg hCf0 hdU)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hCf0))
      (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCf0 hdU) hD.le)))
  have h2 : ‖X₁ - X₂‖ + (Cf * dU) * D ≤ max 1 (D * Cf) * (‖X₁ - X₂‖ + dU) := by
    have hle1 : (1 : ℝ) ≤ max 1 (D * Cf) := le_max_left 1 (D * Cf)
    have hle2 : D * Cf ≤ max 1 (D * Cf) := le_max_right 1 (D * Cf)
    calc ‖X₁ - X₂‖ + (Cf * dU) * D
      _ = 1 * ‖X₁ - X₂‖ + (D * Cf) * dU := by ring
      _ ≤ max 1 (D * Cf) * ‖X₁ - X₂‖ + max 1 (D * Cf) * dU :=
          add_le_add (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hle2 hdU)
      _ = max 1 (D * Cf) * (‖X₁ - X₂‖ + dU) := by ring
  calc ‖P₁ s - P₂ s‖
    _ ≤ (‖X₁ - X₂‖ + (Cf * dU) * D) * Real.exp (Cf * D) := h1
    _ ≤ (max 1 (D * Cf) * (‖X₁ - X₂‖ + dU)) * Real.exp (Cf * D) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = predictorLipConst D Cf * (‖X₁ - X₂‖ + dU) := by
        rw [predictorLipConst_def, mul_comm Cf D]; ring

/-- Closed-ball specialization of Lemma 1 where trajectory containment in
`Metric.closedBall 0 (forwardBound hfc r₀ M D)` holds automatically. -/
theorem predictorOp_lipschitzOn_closedBall {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D r₀ M Cf : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (hlip : IsLipschitzOnProd f (Metric.closedBall 0 (forwardBound hfc r₀ M D))
      (Metric.closedBall 0 M) Cf)
    {X₁ X₂ : State n} (hX₁ : ‖X₁‖ ≤ r₀) (hX₂ : ‖X₂‖ ≤ r₀)
    {U₁ U₂ : ℝ → Input m}
    (hU₁_meas :
      MeasureTheory.AEStronglyMeasurable U₁ (MeasureTheory.volume.restrict (Set.Icc (-D) 0)))
    (hU₂_meas :
      MeasureTheory.AEStronglyMeasurable U₂ (MeasureTheory.volume.restrict (Set.Icc (-D) 0)))
    (hU₁_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖U₁ θ‖ ≤ M)
    (hU₂_bnd : ∀ θ ∈ Set.Icc (-D) 0, ‖U₂ θ‖ ≤ M) :
    supNormOn (fun s ↦ predictorOp hf hfc hD X₁ U₁ s - predictorOp hf hfc hD X₂ U₂ s) (-D) 0 ≤
      predictorLipConst D Cf *
        (‖X₁ - X₂‖ + supNormOn (fun θ ↦ U₁ θ - U₂ θ) (-D) 0) :=
  predictorOp_lipschitzOn hf hfc hD hlip ⟨hU₁_meas, M, hM, hU₁_bnd⟩ ⟨hU₂_meas, M, hM, hU₂_bnd⟩
    (fun s hs ↦ Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact predictorOp_norm_le hf hfc hD hM hX₁ hU₁_meas hU₁_bnd s hs))
    (fun s hs ↦ Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact predictorOp_norm_le hf hfc hD hM hX₂ hU₂_meas hU₂_bnd s hs))
    (fun θ hθ ↦ Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hU₁_bnd θ hθ))
    (fun θ hθ ↦ Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hU₂_bnd θ hθ))

end PredictorOperator

/-! ### 3. Sample-Horizon Flow Operator $\mathcal{Z}$ (Definition 2 & Lemma 2) -/

section SampleHorizonFlow

variable {n m : ℕ}

/-- Global existence, uniqueness, and `IsGASFeedback` norm bound on `[0, h]` for the autonomous
closed-loop flow `Z s = P + ∫ τ in (0 : ℝ)..s, f (Z τ) (κ (Z τ))`. -/
theorem existsUnique_autonomousClosedLoopSol {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    (P : State n) {h : ℝ} (hh : 0 ≤ h) :
    ∃ Z : ℝ → State n, ContinuousOn Z (Set.Icc 0 h) ∧
      (∀ s ∈ Set.Icc 0 h, Z s = P + ∫ τ in (0 : ℝ)..s, f (Z τ) (κ (Z τ))) ∧
      ∀ Y : ℝ → State n, ContinuousOn Y (Set.Icc 0 h) →
        (∀ s ∈ Set.Icc 0 h, Y s = P + ∫ τ in (0 : ℝ)..s, f (Y τ) (κ (Y τ))) →
        Set.EqOn Y Z (Set.Icc 0 h) := by
  obtain ⟨hκ, _, β, hβ, hβ_bound⟩ := hgas
  let B : ℝ := β ‖P‖ 0
  have hB0 : 0 ≤ B := hβ.nonneg (norm_nonneg P) le_rfl
  have hP_le_B : ‖P‖ ≤ B := by
    have h0 := hβ_bound (fun _ ↦ P) 0 le_rfl continuousOn_const
      (fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0; simp)
      0 (left_mem_Icc.mpr le_rfl)
    exact h0
  let R : ℝ := B + 1
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨Rκ, hRκ⟩ := (isCompact_closedBall (0 : State n) R).exists_bound_of_continuousOn
    hκ.continuous.continuousOn
  let Mκ : ℝ := max Rκ 0
  have hMκ : 0 ≤ Mκ := le_max_right Rκ 0
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R Mκ
  obtain ⟨Cκ, hCκ, hκ_lip⟩ := lipschitzOn_of_contDiff_closedBall hκ R
  let ret := TauCeti.radialRetraction (E := State n) R
  let g : ℝ → State n → State n := fun _ x ↦ f (ret x) (κ (ret x))
  have hg_car : ODE.IsCaratheodoryLipschitzOn g 0 h (fun _ ↦ 2 * Cf * (1 + Cκ)) := by
    refine ⟨hh, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with _ _ x y
    have hx_mem : ret x ∈ Metric.closedBall 0 R := TauCeti.radialRetraction_mem_closedBall hR0 x
    have hy_mem : ret y ∈ Metric.closedBall 0 R := TauCeti.radialRetraction_mem_closedBall hR0 y
    have hκx_mem : κ (ret x) ∈ Metric.closedBall 0 Mκ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRκ (ret x) hx_mem).trans (le_max_left Rκ 0)
    have hκy_mem : κ (ret y) ∈ Metric.closedBall 0 Mκ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRκ (ret y) hy_mem).trans (le_max_left Rκ 0)
    have hlip_ret : ‖ret x - ret y‖ ≤ 2 * ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        (TauCeti.lipschitzWith_radialRetraction hR0).dist_le_mul x y
    calc ‖f (ret x) (κ (ret x)) - f (ret y) (κ (ret y))‖
      _ ≤ Cf * (‖ret x - ret y‖ + ‖κ (ret x) - κ (ret y)‖) :=
          hlip.2 (ret x) hx_mem (ret y) hy_mem (κ (ret x)) hκx_mem (κ (ret y)) hκy_mem
      _ ≤ Cf * (‖ret x - ret y‖ + Cκ * ‖ret x - ret y‖) := by
          gcongr; exact hκ_lip (ret x) hx_mem (ret y) hy_mem
      _ = Cf * (1 + Cκ) * ‖ret x - ret y‖ := by ring
      _ ≤ Cf * (1 + Cκ) * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hlip_ret (by positivity)
      _ = 2 * Cf * (1 + Cκ) * ‖x - y‖ := by ring
  let Z : ℝ → State n := hg_car.forwardSol P
  have hZ_cont : ContinuousOn Z (Set.Icc 0 h) := hg_car.continuousOn_forwardSol P
  have hZ_sol : ∀ s ∈ Set.Icc 0 h, Z s = P + ∫ τ in (0 : ℝ)..s, g τ (Z τ) :=
    hg_car.forwardSol_eq_add_intervalIntegral P
  have hZ_0 : Z 0 = P := hg_car.forwardSol_initial P
  have hZ_stay : ∀ s ∈ Set.Icc 0 h, ‖Z s‖ ≤ R := by
    let r_mid : ℝ := B + 1 / 2
    have hstay_mid : ∀ s ∈ Set.Icc 0 h, ‖Z s‖ < r_mid := by
      by_contra hnot; push Not at hnot
      let S : Set ℝ := {s ∈ Set.Icc 0 h | r_mid ≤ ‖Z s‖}
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
      have hS_closed : IsClosed S :=
        hZ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hnot hS_bdd
      have h0_lt : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
        have := htstar_mem.2; rw [← h0, hZ_0] at this; dsimp only [r_mid] at this; linarith
      have hlt_ico : ∀ s ∈ Set.Ico 0 tstar, ‖Z s‖ < r_mid := by
        intro s hs; by_contra hge
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩,
          not_lt.mp hge⟩) hs.2
      have hle_tstar : ‖Z tstar‖ ≤ r_mid := by
        have hnhds_le : 𝓝[<] tstar ≤ 𝓝[Set.Icc 0 h] tstar :=
          nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT h0_lt)
            fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩)
        exact le_of_tendsto ((hZ_cont.norm tstar htstar_mem.1).tendsto.mono_left hnhds_le)
          (Filter.eventually_of_mem (Ico_mem_nhdsLT h0_lt) fun s hs ↦ (hlt_ico s hs).le)
      have hsub_sol : ∀ s ∈ Set.Icc 0 tstar, Z s = Z 0 + ∫ τ in (0 : ℝ)..s, f (Z τ) (κ (Z τ)) := by
        intro s hs
        rw [hZ_0, hZ_sol s ⟨hs.1, hs.2.trans htstar_mem.1.2⟩]; congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs.1] at hτ
        have hτ_le : ‖Z τ‖ ≤ R := by
          rcases (hτ.2.trans hs.2).eq_or_lt with heq | hlt_τ
          · rw [heq]; dsimp only [R, r_mid] at hle_tstar ⊢; linarith
          · have h1 := (hlt_ico τ ⟨hτ.1, hlt_τ⟩).le; dsimp only [R, r_mid] at h1 ⊢; linarith
        dsimp only [g, ret]; rw [TauCeti.radialRetraction_of_norm_le hτ_le]
      have hgas_t := hβ_bound Z tstar htstar_mem.1.1
        (hZ_cont.mono (Icc_subset_Icc_right htstar_mem.1.2)) hsub_sol
        tstar (right_mem_Icc.mpr htstar_mem.1.1)
      rw [hZ_0] at hgas_t
      have hβ_le : β ‖P‖ tstar ≤ B :=
        hβ.antitoneOn_right (norm_nonneg P) le_rfl htstar_mem.1.1 htstar_mem.1.1
      have := htstar_mem.2; dsimp only [r_mid] at this; linarith
    intro s hs; have h1 := (hstay_mid s hs).le; dsimp only [R, r_mid] at h1 ⊢; linarith
  have hZ_sol_f : ∀ s ∈ Set.Icc 0 h, Z s = P + ∫ τ in (0 : ℝ)..s, f (Z τ) (κ (Z τ)) := by
    intro s hs; rw [hZ_sol s hs]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1] at hτ
    dsimp only [g, ret]
    rw [TauCeti.radialRetraction_of_norm_le (hZ_stay τ ⟨hτ.1, hτ.2.trans hs.2⟩)]
  refine ⟨Z, hZ_cont, hZ_sol_f, fun Y hY_cont hY_sol ↦ ?_⟩
  obtain ⟨RY, hRY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  let R' : ℝ := max (max R RY) 0
  have hR'0 : 0 ≤ R' := le_max_right _ 0
  obtain ⟨Rκ', hRκ'⟩ := (isCompact_closedBall (0 : State n) R').exists_bound_of_continuousOn
    hκ.continuous.continuousOn
  obtain ⟨Cf', hCf', hlip'⟩ :=
    isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R' (max Rκ' 0)
  obtain ⟨Cκ', hCκ', hκ_lip'⟩ := lipschitzOn_of_contDiff_closedBall hκ R'
  have hY0 : Y 0 = P := by
    simpa only [intervalIntegral.integral_same, add_zero] using hY_sol 0 (left_mem_Icc.mpr hh)
  have hgron := norm_sub_le_exp_of_eq_add_intervalIntegral (L := Cf' * (1 + Cκ')) (B := 0)
    (mul_nonneg hCf'.le (by positivity)) le_rfl hY_cont hZ_cont
    (integrableOn_autonomous_of_continuousOn hf hκ hY_cont)
    (integrableOn_autonomous_of_continuousOn hf hκ hZ_cont)
    (fun s hs ↦ by rw [hY0]; exact hY_sol s hs)
    (fun s hs ↦ by rw [hZ_0]; exact hZ_sol_f s hs)
    (fun s hs ↦ by
      have hYs_mem : Y s ∈ Metric.closedBall 0 R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((hRY s hs).trans (le_max_right R RY)).trans (le_max_left _ 0)
      have hZs_mem : Z s ∈ Metric.closedBall 0 R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((hZ_stay s hs).trans (le_max_left R RY)).trans (le_max_left _ 0)
      have hκY_mem : κ (Y s) ∈ Metric.closedBall 0 (max Rκ' 0) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hRκ' _ hYs_mem).trans (le_max_left _ 0)
      have hκZ_mem : κ (Z s) ∈ Metric.closedBall 0 (max Rκ' 0) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hRκ' _ hZs_mem).trans (le_max_left _ 0)
      calc ‖f (Y s) (κ (Y s)) - f (Z s) (κ (Z s))‖
        _ ≤ Cf' * (‖Y s - Z s‖ + ‖κ (Y s) - κ (Z s)‖) :=
            hlip'.2 (Y s) hYs_mem (Z s) hZs_mem (κ (Y s)) hκY_mem (κ (Z s)) hκZ_mem
        _ ≤ Cf' * (‖Y s - Z s‖ + Cκ' * ‖Y s - Z s‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (hκ_lip' (Y s) hYs_mem (Z s) hZs_mem)) hCf'.le
        _ = Cf' * (1 + Cκ') * ‖Y s - Z s‖ + 0 := by ring)
  intro s hs
  have h0 := hgron s hs
  rw [hY0, hZ_0, sub_self, norm_zero, zero_mul, add_zero, zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Definition 2 (`\label{def:sample-horizon-prediction-operator}`, Eq. (12))**: Sample-horizon
flow operator $\mathcal{Z}(P)$ solving `Z s = P + ∫ τ in (0 : ℝ)..s, f (Z τ) (κ (Z τ))` on
`[0, h]`. -/
@[expose] noncomputable def sampleHorizonFlowOp {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) : ℝ → State n :=
  Classical.choose (existsUnique_autonomousClosedLoopSol hf hgas P hh.le)

/-- `sampleHorizonFlowOp hf hgas hh P` is continuous on `Set.Icc 0 h`. -/
theorem sampleHorizonFlowOp_continuousOn {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) :
    ContinuousOn (sampleHorizonFlowOp hf hgas hh P) (Set.Icc 0 h) :=
  (Classical.choose_spec (existsUnique_autonomousClosedLoopSol hf hgas P hh.le)).1

/-- Integral equation (12) satisfied by `sampleHorizonFlowOp hf hgas hh P` on `Set.Icc 0 h`. -/
theorem sampleHorizonFlowOp_eq_add_intervalIntegral {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) :
    ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P s =
      P + ∫ τ in (0 : ℝ)..s,
        f (sampleHorizonFlowOp hf hgas hh P τ) (κ (sampleHorizonFlowOp hf hgas hh P τ)) :=
  (Classical.choose_spec (existsUnique_autonomousClosedLoopSol hf hgas P hh.le)).2.1

/-- `sampleHorizonFlowOp hf hgas hh P` is `C^1` (`ContDiffOn ℝ 1`) on `Set.Icc 0 h` (hence on
`Set.Ico 0 h`, matching Definition 2). -/
theorem sampleHorizonFlowOp_contDiffOn_one {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) :
    ContDiffOn ℝ 1 (sampleHorizonFlowOp hf hgas hh P) (Set.Icc 0 h) := by
  have hsol := sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P
  have hinit : sampleHorizonFlowOp hf hgas hh P 0 = P := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hsol 0 (left_mem_Icc.mpr hh.le)
  exact contDiffOn_one_of_eq_add_intervalIntegral hf hh
    (sampleHorizonFlowOp_continuousOn hf hgas hh P)
    (hgas.1.continuous.comp_continuousOn (sampleHorizonFlowOp_continuousOn hf hgas hh P))
    fun t ht ↦ by rw [hinit]; exact hsol t ht

/-- Uniqueness of continuous integral solutions to (12) on `Set.Icc 0 τ` (`0 ≤ τ ≤ h`). -/
theorem sampleHorizonFlowOp_unique_Icc {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h τ : ℝ} (hh : 0 < h) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) (P : State n)
    {Y : ℝ → State n} (hY : ContinuousOn Y (Set.Icc 0 τ))
    (hsol : ∀ s ∈ Set.Icc 0 τ, Y s = P + ∫ q in (0 : ℝ)..s, f (Y q) (κ (Y q))) :
    Set.EqOn Y (sampleHorizonFlowOp hf hgas hh P) (Set.Icc 0 τ) := by
  obtain ⟨Z_sub, hZ_sub_cont, hZ_sub_sol, hZ_sub_uniq⟩ :=
    existsUnique_autonomousClosedLoopSol hf hgas P hτ0
  have h1 := hZ_sub_uniq Y hY hsol
  have h2 := hZ_sub_uniq (sampleHorizonFlowOp hf hgas hh P)
    ((sampleHorizonFlowOp_continuousOn hf hgas hh P).mono (Icc_subset_Icc_right hτh))
    (fun s hs ↦ sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P s
      ⟨hs.1, hs.2.trans hτh⟩)
  exact fun s hs ↦ (h1 hs).trans (h2 hs).symm

/-- `IsGASFeedback` norm bound along `sampleHorizonFlowOp`. -/
theorem sampleHorizonFlowOp_norm_le {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) :
    let β := hgas.2.2.choose
    ∀ s ∈ Set.Icc 0 h, ‖sampleHorizonFlowOp hf hgas hh P s‖ ≤ β ‖P‖ s := by
  intro β s hs
  have hβ_bound := hgas.2.2.choose_spec.2
  have h0 : sampleHorizonFlowOp hf hgas hh P 0 = P := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P 0 (left_mem_Icc.mpr hh.le)
  have hres := hβ_bound (sampleHorizonFlowOp hf hgas hh P) h hh.le
    (sampleHorizonFlowOp_continuousOn hf hgas hh P)
    (fun t ht ↦ by rw [h0]; exact sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P t ht)
    s hs
  rwa [h0] at hres

/-- Explicit Lipschitz constant $C_{\mathcal{Z}}(h, C_f, C_\kappa) = e^{h C_f (1 + C_\kappa)}$ of
the sample-horizon flow operator $\mathcal{Z}$ (Eq. (14)). -/
@[expose] noncomputable def flowLipConst (h Cf Cκ : ℝ) : ℝ :=
  Real.exp (h * Cf * (1 + Cκ))

/-- Defining formula for `flowLipConst`. -/
theorem flowLipConst_def (h Cf Cκ : ℝ) :
    flowLipConst h Cf Cκ = Real.exp (h * Cf * (1 + Cκ)) := rfl

/-- Positivity of `flowLipConst h Cf Cκ`. -/
theorem flowLipConst_pos (h Cf Cκ : ℝ) : 0 < flowLipConst h Cf Cκ :=
  Real.exp_pos _

/-- **Lemma 2 (`\label{lemma:chunked-operator-lipschitz}`, Eqs. (13)–(14))**, pointwise form on
`[0, h]`: `‖Z₁ s - Z₂ s‖ ≤ Real.exp (s * Cf * (1 + Cκ)) * ‖P₁ - P₂‖`. -/
theorem sampleHorizonFlowOp_norm_sub_le {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {h Cf Cκ : ℝ}
    (hh : 0 < h) (hlip : IsLipschitzOnProd f 𝒳 𝒰 Cf)
    (hCκ : 0 < Cκ) (hκ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    (P₁ P₂ : State n)
    (hZ₁_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₁ s ∈ 𝒳)
    (hZ₂_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₂ s ∈ 𝒳)
    (hκ₁_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₁ s) ∈ 𝒰)
    (hκ₂_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₂ s) ∈ 𝒰) :
    ∀ s ∈ Set.Icc 0 h,
      ‖sampleHorizonFlowOp hf hgas hh P₁ s - sampleHorizonFlowOp hf hgas hh P₂ s‖ ≤
        Real.exp (s * Cf * (1 + Cκ)) * ‖P₁ - P₂‖ := by
  let Z₁ := sampleHorizonFlowOp hf hgas hh P₁
  let Z₂ := sampleHorizonFlowOp hf hgas hh P₂
  have hZ₁_cont := sampleHorizonFlowOp_continuousOn hf hgas hh P₁
  have hZ₂_cont := sampleHorizonFlowOp_continuousOn hf hgas hh P₂
  have hZ₁_sol := sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P₁
  have hZ₂_sol := sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh P₂
  have hZ₁_0 : sampleHorizonFlowOp hf hgas hh P₁ 0 = P₁ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hZ₁_sol 0 (left_mem_Icc.mpr hh.le)
  have hZ₂_0 : sampleHorizonFlowOp hf hgas hh P₂ 0 = P₂ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hZ₂_sol 0 (left_mem_Icc.mpr hh.le)
  have hgron := norm_sub_le_exp_of_eq_add_intervalIntegral (L := Cf * (1 + Cκ)) (B := 0)
    (mul_nonneg hlip.1.le (by positivity)) le_rfl hZ₁_cont hZ₂_cont
    (integrableOn_autonomous_of_continuousOn hf hgas.1 hZ₁_cont)
    (integrableOn_autonomous_of_continuousOn hf hgas.1 hZ₂_cont)
    (fun s hs ↦ by rw [hZ₁_0]; exact hZ₁_sol s hs)
    (fun s hs ↦ by rw [hZ₂_0]; exact hZ₂_sol s hs)
    (fun s hs ↦ by
      calc ‖f (Z₁ s) (κ (Z₁ s)) - f (Z₂ s) (κ (Z₂ s))‖
        _ ≤ Cf * (‖Z₁ s - Z₂ s‖ + ‖κ (Z₁ s) - κ (Z₂ s)‖) :=
            hlip.2 (Z₁ s) (hZ₁_mem s hs) (Z₂ s) (hZ₂_mem s hs)
              (κ (Z₁ s)) (hκ₁_mem s hs) (κ (Z₂ s)) (hκ₂_mem s hs)
        _ ≤ Cf * (‖Z₁ s - Z₂ s‖ + Cκ * ‖Z₁ s - Z₂ s‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (hκ_lip (Z₁ s) (hZ₁_mem s hs) (Z₂ s) (hZ₂_mem s hs)))
              hlip.1.le
        _ = Cf * (1 + Cκ) * ‖Z₁ s - Z₂ s‖ + 0 := by ring)
  intro s hs
  have h0 := hgron s hs
  rw [hZ₁_0, hZ₂_0, sub_zero, zero_mul, add_zero] at h0
  calc ‖Z₁ s - Z₂ s‖
    _ ≤ ‖P₁ - P₂‖ * Real.exp (Cf * (1 + Cκ) * s) := h0
    _ = Real.exp (s * Cf * (1 + Cκ)) * ‖P₁ - P₂‖ := by
        rw [mul_comm]; congr 2; ring

/-- **Lemma 2 (`\label{lemma:chunked-operator-lipschitz}`, Eq. (13))**, supremum-norm form on
`[0, τ]` for any `0 ≤ τ ≤ h` (and in particular on `[0, h]`). -/
theorem sampleHorizonFlowOp_lipschitzOn_Icc {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {h τ Cf Cκ : ℝ}
    (hh : 0 < h) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) (hlip : IsLipschitzOnProd f 𝒳 𝒰 Cf)
    (hCκ : 0 < Cκ) (hκ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    (P₁ P₂ : State n)
    (hZ₁_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₁ s ∈ 𝒳)
    (hZ₂_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₂ s ∈ 𝒳)
    (hκ₁_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₁ s) ∈ 𝒰)
    (hκ₂_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₂ s) ∈ 𝒰) :
    supNormOn (fun s ↦ sampleHorizonFlowOp hf hgas hh P₁ s - sampleHorizonFlowOp hf hgas hh P₂ s)
      0 τ ≤ flowLipConst h Cf Cκ * ‖P₁ - P₂‖ := by
  have hpt := sampleHorizonFlowOp_norm_sub_le hf hgas hh hlip hCκ hκ_lip P₁ P₂
    hZ₁_mem hZ₂_mem hκ₁_mem hκ₂_mem
  refine supNormOn_le hτ0 fun s hs ↦ (hpt s ⟨hs.1, hs.2.trans hτh⟩).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hs_le : s ≤ h := hs.2.trans hτh
  have h1 : s * Cf ≤ h * Cf := mul_le_mul_of_nonneg_right hs_le hlip.1.le
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Lemma 2**: supremum-norm Lipschitz bound on
`[0, h]` with constant `flowLipConst h Cf Cκ = Real.exp (h * Cf * (1 + Cκ))`. -/
theorem sampleHorizonFlowOp_lipschitzOn {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {h Cf Cκ : ℝ}
    (hh : 0 < h) (hlip : IsLipschitzOnProd f 𝒳 𝒰 Cf)
    (hCκ : 0 < Cκ) (hκ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    (P₁ P₂ : State n)
    (hZ₁_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₁ s ∈ 𝒳)
    (hZ₂_mem : ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh P₂ s ∈ 𝒳)
    (hκ₁_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₁ s) ∈ 𝒰)
    (hκ₂_mem : ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh P₂ s) ∈ 𝒰) :
    supNormOn (fun s ↦ sampleHorizonFlowOp hf hgas hh P₁ s - sampleHorizonFlowOp hf hgas hh P₂ s)
      0 h ≤ flowLipConst h Cf Cκ * ‖P₁ - P₂‖ :=
  sampleHorizonFlowOp_lipschitzOn_Icc hf hgas hh hh.le le_rfl hlip hCκ hκ_lip P₁ P₂
    hZ₁_mem hZ₂_mem hκ₁_mem hκ₂_mem

end SampleHorizonFlow

/-! ### 4. Sampling-Horizon Operator $\mathcal{M}$ (Definition 3), Continuity, and Corollary 1 -/

section SamplingHorizonAndCorollary

variable {n m : ℕ}

/-- **Definition 3 (`Sampling-horizon prediction operator`)**: composed multi-step prediction
operator $\mathcal{M}(X, U) = \mathcal{Z}(\mathcal{P}(X, U)(0))$. -/
@[expose] noncomputable def samplingHorizonOp {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) (U : ℝ → Input m) : ℝ → State n :=
  sampleHorizonFlowOp hf hgas hh (predictorOp hf hfc hD X U 0)

/-- Defining formula for `samplingHorizonOp`. -/
theorem samplingHorizonOp_def {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) (U : ℝ → Input m) :
    samplingHorizonOp hf hfc hgas hD hh X U =
      sampleHorizonFlowOp hf hgas hh (predictorOp hf hfc hD X U 0) := rfl

/-- Pointwise evaluation of `samplingHorizonOp`. -/
@[simp]
theorem samplingHorizonOp_apply {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) (U : ℝ → Input m) (s : ℝ) :
    samplingHorizonOp hf hfc hgas hD hh X U s =
      sampleHorizonFlowOp hf hgas hh (predictorOp hf hfc hD X U 0) s := rfl

/-- `samplingHorizonOp` is `C^1` on `Set.Icc 0 h` (hence on `Set.Ico 0 h`,
matching Definition 3). -/
theorem samplingHorizonOp_contDiffOn_one {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) (U : ℝ → Input m) :
    ContDiffOn ℝ 1 (samplingHorizonOp hf hfc hgas hD hh X U) (Set.Icc 0 h) :=
  sampleHorizonFlowOp_contDiffOn_one hf hgas hh _

/-- **Corollary 1 (`\label{corr:one}`, Eqs. (16)–(17))**: if `Z` and `Z_hat` solve the closed-loop
sample-horizon flow on `[T_i, T_{i+1}]` with `T_{i+1} - T_i ≤ h` and initial mismatch
`‖P_hat - P_exact‖ ≤ ε`, then `‖Z_hat s - Z s‖ ≤ ε * flowLipConst h Cf Cκ` for all
`s ∈ [T_i, T_{i+1}]`. -/
theorem norm_sub_flow_le_of_predictor_approx {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {h Ti Ti1 Cf Cκ ε : ℝ}
    (hTi : Ti ≤ Ti1) (hstep : Ti1 - Ti ≤ h) (hε : 0 ≤ ε)
    (hlip : IsLipschitzOnProd f 𝒳 𝒰 Cf)
    (hCκ : 0 < Cκ) (hκ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖)
    {P_exact P_hat : State n} (hinit : ‖P_hat - P_exact‖ ≤ ε)
    {Z Z_hat : ℝ → State n}
    (hZ_cont : ContinuousOn Z (Set.Icc Ti Ti1))
    (hZhat_cont : ContinuousOn Z_hat (Set.Icc Ti Ti1))
    (hZ_sol : ∀ s ∈ Set.Icc Ti Ti1, Z s = P_exact + ∫ τ in Ti..s, f (Z τ) (κ (Z τ)))
    (hZhat_sol : ∀ s ∈ Set.Icc Ti Ti1,
      Z_hat s = P_hat + ∫ τ in Ti..s, f (Z_hat τ) (κ (Z_hat τ)))
    (hZ_mem : ∀ s ∈ Set.Icc Ti Ti1, Z s ∈ 𝒳)
    (hZhat_mem : ∀ s ∈ Set.Icc Ti Ti1, Z_hat s ∈ 𝒳)
    (hκZ_mem : ∀ s ∈ Set.Icc Ti Ti1, κ (Z s) ∈ 𝒰)
    (hκZhat_mem : ∀ s ∈ Set.Icc Ti Ti1, κ (Z_hat s) ∈ 𝒰) :
    ∀ s ∈ Set.Icc Ti Ti1, ‖Z_hat s - Z s‖ ≤ ε * flowLipConst h Cf Cκ := by
  have hZ_Ti : Z Ti = P_exact := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hZ_sol Ti (left_mem_Icc.mpr hTi)
  have hZhat_Ti : Z_hat Ti = P_hat := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hZhat_sol Ti (left_mem_Icc.mpr hTi)
  have hgron := norm_sub_le_exp_of_eq_add_intervalIntegral (L := Cf * (1 + Cκ)) (B := 0)
    (mul_nonneg hlip.1.le (by positivity)) le_rfl hZhat_cont hZ_cont
    (integrableOn_autonomous_of_continuousOn hf hgas.1 hZhat_cont)
    (integrableOn_autonomous_of_continuousOn hf hgas.1 hZ_cont)
    (fun s hs ↦ by rw [hZhat_Ti]; exact hZhat_sol s hs)
    (fun s hs ↦ by rw [hZ_Ti]; exact hZ_sol s hs)
    (fun s hs ↦ by
      calc ‖f (Z_hat s) (κ (Z_hat s)) - f (Z s) (κ (Z s))‖
        _ ≤ Cf * (‖Z_hat s - Z s‖ + ‖κ (Z_hat s) - κ (Z s)‖) :=
            hlip.2 (Z_hat s) (hZhat_mem s hs) (Z s) (hZ_mem s hs)
              (κ (Z_hat s)) (hκZhat_mem s hs) (κ (Z s)) (hκZ_mem s hs)
        _ ≤ Cf * (‖Z_hat s - Z s‖ + Cκ * ‖Z_hat s - Z s‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (hκ_lip (Z_hat s) (hZhat_mem s hs) (Z s) (hZ_mem s hs)))
              hlip.1.le
        _ = Cf * (1 + Cκ) * ‖Z_hat s - Z s‖ + 0 := by ring)
  intro s hs
  have h0 := hgron s hs
  rw [hZhat_Ti, hZ_Ti, zero_mul, add_zero] at h0
  have hexp_le : Real.exp (Cf * (1 + Cκ) * (s - Ti)) ≤ flowLipConst h Cf Cκ := by
    rw [flowLipConst_def]
    refine Real.exp_le_exp.mpr ?_
    have h1 : Cf * (1 + Cκ) * (s - Ti) = (s - Ti) * Cf * (1 + Cκ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((sub_le_sub_right hs.2 Ti).trans hstep) hlip.1.le)
      (by positivity)
  calc ‖Z_hat s - Z s‖
    _ ≤ ‖P_hat - P_exact‖ * Real.exp (Cf * (1 + Cκ) * (s - Ti)) := h0
    _ ≤ ε * flowLipConst h Cf Cκ :=
        mul_le_mul hinit hexp_le (Real.exp_pos _).le hε

/-- Zero-padded extension of a continuous map `U : C(Set.Icc a b, E)` to `ℝ → E`. -/
@[expose] noncomputable def extendOnIcc {a b : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (U : C(Set.Icc a b, E)) (θ : ℝ) : E :=
  if h : θ ∈ Set.Icc a b then U ⟨θ, h⟩ else 0

@[simp]
theorem extendOnIcc_of_mem {a b : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (U : C(Set.Icc a b, E)) {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    extendOnIcc U θ = U ⟨θ, hθ⟩ := by
  unfold extendOnIcc; split_ifs; rfl

theorem continuousOn_extendOnIcc {a b : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (U : C(Set.Icc a b, E)) : ContinuousOn (extendOnIcc U) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact U.continuous.congr fun x ↦ (extendOnIcc_of_mem U x.2).symm

theorem norm_extendOnIcc_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (U : C(Set.Icc a b, E)) (θ : ℝ) : ‖extendOnIcc U θ‖ ≤ ‖U‖ := by
  dsimp only [extendOnIcc]; split_ifs with h
  · exact U.norm_coe_le_norm ⟨θ, h⟩
  · simp [norm_nonneg]

theorem supNormOn_extendOnIcc_sub_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hab : a ≤ b) (U₁ U₂ : C(Set.Icc a b, E)) :
    supNormOn (fun θ ↦ extendOnIcc U₁ θ - extendOnIcc U₂ θ) a b ≤ ‖U₁ - U₂‖ := by
  refine supNormOn_le hab fun θ hθ ↦ ?_
  rw [extendOnIcc_of_mem U₁ hθ, extendOnIcc_of_mem U₂ hθ]
  exact (U₁ - U₂).norm_coe_le_norm ⟨θ, hθ⟩

/-- `C([-D, 0], ℝ^m) → C([-D, 0], ℝ^n)` realization of the predictor operator $\mathcal{P}$. -/
@[expose] noncomputable def predictorOpContinuousMap {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (p : State n × C(Set.Icc (-D) 0, Input m)) :
    C(Set.Icc (-D) 0, State n) where
  toFun s := predictorOp hf hfc hD p.1 (extendOnIcc p.2) s.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp
      (predictorOp_continuousOn hf hfc hD p.1
        (isValidInputHistory_of_continuousOn (continuousOn_extendOnIcc p.2)))

/-- Global continuity of `predictorOpContinuousMap hf hfc hD` on `ℝ^n × C([-D, 0], ℝ^m)`. -/
theorem continuous_predictorOpContinuousMap {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) :
    Continuous (predictorOpContinuousMap hf hfc hD) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨X₀, U₀⟩
  let r₀ : ℝ := ‖X₀‖ + 1
  let M : ℝ := ‖U₀‖ + 1
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf
    (forwardBound hfc r₀ M D) M
  let L : ℝ := 2 * predictorLipConst D Cf
  have hL : 0 < L := mul_pos two_pos (predictorLipConst_pos D Cf)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), ?_⟩
  rintro ⟨X, U⟩ hdist
  have hdist1 : dist (X, U) (X₀, U₀) < 1 := hdist.trans_le (min_le_left _ _)
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist1
  have hX : ‖X‖ ≤ r₀ := by linarith [norm_sub_norm_le X X₀]
  have hX₀ : ‖X₀‖ ≤ r₀ := by dsimp only [r₀]; linarith
  have hU : ‖U‖ ≤ M := by linarith [norm_sub_norm_le U U₀]
  have hU₀ : ‖U₀‖ ≤ M := by dsimp only [M]; linarith
  have hlip_P := predictorOp_lipschitzOn_closedBall hf hfc hD hM hlip hX hX₀
    ((continuousOn_extendOnIcc U).aestronglyMeasurable measurableSet_Icc)
    ((continuousOn_extendOnIcc U₀).aestronglyMeasurable measurableSet_Icc)
    (fun θ _ ↦ (norm_extendOnIcc_le U θ).trans hU)
    (fun θ _ ↦ (norm_extendOnIcc_le U₀ θ).trans hU₀)
  have hbdd : BddAbove ((fun s ↦ ‖predictorOp hf hfc hD X (extendOnIcc U) s -
      predictorOp hf hfc hD X₀ (extendOnIcc U₀) s‖) '' Set.Icc (-D) 0) :=
    bddAbove_norm_image_Icc_of_continuousOn
      ((predictorOp_continuousOn hf hfc hD X
          (isValidInputHistory_of_continuousOn (continuousOn_extendOnIcc U))).sub
        (predictorOp_continuousOn hf hfc hD X₀
          (isValidInputHistory_of_continuousOn (continuousOn_extendOnIcc U₀))))
  have hnorm_le : ‖predictorOpContinuousMap hf hfc hD (X, U) -
      predictorOpContinuousMap hf hfc hD (X₀, U₀)‖ ≤
      L * dist (X, U) (X₀, U₀) := by
    rw [(predictorOpContinuousMap hf hfc hD (X, U) -
        predictorOpContinuousMap hf hfc hD (X₀, U₀)).norm_le (mul_nonneg hL.le dist_nonneg)]
    intro s
    have hpt : ‖predictorOp hf hfc hD X (extendOnIcc U) s.1 -
        predictorOp hf hfc hD X₀ (extendOnIcc U₀) s.1‖ ≤ _ :=
      (norm_le_supNormOn hbdd s.2).trans hlip_P
    have hsupU := supNormOn_extendOnIcc_sub_le (neg_nonpos.mpr hD.le) U U₀
    have hd_prod : ‖X - X₀‖ + ‖U - U₀‖ ≤ 2 * dist (X, U) (X₀, U₀) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      linarith [le_max_left ‖X - X₀‖ ‖U - U₀‖, le_max_right ‖X - X₀‖ ‖U - U₀‖]
    rw [ContinuousMap.sub_apply]
    calc ‖predictorOpContinuousMap hf hfc hD (X, U) s -
            predictorOpContinuousMap hf hfc hD (X₀, U₀) s‖
      _ ≤ predictorLipConst D Cf *
            (‖X - X₀‖ + supNormOn (fun θ ↦ extendOnIcc U θ - extendOnIcc U₀ θ) (-D) 0) := hpt
      _ ≤ predictorLipConst D Cf * (‖X - X₀‖ + ‖U - U₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsupU) (predictorLipConst_pos D Cf).le
      _ ≤ predictorLipConst D Cf * (2 * dist (X, U) (X₀, U₀)) :=
          mul_le_mul_of_nonneg_left hd_prod (predictorLipConst_pos D Cf).le
      _ = L * dist (X, U) (X₀, U₀) := by dsimp only [L]; ring
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt ((mul_lt_mul_of_pos_left
    (hdist.trans_le (min_le_right _ _)) hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

/-- `ℝ^n → C([0, h], ℝ^n)` realization of the sample-horizon flow operator $\mathcal{Z}$. -/
@[expose] noncomputable def sampleHorizonFlowOpContinuousMap {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) (P : State n) : C(Set.Icc 0 h, State n) where
  toFun s := sampleHorizonFlowOp hf hgas hh P s.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp (sampleHorizonFlowOp_continuousOn hf hgas hh P)

/-- Global continuity of `sampleHorizonFlowOpContinuousMap hf hgas hh` on `ℝ^n`. -/
theorem continuous_sampleHorizonFlowOpContinuousMap {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hgas : IsGASFeedback f κ)
    {h : ℝ} (hh : 0 < h) :
    Continuous (sampleHorizonFlowOpContinuousMap hf hgas hh) := by
  rw [continuous_iff_continuousAt]
  intro P₀
  let rP : ℝ := ‖P₀‖ + 1
  have hrP : 0 ≤ rP := by dsimp only [rP]; positivity
  let β := hgas.2.2.choose
  have hβ := hgas.2.2.choose_spec.1
  let RX : ℝ := β rP 0
  have hRX : 0 ≤ RX := hβ.nonneg hrP le_rfl
  obtain ⟨Rκ, hRκ⟩ := (isCompact_closedBall (0 : State n) RX).exists_bound_of_continuousOn
    hgas.1.continuous.continuousOn
  let Mκ : ℝ := max Rκ 0
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf RX Mκ
  obtain ⟨Cκ, hCκ, hκ_lip⟩ := lipschitzOn_of_contDiff_closedBall hgas.1 RX
  let L : ℝ := flowLipConst h Cf Cκ
  have hL : 0 < L := flowLipConst_pos h Cf Cκ
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), ?_⟩
  intro P hdist
  have hP : ‖P‖ ≤ rP := by
    have h1 : dist P P₀ < 1 := hdist.trans_le (min_le_left _ _)
    rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le P P₀]
  have hP₀ : ‖P₀‖ ≤ rP := by dsimp only [rP]; linarith
  have hmem : ∀ Q : State n, ‖Q‖ ≤ rP →
      ∀ s ∈ Set.Icc 0 h, sampleHorizonFlowOp hf hgas hh Q s ∈ Metric.closedBall 0 RX := by
    intro Q hQ s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖sampleHorizonFlowOp hf hgas hh Q s‖
      _ ≤ β ‖Q‖ s := sampleHorizonFlowOp_norm_le hf hgas hh Q s hs
      _ ≤ β rP s := (hβ.isClassK_left hs.1).monotoneOn (norm_nonneg Q) hrP hQ
      _ ≤ RX := hβ.antitoneOn_right hrP le_rfl hs.1 hs.1
  have hκ_mem : ∀ Q : State n, ‖Q‖ ≤ rP →
      ∀ s ∈ Set.Icc 0 h, κ (sampleHorizonFlowOp hf hgas hh Q s) ∈ Metric.closedBall 0 Mκ := by
    intro Q hQ s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRκ _ (hmem Q hQ s hs)).trans (le_max_left Rκ 0)
  have hpt := sampleHorizonFlowOp_norm_sub_le hf hgas hh hlip hCκ hκ_lip P P₀
    (hmem P hP) (hmem P₀ hP₀) (hκ_mem P hP) (hκ_mem P₀ hP₀)
  have hnorm_le : ‖sampleHorizonFlowOpContinuousMap hf hgas hh P -
      sampleHorizonFlowOpContinuousMap hf hgas hh P₀‖ ≤ L * dist P P₀ := by
    rw [(sampleHorizonFlowOpContinuousMap hf hgas hh P -
        sampleHorizonFlowOpContinuousMap hf hgas hh P₀).norm_le
        (mul_nonneg hL.le dist_nonneg), dist_eq_norm]
    intro s
    rw [ContinuousMap.sub_apply]
    refine (hpt s s.2).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.2.2 hlip.1.le) (by positivity)
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt ((mul_lt_mul_of_pos_left
    (hdist.trans_le (min_le_right _ _)) hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

/-- `ℝ^n × C([-D, 0], ℝ^m) → C([0, h], ℝ^n)` realization of the sampling-horizon prediction
operator $\mathcal{M}$. -/
@[expose] noncomputable def samplingHorizonOpContinuousMap {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (p : State n × C(Set.Icc (-D) 0, Input m)) : C(Set.Icc 0 h, State n) :=
  sampleHorizonFlowOpContinuousMap hf hgas hh
    (predictorOpContinuousMap hf hfc hD p ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr hD.le)⟩)

/-- Global continuity of `samplingHorizonOpContinuousMap hf hfc hgas hD hh` on
`ℝ^n × C([-D, 0], ℝ^m)`. -/
theorem continuous_samplingHorizonOpContinuousMap {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    Continuous (samplingHorizonOpContinuousMap hf hfc hgas hD hh) := by
  unfold samplingHorizonOpContinuousMap
  exact (continuous_sampleHorizonFlowOpContinuousMap hf hgas hh).comp
    ((continuous_eval_const (⟨0, right_mem_Icc.mpr (neg_nonpos.mpr hD.le)⟩ : Set.Icc (-D) 0)).comp
      (continuous_predictorOpContinuousMap hf hfc hD))

end SamplingHorizonAndCorollary

end Papers.arxiv_2603_29119
