module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.WorstCaseGapBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Measure-Theoretic Worst-Case Rate Gap, Theorem D.1, and Full v2 Theorem 2

Formalizes the measure-theoretic rate-distortion extension, rescaling identities, Step I
estimates, **Theorem D.1** (`\label{thm:worst_case_measure}`, `worst_case_gap_analytic.tex`
lines 36–136), empirical-measure bridge (`line 82`), and full **Theorem 2**
(`\label{thm:worst_case}`, `intro.tex` lines 287–292; `worst_case_gap_analytic.tex` lines 29–36)
for all $D^\star \in (0, 1)$, all normalized spectra, all trace-$n$ PSD covariance matrices, and
all dimensions $n \ge 1$ from `arXiv:2602.05790v2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory Real BigOperators Filter Set
open scoped Topology ENNReal

/-! ### Section 1: Nonnegative Probability Measures and Parametric Functionals -/

/-- Space $\mathcal{P}([0, \infty))$ of Borel probability measures supported on $[0, \infty)$. -/
def IsProbOnNonneg (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0

theorem isProbOnNonneg_def (μ : Measure ℝ) :
    IsProbOnNonneg μ = (IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0) := by rfl

@[simp] theorem isProbOnNonneg_iff (μ : Measure ℝ) :
    IsProbOnNonneg μ ↔ IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 := by exact Iff.rfl

/-- Space $\mathcal{P}_1([0, \infty))$ of probability measures on $[0, \infty)$ with unit mean. -/
def IsUnitMeanNonnegMeasure (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ (∫ x, x ∂μ) = 1

theorem isUnitMeanNonnegMeasure_def (μ : Measure ℝ) : IsUnitMeanNonnegMeasure μ =
    (IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ (∫ x, x ∂μ) = 1) := by rfl

@[simp] theorem isUnitMeanNonnegMeasure_iff (μ : Measure ℝ) : IsUnitMeanNonnegMeasure μ ↔
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ (∫ x, x ∂μ) = 1 := by
  exact Iff.rfl

/-- Automatic `Integrable id μ` witness from `(∫ x, x ∂μ) = 1` via `integral_undef`. -/
theorem isUnitMeanNonnegMeasure_of_integral_eq_one {μ : Measure ℝ}
    (hprob : IsProbabilityMeasure μ) (hnonneg : μ (Set.Iio 0) = 0)
    (hmean : (∫ x, x ∂μ) = 1) : IsUnitMeanNonnegMeasure μ :=
  ⟨hprob, hnonneg, by
    by_contra hnot
    have h0 : (∫ x, x ∂μ) = 0 := integral_undef hnot
    linarith, hmean⟩

private lemma ae_nonneg_of_Iio {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬(0 : ℝ) ≤ x} = Set.Iio 0 from Set.ext fun _ ↦ not_le]; exact hnonneg

private lemma measure_Ioi_zero_pos {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫ x, x ∂μ) : 0 < μ (Set.Ioi 0) := by
  by_contra! hle
  have hne0 : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff, show {x : ℝ | ¬x = 0} = Set.Iio 0 ∪ Set.Ioi 0 from Set.ext fun _ ↦ ne_iff_lt_or_gt]
    exact measure_union_null hnonneg (le_antisymm hle bot_le)
  linarith [show (∫ x, x ∂μ) = 0 by rw [integral_congr_ae hne0, integral_zero]]

/-- Parametric random-coding distortion $D_{\mathrm{rc}}(\mu, T)$. -/
noncomputable def rcDistortionParamMeas (μ : Measure ℝ) (T : ℝ) : ℝ := ∫ x, x / (1 + x * T) ∂μ

theorem rcDistortionParamMeas_def :
    rcDistortionParamMeas = fun μ T ↦ ∫ x, x / (1 + x * T) ∂μ := by rfl

@[simp] theorem rcDistortionParamMeas_apply (μ : Measure ℝ) (T : ℝ) :
    rcDistortionParamMeas μ T = ∫ x, x / (1 + x * T) ∂μ := by rfl

/-- Parametric random-coding rate $R_{\mathrm{rc}}(\mu, T)$. -/
noncomputable def rcRateParamMeas (μ : Measure ℝ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, Real.logb 2 (1 + x * T) ∂μ

theorem rcRateParamMeas_def :
    rcRateParamMeas = fun μ T ↦ (1 / 2 : ℝ) * ∫ x, Real.logb 2 (1 + x * T) ∂μ := by rfl

@[simp] theorem rcRateParamMeas_apply (μ : Measure ℝ) (T : ℝ) :
    rcRateParamMeas μ T = (1 / 2 : ℝ) * ∫ x, Real.logb 2 (1 + x * T) ∂μ := by rfl

/-- Parametric waterfilling distortion $D_{\mathrm{wf}}(\mu, t)$. -/
noncomputable def wfDistortionParamMeas (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, min x t ∂μ

theorem wfDistortionParamMeas_def : wfDistortionParamMeas = fun μ t ↦ ∫ x, min x t ∂μ := by rfl

@[simp] theorem wfDistortionParamMeas_apply (μ : Measure ℝ) (t : ℝ) :
    wfDistortionParamMeas μ t = ∫ x, min x t ∂μ := by rfl

/-- Parametric waterfilling rate $R_{\mathrm{wf}}(\mu, t)$. -/
noncomputable def wfRateParamMeas (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, max 0 (Real.logb 2 (x / t)) ∂μ

theorem wfRateParamMeas_def :
    wfRateParamMeas = fun μ t ↦ (1 / 2 : ℝ) * ∫ x, max 0 (Real.logb 2 (x / t)) ∂μ := by rfl

@[simp] theorem wfRateParamMeas_apply (μ : Measure ℝ) (t : ℝ) :
    wfRateParamMeas μ t = (1 / 2 : ℝ) * ∫ x, max 0 (Real.logb 2 (x / t)) ∂μ := by rfl

private lemma integrable_of_nonneg_le_mul {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {f : ℝ → ℝ} (hm : Measurable f) (c : ℝ)
    (hle : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x ∧ f x ≤ c * x) : Integrable f μ := by
  refine (hint.const_mul c).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio hnonneg] with x hx
  rw [Real.norm_of_nonneg (hle x hx).1]; exact (hle x hx).2

private lemma integrable_rcDistortionIntegrand {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x : ℝ ↦ x / (1 + x * T)) μ :=
  integrable_of_nonneg_le_mul hnonneg hint
    (measurable_id.div (measurable_const.add (measurable_id.mul measurable_const))) 1
    fun x hx ↦ ⟨div_nonneg hx (by nlinarith), by rw [one_mul]; exact div_le_self hx (by nlinarith)⟩

private lemma integrable_wfDistortionIntegrand {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x : ℝ ↦ min x t) μ :=
  integrable_of_nonneg_le_mul hnonneg hint (measurable_id.min measurable_const) 1
    fun x hx ↦ ⟨le_min hx ht, by rw [one_mul]; exact min_le_left x t⟩

private lemma integrable_log_one_add {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x * T)) μ :=
  integrable_of_nonneg_le_mul hnonneg hint
    (Real.measurable_log.comp (measurable_const.add (measurable_id.mul measurable_const))) T
    fun x hx ↦ ⟨Real.log_nonneg (by nlinarith),
      by linarith [Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + x * T)]⟩

private lemma integrable_max_log_div {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ max 0 (Real.log (x / t))) μ :=
  integrable_of_nonneg_le_mul hnonneg hint
    (measurable_const.max (Real.measurable_log.comp (measurable_id.div_const t))) (1 / t)
    fun x hx ↦ ⟨le_max_left _ _, by
      rw [one_div_mul_eq_div]
      exact max_le (div_nonneg hx ht.le) <| (eq_or_lt_of_le hx).elim
        (fun h0 ↦ by simp [← h0]) fun hxp ↦ by
          linarith [Real.log_le_sub_one_of_pos (div_pos hxp ht)]⟩

/-! ### Section 2: Implicit Parameter Inversion and Rate-Gap Functionals -/

private lemma rcDistortionParamMeas_strictAntiOn {μ : Measure ℝ} (hnonneg : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hpos : 0 < ∫ x, x ∂μ) :
    StrictAntiOn (rcDistortionParamMeas μ) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h1 := integrable_rcDistortionIntegrand hnonneg hint hT₁
  have h2 := integrable_rcDistortionIntegrand hnonneg hint hT₂
  set g : ℝ → ℝ := fun x ↦ x / (1 + x * T₁) - x / (1 + x * T₂)
  have hg_ae : 0 ≤ᵐ[μ] g := (ae_nonneg_of_Iio hnonneg).mono fun x hx ↦ sub_nonneg.mpr
    (div_le_div_of_nonneg_left hx (by nlinarith [show 0 ≤ T₁ from hT₁]) (by nlinarith))
  have hsub : Set.Ioi 0 ⊆ Function.support g := fun x (hx : 0 < x) ↦ ne_of_gt <| sub_pos.mpr <|
    div_lt_div_of_pos_left hx (by nlinarith [show 0 ≤ T₁ from hT₁]) (by nlinarith)
  have hpos_int := (integral_pos_iff_support_of_nonneg_ae hg_ae (h1.sub h2)).mpr
    (lt_of_lt_of_le (measure_Ioi_zero_pos hnonneg hpos) (measure_mono hsub))
  rw [integral_sub h1 h2, ← rcDistortionParamMeas_apply, ← rcDistortionParamMeas_apply] at hpos_int
  linarith

/-- Existence and uniqueness of $T = T_{\mathrm{rc}}(\mu, D) > 0$ solving
$D_{\mathrm{rc}}(\mu, T) = D$ (`worst_case_gap_analytic.tex`, line 62). -/
theorem existsUnique_rcParamOfDistortionMeas {μ : Measure ℝ} (hprob : IsProbabilityMeasure μ)
    (hnonneg : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < ∫ x, x ∂μ) : ∃! T : ℝ, 0 < T ∧ rcDistortionParamMeas μ T = D := by
  have : IsProbabilityMeasure μ := hprob
  have hcont : ContinuousOn (rcDistortionParamMeas μ) (Set.Icc 0 (1 / D)) := by
    rw [rcDistortionParamMeas_def]
    refine continuousOn_of_dominated (bound := fun x ↦ ‖x‖) (fun T _ ↦ (measurable_id.div
      (measurable_const.add (measurable_id.mul measurable_const))).aestronglyMeasurable)
      (fun T hT ↦ (ae_nonneg_of_Iio hnonneg).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (div_nonneg hx (by nlinarith [hT.1])), Real.norm_of_nonneg hx]
        exact div_le_self hx (by nlinarith [hT.1])) hint.norm ?_
    filter_upwards [ae_nonneg_of_Iio hnonneg] with x hx T hT
    exact (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by nlinarith [hT.1] : 0 < 1 + x * T).ne').continuousWithinAt
  have h0 : rcDistortionParamMeas μ 0 = ∫ x, x ∂μ := by simp [rcDistortionParamMeas_apply]
  have hhi : rcDistortionParamMeas μ (1 / D) ≤ D := by
    rw [rcDistortionParamMeas_apply]
    refine (integral_mono_ae (integrable_rcDistortionIntegrand hnonneg hint
      (one_div_pos.mpr hD₀).le) (integrable_const D) ((ae_nonneg_of_Iio hnonneg).mono
        fun x hx ↦ (div_le_iff₀ (by positivity)).mpr (by
          dsimp only
          rw [mul_add, mul_one, mul_left_comm, mul_one_div_cancel hD₀.ne', mul_one]
          linarith))).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  obtain ⟨T, hTm, hTe⟩ := intermediate_value_Icc' (one_div_pos.mpr hD₀).le hcont ⟨hhi, h0 ▸ hD₁.le⟩
  have hTp : 0 < T := (eq_or_lt_of_le hTm.1).elim (fun h ↦ by rw [← h, h0] at hTe; linarith) id
  refine ⟨T, ⟨hTp, hTe⟩, fun T' ⟨hT'p, hT'e⟩ ↦
    (rcDistortionParamMeas_strictAntiOn hnonneg hint (lt_trans hD₀ hD₁)).injOn
      hT'p.le hTp.le (hT'e.trans hTe.symm)⟩

/-- Implicit random-coding parameter $T_{\mathrm{rc}}(\mu, D)$. -/
noncomputable def rcParamOfDistortionMeas (μ : Measure ℝ) (D : ℝ) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧
      0 < D ∧ D < ∫ x, x ∂μ
    then Classical.choose
      (existsUnique_rcParamOfDistortionMeas h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 0

private lemma rcParamOfDistortionMeas_eq_choose {μ : Measure ℝ} (hp : IsProbabilityMeasure μ)
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    rcParamOfDistortionMeas μ D =
      Classical.choose (existsUnique_rcParamOfDistortionMeas hp hn hi hD₀ hD₁) := by
  dsimp only [rcParamOfDistortionMeas]
  exact dite_eq_left_of_eq_true (eq_true ⟨hp, hn, hi, hD₀, hD₁⟩)

theorem rcParamOfDistortionMeas_eq_zero_of_not (μ : Measure ℝ) (D : ℝ)
    (hnot : ¬(IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧
      0 < D ∧ D < ∫ x, x ∂μ)) : rcParamOfDistortionMeas μ D = 0 := by
  dsimp only [rcParamOfDistortionMeas]
  exact dite_eq_right_of_eq_false (eq_false hnot)

theorem rcParamOfDistortionMeas_pos {μ : Measure ℝ} (hp : IsProbabilityMeasure μ)
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    0 < rcParamOfDistortionMeas μ D :=
  (rcParamOfDistortionMeas_eq_choose hp hn hi hD₀ hD₁) ▸
    (Classical.choose_spec (existsUnique_rcParamOfDistortionMeas hp hn hi hD₀ hD₁)).1.1

theorem rcDistortionParamMeas_rcParamOfDistortionMeas {μ : Measure ℝ} (hp : IsProbabilityMeasure μ)
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    rcDistortionParamMeas μ (rcParamOfDistortionMeas μ D) = D :=
  (rcParamOfDistortionMeas_eq_choose hp hn hi hD₀ hD₁) ▸
    (Classical.choose_spec (existsUnique_rcParamOfDistortionMeas hp hn hi hD₀ hD₁)).1.2

theorem rcParamOfDistortionMeas_eq_of_rcDistortionParamMeas_eq {μ : Measure ℝ}
    (hp : IsProbabilityMeasure μ) (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D T : ℝ}
    (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) (hT : 0 < T) (heq : rcDistortionParamMeas μ T = D) :
    rcParamOfDistortionMeas μ D = T :=
  (rcParamOfDistortionMeas_eq_choose hp hn hi hD₀ hD₁) ▸ ((Classical.choose_spec
    (existsUnique_rcParamOfDistortionMeas hp hn hi hD₀ hD₁)).2 T ⟨hT, heq⟩).symm

private lemma wfDistortionParamMeas_strictMono_of_lt_mean {μ : Measure ℝ}
    (hnonneg : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (hlt : t₁ < t₂) (hd : wfDistortionParamMeas μ t₁ < ∫ x, x ∂μ) :
    wfDistortionParamMeas μ t₁ < wfDistortionParamMeas μ t₂ := by
  have h1 := integrable_wfDistortionIntegrand hnonneg hint ht₁
  have h2 := integrable_wfDistortionIntegrand hnonneg hint (ht₁.trans hlt.le)
  set g : ℝ → ℝ := fun x ↦ min x t₂ - min x t₁
  have hg_ae : 0 ≤ᵐ[μ] g := Eventually.of_forall fun x ↦ sub_nonneg.mpr (min_le_min_left x hlt.le)
  have hsupp : 0 < μ (Function.support g) := by
    by_contra! hle
    have hsub : Set.Ioi t₁ ⊆ Function.support g := fun x (hx : t₁ < x) ↦
      ne_of_gt (sub_pos.mpr (by rw [min_eq_right hx.le]; exact lt_min hx hlt))
    have h_ae_le : ∀ᵐ x ∂μ, x ≤ t₁ := by
      rw [ae_iff, show {x : ℝ | ¬x ≤ t₁} = Set.Ioi t₁ from Set.ext fun _ ↦ not_le]
      exact measure_mono_null hsub (le_antisymm hle bot_le)
    linarith [show wfDistortionParamMeas μ t₁ = ∫ x, x ∂μ from
      integral_congr_ae (h_ae_le.mono fun x hx ↦ min_eq_left hx)]
  have hpos_int := (integral_pos_iff_support_of_nonneg_ae hg_ae (h2.sub h1)).mpr hsupp
  rw [integral_sub h2 h1, ← wfDistortionParamMeas_apply, ← wfDistortionParamMeas_apply] at hpos_int
  linarith

/-- Existence and uniqueness of $t = t_{\mathrm{wf}}(\mu, D) > 0$ solving
$D_{\mathrm{wf}}(\mu, t) = D$ (`worst_case_gap_analytic.tex`, line 62). -/
theorem existsUnique_wfLevelOfDistortionMeas {μ : Measure ℝ}
    (hnonneg : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < ∫ x, x ∂μ) : ∃! t : ℝ, 0 < t ∧ wfDistortionParamMeas μ t = D := by
  have htend : Tendsto (fun n : ℕ ↦ wfDistortionParamMeas μ (n : ℝ)) atTop (𝓝 (∫ x, x ∂μ)) := by
    simp_rw [wfDistortionParamMeas_apply]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖)
      (fun n ↦ (measurable_id.min measurable_const).aestronglyMeasurable) hint.norm
      (fun n ↦ (ae_nonneg_of_Iio hnonneg).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (le_min hx (Nat.cast_nonneg n)), Real.norm_of_nonneg hx]
        exact min_le_left x (n : ℝ)) (Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge x
        exact tendsto_atTop_of_eventually_const fun n hn ↦
          min_eq_left (hN.trans (by exact_mod_cast hn)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hD₁))
  have hcont : ContinuousOn (wfDistortionParamMeas μ) (Set.Icc 0 (N : ℝ)) := by
    rw [wfDistortionParamMeas_def]
    refine continuousOn_of_dominated (bound := fun x ↦ ‖x‖)
      (fun t _ ↦ (measurable_id.min measurable_const).aestronglyMeasurable) (fun t ht ↦
      (ae_nonneg_of_Iio hnonneg).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (le_min hx ht.1), Real.norm_of_nonneg hx]; exact min_le_left x t)
      hint.norm (Eventually.of_forall fun x ↦ (continuous_const.min continuous_id).continuousOn)
  have h0 : wfDistortionParamMeas μ 0 = 0 := by
    rw [wfDistortionParamMeas_apply, integral_congr_ae ((ae_nonneg_of_Iio hnonneg).mono
      fun _ hx ↦ min_eq_right hx), integral_zero]
  obtain ⟨t, htm, hte⟩ := intermediate_value_Icc (Nat.cast_nonneg N) hcont
    ⟨by rw [h0]; exact hD₀.le, (hN N le_rfl).le⟩
  have htp : 0 < t := (eq_or_lt_of_le htm.1).elim (fun h ↦ by rw [← h, h0] at hte; linarith) id
  refine ⟨t, ⟨htp, hte⟩, fun t' ⟨ht'p, ht'e⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · linarith [wfDistortionParamMeas_strictMono_of_lt_mean hnonneg hint ht'p.le hlt (by linarith)]
  · rfl
  · linarith [wfDistortionParamMeas_strictMono_of_lt_mean hnonneg hint htp.le hgt (by linarith)]

/-- Implicit waterfilling level $t_{\mathrm{wf}}(\mu, D)$. -/
noncomputable def wfLevelOfDistortionMeas (μ : Measure ℝ) (D : ℝ) : ℝ := by
  classical
  exact if h : μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ 0 < D ∧ D < ∫ x, x ∂μ
    then Classical.choose (existsUnique_wfLevelOfDistortionMeas h.1 h.2.1 h.2.2.1 h.2.2.2) else 0

private lemma wfLevelOfDistortionMeas_eq_choose {μ : Measure ℝ} (hn : μ (Set.Iio 0) = 0)
    (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    wfLevelOfDistortionMeas μ D =
      Classical.choose (existsUnique_wfLevelOfDistortionMeas hn hi hD₀ hD₁) := by
  classical
  dsimp only [wfLevelOfDistortionMeas]
  exact dite_eq_left_of_eq_true (eq_true ⟨hn, hi, hD₀, hD₁⟩)

theorem wfLevelOfDistortionMeas_eq_zero_of_not (μ : Measure ℝ) (D : ℝ)
    (hnot : ¬(μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ 0 < D ∧ D < ∫ x, x ∂μ)) :
    wfLevelOfDistortionMeas μ D = 0 := by
  classical
  dsimp only [wfLevelOfDistortionMeas]
  exact dite_eq_right_of_eq_false (eq_false hnot)

theorem wfLevelOfDistortionMeas_pos {μ : Measure ℝ} (hn : μ (Set.Iio 0) = 0)
    (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    0 < wfLevelOfDistortionMeas μ D :=
  (wfLevelOfDistortionMeas_eq_choose hn hi hD₀ hD₁) ▸
    (Classical.choose_spec (existsUnique_wfLevelOfDistortionMeas hn hi hD₀ hD₁)).1.1

theorem wfDistortionParamMeas_wfLevelOfDistortionMeas {μ : Measure ℝ} (hn : μ (Set.Iio 0) = 0)
    (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    wfDistortionParamMeas μ (wfLevelOfDistortionMeas μ D) = D :=
  (wfLevelOfDistortionMeas_eq_choose hn hi hD₀ hD₁) ▸
    (Classical.choose_spec (existsUnique_wfLevelOfDistortionMeas hn hi hD₀ hD₁)).1.2

theorem wfLevelOfDistortionMeas_eq_of_wfDistortionParamMeas_eq {μ : Measure ℝ}
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D t : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < ∫ x, x ∂μ) (ht : 0 < t) (heq : wfDistortionParamMeas μ t = D) :
    wfLevelOfDistortionMeas μ D = t :=
  (wfLevelOfDistortionMeas_eq_choose hn hi hD₀ hD₁) ▸ ((Classical.choose_spec
    (existsUnique_wfLevelOfDistortionMeas hn hi hD₀ hD₁)).2 t ⟨ht, heq⟩).symm

/-- Implicit random-coding rate $\mathbf{R}_{\mathrm{rc}}(\mu, D)$. -/
noncomputable def rcRateMeas (μ : Measure ℝ) (D : ℝ) : ℝ :=
  rcRateParamMeas μ (rcParamOfDistortionMeas μ D)

theorem rcRateMeas_def :
    rcRateMeas = fun μ D ↦ rcRateParamMeas μ (rcParamOfDistortionMeas μ D) := by rfl

theorem rcRateMeas_apply (μ : Measure ℝ) (D : ℝ) :
    rcRateMeas μ D = rcRateParamMeas μ (rcParamOfDistortionMeas μ D) := by rfl

/-- Implicit waterfilling rate $\mathbf{R}_{\mathrm{wf}}(\mu, D)$. -/
noncomputable def wfRateMeas (μ : Measure ℝ) (D : ℝ) : ℝ :=
  wfRateParamMeas μ (wfLevelOfDistortionMeas μ D)

theorem wfRateMeas_def :
    wfRateMeas = fun μ D ↦ wfRateParamMeas μ (wfLevelOfDistortionMeas μ D) := by rfl

theorem wfRateMeas_apply (μ : Measure ℝ) (D : ℝ) :
    wfRateMeas μ D = wfRateParamMeas μ (wfLevelOfDistortionMeas μ D) := by rfl

/-- Rate-gap functional $\Delta(\mu, D) = \mathbf{R}_{\mathrm{rc}}(\mu, D) -
\mathbf{R}_{\mathrm{wf}}(\mu, D)$. -/
noncomputable def rateGapMeas (μ : Measure ℝ) (D : ℝ) : ℝ := rcRateMeas μ D - wfRateMeas μ D

theorem rateGapMeas_def : rateGapMeas = fun μ D ↦ rcRateMeas μ D - wfRateMeas μ D := by rfl

@[simp] theorem rateGapMeas_apply (μ : Measure ℝ) (D : ℝ) :
    rateGapMeas μ D = rcRateMeas μ D - wfRateMeas μ D := by rfl

/-! ### Section 3: Rescaling, Step I Bounds, and Sharp Analytic Bound -/

/-- Rescaled measure $\tilde{\mu} = (x \mapsto x / D)_\# \mu$ (`worst_case_gap_analytic.tex`,
line 94). -/
noncomputable def rescaleMeasure (μ : Measure ℝ) (D : ℝ) : Measure ℝ := μ.map (fun x ↦ x / D)

theorem rescaleMeasure_def : rescaleMeasure = fun μ D ↦ μ.map (fun x ↦ x / D) := by rfl

@[simp] theorem rescaleMeasure_apply (μ : Measure ℝ) (D : ℝ) :
    rescaleMeasure μ D = μ.map (fun x ↦ x / D) := by rfl

theorem isProbOnNonneg_rescaleMeasure {μ : Measure ℝ} (hμ : IsProbOnNonneg μ) {D : ℝ}
    (hD : 0 < D) : IsProbOnNonneg (rescaleMeasure μ D) := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have : IsProbabilityMeasure μ := hμ.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hμ.1, ?_⟩
  rw [rescaleMeasure_apply, Measure.map_apply hm measurableSet_Iio, show (fun x : ℝ ↦ x / D) ⁻¹'
    Set.Iio 0 = Set.Iio 0 by ext x; simp [Set.mem_Iio, div_neg_iff, hD, hD.not_gt], hμ.2]

theorem integrable_id_rescaleMeasure {μ : Measure ℝ} (hint : Integrable id μ) (D : ℝ) :
    Integrable id (rescaleMeasure μ D) :=
  (rescaleMeasure_apply μ D).symm ▸ (integrable_map_measure aestronglyMeasurable_id
    (measurable_id.div_const D).aemeasurable).mpr (hint.div_const D)

theorem integral_id_rescaleMeasure {μ : Measure ℝ} (D : ℝ) :
    ∫ x, x ∂(rescaleMeasure μ D) = (∫ x, x ∂μ) / D := by
  rw [rescaleMeasure_apply]
  change ∫ x, id x ∂(μ.map (fun x ↦ id x / D)) = (∫ x, x ∂μ) / D
  rw [integral_map (measurable_id.div_const D).aemeasurable aestronglyMeasurable_id]
  simpa only [id_eq] using integral_div D (fun x : ℝ ↦ x)

/-- Rescaling identity for the parametric random-coding distortion
$D_{\mathrm{rc}}(\tilde{\mu}, T D) = D_{\mathrm{rc}}(\mu, T) / D$ (`\label{eq:rescaling}`,
`worst_case_gap_analytic.tex`, lines 93–103). -/
theorem rcDistortionParamMeas_rescaleMeasure (μ : Measure ℝ) {D : ℝ} (hD : D ≠ 0) (T : ℝ) :
    rcDistortionParamMeas (rescaleMeasure μ D) (T * D) = rcDistortionParamMeas μ T / D := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have hf : Measurable (fun x : ℝ ↦ x / (1 + x * (T * D))) :=
    measurable_id.div (measurable_const.add (measurable_id.mul measurable_const))
  rw [rcDistortionParamMeas_apply, rcDistortionParamMeas_apply, rescaleMeasure_apply,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rw [show (fun x : ℝ ↦ (x / D) / (1 + (x / D) * (T * D))) =
      fun x ↦ (x / (1 + x * T)) / D by
        funext x; rw [show (x / D) * (T * D) = x * T by field_simp [hD], div_right_comm]]
  exact integral_div D (fun x : ℝ ↦ x / (1 + x * T))

/-- Rescaling invariance of the parametric random-coding rate
$R_{\mathrm{rc}}(\tilde{\mu}, T D) = R_{\mathrm{rc}}(\mu, T)$ (`\label{eq:rescaling}`,
`worst_case_gap_analytic.tex`, lines 93–107). -/
theorem rcRateParamMeas_rescaleMeasure (μ : Measure ℝ) {D : ℝ} (hD : D ≠ 0) (T : ℝ) :
    rcRateParamMeas (rescaleMeasure μ D) (T * D) = rcRateParamMeas μ T := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have hf : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + x * (T * D))) :=
    (Real.measurable_log.comp (measurable_const.add (measurable_id.mul measurable_const))).div_const
      (Real.log 2)
  rw [rcRateParamMeas_apply, rcRateParamMeas_apply, rescaleMeasure_apply,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  congr 1; congr 1; funext x
  rw [show (x / D) * (T * D) = x * T by field_simp [hD]]

/-- Rescaling identity for the parametric waterfilling distortion
$D_{\mathrm{wf}}(\tilde{\mu}, t / D) = D_{\mathrm{wf}}(\mu, t) / D$ for $D > 0$
(`\label{eq:rescaling}`, `worst_case_gap_analytic.tex`,
lines 93–103). -/
theorem wfDistortionParamMeas_rescaleMeasure (μ : Measure ℝ) {D : ℝ} (hD : 0 < D) (t : ℝ) :
    wfDistortionParamMeas (rescaleMeasure μ D) (t / D) = wfDistortionParamMeas μ t / D := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have hf : Measurable (fun x : ℝ ↦ min x (t / D)) := measurable_id.min measurable_const
  rw [wfDistortionParamMeas_apply, wfDistortionParamMeas_apply, rescaleMeasure_apply,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rw [show (fun x : ℝ ↦ min (x / D) (t / D)) = fun x ↦ min x t / D by
    funext x; simp only [div_eq_mul_inv, ← min_mul_of_nonneg _ _ (inv_nonneg.mpr hD.le)]]
  exact integral_div D (fun x : ℝ ↦ min x t)

/-- Rescaling invariance of the parametric waterfilling rate
$R_{\mathrm{wf}}(\tilde{\mu}, t / D) = R_{\mathrm{wf}}(\mu, t)$ (`\label{eq:rescaling}`,
`worst_case_gap_analytic.tex`, lines 93–107). -/
theorem wfRateParamMeas_rescaleMeasure (μ : Measure ℝ) {D : ℝ} (hD : D ≠ 0) (t : ℝ) :
    wfRateParamMeas (rescaleMeasure μ D) (t / D) = wfRateParamMeas μ t := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have hf : Measurable (fun x : ℝ ↦ max 0 (Real.logb 2 (x / (t / D)))) :=
    measurable_const.max
      ((Real.measurable_log.comp (measurable_id.div_const (t / D))).div_const (Real.log 2))
  rw [wfRateParamMeas_apply, wfRateParamMeas_apply, rescaleMeasure_apply,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  congr 1; congr 1; funext x
  rw [div_div_div_cancel_right₀ hD]

/-- Rescaled random-coding parameter $\tilde{T}_{\mathrm{rc}}(\tilde{\mu}) =
T_{\mathrm{rc}}(\mu, D) \cdot D$ (`\label{eq:rescaling}`,
`worst_case_gap_analytic.tex`, lines 98–103). -/
theorem rcParamOfDistortionMeas_rescaleMeasure {μ : Measure ℝ} (hp : IsProbabilityMeasure μ)
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < ∫ x, x ∂μ) :
    rcParamOfDistortionMeas (rescaleMeasure μ D) 1 = rcParamOfDistortionMeas μ D * D := by
  have hprob := isProbOnNonneg_rescaleMeasure ⟨hp, hn⟩ hD₀
  have hmean : (1 : ℝ) < ∫ x, x ∂(rescaleMeasure μ D) := by
    rw [integral_id_rescaleMeasure]; exact (one_lt_div hD₀).mpr hD₁
  refine rcParamOfDistortionMeas_eq_of_rcDistortionParamMeas_eq hprob.1 hprob.2
    (integrable_id_rescaleMeasure hi D) zero_lt_one hmean
    (mul_pos (rcParamOfDistortionMeas_pos hp hn hi hD₀ hD₁) hD₀) ?_
  rw [rcDistortionParamMeas_rescaleMeasure μ hD₀.ne',
    rcDistortionParamMeas_rcParamOfDistortionMeas hp hn hi hD₀ hD₁, div_self hD₀.ne']

/-- Rescaled waterfilling level $\tilde{t}_{\mathrm{wf}}(\tilde{\mu}) =
t_{\mathrm{wf}}(\mu, D) / D$ (`\label{eq:rescaling}`,
`worst_case_gap_analytic.tex`, lines 98–103). -/
theorem wfLevelOfDistortionMeas_rescaleMeasure {μ : Measure ℝ} (hn : μ (Set.Iio 0) = 0)
    (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < ∫ x, x ∂μ) :
    wfLevelOfDistortionMeas (rescaleMeasure μ D) 1 = wfLevelOfDistortionMeas μ D / D := by
  have hm : Measurable (fun x : ℝ ↦ x / D) := measurable_id.div_const D
  have hnn : rescaleMeasure μ D (Set.Iio 0) = 0 := by
    rw [rescaleMeasure_apply, Measure.map_apply hm measurableSet_Iio,
      show (fun x : ℝ ↦ x / D) ⁻¹' Set.Iio 0 = Set.Iio 0 by
        ext x; simp [Set.mem_Iio, div_neg_iff, hD₀, hD₀.not_gt], hn]
  have hmean : (1 : ℝ) < ∫ x, x ∂(rescaleMeasure μ D) := by
    rw [integral_id_rescaleMeasure]; exact (one_lt_div hD₀).mpr hD₁
  refine wfLevelOfDistortionMeas_eq_of_wfDistortionParamMeas_eq hnn
    (integrable_id_rescaleMeasure hi D) zero_lt_one hmean
    (div_pos (wfLevelOfDistortionMeas_pos hn hi hD₀ hD₁) hD₀) ?_
  rw [wfDistortionParamMeas_rescaleMeasure μ hD₀,
    wfDistortionParamMeas_wfLevelOfDistortionMeas hn hi hD₀ hD₁, div_self hD₀.ne']

/-- Rescaling invariance of the measure-theoretic rate gap $\Delta(\tilde{\mu}, 1) =
\Delta(\mu, D)$ (`\label{eq:objective_reparam}`, `worst_case_gap_analytic.tex`,
lines 104–107). -/
theorem rateGapMeas_rescaleMeasure {μ : Measure ℝ} (hp : IsProbabilityMeasure μ)
    (hn : μ (Set.Iio 0) = 0) (hi : Integrable id μ) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < ∫ x, x ∂μ) :
    rateGapMeas (rescaleMeasure μ D) 1 = rateGapMeas μ D := by
  rw [rateGapMeas_apply, rateGapMeas_apply, rcRateMeas_apply, rcRateMeas_apply,
    wfRateMeas_apply, wfRateMeas_apply,
    rcParamOfDistortionMeas_rescaleMeasure hp hn hi hD₀ hD₁,
    wfLevelOfDistortionMeas_rescaleMeasure hn hi hD₀ hD₁,
    rcRateParamMeas_rescaleMeasure μ hD₀.ne', wfRateParamMeas_rescaleMeasure μ hD₀.ne']

private lemma rateGapMeas_eq_integral_log_sub {μ : Measure ℝ} (hμ : IsUnitMeanNonnegMeasure μ)
    {D : ℝ} (hD : D ∈ Set.Ioo (0 : ℝ) 1) :
    let T := rcParamOfDistortionMeas μ D; let t := wfLevelOfDistortionMeas μ D
    rateGapMeas μ D = (1 / (2 * Real.log 2)) *
      ∫ x, (Real.log (1 + x * T) - max 0 (Real.log (x / t))) ∂μ := by
  intro T t; have hD₁ : D < ∫ x, x ∂μ := hμ.2.2.2 ▸ hD.2
  have hT := rcParamOfDistortionMeas_pos hμ.1 hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have ht := wfLevelOfDistortionMeas_pos hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : (fun x : ℝ ↦ max 0 (Real.logb 2 (x / t))) =
      fun x ↦ max 0 (Real.log (x / t)) / Real.log 2 := funext fun x ↦ by
    rw [Real.logb]; rcases le_total 0 (Real.log (x / t)) with h | h
    · rw [max_eq_right (div_nonneg h hlog2.le), max_eq_right h]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hlog2.le), max_eq_left h, zero_div]
  rw [rateGapMeas_apply, rcRateMeas_apply, wfRateMeas_apply, rcRateParamMeas_apply,
    wfRateParamMeas_apply, hmax]
  simp_rw [Real.logb]; rw [integral_div, integral_div, ← mul_sub, div_sub_div_same, ← integral_sub
    (integrable_log_one_add hμ.2.1 hμ.2.2.1 hT.le) (integrable_max_log_div hμ.2.1 hμ.2.2.1 ht)]
  dsimp only [T]; ring

private lemma wf_mul_rc_lt_one {μ : Measure ℝ} (hμ : IsUnitMeanNonnegMeasure μ) {D : ℝ}
    (hD : D ∈ Set.Ioo (0 : ℝ) 1) :
    wfLevelOfDistortionMeas μ D * rcParamOfDistortionMeas μ D < 1 := by
  have hD₁ : D < ∫ x, x ∂μ := hμ.2.2.2 ▸ hD.2
  set T := rcParamOfDistortionMeas μ D; set t := wfLevelOfDistortionMeas μ D
  have hT := rcParamOfDistortionMeas_pos hμ.1 hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have ht := wfLevelOfDistortionMeas_pos hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have hrcD := rcDistortionParamMeas_rcParamOfDistortionMeas hμ.1 hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have hwfD := wfDistortionParamMeas_wfLevelOfDistortionMeas hμ.2.1 hμ.2.2.1 hD.1 hD₁
  by_contra! hge
  have hwi := integrable_wfDistortionIntegrand hμ.2.1 hμ.2.2.1 ht.le
  have hri := integrable_rcDistortionIntegrand hμ.2.1 hμ.2.2.1 hT.le
  have hg_ae : 0 ≤ᵐ[μ] fun x ↦ min x t - x / (1 + x * T) :=
    (ae_nonneg_of_Iio hμ.2.1).mono fun x hx ↦ sub_nonneg.mpr
      (le_min (div_le_self hx (by nlinarith)) ((div_le_iff₀ (by nlinarith)).mpr (by nlinarith)))
  have hsub : Set.Ioi 0 ⊆ Function.support (fun x ↦ min x t - x / (1 + x * T)) :=
    fun x (hxp : 0 < x) ↦ ne_of_gt <| sub_pos.mpr <| lt_min (div_lt_self hxp (by nlinarith))
      ((div_lt_iff₀ (by nlinarith)).mpr (by linarith [mul_le_mul_of_nonneg_left hge hxp.le]))
  have hpos_int := (integral_pos_iff_support_of_nonneg_ae hg_ae (hwi.sub hri)).mpr
    (lt_of_lt_of_le (measure_Ioi_zero_pos hμ.2.1 (by rw [hμ.2.2.2]; norm_num)) (measure_mono hsub))
  rw [integral_sub hwi hri, ← wfDistortionParamMeas_apply, ← rcDistortionParamMeas_apply,
    hwfD, hrcD, sub_self] at hpos_int; exact lt_irrefl 0 hpos_int

/-- **Step I bounds** (`worst_case_gap_analytic.tex`, lines 114–135). -/
theorem step1_rateGapMeas_bounds {μ : Measure ℝ} (hμ : IsUnitMeanNonnegMeasure μ)
    {D : ℝ} (hD : D ∈ Set.Ioo (0 : ℝ) 1) :
    let t_tilde := wfLevelOfDistortionMeas μ D / D
    let T_tilde := rcParamOfDistortionMeas μ D * D
    1 ≤ t_tilde ∧ T_tilde ≤ 1 ∧ t_tilde * T_tilde ≤ 1 ∧ rateGapMeas μ D ≤ T_tilde / Real.log 2 ∧
      T_tilde / Real.log 2 ≤ 1 / (t_tilde * Real.log 2) := by
  intro t_tilde T_tilde; have : IsProbabilityMeasure μ := hμ.1
  have hD₁ : D < ∫ x, x ∂μ := hμ.2.2.2 ▸ hD.2
  set T := rcParamOfDistortionMeas μ D; set t := wfLevelOfDistortionMeas μ D
  have hT := rcParamOfDistortionMeas_pos hμ.1 hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have ht := wfLevelOfDistortionMeas_pos hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have hrcD := rcDistortionParamMeas_rcParamOfDistortionMeas hμ.1 hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have hwfD := wfDistortionParamMeas_wfLevelOfDistortionMeas hμ.2.1 hμ.2.2.1 hD.1 hD₁
  have h1_le_t : 1 ≤ t_tilde := (one_le_div hD.1).mpr <| (integral_mono_ae
    (integrable_wfDistortionIntegrand hμ.2.1 hμ.2.2.1 ht.le) (integrable_const t)
    (Eventually.of_forall fun x ↦ min_le_right x t)).trans_eq'
    (by rw [← wfDistortionParamMeas_apply, hwfD]) |>.trans_eq (by rw [integral_const,
      probReal_univ, one_smul])
  have hT_le_1 : T_tilde ≤ 1 := by
    refine (integral_mono_ae ((integrable_rcDistortionIntegrand hμ.2.1 hμ.2.2.1 hT.le).const_mul T)
      (integrable_const 1) ((ae_nonneg_of_Iio hμ.2.1).mono fun x hx ↦ by
        dsimp only [T]; rw [← mul_div_assoc, div_le_one (by nlinarith)]; linarith)).trans_eq'
      ?_ |>.trans_eq (by simp [probReal_univ])
    rw [integral_const_mul, ← rcDistortionParamMeas_apply, hrcD]
  have hprod_le : t_tilde * T_tilde ≤ 1 := by
    rw [show t_tilde * T_tilde = t * T by
      dsimp only [t_tilde, T_tilde, t, T]; field_simp [hD.1.ne']]
    exact (wf_mul_rc_lt_one hμ hD).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_le : rateGapMeas μ D ≤ T_tilde / Real.log 2 := by
    have h_ae : ∀ᵐ x ∂μ, Real.log (1 + x * T) - max 0 (Real.log (x / t)) ≤ min x t * T :=
      (ae_nonneg_of_Iio hμ.2.1).mono fun x hx ↦ by
        rcases le_or_gt x t with hle | hgt
        · rw [max_eq_left ((eq_or_lt_of_le hx).elim (fun h0 ↦ by simp [← h0]) fun hxp ↦
            Real.log_nonpos (div_nonneg hxp.le ht.le) ((div_le_one ht).mpr hle)), sub_zero,
            min_eq_left hle]; linarith [Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + x * T)]
        · have hxp : 0 < x := lt_trans ht hgt
          rw [max_eq_right (Real.log_nonneg ((one_le_div ht).mpr hgt.le)), min_eq_right hgt.le,
            ← Real.log_div (by nlinarith : 0 < 1 + x * T).ne' (div_pos hxp ht).ne',
            show (1 + x * T) / (x / t) = t * T + t / x by field_simp [hxp.ne', ht.ne']; ring]
          have htx : t / x ≤ 1 := (div_le_one hxp).mpr hgt.le
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < t * T + t / x)]
    have hint_le : ∫ x, (Real.log (1 + x * T) - max 0 (Real.log (x / t))) ∂μ ≤ T_tilde := by
      refine (integral_mono_ae ((integrable_log_one_add hμ.2.1 hμ.2.2.1 hT.le).sub
        (integrable_max_log_div hμ.2.1 hμ.2.2.1 ht))
        ((integrable_wfDistortionIntegrand hμ.2.1 hμ.2.2.1 ht.le).mul_const T) h_ae).trans_eq ?_
      rw [integral_mul_const, ← wfDistortionParamMeas_apply, hwfD]; dsimp [T_tilde]; ring
    rw [rateGapMeas_eq_integral_log_sub hμ hD]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans <| by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hT.le hD.1.le) hlog2 (by linarith)
  exact ⟨h1_le_t, hT_le_1, hprod_le, hgap_le, (div_le_div_of_nonneg_right
    ((le_div_iff₀' (by linarith)).mpr hprod_le) hlog2.le).trans_eq (div_div 1 t_tilde (Real.log 2))⟩
/-! #### Padé and Pointwise Lagrangian Majorant -/

private lemma thirty_three_twentieths_le_slope {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (33 / 20 : ℝ) ≤ (19 / 125 - Real.log τ) / (1 - τ) := by
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (33 / 20 : ℝ) ^ 2)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog
  have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (33 / 20 : ℝ) * τ)
  rw [Real.log_mul (by norm_num) hτ₀.ne'] at hln; rw [le_div_iff₀ (sub_pos.mpr hτ₁)]; linarith

private lemma lagrangian_bound_case_one_meas {y c : ℝ} (hy : 0 ≤ y) (hc : (33 / 20 : ℝ) ≤ c) :
    Real.log (1 + y) + c * (y / (1 + y) - y) ≤ 19 / 125 := by
  let g : ℝ → ℝ := fun z ↦ z * (6 + z) / (6 + 4 * z) - Real.log (1 + z)
  have hd : ∀ z : ℝ, 0 ≤ z → HasDerivAt g (4 * z ^ 3 / ((6 + 4 * z) ^ 2 * (1 + z))) z :=
    fun z hz ↦ by
    have h1 : 6 + 4 * z ≠ 0 := by linarith
    have h2 : 1 + z ≠ 0 := by linarith
    convert (((hasDerivAt_id' z).mul ((hasDerivAt_const z 6).add (hasDerivAt_id' z))).div
      ((hasDerivAt_const z 6).add ((hasDerivAt_id' z).const_mul 4)) h1).sub
      (((hasDerivAt_const z 1).add (hasDerivAt_id' z)).log h2) using 1
    simp only [Pi.add_apply, Pi.mul_apply]; field_simp [h1, h2]; ring
  have hpade : Real.log (1 + y) ≤ y * (6 + y) / (6 + 4 * y) := by
    have h0 : g 0 ≤ g y := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hd z (interior_subset hz)).deriv]; have hzn : 0 ≤ z := interior_subset hz; positivity)
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    dsimp only [g] at h0
    simp only [zero_mul, mul_zero, add_zero, zero_div, Real.log_one, sub_zero] at h0; linarith
  have h1y : 0 < 1 + y := by linarith
  have h3y : 0 < 2 * y + 3 := by linarith
  have hdiff_eq : y / (1 + y) - y = -y ^ 2 / (1 + y) := by field_simp [h1y.ne']; ring
  have hcmul := mul_le_mul_of_nonpos_right hc
    (hdiff_eq ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) h1y.le)
  have hrat : 19 / 125 - (y * (6 + y) / (6 + 4 * y) + (33 / 20 : ℝ) * (-y ^ 2 / (1 + y))) =
      (1400 * y * (y - 2 / 5) ^ 2 + ((1997 * y - 672) ^ 2 + 3732) / 1997) /
        (500 * (y + 1) * (2 * y + 3)) := by
    rw [show 6 + 4 * y = 2 * (2 * y + 3) by ring]; field_simp [h1y.ne', h3y.ne']; ring
  have hpos : 0 < (1400 * y * (y - 2 / 5) ^ 2 + ((1997 * y - 672) ^ 2 + 3732) / 1997) /
      (500 * (y + 1) * (2 * y + 3)) := by positivity
  rw [hdiff_eq] at hcmul ⊢; linarith

private lemma lagrangian_bound_case_two_meas {τ y : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hτy : τ ≤ y) :
    let c := (19 / 125 - Real.log τ) / (1 - τ)
    Real.log (1 + y) - Real.log (y / τ) + c * (y / (1 + y) - τ) ≤ 19 / 125 := by
  intro c; have hy : 0 < y := lt_of_lt_of_le hτ₀ hτy
  have hrew : ∀ {z : ℝ}, 0 < z → Real.log (1 + z) - Real.log (z / τ) + c * (z / (1 + z) - τ) =
      19 / 125 + Real.log (1 + 1 / z) - c / (1 + z) := fun {z} hz ↦ by
    have h1z : 0 < 1 + z := by linarith
    have hlog : Real.log (1 + z) - Real.log (z / τ) = Real.log (1 + 1 / z) + Real.log τ := by
      rw [← Real.log_div h1z.ne' (div_pos hz hτ₀).ne', show (1 + z) / (z / τ) = (1 + 1 / z) * τ
        by field_simp [hz.ne', hτ₀.ne']; ring, Real.log_mul (by positivity :
        (0 : ℝ) < 1 + 1 / z).ne' hτ₀.ne']
    have hlin : c * (z / (1 + z) - τ) = (19 / 125 - Real.log τ) - c / (1 + z) := by
      rw [show z / (1 + z) - τ = (1 - τ) - 1 / (1 + z) by field_simp [h1z.ne']; ring,
        mul_sub, div_mul_cancel₀ _ (sub_pos.mpr hτ₁).ne', mul_one_div]
    linarith
  let f : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) / u
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt f ((u - Real.log (1 + u)) / u ^ 2) u := fun u hu ↦ by
    have h1u : 1 + u ≠ 0 := by linarith
    have h1 := (hasDerivAt_const u 1).add (hasDerivAt_id' u)
    convert (h1.mul (h1.log h1u)).div (hasDerivAt_id' u) hu.ne' using 1
    simp only [Pi.add_apply, Pi.mul_apply]; field_simp [hu.ne', h1u]; ring
  have hmono : MonotoneOn f (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (by rwa [interior_Ioi] at hu)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ioi]; intro u hu; have hu0 : 0 < u := hu; rw [(hd u hu0).deriv]
        exact div_nonneg (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)])
          (sq_nonneg u))
  have hcase1 := lagrangian_bound_case_one_meas hτ₀.le (thirty_three_twentieths_le_slope hτ₀ hτ₁)
  have hrew_tau := hrew hτ₀; rw [div_self hτ₀.ne', Real.log_one, sub_zero] at hrew_tau
  have hmono_step :=
    hmono (one_div_pos.mpr hy) (one_div_pos.mpr hτ₀) (one_div_le_one_div_of_le hτ₀ hτy)
  have hev : ∀ {z : ℝ}, 0 < z → f (1 / z) = (1 + z) * Real.log (1 + 1 / z) :=
    fun {z} hz ↦ by dsimp only [f]; field_simp [hz.ne']; ring
  rw [hev hy, hev hτ₀] at hmono_step
  have hy_le : Real.log (1 + 1 / y) ≤ c / (1 + y) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + y), mul_comm]
    exact hmono_step.trans ((mul_comm _ _).trans_le
      ((le_div_iff₀ (by linarith : 0 < 1 + τ)).mp (by linarith)))
  linarith [hrew hy]

/-- Sharp analytic upper bound on the measure-theoretic rate gap: for every
$\mu \in \mathcal{P}_1([0, \infty))$ and $D^\star \in (0, 1)$,
$\Delta(\mu, D^\star) \le \frac{19}{250 \ln 2} < 0.11$. -/
theorem rateGapMeas_le_sharp_const {μ : Measure ℝ} (hμ : IsUnitMeanNonnegMeasure μ)
    {Dstar : ℝ} (hDstar : Dstar ∈ Set.Ioo (0 : ℝ) 1) :
    rateGapMeas μ Dstar ≤ 19 / (250 * Real.log 2) := by
  have : IsProbabilityMeasure μ := hμ.1; have hD₁ : Dstar < ∫ x, x ∂μ := hμ.2.2.2 ▸ hDstar.2
  set T := rcParamOfDistortionMeas μ Dstar; set t := wfLevelOfDistortionMeas μ Dstar
  have hT := rcParamOfDistortionMeas_pos hμ.1 hμ.2.1 hμ.2.2.1 hDstar.1 hD₁
  have ht := wfLevelOfDistortionMeas_pos hμ.2.1 hμ.2.2.1 hDstar.1 hD₁
  have hrcD := rcDistortionParamMeas_rcParamOfDistortionMeas hμ.1 hμ.2.1 hμ.2.2.1 hDstar.1 hD₁
  have hwfD := wfDistortionParamMeas_wfLevelOfDistortionMeas hμ.2.1 hμ.2.2.1 hDstar.1 hD₁
  set τ : ℝ := t * T; have hτ₀ : 0 < τ := mul_pos ht hT
  have hτ₁ : τ < 1 := wf_mul_rc_lt_one hμ hDstar
  set c : ℝ := (19 / 125 - Real.log τ) / (1 - τ)
  have hc := thirty_three_twentieths_le_slope hτ₀ hτ₁
  have h_ae : ∀ᵐ x ∂μ, Real.log (1 + x * T) - max 0 (Real.log (x / t)) +
      c * ((x * T) / (1 + x * T) - min (x * T) τ) ≤ 19 / 125 :=
    (ae_nonneg_of_Iio hμ.2.1).mono fun x hx ↦ by
      rw [(mul_div_mul_right x t hT.ne').symm]
      rcases le_total (x * T) τ with hle | hge
      · rw [min_eq_left hle, max_eq_left (Real.log_nonpos (div_nonneg (mul_nonneg hx hT.le) hτ₀.le)
          ((div_le_one hτ₀).mpr hle)), sub_zero]
        exact lagrangian_bound_case_one_meas (mul_nonneg hx hT.le) hc
      · rw [min_eq_right hge, max_eq_right (Real.log_nonneg ((one_le_div hτ₀).mpr hge))]
        exact lagrangian_bound_case_two_meas hτ₀ hτ₁ hge
  have hrc_eq : (fun x ↦ (x * T) / (1 + x * T)) = fun x ↦ T * (x / (1 + x * T)) :=
    funext fun _ ↦ by ring
  have hwf_eq : (fun x ↦ min (x * T) τ) = fun x ↦ min x t * T :=
    funext fun x ↦ (min_mul_of_nonneg x t hT.le).symm
  have hrc_int := hrc_eq ▸ (integrable_rcDistortionIntegrand hμ.2.1 hμ.2.2.1 hT.le).const_mul T
  have hwf_int := hwf_eq ▸ (integrable_wfDistortionIntegrand hμ.2.1 hμ.2.2.1 ht.le).mul_const T
  have h_diff0 : ∫ x, ((x * T) / (1 + x * T) - min (x * T) τ) ∂μ = 0 := by
    rw [integral_sub hrc_int hwf_int, hrc_eq, hwf_eq, integral_const_mul,
      ← rcDistortionParamMeas_apply, hrcD, integral_mul_const, ← wfDistortionParamMeas_apply,
      hwfD, mul_comm, sub_self]
  have hint_le : ∫ x, (Real.log (1 + x * T) - max 0 (Real.log (x / t))) ∂μ ≤ 19 / 125 := by
    have h12 := (integrable_log_one_add hμ.2.1 hμ.2.2.1 hT.le).sub
      (integrable_max_log_div hμ.2.1 hμ.2.2.1 ht)
    have hm := integral_mono_ae (h12.add ((hrc_int.sub hwf_int).const_mul c))
      (integrable_const (19 / 125)) h_ae
    simp only [Pi.add_apply] at hm
    rw [integral_add h12 ((hrc_int.sub hwf_int).const_mul c), integral_const_mul] at hm
    simp only [Pi.sub_apply] at hm
    rwa [h_diff0, mul_zero, add_zero, integral_const, probReal_univ, one_smul] at hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [rateGapMeas_eq_integral_log_sub hμ hDstar]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by field_simp [hlog2.ne']; ring)

private lemma sharp_const_lt_eleven_hundredths_meas : (19 : ℝ) / (250 * Real.log 2) < 11 / 100 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith : 0 < 250 * Real.log 2)]; linarith

/-- **Theorem D.1** (`\label{thm:worst_case_measure}`, `worst_case_gap_analytic.tex`, lines
75–80): across all $D^\star \in (0, 1)$ and $\mu \in \mathcal{P}_1([0, \infty))$,
$\Delta(\mu, D^\star) \le 0.11$ pointwise and in double supremum. -/
theorem worst_case_rateGap_measure_le :
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ μ : Measure ℝ, IsUnitMeanNonnegMeasure μ →
      rateGapMeas μ Dstar ≤ 11 / 100) ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∃ μ : Measure ℝ,
      IsUnitMeanNonnegMeasure μ ∧ r = rateGapMeas μ Dstar} ≤ 11 / 100 ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1, r = sSup {v : ℝ | ∃ μ : Measure ℝ,
      IsUnitMeanNonnegMeasure μ ∧ v = rateGapMeas μ Dstar}} ≤ 11 / 100 := by
  have hdirac := isUnitMeanNonnegMeasure_of_integral_eq_one
    (inferInstance : IsProbabilityMeasure (Measure.dirac (1 : ℝ)))
    (by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp) (integral_dirac (fun x : ℝ ↦ x) 1)
  have hpt : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ μ : Measure ℝ, IsUnitMeanNonnegMeasure μ →
      rateGapMeas μ Dstar ≤ 11 / 100 := fun Dstar hDstar μ hμ ↦
    (rateGapMeas_le_sharp_const hμ hDstar).trans sharp_const_lt_eleven_hundredths_meas.le
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hpt, csSup_le ⟨_, 1 / 2, h12, Measure.dirac 1, hdirac, rfl⟩
    (by rintro r ⟨Dstar, hDstar, μ, hμ, rfl⟩; exact hpt Dstar hDstar μ hμ),
    csSup_le ⟨_, 1 / 2, h12, rfl⟩ fun r ⟨Dstar, hDstar, hr⟩ ↦ hr ▸
      csSup_le ⟨_, Measure.dirac 1, hdirac, rfl⟩ fun v ⟨μ, hμ, hv⟩ ↦ hv ▸ hpt Dstar hDstar μ hμ⟩

/-! ### Section 4: Empirical-Measure Bridge and Non-Vacuity -/

/-- Empirical spectral measure $\mu_\Lambda = \frac{1}{n} \sum_{i=1}^n \delta_{\lambda_i}$. -/
noncomputable def empiricalSpectrumMeasure {n : ℕ} (lam : Fin n → ℝ) : Measure ℝ :=
  ((n : ℝ)⁻¹).toNNReal • ∑ i : Fin n, Measure.dirac (lam i)

theorem empiricalSpectrumMeasure_def {n : ℕ} : empiricalSpectrumMeasure (n := n) =
    fun lam ↦ ((n : ℝ)⁻¹).toNNReal • ∑ i : Fin n, Measure.dirac (lam i) := by rfl

@[simp] theorem empiricalSpectrumMeasure_apply {n : ℕ} (lam : Fin n → ℝ) :
    empiricalSpectrumMeasure lam = ((n : ℝ)⁻¹).toNNReal • ∑ i : Fin n, Measure.dirac (lam i) := by
  rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integral_empiricalSpectrumMeasure {n : ℕ} (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (empiricalSpectrumMeasure lam) ∧
      ∫ x, f x ∂(empiricalSpectrumMeasure lam) = (1 / (n : ℝ)) * ∑ i : Fin n, f (lam i) := by
  have hsum : ∀ s : Finset (Fin n), Integrable f (∑ i ∈ s, Measure.dirac (lam i)) ∧
      ∫ x, f x ∂(∑ i ∈ s, Measure.dirac (lam i)) = ∑ i ∈ s, f (lam i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(integrable_dirac eNorm_lt_top).add_measure ih.1,
        by rw [integral_add_measure (integrable_dirac eNorm_lt_top) ih.1, integral_dirac, ih.2]⟩
  rw [empiricalSpectrumMeasure_apply]; refine ⟨(hsum Finset.univ).1.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, (hsum Finset.univ).2,
    Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg n)), one_div]

/-- For every normalized spectrum $\lambda \in \mathbb{R}_+^n$ ($n > 0$), $\mu_\lambda \in
\mathcal{P}_1([0, \infty))$ (`worst_case_gap_analytic.tex`, line 82). -/
theorem empiricalSpectrumMeasure_isUnitMeanNonnegMeasure {n : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : IsNormalizedSpectrum lam) :
    IsUnitMeanNonnegMeasure (empiricalSpectrumMeasure lam) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := ((isNormalizedSpectrum_iff lam).mp hlam).1
  refine ⟨?_, ?_, (integral_empiricalSpectrumMeasure lam id).1,
    by rw [(integral_empiricalSpectrumMeasure lam (fun x ↦ x)).2, hlam.mean_eq_one hn]⟩
  · rw [isProbabilityMeasure_iff, empiricalSpectrumMeasure_apply, Measure.coe_nnreal_smul_apply,
      finset_sum_measure_apply, (show ∑ i : Fin n, Measure.dirac (lam i) Set.univ = (n : ℝ≥0∞)
        by simp), ← ENNReal.coe_natCast n, ← ENNReal.coe_mul, ← ENNReal.coe_one]
    congr 1; ext; simp [Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
  · rw [empiricalSpectrumMeasure_apply, Measure.coe_nnreal_smul_apply, finset_sum_measure_apply,
      (Finset.sum_eq_zero fun i _ ↦ by
        rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [hlam_nn i]), mul_zero]

/-- Empirical-measure bridge $\Delta(\mu_\lambda, D) = G(\lambda, D)$
(`worst_case_gap_analytic.tex`, line 82). -/
theorem rateGapMeas_empirical {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : IsNormalizedSpectrum lam) {D : ℝ} (hD : D ∈ Set.Ioo (0 : ℝ) 1) :
    rateGapMeas (empiricalSpectrumMeasure lam) D = rateGap lam D := by
  have hμ := empiricalSpectrumMeasure_isUnitMeanNonnegMeasure hn hlam
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := ((isNormalizedSpectrum_iff lam).mp hlam).1
  have hD₁ : D < (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by rw [hlam.mean_eq_one hn]; exact hD.2
  have hD₁' : D < ∫ x, x ∂(empiricalSpectrumMeasure lam) := by rw [hμ.2.2.2]; exact hD.2
  have hT := rcParamOfDistortionMeas_eq_of_rcDistortionParamMeas_eq hμ.1 hμ.2.1 hμ.2.2.1 hD.1
    hD₁' (rcParamOfDistortion_pos hn hlam_nn hD.1 hD₁) <| by
      rw [rcDistortionParamMeas_apply, (integral_empiricalSpectrumMeasure lam _).2,
        ← rcDistortionParam_apply]; exact rcDistortionParam_rcParamOfDistortion hn hlam_nn hD.1 hD₁
  have ht := wfLevelOfDistortionMeas_eq_of_wfDistortionParamMeas_eq hμ.2.1 hμ.2.2.1 hD.1
    hD₁' (wfLevelOfDistortion_pos hn hlam_nn hD.1 hD₁) <| by
      rw [wfDistortionParamMeas_apply, (integral_empiricalSpectrumMeasure lam _).2,
        ← wfDistortionParam_apply]; exact wfDistortionParam_wfLevelOfDistortion hn hlam_nn hD.1 hD₁
  rw [rateGapMeas_apply, rcRateMeas_apply, wfRateMeas_apply, hT, ht, rcRateParamMeas_apply,
    wfRateParamMeas_apply, (integral_empiricalSpectrumMeasure lam _).2,
    (integral_empiricalSpectrumMeasure lam _).2, rateGap_apply, rcRate_def, wfRate_def,
    rcRateParam_apply, wfRateParam_apply]; ring

/-- **Theorem 2** (Main Result II, `intro.tex`, lines 287–292;
`worst_case_gap_analytic.tex`, lines 29–36 and 82): deduced directly from Theorem D.1
(`worst_case_rateGap_measure_le`) via the empirical-measure bridge `rateGapMeas_empirical` for
every $n \ge 1$ and every $D^\star \in (0, 1)$, in pointwise, fixed-$D^\star$ supremum, joint
supremum, and iterated double-supremum forms. -/
theorem worst_case_rateGap_le_of_measure {n : ℕ} (hn : 0 < n) :
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, IsNormalizedSpectrum lam →
      rateGap lam Dstar ≤ 11 / 100) ∧
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      sSup {r : ℝ | ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤
        11 / 100) ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : Fin n → ℝ,
      IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤ 11 / 100 ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      r = sSup {v : ℝ | ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ v = rateGap lam Dstar}} ≤
        11 / 100 := by
  have hpt : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, IsNormalizedSpectrum lam →
      rateGap lam Dstar ≤ 11 / 100 := fun Dstar hDstar lam hlam ↦ by
    rw [← rateGapMeas_empirical hn hlam hDstar]
    exact worst_case_rateGap_measure_le.1 Dstar hDstar _
      (empiricalSpectrumMeasure_isUnitMeanNonnegMeasure hn hlam)
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfixed : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      sSup {r : ℝ | ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤
        11 / 100 := fun Dstar hDstar ↦
    csSup_le ⟨_, fun _ ↦ 1, isNormalizedSpectrum_const_one n, rfl⟩
      (by rintro r ⟨lam, hlam, rfl⟩; exact hpt Dstar hDstar lam hlam)
  refine ⟨hpt, hfixed,
    csSup_le ⟨_, 1 / 2, h12, fun _ ↦ 1, isNormalizedSpectrum_const_one n, rfl⟩
      (by rintro r ⟨Dstar, hDstar, lam, hlam, rfl⟩; exact hpt Dstar hDstar lam hlam),
    csSup_le ⟨_, 1 / 2, h12, rfl⟩
      (by rintro r ⟨Dstar, hDstar, rfl⟩; exact hfixed Dstar hDstar)⟩

/-- Eigenvalues of a real positive semidefinite matrix $\Sigma_X \in \mathbb{R}^{n \times n}$
with $\mathrm{tr}(\Sigma_X) = n$ form a normalized spectrum. -/
theorem isNormalizedSpectrum_eigenvalues_of_posSemidef {n : ℕ}
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (htrace : SigmaX.trace = (n : ℝ)) :
    IsNormalizedSpectrum hSigma.isHermitian.eigenvalues := by
  refine (isNormalizedSpectrum_iff _).mpr ⟨hSigma.eigenvalues_nonneg, ?_⟩
  simpa [symmSpectrum_of_isHermitian hSigma.isHermitian] using
    (sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htrace

/-- Basis invariance of `rateGap` under orthogonal conjugation of a diagonal spectrum
$\Sigma_X = U \mathrm{diag}(\lambda) U^\top$. -/
theorem rateGap_symmSpectrum_orthogonal_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (D : ℝ) :
    rateGap (symmSpectrum (U * Matrix.diagonal lam * U.transpose)) D = rateGap lam D := by
  obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal hU lam
  have hfun : symmSpectrum (U * Matrix.diagonal lam * U.transpose) = lam ∘ σ := funext hσ
  rw [hfun, rateGap_comp_equiv]

/-- For a diagonal matrix $\Lambda = \mathrm{diag}(\lambda)$, the rate gap of
`symmSpectrum Λ` equals `rateGap lam D`. -/
theorem rateGap_symmSpectrum_diagonal {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) :
    rateGap (symmSpectrum (Matrix.diagonal lam)) D = rateGap lam D := by
  simpa using rateGap_symmSpectrum_orthogonal_diagonal
    (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin n) ℝ)) lam D

/-- **Theorem 2** in covariance-matrix form (`\label{thm:worst_case}`, `intro.tex`,
lines 287–292): for any $n \ge 1$, any real positive semidefinite matrix
$\Sigma_X \in \mathbb{R}^{n \times n}$ with $\mathrm{tr}(\Sigma_X) = n$, and any
$D^\star \in (0, 1)$, the rate gap on its eigenvalues is at most $0.11$ bits per coordinate. -/
theorem worst_case_rateGap_matrix_le {n : ℕ} (hn : 0 < n)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (htrace : SigmaX.trace = (n : ℝ)) {Dstar : ℝ} (hDstar : Dstar ∈ Set.Ioo (0 : ℝ) 1) :
    rateGap hSigma.isHermitian.eigenvalues Dstar ≤ 11 / 100 :=
  (worst_case_rateGap_le_of_measure hn).1 Dstar hDstar _
    (isNormalizedSpectrum_eigenvalues_of_posSemidef hSigma htrace)

/-- **Theorem 2** in diagonal-matrix form (`\label{thm:worst_case}`,
`worst_case_gap_analytic.tex`, lines 29–34): for $\Lambda = \mathrm{diag}(\lambda) \succeq 0$
with $\mathrm{tr}(\Lambda) = n$ and $D^\star \in (0, 1)$, `rateGap lam Dstar ≤ 11 / 100`. -/
theorem worst_case_rateGap_diagonal_le {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hdiag : (Matrix.diagonal lam).PosSemidef) (htrace : (Matrix.diagonal lam).trace = (n : ℝ))
    {Dstar : ℝ} (hDstar : Dstar ∈ Set.Ioo (0 : ℝ) 1) :
    rateGap lam Dstar ≤ 11 / 100 := by
  rw [← rateGap_symmSpectrum_diagonal lam Dstar, symmSpectrum_of_isHermitian hdiag.isHermitian]
  exact worst_case_rateGap_matrix_le hn hdiag htrace hDstar

/-- **Theorem 2** via `symmSpectrum` across all positive semidefinite trace-$n$ matrices
$\Sigma_X \in \mathbb{R}^{n \times n}$ (pointwise and iterated double supremum over
$D^\star \in (0, 1)$). -/
theorem worst_case_rateGap_symmSpectrum_le {n : ℕ} (hn : 0 < n) :
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ,
      SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
        rateGap (symmSpectrum SigmaX) Dstar ≤ 11 / 100) ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      r = sSup {v : ℝ | ∃ SigmaX : Matrix (Fin n) (Fin n) ℝ,
        SigmaX.PosSemidef ∧ SigmaX.trace = (n : ℝ) ∧
          v = rateGap (symmSpectrum SigmaX) Dstar}} ≤ 11 / 100 := by
  have hpt : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ,
      SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
        rateGap (symmSpectrum SigmaX) Dstar ≤ 11 / 100 :=
    fun Dstar hDstar SigmaX hSigma htrace ↦ by
      rw [symmSpectrum_of_isHermitian hSigma.isHermitian]
      exact worst_case_rateGap_matrix_le hn hSigma htrace hDstar
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_psd : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := Matrix.PosSemidef.one
  have h1_tr : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by simp
  refine ⟨hpt, csSup_le ⟨_, 1 / 2, h12, rfl⟩ ?_⟩
  rintro r ⟨Dstar, hDstar, rfl⟩
  exact csSup_le ⟨_, 1, h1_psd, h1_tr, rfl⟩
    (by rintro v ⟨SigmaX, hSigma, htrace, rfl⟩; exact hpt Dstar hDstar SigmaX hSigma htrace)

/-- Dimension-free **Theorem 2** (`\label{thm:worst_case}`, `intro.tex`, lines 287–292;
`worst_case_gap_analytic.tex`, lines 29–34): the joint supremum of
$\mathbf{R}_{\mathrm{rc}}(\lambda, D^\star) - \mathbf{R}_{\mathrm{wf}}(\lambda, D^\star)$
over all dimensions $n \ge 1$, all distortion levels $D^\star \in (0, 1)$, and all normalized
spectra $\lambda \in \mathbb{R}_+^n$ is at most $0.11$ bits per coordinate. -/
theorem worst_case_rateGap_all_dim_le :
    sSup {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤ 11 / 100 := by
  refine csSup_le ⟨_, 1, Nat.one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ 1, isNormalizedSpectrum_const_one 1, rfl⟩ ?_
  rintro r ⟨n, hn, Dstar, hDstar, lam, hlam, rfl⟩
  exact (worst_case_rateGap_le_of_measure hn).1 Dstar hDstar lam hlam

/-- Non-vacuity witness for Theorem D.1 on $\mu = \frac{1}{2}(\delta_{3/2} + \delta_{1/2})$ at
$D^\star = 1/2$. -/
theorem exists_pos_rateGapMeas_lt_eleven_hundredths :
    ∃ (μ : Measure ℝ) (Dstar : ℝ), Dstar ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUnitMeanNonnegMeasure μ ∧
      0 < rateGapMeas μ Dstar ∧ rateGapMeas μ Dstar < 11 / 100 := by
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 2 else 1 / 2
  have h0 : lam 0 = 3 / 2 := by simp [lam]
  have h1 : lam 1 = 1 / 2 := by simp [lam]
  have hD : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam_nn : ∀ i : Fin 2, 0 ≤ lam i :=
    Fin.forall_fin_two.mpr ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩
  have hlam_sum : ∑ i : Fin 2, lam i = (2 : ℝ) := by rw [Fin.sum_univ_two, h0, h1]; norm_num
  have hnorm : IsNormalizedSpectrum lam := (isNormalizedSpectrum_iff lam).mpr ⟨hlam_nn, hlam_sum⟩
  have hμ := empiricalSpectrumMeasure_isUnitMeanNonnegMeasure (by decide) hnorm
  have hD₁ : (1 / 2 : ℝ) < (1 / (2 : ℝ)) * ∑ i : Fin 2, lam i := by rw [hlam_sum]; norm_num
  have ht_eq : wfLevelOfDistortion lam (1 / 2) = 1 / 2 :=
    wfLevelOfDistortion_eq_of_wfDistortionParam_eq (by decide) hlam_nn hD.1 hD₁ (by norm_num)
      (by rw [wfDistortionParam_apply, Fin.sum_univ_two, h0, h1]; norm_num)
  set T := rcParamOfDistortion lam (1 / 2)
  have hT_pos : 0 < T := rcParamOfDistortion_pos (by decide) hlam_nn hD.1 hD₁
  have hT_gt : (4 / 5 : ℝ) < T := by
    by_contra! hle
    have hanti : rcDistortionParam lam (4 / 5) ≤ rcDistortionParam lam T := by
      rw [rcDistortionParam_apply, rcDistortionParam_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact div_le_div_of_nonneg_left (hlam_nn i) (by nlinarith [hlam_nn i])
        (by nlinarith [hlam_nn i])
    rw [rcDistortionParam_rcParamOfDistortion (by decide) hlam_nn hD.1 hD₁,
      rcDistortionParam_apply, Fin.sum_univ_two, h0, h1] at hanti; norm_num at hanti
  have hgap_pos : 0 < rateGap lam (1 / 2) := by
    rw [rateGap_apply, rcRate_def, wfRate_def, ht_eq, rcRateParam_apply, wfRateParam_apply]
    simp_rw [Fin.sum_univ_two]; rw [h0, h1, show (3 / 2 : ℝ) / (1 / 2) = 3 by norm_num,
      show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.logb_one, max_self, add_zero]
    simp only [Real.logb, Nat.cast_ofNat]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [max_eq_right (div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le)]
    have h3 : (3 : ℝ) < (1 + (3 / 2 : ℝ) * T) * (1 + (1 / 2 : ℝ) * T) := by nlinarith
    have hl := div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) h3) hlog2
    rw [Real.log_mul (by nlinarith) (by nlinarith), add_div] at hl; norm_num; linarith
  exact ⟨empiricalSpectrumMeasure lam, 1 / 2, hD, hμ,
    (rateGapMeas_empirical (by decide) hnorm hD).symm ▸ hgap_pos,
    (rateGapMeas_le_sharp_const hμ hD).trans_lt sharp_const_lt_eleven_hundredths_meas⟩

end Papers.arxiv_2602_05790
