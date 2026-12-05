module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
   Zheng, Lu Tian, Tianxi Cai, "Cost-optimal Sequential Testing via Doubly Robust Q-learning",
   arXiv:2604.11165 (v1), https://arxiv.org/abs/2604.11165. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11165.BellmanPolicy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Policy Regret Bounds, Tsybakov Margin Rates, and Non-Vacuity Instantiation

Formalizes Section 3.2 (`subsec:policy_performance`: Theorem 3 `thm:policy_regret`, Corollary 1
`thm:margin_rates_single`, and Corollary 2 `coro:margin_costq`) together with a concrete
non-vacuity instantiation of `SequentialTestingModel`, `SequentialMAR`, and `Positivity` from
Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, and Tianxi Cai, *Cost-optimal Sequential
Testing via Doubly Robust Q-learning*, `arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».SequentialTestingModel.estimatedPolicy`: admissible policy
  $\widehat{\mathbf{d}} = (\widehat{d}_0, \widehat{d}_1, \widehat{d}_2)$ induced by thresholding
  stage-wise contrast estimators (Eqs. 4 and 7).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.l2ErrorStage2` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.l2ErrorStage1`: stage-wise $L_2(P)$ contrast
  estimation errors $r_{n, j^c \mid j}$ and $r_{n, j \mid 0}$.
- `Papers.«arxiv-2604.11165».IsBigOProb`: stochastic boundedness $X_n = O_{\mathbb{P}}(a_n)$.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.expected_regret_bound` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.expectedRegret_isBigOProb_of_sum`:
  Theorem 3 (`thm:policy_regret`) non-asymptotic and $O_{\mathbb{P}}$ regret bounds.
- `Papers.«arxiv-2604.11165».HasTsybakovMarginStage2`,
  `Papers.«arxiv-2604.11165».SequentialTestingModel.stage2_excess_regret_le`, and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.stage2_misclassification_rate`:
  Corollary 1 (`thm:margin_rates_single`).
- `Papers.«arxiv-2604.11165».stage0DecisionGap`,
  `Papers.«arxiv-2604.11165».HasTsybakovMarginStage0`,
  `Papers.«arxiv-2604.11165».SequentialTestingModel.stage0_misclassification_rate`, and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.asymptotic_convergence_rates`:
  Corollary 2 (`coro:margin_costq`).
- `Papers.«arxiv-2604.11165».exists_sequentialTestingModel_nonvacuous`: non-vacuity witness
  jointly satisfying `SequentialMAR` and `Positivity` with positive costs and non-constant features.

## Source correspondence

- Equations (4) and (7) (`eq:dj_dr`, `eq:d0_dr`): `SequentialTestingModel.estimatedPolicy`.
- Theorem 3 (`thm:policy_regret`): `SequentialTestingModel.expected_regret_bound`,
  `SequentialTestingModel.expectedRegret_isBigOProb_of_sum`.
- Corollary 1 (`thm:margin_rates_single`): `HasTsybakovMarginStage2`,
  `SequentialTestingModel.stage2_excess_regret_le`,
  `SequentialTestingModel.stage2_misclassification_rate`.
- Corollary 2 (`coro:margin_costq`): `stage0DecisionGap`, `HasTsybakovMarginStage0`,
  `SequentialTestingModel.stage0_misclassification_rate`,
  `SequentialTestingModel.asymptotic_convergence_rates`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

section Helpers

private theorem integral_abs_le_toReal_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ (eLpNorm f 2 μ).toReal := by
  have hint : Integrable f μ := hf.integrable (by norm_num)
  have hnorm_eq : ∫ ω, |f ω| ∂μ = (eLpNorm f 1 μ).toReal := by
    have h1 : ENNReal.ofReal (∫ ω, ‖f ω‖ ∂μ) = eLpNorm f 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
      exact ofReal_integral_norm_eq_lintegral_eNorm hint
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
    simpa only [Real.norm_eq_abs] using h2
  have hle : eLpNorm f 1 μ ≤ eLpNorm f 2 μ := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (f := f) (μ := μ)
    simpa using h
  rw [hnorm_eq]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top hle

private theorem mul_meas_ge_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) {B : Set Ω} (hB : MeasurableSet B) {t : ℝ}
    (hle : ∀ ω ∈ B, t ≤ f ω) :
    t * (μ B).toReal ≤ ∫ ω, f ω ∂μ := by
  have h1 : ∫ _ in B, t ∂μ ≤ ∫ ω in B, f ω ∂μ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ B)) hf.integrableOn hB hle
  have h2 : ∫ ω in B, f ω ∂μ ≤ ∫ ω, f ω ∂μ :=
    setIntegral_le_integral hf (Eventually.of_forall hf_nonneg)
  simp only [setIntegral_const, smul_eq_mul, Measure.real] at h1
  linarith

private theorem rpow_add_le_add_rpow_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.zero_rpow hp0.ne']
  have hs : 0 < a + b := add_pos ha' hb'
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_right hb)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_left ha)
  have hpa : a / (a + b) ≤ a ^ p / (a + b) ^ p := by
    rw [← Real.div_rpow ha hs.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hs) ha_le hp1
  have hpb : b / (a + b) ≤ b ^ p / (a + b) ^ p := by
    rw [← Real.div_rpow hb hs.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hs) hb_le hp1
  have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hs.ne']
    rw [add_div]
    linarith
  have hsp : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hs p
  rwa [one_le_div hsp] at hsum

private theorem measure_eq_zero_of_le_ofReal_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {E : Set Ω} {C₀ κ : ℝ} (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ t : ℝ, 0 < t → μ E ≤ ENNReal.ofReal (C₀ * t ^ κ)) :
    μ E = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  rcases eq_or_lt_of_le hC₀ with rfl | hCpos
  · exact (hbound 1 zero_lt_one).trans (by simp)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let t : ℝ := ((ε : ℝ) / C₀) ^ (1 / κ)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hε_pos hCpos) _
  have hcalc : C₀ * t ^ κ = (ε : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul (div_pos hε_pos hCpos).le, one_div_mul_cancel hκ.ne', Real.rpow_one]
    exact mul_div_cancel₀ _ hCpos.ne'
  calc μ E ≤ ENNReal.ofReal (C₀ * t ^ κ) := hbound t ht
    _ = ENNReal.ofReal (ε : ℝ) := by rw [hcalc]
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

end Helpers

/-- Stochastic boundedness $X_n = O_{\mathbb{P}}(a_n)$: for every $\varepsilon > 0$ there exist
$C > 0$ and $N \in \mathbb{N}$ such that $\mathbb{P}(|X_n| > C a_n) \le \varepsilon$ for all
$n \ge N$. -/
def IsBigOProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X a : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    μ {ω | C * a n ω < |X n ω|} ≤ ENNReal.ofReal ε

namespace IsBigOProb

theorem of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω) (hle : ∀ n ω, X n ω ≤ K * Y n ω)
    (hY : IsBigOProb μ Y a) : IsBigOProb μ X a := by
  intro ε hε
  rcases hY ε hε with ⟨C, hC, N, hN⟩
  refine ⟨K * C, mul_pos hK hC, N, fun n hn ↦ (measure_mono fun ω hω ↦ ?_).trans (hN n hn)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (hX_nonneg n ω)] at hω
  have h1 : K * (C * a n ω) < K * Y n ω := by
    calc K * (C * a n ω) = K * C * a n ω := by ring
      _ < X n ω := hω
      _ ≤ K * Y n ω := hle n ω
  exact (lt_of_mul_lt_mul_left h1 hK.le).trans_le (le_abs_self _)

theorem add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y a : ℕ → Ω → ℝ} (ha : ∀ n ω, 0 ≤ a n ω)
    (hX : IsBigOProb μ X a) (hY : IsBigOProb μ Y a) :
    IsBigOProb μ (fun n ω ↦ X n ω + Y n ω) a := by
  intro ε hε
  rcases hX (ε / 2) (half_pos hε) with ⟨C₁, hC₁, N₁, hN₁⟩
  rcases hY (ε / 2) (half_pos hε) with ⟨C₂, hC₂, N₂, hN₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : {ω | (C₁ + C₂) * a n ω < |X n ω + Y n ω|} ⊆
      {ω | C₁ * a n ω < |X n ω|} ∪ {ω | C₂ * a n ω < |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have habs : |X n ω + Y n ω| ≤ |X n ω| + |Y n ω| := abs_add_le _ _
    have _ := ha n ω
    linarith [hnot.1, hnot.2]
  calc μ {ω | (C₁ + C₂) * a n ω < |X n ω + Y n ω|}
      ≤ μ ({ω | C₁ * a n ω < |X n ω|} ∪ {ω | C₂ * a n ω < |Y n ω|}) := measure_mono hsub
    _ ≤ μ {ω | C₁ * a n ω < |X n ω|} + μ {ω | C₂ * a n ω < |Y n ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} {α : ℝ}
    (hb : ∀ n, 0 ≤ b n) (hX_nonneg : ∀ n ω, 0 ≤ X n ω) (hα : 0 < α)
    (hX : IsBigOProb μ X (fun n _ ↦ b n)) :
    IsBigOProb μ (fun n ω ↦ (X n ω) ^ α) (fun n _ ↦ (b n) ^ α) := by
  intro ε hε
  rcases hX ε hε with ⟨C, hC, N, hN⟩
  refine ⟨C ^ α, Real.rpow_pos_of_pos hC α, N, fun n hn ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hN n hn)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.rpow_nonneg (hX_nonneg n ω) α)] at hω
  rw [abs_of_nonneg (hX_nonneg n ω)]
  by_contra hle
  push Not at hle
  have hpow : (X n ω) ^ α ≤ (C * b n) ^ α := Real.rpow_le_rpow (hX_nonneg n ω) hle hα.le
  rw [Real.mul_rpow hC.le (hb n)] at hpow
  linarith

theorem congr_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X a b : ℕ → Ω → ℝ} (hab : ∀ n ω, a n ω = b n ω) (hX : IsBigOProb μ X a) :
    IsBigOProb μ X b := by
  intro ε hε
  rcases hX ε hε with ⟨C, hC, N, hN⟩
  refine ⟨C, hC, N, fun n hn ↦ ?_⟩
  have heq : {ω | C * b n ω < |X n ω|} = {ω | C * a n ω < |X n ω|} := by ext ω; simp [hab n ω]
  rw [heq]; exact hN n hn

end IsBigOProb

/-- Pointwise second-stage regret bound:
$|\Delta^*_{j^c \mid j}(\mathbf{x}_j)| \, \mathbb{I}(\widehat{d}_j(\mathbf{x}_j) \neq
d_j^*(\mathbf{x}_j)) \le |\widehat{\Delta}_{j^c \mid j}(\mathbf{x}_j) -
\Delta^*_{j^c \mid j}(\mathbf{x}_j)|$. -/
theorem stage2_pointwise_regret_le {Ω : Type*} (j : TestId) (Δhat Δstar : Ω → ℝ) (ω : Ω) :
    |Δstar ω| * indReal (thresholdRuleStage2 j Δhat ω ≠ thresholdRuleStage2 j Δstar ω) ≤
      |Δhat ω - Δstar ω| := by
  by_cases hne : thresholdRuleStage2 j Δhat ω = thresholdRuleStage2 j Δstar ω
  · simp [hne, abs_nonneg]
  · simp only [ne_eq, hne, not_false_eq_true, indReal_pos, mul_one]
    by_cases hhat : Δhat ω < 0 <;> by_cases hstar : Δstar ω < 0
    · exfalso; apply hne
      rw [(thresholdRuleStage2_eq_acquire_iff j Δhat ω).mpr hhat,
        (thresholdRuleStage2_eq_acquire_iff j Δstar ω).mpr hstar]
    · have h0 : 0 ≤ Δstar ω := not_lt.mp hstar
      rw [abs_of_nonneg h0, abs_of_neg (sub_neg.mpr (hhat.trans_le h0))]; linarith
    · have h0 : 0 ≤ Δhat ω := not_lt.mp hhat
      rw [abs_of_neg hstar, abs_of_nonneg (sub_nonneg.mpr (hstar.le.trans h0))]; linarith
    · exfalso; apply hne
      rw [(thresholdRuleStage2_eq_stop_iff j Δhat ω).mpr (not_lt.mp hhat),
        (thresholdRuleStage2_eq_stop_iff j Δstar ω).mpr (not_lt.mp hstar)]

/-- Stage-0 pairwise decision margin gap $\Delta_{\mathrm{gap}, 0}(\Delta_1, \Delta_2) \ge 0$
measuring the minimum excess contrast value of any suboptimal action at stage $0$. -/
noncomputable def stage0DecisionGap (Δ₁ Δ₂ : ℝ) : ℝ := by
  classical
  exact if Δ₁ < 0 ∧ Δ₁ ≤ Δ₂ then min (-Δ₁) (Δ₂ - Δ₁)
    else if Δ₂ < 0 ∧ Δ₂ < Δ₁ then min (-Δ₂) (Δ₁ - Δ₂)
    else min Δ₁ Δ₂

theorem stage0DecisionGap_nonneg (Δ₁ Δ₂ : ℝ) : 0 ≤ stage0DecisionGap Δ₁ Δ₂ := by
  classical
  simp only [stage0DecisionGap]
  split_ifs with h1 h2
  · exact le_min (by linarith [h1.1]) (by linarith [h1.2])
  · exact le_min (by linarith [h2.1]) (by linarith [h2.2])
  · have h01 : 0 ≤ Δ₁ := by
      by_contra hlt; push Not at hlt
      by_cases hle : Δ₁ ≤ Δ₂
      · exact h1 ⟨hlt, hle⟩
      · push Not at hle; exact h2 ⟨hle.trans hlt, hle⟩
    have h02 : 0 ≤ Δ₂ := by
      by_contra hlt; push Not at hlt
      exact h2 ⟨hlt, hlt.trans_le h01⟩
    exact le_min h01 h02

theorem stage0DecisionGap_le_sub_of_ne {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω) {a : Action}
    (ha : a ≠ thresholdRuleStage0 Δ₁ Δ₂ ω) :
    stage0DecisionGap (Δ₁ ω) (Δ₂ ω) ≤
      stage0ActionValue (Δ₁ ω) (Δ₂ ω) a - min 0 (min (Δ₁ ω) (Δ₂ ω)) := by
  classical
  rw [thresholdRuleStage0_def] at ha
  dsimp only [stage0DecisionGap] at ha ⊢
  split_ifs at ha ⊢ with h1 h2
  · rw [min_eq_left h1.2, min_eq_right h1.1.le]
    cases a with
    | stop => rw [stage0ActionValue_stop, zero_sub]; exact min_le_left _ _
    | acquire j =>
      cases j
      · exact absurd rfl ha
      · rw [stage0ActionValue_test2]; exact min_le_right _ _
  · rw [min_eq_right h2.2.le, min_eq_right h2.1.le]
    cases a with
    | stop => rw [stage0ActionValue_stop, zero_sub]; exact min_le_left _ _
    | acquire j =>
      cases j
      · rw [stage0ActionValue_test1]; exact min_le_right _ _
      · exact absurd rfl ha
  · have h01 : 0 ≤ Δ₁ ω := by
      by_contra hlt; push Not at hlt
      by_cases hle : Δ₁ ω ≤ Δ₂ ω
      · exact h1 ⟨hlt, hle⟩
      · push Not at hle; exact h2 ⟨hle.trans hlt, hle⟩
    have h02 : 0 ≤ Δ₂ ω := by
      by_contra hlt; push Not at hlt
      exact h2 ⟨hlt, hlt.trans_le h01⟩
    rw [min_eq_left (le_min h01 h02)]
    cases a with
    | stop => exact absurd rfl ha
    | acquire j =>
      cases j
      · rw [stage0ActionValue_test1, sub_zero]; exact min_le_left _ _
      · rw [stage0ActionValue_test2, sub_zero]; exact min_le_right _ _

/-- Pointwise stage-0 margin-weighted decision bound:
$\Delta_{\mathrm{gap}, 0}(\Delta_1^*, \Delta_2^*) \, \mathbb{I}(\widehat{d}_0 \neq d_0^*) \le
2(|\widehat{\Delta}_1 - \Delta_1^*| + |\widehat{\Delta}_2 - \Delta_2^*|)$. -/
theorem stage0_pointwise_regret_le {Ω : Type*} (Δhat₁ Δhat₂ Δstar₁ Δstar₂ : Ω → ℝ) (ω : Ω) :
    stage0DecisionGap (Δstar₁ ω) (Δstar₂ ω) *
      indReal (thresholdRuleStage0 Δhat₁ Δhat₂ ω ≠ thresholdRuleStage0 Δstar₁ Δstar₂ ω) ≤
    2 * (|Δhat₁ ω - Δstar₁ ω| + |Δhat₂ ω - Δstar₂ ω|) := by
  by_cases hne : thresholdRuleStage0 Δhat₁ Δhat₂ ω = thresholdRuleStage0 Δstar₁ Δstar₂ ω
  · have hind : indReal (thresholdRuleStage0 Δhat₁ Δhat₂ ω ≠ thresholdRuleStage0 Δstar₁ Δstar₂ ω) =
        0 :=
      indReal_neg _ (not_not.mpr hne)
    rw [hind, mul_zero]
    positivity
  · simp only [ne_eq, hne, not_false_eq_true, indReal_pos, mul_one]
    exact (stage0DecisionGap_le_sub_of_ne Δstar₁ Δstar₂ ω hne).trans
      (stage0_decision_regret_le Δhat₁ Δhat₂ Δstar₁ Δstar₂ ω)

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- Estimated sequential testing policy $\widehat{\mathbf{d}} = (\widehat{d}_0, \widehat{d}_1,
\widehat{d}_2)$ induced by thresholding stage-wise contrast estimators (Eqs. 4 and 7). -/
noncomputable def estimatedPolicy (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : Ω → ℝ)
    (h₀₁ : Measurable[M.sigma0] Δhat₀₁) (h₀₂ : Measurable[M.sigma0] Δhat₀₂)
    (h₂₁ : Measurable[M.sigma1] Δhat₂₁) (h₁₂ : Measurable[M.sigma2] Δhat₁₂) :
    AdmissiblePolicy M where
  d₀ := thresholdRuleStage0 Δhat₀₁ Δhat₀₂
  d₁ := thresholdRuleStage2 .test1 Δhat₂₁
  d₂ := thresholdRuleStage2 .test2 Δhat₁₂
  measurable_d₀ := by
    classical
    have hs1 : MeasurableSet[M.sigma0] {ω | Δhat₀₁ ω < 0 ∧ Δhat₀₁ ω ≤ Δhat₀₂ ω} :=
      (h₀₁ measurableSet_Iio).inter (measurableSet_le h₀₁ h₀₂)
    have hs2 : MeasurableSet[M.sigma0] {ω | Δhat₀₂ ω < 0 ∧ Δhat₀₂ ω < Δhat₀₁ ω} :=
      (h₀₂ measurableSet_Iio).inter (measurableSet_lt h₀₂ h₀₁)
    exact Measurable.ite (hp := hs1) measurable_const
      (Measurable.ite (hp := hs2) measurable_const measurable_const)
  measurable_d₁ := by
    classical
    exact Measurable.ite (hp := h₂₁ measurableSet_Iio) measurable_const measurable_const
  measurable_d₂ := by
    classical
    exact Measurable.ite (hp := h₁₂ measurableSet_Iio) measurable_const measurable_const
  admissible_d₁ := thresholdRuleStage2_admissible .test1 Δhat₂₁
  admissible_d₂ := thresholdRuleStage2_admissible .test2 Δhat₁₂

@[simp] theorem estimatedPolicy_d₀ (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : Ω → ℝ)
    (h₀₁ : Measurable[M.sigma0] Δhat₀₁) (h₀₂ : Measurable[M.sigma0] Δhat₀₂)
    (h₂₁ : Measurable[M.sigma1] Δhat₂₁) (h₁₂ : Measurable[M.sigma2] Δhat₁₂) :
    (M.estimatedPolicy Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ h₀₁ h₀₂ h₂₁ h₁₂).d₀ =
      thresholdRuleStage0 Δhat₀₁ Δhat₀₂ := rfl

@[simp] theorem estimatedPolicy_d₁ (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : Ω → ℝ)
    (h₀₁ : Measurable[M.sigma0] Δhat₀₁) (h₀₂ : Measurable[M.sigma0] Δhat₀₂)
    (h₂₁ : Measurable[M.sigma1] Δhat₂₁) (h₁₂ : Measurable[M.sigma2] Δhat₁₂) :
    (M.estimatedPolicy Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ h₀₁ h₀₂ h₂₁ h₁₂).d₁ =
      thresholdRuleStage2 .test1 Δhat₂₁ := rfl

@[simp] theorem estimatedPolicy_d₂ (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : Ω → ℝ)
    (h₀₁ : Measurable[M.sigma0] Δhat₀₁) (h₀₂ : Measurable[M.sigma0] Δhat₀₂)
    (h₂₁ : Measurable[M.sigma1] Δhat₂₁) (h₁₂ : Measurable[M.sigma2] Δhat₁₂) :
    (M.estimatedPolicy Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ h₀₁ h₀₂ h₂₁ h₁₂).d₂ =
      thresholdRuleStage2 .test2 Δhat₁₂ := rfl

/-- Stage-2 $L_2(P)$ contrast estimation error
$r_{n, j^c \mid j} := \|\widehat{\Delta}_{j^c \mid j} - \Delta^*_{j^c \mid j}\|_{L_2(P)}$
(Section 3.2, line 659). -/
noncomputable def l2ErrorStage2 (j : TestId) (Δhat : Ω → ℝ) : ℝ :=
  (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob).toReal

theorem l2ErrorStage2_def (j : TestId) (Δhat : Ω → ℝ) :
    M.l2ErrorStage2 j Δhat =
      (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob).toReal := rfl

theorem l2ErrorStage2_nonneg (j : TestId) (Δhat : Ω → ℝ) :
    0 ≤ M.l2ErrorStage2 j Δhat :=
  ENNReal.toReal_nonneg

/-- Stage-1 $L_2(P)$ contrast estimation error
$r_{n, j \mid 0} := \|\widehat{\Delta}_{j \mid 0} - \Delta^*_{j \mid 0}\|_{L_2(P)}$
(Section 3.2, line 659). -/
noncomputable def l2ErrorStage1 (j : TestId) (Δhat : Ω → ℝ) : ℝ :=
  (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage1 j ω) 2 M.prob).toReal

theorem l2ErrorStage1_def (j : TestId) (Δhat : Ω → ℝ) :
    M.l2ErrorStage1 j Δhat =
      (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage1 j ω) 2 M.prob).toReal := rfl

theorem l2ErrorStage1_nonneg (j : TestId) (Δhat : Ω → ℝ) :
    0 ≤ M.l2ErrorStage1 j Δhat :=
  ENNReal.toReal_nonneg

/-- **Corollary 1, Part 1 (`thm:margin_rates_single`)**: second-stage excess risk is bounded by
the second-stage $L_2(P)$ contrast estimation error:
$\mathbb{E}[|\Delta^*_{j^c \mid j}(\mathbf{X}_j)| \, \mathbb{I}(\widehat{d}_j(\mathbf{X}_j)
\neq d_j^*(\mathbf{X}_j))] \le \|\widehat{\Delta}_{j^c \mid j} -
\Delta^*_{j^c \mid j}\|_{L_2(P)}$. -/
theorem stage2_excess_regret_le (j : TestId) (Δhat : Ω → ℝ)
    (hmem : MemLp (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob)
    (dhat : AdmissiblePolicy M) (hd : dhat.stage2 j = thresholdRuleStage2 j Δhat) :
    ∫ ω, |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) ∂M.prob ≤
      M.l2ErrorStage2 j Δhat := by
  have hint_abs : Integrable (fun ω ↦ |Δhat ω - M.contrastStarStage2 j ω|) M.prob :=
    (hmem.integrable (by norm_num)).abs
  have hmeas_ind : Measurable (fun ω ↦ indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω)) := by
    have h1 : Measurable (dhat.stage2 j) :=
      (dhat.measurable_stage2 j).mono (M.sigmaStage_le j) le_rfl
    have h2 : Measurable (M.optRuleStage2 j) :=
      (M.measurable_optRuleStage2 j).mono (M.sigmaStage_le j) le_rfl
    exact Measurable.ite (hp := (measurableSet_eq_fun h1 h2).compl)
      measurable_const measurable_const
  have hmeas_lhs : Measurable
      (fun ω ↦ |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω)) :=
    (continuous_abs.measurable.comp
      ((M.measurable_contrastStarStage2 j).mono (M.sigmaStage_le j) le_rfl)).mul hmeas_ind
  have hpoint : ∀ ω,
      |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) ≤
        |Δhat ω - M.contrastStarStage2 j ω| := fun ω ↦ by
    rw [hd, optRuleStage2_def]
    exact stage2_pointwise_regret_le j Δhat (M.contrastStarStage2 j) ω
  have hint_lhs : Integrable
      (fun ω ↦ |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω))
      M.prob :=
    hint_abs.mono' hmeas_lhs.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (indReal_nonneg _))]
      exact hpoint ω)
  calc ∫ ω, |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) ∂M.prob
      ≤ ∫ ω, |Δhat ω - M.contrastStarStage2 j ω| ∂M.prob :=
        integral_mono hint_lhs hint_abs hpoint
    _ ≤ M.l2ErrorStage2 j Δhat := integral_abs_le_toReal_eLpNorm_two M.prob hmem

/-- **Theorem 3, non-asymptotic bound (`thm:policy_regret`)**: expected regret of the induced
policy $\widehat{\mathbf{d}}$ is bounded by twice the sum of the four stage-wise $L_2(P)$
contrast estimation errors. -/
theorem expected_regret_bound (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : Ω → ℝ)
    (h₀₁ : Measurable[M.sigma0] Δhat₀₁) (h₀₂ : Measurable[M.sigma0] Δhat₀₂)
    (h₂₁ : Measurable[M.sigma1] Δhat₂₁) (h₁₂ : Measurable[M.sigma2] Δhat₁₂)
    (hmem₀₁ : MemLp (fun ω ↦ Δhat₀₁ ω - M.contrastStarStage1 .test1 ω) 2 M.prob)
    (hmem₀₂ : MemLp (fun ω ↦ Δhat₀₂ ω - M.contrastStarStage1 .test2 ω) 2 M.prob)
    (hmem₂₁ : MemLp (fun ω ↦ Δhat₂₁ ω - M.contrastStarStage2 .test1 ω) 2 M.prob)
    (hmem₁₂ : MemLp (fun ω ↦ Δhat₁₂ ω - M.contrastStarStage2 .test2 ω) 2 M.prob) :
    M.expectedRegret (M.estimatedPolicy Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ h₀₁ h₀₂ h₂₁ h₁₂) ≤
      2 * (M.l2ErrorStage1 .test1 Δhat₀₁ + M.l2ErrorStage1 .test2 Δhat₀₂ +
        M.l2ErrorStage2 .test1 Δhat₂₁ + M.l2ErrorStage2 .test2 Δhat₁₂) := by
  let dhat := M.estimatedPolicy Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ h₀₁ h₀₂ h₂₁ h₁₂
  let r2 (j : TestId) : Ω → ℝ :=
    M.prob[fun ω' ↦ M.valueStage2 dhat j ω' - M.optValueStage2 j ω' | M.sigma0]
  have hint_r2 (j : TestId) : Integrable (r2 j) M.prob := integrable_condExp
  have hint_abs01 : Integrable (fun ω ↦ |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω|) M.prob :=
    (hmem₀₁.integrable (by norm_num)).abs
  have hint_abs02 : Integrable (fun ω ↦ |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) M.prob :=
    (hmem₀₂.integrable (by norm_num)).abs
  have hint_rhs0 : Integrable
      (fun ω ↦ 2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
        |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|)) M.prob :=
    (hint_abs01.add hint_abs02).const_mul 2
  have hae_le : (fun ω ↦ M.valueStage0 dhat ω - M.valueStage0 M.optPolicy ω) ≤ᵐ[M.prob]
      fun ω ↦ 2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
        |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) + r2 .test1 ω + r2 .test2 ω := by
    have hr2_nonneg (j : TestId) : (0 : Ω → ℝ) ≤ᵐ[M.prob] r2 j := by
      refine condExp_nonneg ?_
      filter_upwards [M.optValueStage2_le_valueStage2 dhat j] with ω hω
      exact sub_nonneg.mpr hω
    filter_upwards [M.valueStage0_ae_eq dhat, M.valueStage0_optPolicy_ae_eq,
      hr2_nonneg .test1, hr2_nonneg .test2] with ω hd hopt hn1 hn2
    have hg0_le := stage0_decision_regret_le Δhat₀₁ Δhat₀₂
      (M.contrastStarStage1 .test1) (M.contrastStarStage1 .test2) ω
    have ht1 : indReal (dhat.d₀ ω = .acquire .test1) * r2 .test1 ω ≤ r2 .test1 ω :=
      mul_le_of_le_one_left hn1 (indReal_le_one _)
    have ht2 : indReal (dhat.d₀ ω = .acquire .test2) * r2 .test2 ω ≤ r2 .test2 ω :=
      mul_le_of_le_one_left hn2 (indReal_le_one _)
    dsimp only [dhat, estimatedPolicy_d₀, r2] at hd hopt hg0_le ht1 ht2 ⊢
    linarith
  have hint_r2_eq (j : TestId) :
      ∫ ω, r2 j ω ∂M.prob =
        ∫ ω, |M.contrastStarStage2 j ω| *
          indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) ∂M.prob := by
    rw [integral_condExp M.sigma0_le]
    exact integral_congr_ae (M.valueStage2_sub_optValue_ae_eq dhat j)
  have h1 : ∫ ω, (M.valueStage0 dhat ω - M.valueStage0 M.optPolicy ω) ∂M.prob ≤
      ∫ ω, (2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
        |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) + r2 .test1 ω + r2 .test2 ω) ∂M.prob :=
    integral_mono_ae ((M.integrable_valueStage0 dhat).sub (M.integrable_valueStage0 M.optPolicy))
      ((hint_rhs0.add (hint_r2 .test1)).add (hint_r2 .test2)) hae_le
  have hsplit1 := integral_add (hint_rhs0.add (hint_r2 .test1)) (hint_r2 .test2)
  have hsplit2 := integral_add hint_rhs0 (hint_r2 .test1)
  simp only [Pi.add_apply] at hsplit1 hsplit2
  have hsplit3 : ∫ ω, 2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
      |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) ∂M.prob =
      2 * (∫ ω, |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| ∂M.prob +
        ∫ ω, |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω| ∂M.prob) := by
    rw [integral_const_mul, integral_add hint_abs01 hint_abs02]
  have hl01 : ∫ ω, |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| ∂M.prob ≤
      M.l2ErrorStage1 .test1 Δhat₀₁ :=
    integral_abs_le_toReal_eLpNorm_two M.prob hmem₀₁
  have hl02 : ∫ ω, |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω| ∂M.prob ≤
      M.l2ErrorStage1 .test2 Δhat₀₂ :=
    integral_abs_le_toReal_eLpNorm_two M.prob hmem₀₂
  have hl21 := M.stage2_excess_regret_le .test1 Δhat₂₁ hmem₂₁ dhat rfl
  have hl12 := M.stage2_excess_regret_le .test2 Δhat₁₂ hmem₁₂ dhat rfl
  have hnn21 := M.l2ErrorStage2_nonneg .test1 Δhat₂₁
  have hnn12 := M.l2ErrorStage2_nonneg .test2 Δhat₁₂
  rw [expectedRegret_def]
  change ∫ ω, (M.valueStage0 dhat ω - M.valueStage0 M.optPolicy ω) ∂M.prob ≤ _
  linarith [hint_r2_eq .test1, hint_r2_eq .test2]

/-- **Theorem 3, asymptotic $O_{\mathbb{P}}$ corollary (`thm:policy_regret`)**: if the sum of the
four stage-wise $L_2(P)$ contrast errors is bounded by $r_{\mathrm{sum}, n}$, then
$\mathfrak{R}(\widehat{\mathbf{d}}_n) = O_{\mathbb{P}}(r_{\mathrm{sum}, n})$. -/
theorem expectedRegret_isBigOProb_of_sum {Ω_data : Type*} [MeasurableSpace Ω_data]
    (P_data : Measure Ω_data)
    (dhat : ℕ → Ω_data → AdmissiblePolicy M)
    (r_sum : ℕ → Ω_data → ℝ)
    (hbound : ∀ n ω, M.expectedRegret (dhat n ω) ≤ 2 * r_sum n ω) :
    IsBigOProb P_data (fun n ω ↦ M.expectedRegret (dhat n ω)) r_sum :=
  IsBigOProb.of_bound zero_lt_two (fun n ω ↦ M.expectedRegret_nonneg (dhat n ω)) hbound
    (fun ε _ ↦ ⟨1, zero_lt_one, 0, fun n _ ↦ by
      have hemp : {ω | r_sum n ω < |r_sum n ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        by_cases hr : 0 ≤ r_sum n ω
        · rw [abs_of_nonneg hr]
        · push Not at hr
          have h0 : 0 ≤ 2 * r_sum n ω :=
            (M.expectedRegret_nonneg (dhat n ω)).trans (hbound n ω)
          linarith
      simp [hemp]⟩)

end SequentialTestingModel

/-- **Tsybakov margin condition at stage 2 (Assumption 6, Supplementary S.2)**: there exist
$\kappa > 0$ and $C_0 \ge 0$ such that
$\mathbb{P}(|\Delta^*_{j^c \mid j}(\mathbf{X}_j)| \le t) \le C_0 t^\kappa$ for all $t > 0$. -/
def HasTsybakovMarginStage2 {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (j : TestId) (C₀ κ : ℝ) : Prop :=
  0 < κ ∧ 0 ≤ C₀ ∧ ∀ t : ℝ, 0 < t →
    M.prob {ω | |M.contrastStarStage2 j ω| ≤ t} ≤ ENNReal.ofReal (C₀ * t ^ κ)

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- **Corollary 1, Part 2 (`thm:margin_rates_single`)**: under the stage-2 Tsybakov margin
condition with exponent $\kappa > 0$ and constant $C_0 \ge 0$,
$\mathbb{P}(\widehat{d}_j(\mathbf{X}_j) \neq d_j^*(\mathbf{X}_j)) \le
(C_0 + 1) \|\widehat{\Delta}_{j^c \mid j} -
\Delta^*_{j^c \mid j}\|_{L_2(P)}^{\kappa / (\kappa + 1)}$. -/
theorem stage2_misclassification_rate (j : TestId) (Δhat : Ω → ℝ) (C₀ κ : ℝ)
    (hmargin : HasTsybakovMarginStage2 M j C₀ κ)
    (hmem : MemLp (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob)
    (dhat : AdmissiblePolicy M) (hd : dhat.stage2 j = thresholdRuleStage2 j Δhat) :
    (M.prob {ω | dhat.stage2 j ω ≠ M.optRuleStage2 j ω}).toReal ≤
      (C₀ + 1) * (M.l2ErrorStage2 j Δhat) ^ (κ / (κ + 1)) := by
  classical
  rcases hmargin with ⟨hκ, hC₀, htsyb⟩
  let E : Set Ω := {ω | dhat.stage2 j ω ≠ M.optRuleStage2 j ω}
  have hmeas_d : Measurable (dhat.stage2 j) :=
    (dhat.measurable_stage2 j).mono (M.sigmaStage_le j) le_rfl
  have hmeas_opt : Measurable (M.optRuleStage2 j) :=
    (M.measurable_optRuleStage2 j).mono (M.sigmaStage_le j) le_rfl
  have hE : MeasurableSet E := (measurableSet_eq_fun hmeas_d hmeas_opt).compl
  have hmeas_cs : Measurable (M.contrastStarStage2 j) :=
    (M.measurable_contrastStarStage2 j).mono (M.sigmaStage_le j) le_rfl
  have hmeas_ind : Measurable (fun ω ↦ indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω)) :=
    Measurable.ite (hp := hE) measurable_const measurable_const
  have hint_abs : Integrable (fun ω ↦ |Δhat ω - M.contrastStarStage2 j ω|) M.prob :=
    (hmem.integrable (by norm_num)).abs
  have hint_reg : Integrable
      (fun ω ↦ |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω))
      M.prob :=
    hint_abs.mono' ((continuous_abs.measurable.comp hmeas_cs).mul hmeas_ind).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (indReal_nonneg _)), hd,
          optRuleStage2_def]
        exact stage2_pointwise_regret_le j Δhat (M.contrastStarStage2 j) ω)
  have hreg_le := M.stage2_excess_regret_le j Δhat hmem dhat hd
  let r : ℝ := M.l2ErrorStage2 j Δhat
  rcases eq_or_lt_of_le (M.l2ErrorStage2_nonneg j Δhat) with hr0 | hrpos
  · have hzero_set : M.prob {ω | |M.contrastStarStage2 j ω| ≤ 0} = 0 :=
      measure_eq_zero_of_le_ofReal_rpow M.prob hκ hC₀ fun t ht ↦
        (measure_mono fun ω hω ↦ le_trans hω ht.le).trans (htsyb t ht)
    have hae_pos : ∀ᵐ ω ∂M.prob, 0 < |M.contrastStarStage2 j ω| := by
      rw [ae_iff]
      have hcomp : {ω | ¬ 0 < |M.contrastStarStage2 j ω|} =
          {ω | |M.contrastStarStage2 j ω| ≤ 0} := by
        ext ω; simp
      rwa [hcomp]
    have hint_zero :
        ∫ ω, |M.contrastStarStage2 j ω| * indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) ∂M.prob =
          0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (indReal_nonneg _))
      have h0 : M.l2ErrorStage2 j Δhat = 0 := hr0.symm
      linarith
    have hae_zero :
        (fun ω ↦ |M.contrastStarStage2 j ω| *
          indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω)) =ᵐ[M.prob] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ mul_nonneg (abs_nonneg _) (indReal_nonneg _)) hint_reg).mp hint_zero
    have hE_null : M.prob E = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hae_pos hae_zero)
      simp only [E, Set.mem_ofPred_eq] at hω
      have hind1 : indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) = 1 := indReal_pos _ hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_cases hpos : 0 < |M.contrastStarStage2 j ω|
      · exact Or.inr (by simp [hind1, abs_pos.mp hpos])
      · exact Or.inl hpos
    change (M.prob E).toReal ≤ _
    rw [hE_null, ENNReal.toReal_zero]
    have hpow_nn := Real.rpow_nonneg (M.l2ErrorStage2_nonneg j Δhat) (κ / (κ + 1))
    positivity
  · let t : ℝ := r ^ (1 / (κ + 1))
    have ht : 0 < t := Real.rpow_pos_of_pos hrpos _
    let A : Set Ω := {ω | |M.contrastStarStage2 j ω| ≤ t}
    let B : Set Ω := E ∩ {ω | t < |M.contrastStarStage2 j ω|}
    have hB : MeasurableSet B :=
      hE.inter ((continuous_abs.measurable.comp hmeas_cs) measurableSet_Ioi)
    have hsub : E ⊆ A ∪ B := fun ω hω ↦
      if hle : |M.contrastStarStage2 j ω| ≤ t then Or.inl hle else Or.inr ⟨hω, not_le.mp hle⟩
    have hA_bound : (M.prob A).toReal ≤ C₀ * r ^ (κ / (κ + 1)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htsyb t ht)
      rw [ENNReal.toReal_ofReal (mul_nonneg hC₀ (Real.rpow_nonneg ht.le κ))] at h1
      have hpow : t ^ κ = r ^ (κ / (κ + 1)) := by
        dsimp [t]; rw [← Real.rpow_mul hrpos.le, one_div_mul_eq_div]
      rwa [hpow] at h1
    have hB_bound : (M.prob B).toReal ≤ r ^ (κ / (κ + 1)) := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg M.prob hint_reg
        (fun _ ↦ mul_nonneg (abs_nonneg _) (indReal_nonneg _)) hB fun ω hω ↦ by
          have hind1 : indReal (dhat.stage2 j ω ≠ M.optRuleStage2 j ω) = 1 := indReal_pos _ hω.1
          simp only [hind1, mul_one]; exact hω.2.le
      have hdiv : (M.prob B).toReal ≤ r / t := (le_div_iff₀' ht).mpr (hmarkov.trans hreg_le)
      have hpow_div : r / t = r ^ (κ / (κ + 1)) := by
        dsimp [t]
        calc
          r / r ^ (1 / (κ + 1)) = r ^ (1 : ℝ) / r ^ (1 / (κ + 1)) := by rw [Real.rpow_one]
          _ = r ^ (1 - 1 / (κ + 1)) := (Real.rpow_sub hrpos 1 (1 / (κ + 1))).symm
          _ = r ^ (κ / (κ + 1)) := by
            congr 1
            have hne : κ + 1 ≠ 0 := by linarith
            field_simp; ring
      rwa [hpow_div] at hdiv
    have hunion : (M.prob E).toReal ≤ (M.prob A).toReal + (M.prob B).toReal :=
      (ENNReal.toReal_mono (measure_ne_top M.prob _) (measure_mono hsub)).trans
        ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le A B)).trans_eq
          (ENNReal.toReal_add (measure_ne_top M.prob A) (measure_ne_top M.prob B)))
    change (M.prob E).toReal ≤ (C₀ + 1) * r ^ (κ / (κ + 1))
    linarith

/-- Stage-0 margin gap $\Delta_{\mathrm{gap}, 0}(\Delta^*_{1 \mid 0}(\mathbf{X}_0),
\Delta^*_{2 \mid 0}(\mathbf{X}_0))$. -/
noncomputable def stage0MarginGap (ω : Ω) : ℝ :=
  stage0DecisionGap (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)

theorem stage0MarginGap_def (ω : Ω) :
    M.stage0MarginGap ω =
      stage0DecisionGap (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω) := rfl

theorem stage0MarginGap_nonneg (ω : Ω) : 0 ≤ M.stage0MarginGap ω :=
  stage0DecisionGap_nonneg _ _

theorem measurable_stage0MarginGap : Measurable M.stage0MarginGap := by
  classical
  have hm1 : Measurable (M.contrastStarStage1 .test1) :=
    (M.measurable_contrastStarStage1 .test1).mono M.sigma0_le le_rfl
  have hm2 : Measurable (M.contrastStarStage1 .test2) :=
    (M.measurable_contrastStarStage1 .test2).mono M.sigma0_le le_rfl
  have hs1 : MeasurableSet
      {ω | M.contrastStarStage1 .test1 ω < 0 ∧
        M.contrastStarStage1 .test1 ω ≤ M.contrastStarStage1 .test2 ω} :=
    (hm1 measurableSet_Iio).inter (measurableSet_le hm1 hm2)
  have hs2 : MeasurableSet
      {ω | M.contrastStarStage1 .test2 ω < 0 ∧
        M.contrastStarStage1 .test2 ω < M.contrastStarStage1 .test1 ω} :=
    (hm2 measurableSet_Iio).inter (measurableSet_lt hm2 hm1)
  exact Measurable.ite (hp := hs1) (hm1.neg.min (hm2.sub hm1))
    (Measurable.ite (hp := hs2) (hm2.neg.min (hm1.sub hm2)) (hm1.min hm2))

end SequentialTestingModel

/-- **Tsybakov margin condition at stage 0 (Assumption 7, Supplementary S.2)**: there exist
$\kappa > 0$ and $C_0 \ge 0$ such that
$\mathbb{P}(\Delta_{\mathrm{gap}, 0}(\mathbf{X}_0) \le t) \le C_0 t^\kappa$ for all $t > 0$. -/
def HasTsybakovMarginStage0 {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (C₀ κ : ℝ) : Prop :=
  0 < κ ∧ 0 ≤ C₀ ∧ ∀ t : ℝ, 0 < t →
    M.prob {ω | M.stage0MarginGap ω ≤ t} ≤ ENNReal.ofReal (C₀ * t ^ κ)

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- **Corollary 2, first-stage misclassification bound (`coro:margin_costq`)**: under the stage-0
Tsybakov margin condition with exponent $\kappa > 0$ and constant $C_0 \ge 0$,
$\mathbb{P}(\widehat{d}_0(\mathbf{X}_0) \neq d_0^*(\mathbf{X}_0)) \le
(C_0 + 2)\bigl(r_{n, 1 \mid 0}^{\kappa / (\kappa + 1)} +
r_{n, 2 \mid 0}^{\kappa / (\kappa + 1)}\bigr)$. -/
theorem stage0_misclassification_rate (Δhat₀₁ Δhat₀₂ : Ω → ℝ) (C₀ κ : ℝ)
    (hmargin : HasTsybakovMarginStage0 M C₀ κ)
    (hmem₀₁ : MemLp (fun ω ↦ Δhat₀₁ ω - M.contrastStarStage1 .test1 ω) 2 M.prob)
    (hmem₀₂ : MemLp (fun ω ↦ Δhat₀₂ ω - M.contrastStarStage1 .test2 ω) 2 M.prob)
    (dhat : AdmissiblePolicy M) (hd : dhat.d₀ = thresholdRuleStage0 Δhat₀₁ Δhat₀₂) :
    (M.prob {ω | dhat.d₀ ω ≠ M.optRuleStage0 ω}).toReal ≤
      (C₀ + 2) * ((M.l2ErrorStage1 .test1 Δhat₀₁) ^ (κ / (κ + 1)) +
        (M.l2ErrorStage1 .test2 Δhat₀₂) ^ (κ / (κ + 1))) := by
  classical
  rcases hmargin with ⟨hκ, hC₀, htsyb⟩
  let E : Set Ω := {ω | dhat.d₀ ω ≠ M.optRuleStage0 ω}
  have hmeas_d : Measurable dhat.d₀ := dhat.measurable_d₀.mono M.sigma0_le le_rfl
  have hmeas_opt : Measurable M.optRuleStage0 := M.measurable_optRuleStage0.mono M.sigma0_le le_rfl
  have hE : MeasurableSet E := (measurableSet_eq_fun hmeas_d hmeas_opt).compl
  have hmeas_ind : Measurable (fun ω ↦ indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω)) :=
    Measurable.ite (hp := hE) measurable_const measurable_const
  have hint_abs01 : Integrable (fun ω ↦ |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω|) M.prob :=
    (hmem₀₁.integrable (by norm_num)).abs
  have hint_abs02 : Integrable (fun ω ↦ |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) M.prob :=
    (hmem₀₂.integrable (by norm_num)).abs
  have hint_abs : Integrable
      (fun ω ↦ 2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
        |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|)) M.prob :=
    (hint_abs01.add hint_abs02).const_mul 2
  have hpoint : ∀ ω,
      M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) ≤
        2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
          |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) := fun ω ↦ by
    rw [stage0MarginGap_def, hd, optRuleStage0_def]
    exact stage0_pointwise_regret_le Δhat₀₁ Δhat₀₂
      (M.contrastStarStage1 .test1) (M.contrastStarStage1 .test2) ω
  have hint_reg : Integrable
      (fun ω ↦ M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω)) M.prob :=
    hint_abs.mono' (M.measurable_stage0MarginGap.mul hmeas_ind).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (M.stage0MarginGap_nonneg ω) (indReal_nonneg _))]
        exact hpoint ω)
  let r₁ : ℝ := M.l2ErrorStage1 .test1 Δhat₀₁
  let r₂ : ℝ := M.l2ErrorStage1 .test2 Δhat₀₂
  let r : ℝ := r₁ + r₂
  have hr_nonneg : 0 ≤ r := add_nonneg (M.l2ErrorStage1_nonneg .test1 Δhat₀₁)
    (M.l2ErrorStage1_nonneg .test2 Δhat₀₂)
  have hreg_le : ∫ ω, M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) ∂M.prob ≤
      2 * r := by
    calc ∫ ω, M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) ∂M.prob
        ≤ ∫ ω, 2 * (|Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| +
            |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω|) ∂M.prob :=
          integral_mono hint_reg hint_abs hpoint
      _ = 2 * (∫ ω, |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| ∂M.prob +
            ∫ ω, |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω| ∂M.prob) := by
          rw [integral_const_mul, integral_add hint_abs01 hint_abs02]
      _ ≤ 2 * (r₁ + r₂) := by
          have hl01 : ∫ ω, |Δhat₀₁ ω - M.contrastStarStage1 .test1 ω| ∂M.prob ≤ r₁ :=
            integral_abs_le_toReal_eLpNorm_two M.prob hmem₀₁
          have hl02 : ∫ ω, |Δhat₀₂ ω - M.contrastStarStage1 .test2 ω| ∂M.prob ≤ r₂ :=
            integral_abs_le_toReal_eLpNorm_two M.prob hmem₀₂
          linarith
  have hsubadd : r ^ (κ / (κ + 1)) ≤ r₁ ^ (κ / (κ + 1)) + r₂ ^ (κ / (κ + 1)) :=
    rpow_add_le_add_rpow_of_le_one (M.l2ErrorStage1_nonneg .test1 Δhat₀₁)
      (M.l2ErrorStage1_nonneg .test2 Δhat₀₂) (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith))
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
  · have hzero_set : M.prob {ω | M.stage0MarginGap ω ≤ 0} = 0 :=
      measure_eq_zero_of_le_ofReal_rpow M.prob hκ hC₀ fun t ht ↦
        (measure_mono fun ω hω ↦ le_trans hω ht.le).trans (htsyb t ht)
    have hae_pos : ∀ᵐ ω ∂M.prob, 0 < M.stage0MarginGap ω := by
      rw [ae_iff]
      have hcomp : {ω | ¬ 0 < M.stage0MarginGap ω} = {ω | M.stage0MarginGap ω ≤ 0} := by
        ext ω; simp
      rwa [hcomp]
    have hint_zero :
        ∫ ω, M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) ∂M.prob = 0 := by
      refine le_antisymm ?_
        (integral_nonneg fun ω ↦ mul_nonneg (M.stage0MarginGap_nonneg ω) (indReal_nonneg _))
      linarith
    have hae_zero :
        (fun ω ↦ M.stage0MarginGap ω * indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω)) =ᵐ[M.prob] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun ω ↦ mul_nonneg (M.stage0MarginGap_nonneg ω) (indReal_nonneg _)) hint_reg).mp
        hint_zero
    have hE_null : M.prob E = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hae_pos hae_zero)
      simp only [E, Set.mem_ofPred_eq] at hω
      have hind1 : indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) = 1 := indReal_pos _ hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_cases hpos : 0 < M.stage0MarginGap ω
      · exact Or.inr (by simp [hind1, hpos.ne'])
      · exact Or.inl hpos
    change (M.prob E).toReal ≤ _
    rw [hE_null, ENNReal.toReal_zero]
    have hnn1 := Real.rpow_nonneg (M.l2ErrorStage1_nonneg .test1 Δhat₀₁) (κ / (κ + 1))
    have hnn2 := Real.rpow_nonneg (M.l2ErrorStage1_nonneg .test2 Δhat₀₂) (κ / (κ + 1))
    positivity
  · let t : ℝ := r ^ (1 / (κ + 1))
    have ht : 0 < t := Real.rpow_pos_of_pos hrpos _
    let A : Set Ω := {ω | M.stage0MarginGap ω ≤ t}
    let B : Set Ω := E ∩ {ω | t < M.stage0MarginGap ω}
    have hB : MeasurableSet B := hE.inter (M.measurable_stage0MarginGap measurableSet_Ioi)
    have hsub : E ⊆ A ∪ B := fun ω hω ↦
      if hle : M.stage0MarginGap ω ≤ t then Or.inl hle else Or.inr ⟨hω, not_le.mp hle⟩
    have hA_bound : (M.prob A).toReal ≤ C₀ * r ^ (κ / (κ + 1)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htsyb t ht)
      rw [ENNReal.toReal_ofReal (mul_nonneg hC₀ (Real.rpow_nonneg ht.le κ))] at h1
      have hpow : t ^ κ = r ^ (κ / (κ + 1)) := by
        dsimp [t]; rw [← Real.rpow_mul hrpos.le, one_div_mul_eq_div]
      rwa [hpow] at h1
    have hB_bound : (M.prob B).toReal ≤ 2 * r ^ (κ / (κ + 1)) := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg M.prob hint_reg
        (fun ω ↦ mul_nonneg (M.stage0MarginGap_nonneg ω) (indReal_nonneg _)) hB fun ω hω ↦ by
          have hind1 : indReal (dhat.d₀ ω ≠ M.optRuleStage0 ω) = 1 := indReal_pos _ hω.1
          simp only [hind1, mul_one]; exact hω.2.le
      have hdiv : (M.prob B).toReal ≤ (2 * r) / t := (le_div_iff₀' ht).mpr (hmarkov.trans hreg_le)
      have hpow_div : (2 * r) / t = 2 * r ^ (κ / (κ + 1)) := by
        dsimp [t]; rw [mul_div_assoc]; congr 1
        calc
          r / r ^ (1 / (κ + 1)) = r ^ (1 : ℝ) / r ^ (1 / (κ + 1)) := by rw [Real.rpow_one]
          _ = r ^ (1 - 1 / (κ + 1)) := (Real.rpow_sub hrpos 1 (1 / (κ + 1))).symm
          _ = r ^ (κ / (κ + 1)) := by
            congr 1
            have hne : κ + 1 ≠ 0 := by linarith
            field_simp; ring
      rwa [hpow_div] at hdiv
    have hunion : (M.prob E).toReal ≤ (M.prob A).toReal + (M.prob B).toReal :=
      (ENNReal.toReal_mono (measure_ne_top M.prob _) (measure_mono hsub)).trans
        ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le A B)).trans_eq
          (ENNReal.toReal_add (measure_ne_top M.prob A) (measure_ne_top M.prob B)))
    have hstep : (M.prob E).toReal ≤ (C₀ + 2) * r ^ (κ / (κ + 1)) := by linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hsubadd (by linarith))

/-- **Corollary 2, polynomial convergence rates (`coro:margin_costq`)**: if all four stage-wise
$L_2(P)$ contrast estimation errors decay at rate $O_{\mathbb{P}}(n^{-\rho})$ with $\rho > 0$
under Tsybakov margin exponent $\kappa > 0$, then the misclassification probability at every stage
is $O_{\mathbb{P}}(n^{-\rho \kappa / (\kappa + 1)})$ and expected regret is
$O_{\mathbb{P}}(n^{-\rho})$. -/
theorem asymptotic_convergence_rates {Ω_data : Type*} [MeasurableSpace Ω_data]
    (P_data : Measure Ω_data)
    (Δhat₀₁ Δhat₀₂ Δhat₂₁ Δhat₁₂ : ℕ → Ω_data → Ω → ℝ)
    (h₀₁ : ∀ n ω, Measurable[M.sigma0] (Δhat₀₁ n ω))
    (h₀₂ : ∀ n ω, Measurable[M.sigma0] (Δhat₀₂ n ω))
    (h₂₁ : ∀ n ω, Measurable[M.sigma1] (Δhat₂₁ n ω))
    (h₁₂ : ∀ n ω, Measurable[M.sigma2] (Δhat₁₂ n ω))
    (hmem₀₁ : ∀ n ω, MemLp (fun ω' ↦ Δhat₀₁ n ω ω' - M.contrastStarStage1 .test1 ω') 2 M.prob)
    (hmem₀₂ : ∀ n ω, MemLp (fun ω' ↦ Δhat₀₂ n ω ω' - M.contrastStarStage1 .test2 ω') 2 M.prob)
    (hmem₂₁ : ∀ n ω, MemLp (fun ω' ↦ Δhat₂₁ n ω ω' - M.contrastStarStage2 .test1 ω') 2 M.prob)
    (hmem₁₂ : ∀ n ω, MemLp (fun ω' ↦ Δhat₁₂ n ω ω' - M.contrastStarStage2 .test2 ω') 2 M.prob)
    {ρ C₀ C₂₁ C₁₂ κ : ℝ} (hρ : 0 < ρ)
    (hm₀ : HasTsybakovMarginStage0 M C₀ κ)
    (hm₂₁ : HasTsybakovMarginStage2 M .test1 C₂₁ κ)
    (hm₁₂ : HasTsybakovMarginStage2 M .test2 C₁₂ κ)
    (hr₀₁ : IsBigOProb P_data (fun n ω ↦ M.l2ErrorStage1 .test1 (Δhat₀₁ n ω))
      (fun n _ ↦ (n : ℝ) ^ (-ρ)))
    (hr₀₂ : IsBigOProb P_data (fun n ω ↦ M.l2ErrorStage1 .test2 (Δhat₀₂ n ω))
      (fun n _ ↦ (n : ℝ) ^ (-ρ)))
    (hr₂₁ : IsBigOProb P_data (fun n ω ↦ M.l2ErrorStage2 .test1 (Δhat₂₁ n ω))
      (fun n _ ↦ (n : ℝ) ^ (-ρ)))
    (hr₁₂ : IsBigOProb P_data (fun n ω ↦ M.l2ErrorStage2 .test2 (Δhat₁₂ n ω))
      (fun n _ ↦ (n : ℝ) ^ (-ρ))) :
    let dhat : ℕ → Ω_data → AdmissiblePolicy M := fun n ω ↦
      M.estimatedPolicy (Δhat₀₁ n ω) (Δhat₀₂ n ω) (Δhat₂₁ n ω) (Δhat₁₂ n ω)
        (h₀₁ n ω) (h₀₂ n ω) (h₂₁ n ω) (h₁₂ n ω)
    (∀ j : TestId, IsBigOProb P_data
      (fun n ω ↦ (M.prob {ω' | (dhat n ω).stage2 j ω' ≠ M.optRuleStage2 j ω'}).toReal)
      (fun n _ ↦ (n : ℝ) ^ (-ρ * κ / (κ + 1)))) ∧
    IsBigOProb P_data
      (fun n ω ↦ (M.prob {ω' | (dhat n ω).d₀ ω' ≠ M.optRuleStage0 ω'}).toReal)
      (fun n _ ↦ (n : ℝ) ^ (-ρ * κ / (κ + 1))) ∧
    IsBigOProb P_data
      (fun n ω ↦ M.expectedRegret (dhat n ω))
      (fun n _ ↦ (n : ℝ) ^ (-ρ)) := by
  intro dhat
  have _ := hρ
  have hκ : 0 < κ := hm₀.1
  have hα : 0 < κ / (κ + 1) := by positivity
  have hrate_eq : ∀ (n : ℕ) (_ : Ω_data),
      ((n : ℝ) ^ (-ρ)) ^ (κ / (κ + 1)) = (n : ℝ) ^ (-ρ * κ / (κ + 1)) := fun n _ ↦ by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_assoc]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · cases j with
    | test1 =>
      have hpow := IsBigOProb.rpow (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
        (fun n ω ↦ M.l2ErrorStage2_nonneg .test1 (Δhat₂₁ n ω)) hα hr₂₁
      refine IsBigOProb.congr_rate hrate_eq ?_
      exact IsBigOProb.of_bound (by linarith [hm₂₁.2.1])
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (fun n ω ↦ M.stage2_misclassification_rate .test1 (Δhat₂₁ n ω) C₂₁ κ hm₂₁
          (hmem₂₁ n ω) (dhat n ω) rfl)
        hpow
    | test2 =>
      have hpow := IsBigOProb.rpow (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
        (fun n ω ↦ M.l2ErrorStage2_nonneg .test2 (Δhat₁₂ n ω)) hα hr₁₂
      refine IsBigOProb.congr_rate hrate_eq ?_
      exact IsBigOProb.of_bound (by linarith [hm₁₂.2.1])
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (fun n ω ↦ M.stage2_misclassification_rate .test2 (Δhat₁₂ n ω) C₁₂ κ hm₁₂
          (hmem₁₂ n ω) (dhat n ω) rfl)
        hpow
  · have hpow1 := IsBigOProb.rpow (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
      (fun n ω ↦ M.l2ErrorStage1_nonneg .test1 (Δhat₀₁ n ω)) hα hr₀₁
    have hpow2 := IsBigOProb.rpow (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
      (fun n ω ↦ M.l2ErrorStage1_nonneg .test2 (Δhat₀₂ n ω)) hα hr₀₂
    have hpow_nn : ∀ (n : ℕ) (_ : Ω_data), 0 ≤ ((n : ℝ) ^ (-ρ)) ^ (κ / (κ + 1)) := fun n _ ↦
      Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ)) _
    have hsum := IsBigOProb.add hpow_nn hpow1 hpow2
    refine IsBigOProb.congr_rate hrate_eq ?_
    exact IsBigOProb.of_bound (by linarith [hm₀.2.1])
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun n ω ↦ M.stage0_misclassification_rate (Δhat₀₁ n ω) (Δhat₀₂ n ω) C₀ κ hm₀
        (hmem₀₁ n ω) (hmem₀₂ n ω) (dhat n ω) rfl)
      hsum
  · have hr_sum := IsBigOProb.add (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
      (IsBigOProb.add (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ))
        (IsBigOProb.add (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-ρ)) hr₀₁ hr₀₂)
        hr₂₁)
      hr₁₂
    exact IsBigOProb.of_bound zero_lt_two
      (fun n ω ↦ M.expectedRegret_nonneg (dhat n ω))
      (fun n ω ↦ M.expected_regret_bound (Δhat₀₁ n ω) (Δhat₀₂ n ω) (Δhat₂₁ n ω) (Δhat₁₂ n ω)
        (h₀₁ n ω) (h₀₂ n ω) (h₂₁ n ω) (h₁₂ n ω)
        (hmem₀₁ n ω) (hmem₀₂ n ω) (hmem₂₁ n ω) (hmem₁₂ n ω))
      hr_sum

end SequentialTestingModel

end

end Papers.arxiv_2604_11165
