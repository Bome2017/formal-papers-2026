module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selma Benouadah, Mojtaba Vaezi, Ruizhan
   Shen, Hamid Jafarkhani, "End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading
   Channels", arXiv:2602.13446 (v1), https://arxiv.org/abs/2602.13446. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13446.QpskNomaSer

import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Variance Gap and Counterexamples for Rayleigh-Faded QPSK–QPSK NOMA SER

This module analyzes the composite symbol error rate formula in Appendix A, Lemma 1, Eq. (8)
(`main.tex:347–365`) of `arXiv:2602.13446v1` under standard Lean axioms.

Under the paper's flat complex Rayleigh fading channel model `y_k = h_k x + n_k` (Eq. (2)),
the same scalar channel gain `h_k` multiplies both the in-phase (I) and quadrature-phase (Q)
components of the superimposed QPSK symbol `x`, so both branches share the common random
channel power `|h_k|² ~ Exp((2 σ_{h_k}²)⁻¹)`. Consequently,
$$
  \bar{P}_{s,k}^{\mathrm{exact}}
  = \mathbb{E}\!\left[1 - \big(1 - P_{s,k}^I(|h_k|^2)\big)^2\right]
  = 2\bar{P}_{s,k}^I - \mathbb{E}\!\left[\big(P_{s,k}^I(|h_k|^2)\big)^2\right]
  = 1 - \big(1 - \bar{P}_{s,k}^I\big)^2 - \mathrm{Var}\!\left(P_{s,k}^I(|h_k|^2)\right),
$$
whereas Eq. (8) writes $\bar{P}_{s,k} = 1 - (1 - \bar{P}_{s,k}^I)^2$, omitting the
strictly positive variance term $\mathrm{Var}(P_{s,k}^I(|h_k|^2)) > 0$.

## Main declarations

* `Papers.arxiv_2602_13446.exactAvgSer1_lt_qpskCompositeSer_avgInPhase` and
  `Papers.arxiv_2602_13446.exactAvgSer2_lt_qpskCompositeSer_avgInPhase`: universal strict
  inequality showing that for every non-degenerate parameter choice (`0 < σ_{h_k}`, `0 < α`,
  `0 < P`, `σ_k ≠ 0`), the true average SER over flat Rayleigh fading is strictly smaller than
  `1 - (1 - \bar{P}_{s,k}^I)²`.
* `Papers.arxiv_2602_13446.counterexample_lemma1_eq_ps_avg_c_ue1` and
  `Papers.arxiv_2602_13446.counterexample_lemma1_eq_ps_avg_c_ue2`: explicit concrete Rayleigh
  fading counterexamples on `(gaussianReal 0 1).prod (gaussianReal 0 1)` with `σ_{h₁} = 1`,
  `σ_{h₂} = 2`, `P = 2`, `σ₁ = σ₂ = 1`, and `α = 7 / 10`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13446

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Positive Variance Under Exponential Fading -/

private lemma variance_pos_expMeasure {r M : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M)
    (hne : f 1 ≠ f 2) :
    0 < ∫ y, (f y - ∫ z, f z ∂expMeasure r) ^ 2 ∂expMeasure r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  set m : ℝ := ∫ z, f z ∂expMeasure r
  let g : ℝ → ℝ := fun y ↦ (f y - m) ^ 2
  have hg_cont : Continuous g := (hf_cont.sub continuous_const).pow 2
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ sq_nonneg _
  have hm_nonneg : 0 ≤ m := integral_nonneg hf_nonneg
  have hm_le : m ≤ M := by
    calc
      m ≤ ∫ _, M ∂expMeasure r :=
        integral_mono ((integrable_const M).mono' hf_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hf_nonneg y)]; exact hf_le y))
          (integrable_const M) hf_le
      _ = M := by simp
  have hg_le : ∀ y, g y ≤ M ^ 2 := fun y ↦ by
    dsimp only [g]
    nlinarith [hf_nonneg y, hf_le y, hm_nonneg, hm_le]
  have hg_int : Integrable g (expMeasure r) :=
    (integrable_const (M ^ 2)).mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg y)]; exact hg_le y)
  have hnonneg : 0 ≤ ∫ y, g y ∂expMeasure r := integral_nonneg hg_nonneg
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  symm at hzero
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at hzero
  let h : ℝ → ℝ := fun y ↦ (r * Real.exp (-(r * y))) * g y
  have hh_cont : Continuous h :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
      hg_cont
  have hh_nonneg : ∀ y, 0 ≤ h y := fun y ↦ by
    dsimp only [h]; exact mul_nonneg (by positivity) (hg_nonneg y)
  have hh_int : IntegrableOn h (Set.Ioi 0) volume := by
    have hint := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr g).mp hg_int
    simpa only [smul_eq_mul, h] using hint
  have hzero' : ∫ y in Set.Ioi 0, h y = 0 := by
    simpa only [smul_eq_mul, h] using hzero
  rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ hh_nonneg y) hh_int]
    at hzero'
  have hae_null : volume ({y | h y ≠ 0} ∩ Set.Ioi (0 : ℝ)) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi]
    exact ae_iff.mp hzero'
  have hopen : IsOpen ({y | h y ≠ 0} ∩ Set.Ioi (0 : ℝ)) :=
    (isOpen_ne.preimage hh_cont).inter isOpen_Ioi
  have hempty : {y | h y ≠ 0} ∩ Set.Ioi (0 : ℝ) = ∅ :=
    hopen.measure_zero_iff_eq_empty.mp hae_null
  have h_eq_zero_of_pos : ∀ y : ℝ, 0 < y → f y = m := fun y hy ↦ by
    have hnot : y ∉ {z | h z ≠ 0} ∩ Set.Ioi (0 : ℝ) := by rw [hempty]; exact Set.notMem_empty y
    have hhy : h y = 0 := by
      by_contra hne0
      exact hnot ⟨hne0, hy⟩
    have hexp_pos : 0 < r * Real.exp (-(r * y)) := by positivity
    have hgy : g y = 0 := (mul_eq_zero.mp hhy).resolve_left hexp_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hgy)
  exact hne ((h_eq_zero_of_pos 1 zero_lt_one).trans (h_eq_zero_of_pos 2 zero_lt_two).symm)

private lemma mean_sq_lt_integral_sq_expMeasure {r M : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M)
    (hne : f 1 ≠ f 2) :
    (∫ z, f z ∂expMeasure r) ^ 2 < ∫ y, f y ^ 2 ∂expMeasure r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  set m : ℝ := ∫ z, f z ∂expMeasure r
  have hf_int : Integrable f (expMeasure r) :=
    (integrable_const M).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hf_nonneg y)]; exact hf_le y)
  have hf2_int : Integrable (fun y ↦ f y ^ 2) (expMeasure r) :=
    (integrable_const (M ^ 2)).mono' (hf_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hf_nonneg y, hf_le y])
  have hvar := variance_pos_expMeasure hr hf_cont hf_nonneg hf_le hne
  have hident : (fun y ↦ (f y - m) ^ 2) = fun y ↦ (f y ^ 2 - (2 * m) * f y) + m ^ 2 := by
    ext y; ring
  have hsub_int : Integrable (fun y ↦ f y ^ 2 - (2 * m) * f y) (expMeasure r) :=
    hf2_int.sub (hf_int.const_mul (2 * m))
  rw [hident, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul] at hvar
  simp only [m, integral_const, probReal_univ, one_smul] at hvar ⊢
  linarith

/-! ### Strict Monotonicity of Instantaneous In-Phase SERs at `y = 1` vs `y = 2` -/

private lemma awgnInPhaseSer1_one_ne_two {α P σ₁ : ℝ}
    (hα : 0 < α) (hP : 0 < P) (hσ₁ : σ₁ ≠ 0) :
    awgnInPhaseSer1 α P σ₁ 1 ≠ awgnInPhaseSer1 α P σ₁ 2 := by
  have ha₁ : 0 < snrScale11 α P σ₁ := snrScale11_pos hα hP hσ₁
  have ha₂ : 0 ≤ snrScale12 α P σ₁ := snrScale12_nonneg hP.le α σ₁
  have hlt1 : Real.sqrt (instXi11 α P σ₁ 1) < Real.sqrt (instXi11 α P σ₁ 2) := by
    rw [instXi11_apply, instXi11_apply]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hle2 : Real.sqrt (instXi12 α P σ₁ 1) ≤ Real.sqrt (instXi12 α P σ₁ 2) := by
    rw [instXi12_apply, instXi12_apply]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hq1 : gaussianQ (Real.sqrt (instXi11 α P σ₁ 2)) <
      gaussianQ (Real.sqrt (instXi11 α P σ₁ 1)) := strictAnti_gaussianQ hlt1
  have hq2 : gaussianQ (Real.sqrt (instXi12 α P σ₁ 2)) ≤
      gaussianQ (Real.sqrt (instXi12 α P σ₁ 1)) := antitone_gaussianQ hle2
  rw [awgnInPhaseSer1_apply, awgnInPhaseSer1_apply]
  linarith

private lemma awgnInPhaseSer2_one_ne_two {α P σ₂ : ℝ}
    (hα : 0 < α) (hP : 0 < P) (hσ₂ : σ₂ ≠ 0) :
    awgnInPhaseSer2 α P σ₂ 1 ≠ awgnInPhaseSer2 α P σ₂ 2 := by
  have ha₁ : 0 < snrScale21 α P σ₂ := snrScale21_pos hα hP hσ₂
  have ha₂ : 0 ≤ snrScale22 α P σ₂ := snrScale22_nonneg hP.le α σ₂
  have hlt1 : Real.sqrt (instXi21 α P σ₂ 1) < Real.sqrt (instXi21 α P σ₂ 2) := by
    rw [instXi21_apply, instXi21_apply]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hle2 : Real.sqrt (instXi22 α P σ₂ 1) ≤ Real.sqrt (instXi22 α P σ₂ 2) := by
    rw [instXi22_apply, instXi22_apply]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hq1 : gaussianQ (Real.sqrt (instXi21 α P σ₂ 2)) <
      gaussianQ (Real.sqrt (instXi21 α P σ₂ 1)) := strictAnti_gaussianQ hlt1
  have hq2 : gaussianQ (Real.sqrt (instXi22 α P σ₂ 2)) ≤
      gaussianQ (Real.sqrt (instXi22 α P σ₂ 1)) := antitone_gaussianQ hle2
  rw [awgnInPhaseSer2_apply, awgnInPhaseSer2_apply]
  linarith

/-! ### Universal Strict Inequality Disproving Eq. (8) Under Flat Rayleigh Fading -/

/-- Universal strict variance-gap inequality for UE1: for every non-degenerate Rayleigh fading
channel `h₁` (`0 < σ_{h₁}`, `0 < α`, `0 < P`, `σ₁ ≠ 0`), the true average SER over flat Rayleigh
fading is strictly smaller than the product formula `1 - (1 - \bar{P}_{s,1}^I)²` in Eq. (8). -/
theorem exactAvgSer1_lt_qpskCompositeSer_avgInPhase {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {h₁ : Ω → ℂ} {σ_h₁ α P σ₁ : ℝ}
    (hσh : 0 < σ_h₁) (hα : 0 < α) (hP : 0 < P) (hσ₁ : σ₁ ≠ 0)
    (hindep : IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas) :
    ∫ ω, awgnSer1 α P σ₁ (channelPower (h₁ ω)) ∂P_meas <
      qpskCompositeSer (avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁)) := by
  have hr : 0 < (2 * σ_h₁ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  have hmeas : Measurable (awgnSer1 α P σ₁) := by
    rw [show awgnSer1 α P σ₁ = fun y ↦ 1 - (1 - awgnInPhaseSer1 α P σ₁ y) ^ 2 by
      ext y; simp]
    exact measurable_const.sub
      ((measurable_const.sub (measurable_awgnInPhaseSer1 α P σ₁)).pow_const 2)
  have hcont : Continuous (awgnInPhaseSer1 α P σ₁) := by
    rw [show awgnInPhaseSer1 α P σ₁ = fun y ↦
        (gaussianQ (Real.sqrt (snrScale11 α P σ₁ * y)) +
          gaussianQ (Real.sqrt (snrScale12 α P σ₁ * y))) / 2 by ext y; simp]
    fun_prop
  have hsq_lt := mean_sq_lt_integral_sq_expMeasure hr hcont
    (awgnInPhaseSer1_nonneg α P σ₁) (awgnInPhaseSer1_le_one α P σ₁)
    (awgnInPhaseSer1_one_ne_two hα hP hσ₁)
  rw [integral_awgnInPhaseSer1_expMeasure hσh hP.le] at hsq_lt
  rw [← integral_map hlaw.aemeasurable hmeas.aestronglyMeasurable, hlaw.map_eq,
    integral_awgnSer1_expMeasure_eq_two_mul_sub_sq hσh hP.le, qpskCompositeSer_eq_two_mul_sub_sq]
  linarith

/-- Universal strict variance-gap inequality for UE2: for every non-degenerate Rayleigh fading
channel `h₂` (`0 < σ_{h₂}`, `0 < α`, `0 < P`, `σ₂ ≠ 0`), the true average SER over flat Rayleigh
fading is strictly smaller than the product formula `1 - (1 - \bar{P}_{s,2}^I)²` in Eq. (8). -/
theorem exactAvgSer2_lt_qpskCompositeSer_avgInPhase {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {h₂ : Ω → ℂ} {σ_h₂ α P σ₂ : ℝ}
    (hσh : 0 < σ_h₂) (hα : 0 < α) (hP : 0 < P) (hσ₂ : σ₂ ≠ 0)
    (hindep : IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas) :
    ∫ ω, awgnSer2 α P σ₂ (channelPower (h₂ ω)) ∂P_meas <
      qpskCompositeSer (avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂)) := by
  have hr : 0 < (2 * σ_h₂ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  have hmeas : Measurable (awgnSer2 α P σ₂) := by
    rw [show awgnSer2 α P σ₂ = fun y ↦ 1 - (1 - awgnInPhaseSer2 α P σ₂ y) ^ 2 by
      ext y; simp]
    exact measurable_const.sub
      ((measurable_const.sub (measurable_awgnInPhaseSer2 α P σ₂)).pow_const 2)
  have hcont : Continuous (awgnInPhaseSer2 α P σ₂) := by
    rw [show awgnInPhaseSer2 α P σ₂ = fun y ↦
        gaussianQ (Real.sqrt (snrScale21 α P σ₂ * y)) +
          gaussianQ (Real.sqrt (snrScale22 α P σ₂ * y)) / 2 by ext y; simp]
    fun_prop
  have hsq_lt := mean_sq_lt_integral_sq_expMeasure hr hcont
    (awgnInPhaseSer2_nonneg α P σ₂) (awgnInPhaseSer2_le_two α P σ₂)
    (awgnInPhaseSer2_one_ne_two hα hP hσ₂)
  rw [integral_awgnInPhaseSer2_expMeasure hσh hα.le hP.le] at hsq_lt
  rw [← integral_map hlaw.aemeasurable hmeas.aestronglyMeasurable, hlaw.map_eq,
    integral_awgnSer2_expMeasure_eq_two_mul_sub_sq hσh hα.le hP.le,
    qpskCompositeSer_eq_two_mul_sub_sq]
  linarith

/-! ### Concrete Counterexamples on Canonical Rayleigh Fading Channels -/

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t by ext ⟨x, y⟩; simp,
    show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    show Prod.snd ⁻¹' t = Set.univ ×ˢ t by ext ⟨x, y⟩; simp]
  simp [Measure.prod_prod]

/-- Concrete counterexample for UE1 at the paper's benchmark parameters (`σ_{h₁} = 1`, `P = 2`,
`σ₁ = 1`, `α = 7 / 10`) on the canonical product Gaussian probability space
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem counterexample_lemma1_eq_ps_avg_c_ue1 :
    let P_meas : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let h₁ : ℝ × ℝ → ℂ := fun ω ↦ ⟨ω.1, ω.2⟩
    let α : ℝ := 7 / 10
    let P : ℝ := 2
    let σ₁ : ℝ := 1
    let σ_h₁ : ℝ := 1
    IsProbabilityMeasure P_meas ∧
      IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas ∧
      HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas ∧
      HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas ∧
      ∫ ω, awgnSer1 α P σ₁ (channelPower (h₁ ω)) ∂P_meas ≠
        qpskCompositeSer (avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁)) := by
  intro P_meas h₁ α P σ₁ σ_h₁
  have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := inferInstance
  have hprob : IsProbabilityMeasure P_meas := inferInstance
  have hindep : IndepFun (fun ω : ℝ × ℝ ↦ (h₁ ω).re) (fun ω : ℝ × ℝ ↦ (h₁ ω).im) P_meas :=
    indepFun_prod_fst_snd (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) 1)
  have hv1 : (⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩ : ℝ≥0) = 1 := Subtype.ext (by norm_num [σ_h₁])
  have hre : HasLaw (fun ω : ℝ × ℝ ↦ (h₁ ω).re)
      (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [show P_meas.map (fun ω : ℝ × ℝ ↦ (h₁ ω).re) = gaussianReal 0 1 by
      simp only [h₁, P_meas, Measure.map_fst_prod, measure_univ, one_smul], hv1]
    rfl
  have him : HasLaw (fun ω : ℝ × ℝ ↦ (h₁ ω).im)
      (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [show P_meas.map (fun ω : ℝ × ℝ ↦ (h₁ ω).im) = gaussianReal 0 1 by
      simp only [h₁, P_meas, Measure.map_snd_prod, measure_univ, one_smul], hv1]
    rfl
  refine ⟨hprob, hindep, hre, him, ?_⟩
  exact (exactAvgSer1_lt_qpskCompositeSer_avgInPhase (by norm_num [σ_h₁]) (by norm_num [α])
    (by norm_num [P]) (by norm_num [σ₁]) hindep hre him).ne

/-- Concrete counterexample for UE2 at the paper's benchmark parameters (`σ_{h₂} = 2`, `P = 2`,
`σ₂ = 1`, `α = 7 / 10`) on the canonical product Gaussian probability space
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem counterexample_lemma1_eq_ps_avg_c_ue2 :
    let P_meas : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let h₂ : ℝ × ℝ → ℂ := fun ω ↦ ⟨2 * ω.1, 2 * ω.2⟩
    let α : ℝ := 7 / 10
    let P : ℝ := 2
    let σ₂ : ℝ := 1
    let σ_h₂ : ℝ := 2
    IsProbabilityMeasure P_meas ∧
      IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas ∧
      HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas ∧
      HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas ∧
      ∫ ω, awgnSer2 α P σ₂ (channelPower (h₂ ω)) ∂P_meas ≠
        qpskCompositeSer (avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂)) := by
  intro P_meas h₂ α P σ₂ σ_h₂
  have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := inferInstance
  have hprob : IsProbabilityMeasure P_meas := inferInstance
  have hindep0 : IndepFun (fun ω : ℝ × ℝ ↦ ω.1) (fun ω : ℝ × ℝ ↦ ω.2) P_meas :=
    indepFun_prod_fst_snd (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) 1)
  have hindep : IndepFun (fun ω : ℝ × ℝ ↦ (h₂ ω).re) (fun ω : ℝ × ℝ ↦ (h₂ ω).im) P_meas :=
    hindep0.comp (measurable_const_mul (2 : ℝ)) (measurable_const_mul (2 : ℝ))
  have hfst : HasLaw (fun ω : ℝ × ℝ ↦ ω.1) (gaussianReal 0 1) P_meas :=
    ⟨measurable_fst.aemeasurable, by
      simp only [P_meas, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 1) P_meas :=
    ⟨measurable_snd.aemeasurable, by
      simp only [P_meas, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hre : HasLaw (fun ω : ℝ × ℝ ↦ (h₂ ω).re)
      (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas := by
    have hmul := gaussianReal_const_mul hfst (2 : ℝ)
    refine ⟨hmul.aemeasurable, ?_⟩
    rw [hmul.map_eq]
    congr 1
    · norm_num
    · exact Subtype.ext (by norm_num [σ_h₂])
  have him : HasLaw (fun ω : ℝ × ℝ ↦ (h₂ ω).im)
      (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas := by
    have hmul := gaussianReal_const_mul hsnd (2 : ℝ)
    refine ⟨hmul.aemeasurable, ?_⟩
    rw [hmul.map_eq]
    congr 1
    · norm_num
    · exact Subtype.ext (by norm_num [σ_h₂])
  refine ⟨hprob, hindep, hre, him, ?_⟩
  exact (exactAvgSer2_lt_qpskCompositeSer_avgInPhase (by norm_num [σ_h₂]) (by norm_num [α])
    (by norm_num [P]) (by norm_num [σ₂]) hindep hre him).ne

end Papers.arxiv_2602_13446

end
