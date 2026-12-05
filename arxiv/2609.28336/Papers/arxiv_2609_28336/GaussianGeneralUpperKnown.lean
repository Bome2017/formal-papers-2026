module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.DkwMissing
import Papers.arxiv_2609_28336.ExtremeValues
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Generalised Gaussian Scheffé–Tukey Intervals and Known-Scale Upper Bounds

This module formalizes the generalised Gaussian Scheffé–Tukey confidence intervals and the
known-$(\sigma, \epsilon_1, \epsilon_2)$ adaptive upper bounds from Section 2.2.2 and Appendix
C.1.1 of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `qGST`, `ciGST`, `qGeneral3`, `ciGeneral3`: generalised Gaussian Scheffé–Tukey intervals
  (`eq:GST`, `eq:gaussian-general-CI-a`).
- `cGeneral`, `cUnivGeneral`, `tGeneral`, `prop_all_param_known_2_a`,
  `ciGeneral3_mem_ciClassGaussian`, `prop_all_param_known_2_b_explicit`, `prop_all_param_known_2_b`:
  simultaneous coverage and adaptive minimax length upper bound for known
  $(\sigma, \epsilon_1, \epsilon_2)$ (`prop:all-param-known-2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Shared Measure, `EReal`, and Analytic Helpers -/

section Helpers

lemma ofReal_one_sub_le_measure_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} {β : ℝ} (hβ0 : 0 ≤ β)
    (h : μ Sᶜ ≤ ENNReal.ofReal β) : ENNReal.ofReal (1 - β) ≤ μ S := by
  by_cases hβ1 : β ≤ 1
  · refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := β))).mp ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ1) hβ0, sub_add_cancel, ENNReal.ofReal_one,
      ← measure_univ (μ := μ), ← Set.union_compl_self S]
    exact (measure_union_le S Sᶜ).trans (add_le_add_right h _)
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le

lemma compl_union_ofReal_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S A B : Set Ω} {a b c : ℝ} (hsub : S ⊆ A ∪ B) (hA : μ A ≤ ENNReal.ofReal a)
    (hB : μ B ≤ ENNReal.ofReal b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ c) :
    μ S ≤ ENNReal.ofReal c :=
  (measure_mono hsub).trans ((measure_union_le A B).trans ((add_le_add hA hB).trans
    ((ENNReal.ofReal_add ha hb).symm ▸ ENNReal.ofReal_le_ofReal hab)))

private lemma union4_ofReal_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S A B C D : Set Ω} {a : ℝ} (ha : 0 ≤ a) (hsub : S ⊆ (A ∪ B) ∪ (C ∪ D))
    (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal a)
    (hC : μ C ≤ ENNReal.ofReal a) (hD : μ D ≤ ENNReal.ofReal a) :
    μ S ≤ ENNReal.ofReal (4 * a) :=
  compl_union_ofReal_le μ hsub
    (compl_union_ofReal_le μ Set.Subset.rfl hA hB ha ha (c := 2 * a) (by linarith))
    (compl_union_ofReal_le μ Set.Subset.rfl hC hD ha ha (c := 2 * a) (by linarith))
    (by positivity) (by positivity) (by linarith)

lemma exists_coe_QnMinus_QnPlus {n : ℕ} {z : Fin n → RStar}
    (hobs : (obsSet z).Nonempty) (p : ℝ) :
    ∃ qM qP : ℝ, QnMinus z p = (qM : EReal) ∧ QnPlus z p = (qP : EReal) := by
  rw [QnMinus_def, QnPlus_def, Zmax_def, Zmin_def]; simp only [hobs, ↓reduceDIte]
  split_ifs <;> exact ⟨_, _, rfl, rfl⟩

lemma obsSet_nonempty_of_qDiff_le {n : ℕ} {z : Fin n → RStar} {p c B : ℝ}
    (hp : 0 < p) (hle : QnMinus z p - QnPlus z p + (c : EReal) ≤ (B : EReal)) :
    (obsSet z).Nonempty := by
  by_contra hem
  have hp0 : pHat z = 0 := by
    rw [pHat_def, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)]; simp
  have hqm : QnMinus z p = ⊤ := by rw [QnMinus_def, Zmax_def]; simp [hem, hp0, not_le.mpr hp]
  have hqp : QnPlus z p = ⊥ := by rw [QnPlus_def, Zmin_def]; simp [hem, hp0, not_lt.mpr hp.le]
  rw [hqm, hqp] at hle; simp at hle

lemma measurableSet_obsSet_nonempty (n : ℕ) :
    MeasurableSet {z : Fin n → RStar | (obsSet z).Nonempty} := by
  have heq : {z : Fin n → RStar | (obsSet z).Nonempty} =
      ⋃ i : Fin n, (fun z : Fin n → RStar ↦ (z i).isReal) ⁻¹' {true} := by
    ext z; simp [Finset.Nonempty]
  rw [heq]; exact MeasurableSet.iUnion fun i ↦
    (RStar.measurable_isReal.comp (measurable_pi_apply i)) (MeasurableSet.singleton true)

private lemma sub_coe_le_coe_iff (x : EReal) (a b : ℝ) :
    x - (a : EReal) ≤ (b : EReal) ↔ x ≤ ((b + a : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add
  | top => simp

private lemma coe_le_add_coe_iff (x : EReal) (a b : ℝ) :
    (b : EReal) ≤ x + (a : EReal) ↔ ((b - a : ℝ) : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add.symm
  | top => simp

private lemma realisable_normal_bounds {θ σ ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1) {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (1 - ε₁ - ε₂) * (normalDist θ σ).real S ≤ M.real (RStar.ofReal '' S) ∧
      M.real (RStar.ofReal '' S) ≤ (1 - ε₁) * (normalDist θ σ).real S := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have h := (mem_realisableModel_iff_measure (normalDist θ σ) hε₁ hε₂ h12).mp hM |>.2 S hS
  rw [← ofReal_measureReal (μ := M), ← ofReal_measureReal (μ := normalDist θ σ),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)] at h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) measureReal_nonneg)).mp h.2⟩

private lemma realisable_normal_Iic_bounds {θ σ ε₁ ε₂ : ℝ} (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1) {M : Measure RStar}
    (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) (x : ℝ) :
    (1 - ε₁ - ε₂) * gaussianQ (-x) ≤ M.real (RStar.ofReal '' Set.Iic (θ + σ * x)) ∧
      M.real (RStar.ofReal '' Set.Iic (θ + σ * x)) ≤ (1 - ε₁) * gaussianQ (-x) := by
  have h := realisable_normal_bounds hε₁ hε₂ h12 hM (measurableSet_Iic (a := θ + σ * x))
  have hq_eq : cdf (gaussianReal 0 1) x = gaussianQ (-x) := by rw [gaussianQ_eq_cdf_neg, neg_neg]
  rwa [normalDist_real_Iic θ hσ, show (θ + σ * x - θ) / σ = x by field_simp [hσ.ne']; ring,
    gaussianQ_eq_one_sub_cdf, sub_sub_cancel, hq_eq] at h

private lemma realisable_normal_Ioi_bounds {θ σ ε₁ ε₂ : ℝ} (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1) {M : Measure RStar}
    (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) (x : ℝ) :
    (1 - ε₁ - ε₂) * gaussianQ x ≤ M.real (RStar.ofReal '' Set.Ioi (θ + σ * x)) ∧
      M.real (RStar.ofReal '' Set.Ioi (θ + σ * x)) ≤ (1 - ε₁) * gaussianQ x := by
  have h := realisable_normal_bounds hε₁ hε₂ h12 hM (measurableSet_Ioi (a := θ + σ * x))
  rwa [normalDist_real_Ioi θ hσ, show (θ + σ * x - θ) / σ = x by field_simp [hσ.ne']; ring] at h

lemma log_sq_le_four_mul {u : ℝ} (hu : 1 ≤ u) : (Real.log u) ^ 2 ≤ 4 * u := by
  have hlog_ub : Real.log u ≤ 2 * Real.sqrt u := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le hu))
    rw [Real.log_sqrt (zero_le_one.trans hu)] at this; linarith
  exact (pow_le_pow_left₀ (Real.log_nonneg hu) hlog_ub 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hu)]; norm_num)

lemma log_sixteen_div_le_four_logb {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Real.log (16 / β) ≤ 4 * Real.logb 2 (8 / β) ∧ 1 < Real.log (Real.log (16 / β)) := by
  have h8 : (8 : ℝ) ≤ 8 / β := (le_div_iff₀ hβ0).mpr (by linarith)
  have h16_le : 16 / β ≤ (8 / β) ^ 2 := by
    rw [show (16 : ℝ) / β = 2 * (8 / β) by ring, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog1 : Real.log (16 / β) ≤ 2 * Real.log (8 / β) :=
    (Real.log_le_log (by positivity) h16_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog8_pos : 0 < Real.log (8 / β) := Real.log_pos (by linarith)
  have hlogb : Real.log (8 / β) ≤ Real.logb 2 (8 / β) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith
  have h16 : (16 : ℝ) ≤ 16 / β := (le_div_iff₀ hβ0).mpr (by linarith)
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have he_lt : Real.exp 1 < Real.log (16 / β) := by
    have := Real.exp_one_lt_d9; have := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h16]
  refine ⟨by linarith, ?_⟩
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (lt_trans (Real.exp_pos 1) he_lt)]

private lemma inv_one_sub_pow_49_ge {x : ℝ} (hx0 : 1 / 80 ≤ x) (hx1 : x < 1) :
    1 + 18 * x ≤ (1 / Real.sqrt 2) * ((1 - x)⁻¹) ^ 49 := by
  have hinv : 1 + x ≤ (1 - x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
  have h7 : 1 + 7 * x ≤ (1 + x) ^ 7 := by
    have : (1 + x) ^ 7 - (1 + 7 * x) = 21 * x ^ 2 + 35 * x ^ 3 + 35 * x ^ 4 + 21 * x ^ 5 +
        7 * x ^ 6 + x ^ 7 := by ring
    linarith [show 0 ≤ (1 + x) ^ 7 - (1 + 7 * x) by rw [this]; positivity]
  have h49b : 1 + 49 * x + 1029 * x ^ 2 ≤ (1 + 7 * x) ^ 7 := by
    have : (1 + 7 * x) ^ 7 - (1 + 49 * x + 1029 * x ^ 2) = 12005 * x ^ 3 + 84035 * x ^ 4 +
        352947 * x ^ 5 + 823543 * x ^ 6 + 823543 * x ^ 7 := by ring
    linarith [show 0 ≤ (1 + 7 * x) ^ 7 - (1 + 49 * x + 1029 * x ^ 2) by rw [this]; positivity]
  have hsq2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hquad : Real.sqrt 2 * (1 + 18 * x) ≤ 1 + 49 * x + 1029 * x ^ 2 := by nlinarith
  have hpow : (1 + 7 * x) ^ 7 ≤ ((1 - x)⁻¹) ^ 49 :=
    ((pow_le_pow_left₀ (by positivity) h7 7).trans_eq (by ring)).trans
      (pow_le_pow_left₀ (by positivity) hinv 49)
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr two_pos), one_mul]; linarith

private lemma one_add_18_le_mul_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy80 : y ≤ 1 / 80) :
    1 + 18 * y ≤ (1 - y) * (1 + (40 / Real.sqrt (Real.exp 1)) * y) := by
  have hsqe_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hsqe_lt2 : Real.sqrt (Real.exp 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have h40_gt : 20 < 40 / Real.sqrt (Real.exp 1) := (lt_div_iff₀ hsqe_pos).mpr (by linarith)
  have h40_80 : (40 / Real.sqrt (Real.exp 1)) * y ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hy80 (by positivity)).trans ?_
    rw [show (40 / Real.sqrt (Real.exp 1)) * (1 / 80) = 1 / (2 * Real.sqrt (Real.exp 1)) by ring,
      div_le_one (by positivity)]
    linarith [Real.one_le_sqrt.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1)]
  calc 1 + 18 * y ≤ 1 + (40 / Real.sqrt (Real.exp 1) - 1 - (40 / Real.sqrt (Real.exp 1)) * y) * y :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hy0) 1
    _ = (1 - y) * (1 + (40 / Real.sqrt (Real.exp 1)) * y) := by ring

end Helpers

/-! ### 1. Generalised Gaussian Scheffé–Tukey Intervals (`eq:GST`, `eq:gaussian-general-CI-a`) -/

section GSTIntervals

/-- Quantile level $\lambda_1 \{1 - \Phi(t)\} + \sqrt{\lambda_2 \log(4/\beta) / (2n)}$ for the
generalised Gaussian Scheffé–Tukey interval (`eq:GST`). -/
def qGST (n : ℕ) (lam₁ lam₂ β t : ℝ) : ℝ :=
  lam₁ * gaussianQ t + Real.sqrt (lam₂ * Real.log (4 / β) / (2 * n))

lemma qGST_def (n : ℕ) (lam₁ lam₂ β t : ℝ) :
    qGST n lam₁ lam₂ β t = lam₁ * gaussianQ t + Real.sqrt (lam₂ * Real.log (4 / β) / (2 * n)) := by
  unfold qGST; rfl

lemma qGST_nonneg (n : ℕ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ β t : ℝ) :
    0 ≤ qGST n lam₁ lam₂ β t :=
  qGST_def n lam₁ lam₂ β t ▸ add_nonneg (mul_nonneg hlam₁ (gaussianQ_pos t).le) (Real.sqrt_nonneg _)

lemma qGST_pos (n : ℕ) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (lam₂ β t : ℝ) :
    0 < qGST n lam₁ lam₂ β t :=
  qGST_def n lam₁ lam₂ β t ▸
    add_pos_of_pos_of_nonneg (mul_pos hlam₁ (gaussianQ_pos t)) (Real.sqrt_nonneg _)

/-- Generalised Gaussian Scheffé–Tukey confidence interval
$\widehat{\mathrm{CI}}_n^{(\mathrm{GST})}(t; \lambda_1, \lambda_2, \beta, \bar{\sigma})$
(`eq:GST`, Section 2.2.2). -/
def ciGST (n : ℕ) (t lam₁ lam₂ β σBar : ℝ) : ConfidenceInterval n where
  lower z := QnPlus z (max 0 (qGST n lam₁ lam₂ β t)) - ((σBar * t : ℝ) : EReal)
  upper z := if 0 < qGST n lam₁ lam₂ β t then
      QnMinus z (qGST n lam₁ lam₂ β t) + ((σBar * t : ℝ) : EReal) else ⊤
  measurable_lower := (measurable_QnPlus (le_max_left 0 _)).sub measurable_const
  measurable_upper := by
    split_ifs with hq
    · exact (measurable_QnMinus hq).add measurable_const
    · exact measurable_const

lemma ciGST_def (n : ℕ) (t lam₁ lam₂ β σBar : ℝ) :
    (ciGST n t lam₁ lam₂ β σBar).lower =
        (fun z ↦ QnPlus z (max 0 (qGST n lam₁ lam₂ β t)) - ((σBar * t : ℝ) : EReal)) ∧
      (ciGST n t lam₁ lam₂ β σBar).upper = fun z ↦ if 0 < qGST n lam₁ lam₂ β t then
        QnMinus z (qGST n lam₁ lam₂ β t) + ((σBar * t : ℝ) : EReal) else ⊤ := by
  unfold ciGST; exact ⟨rfl, rfl⟩

@[simp] lemma ciGST_lower (n : ℕ) (t lam₁ lam₂ β σBar : ℝ) (z : Fin n → RStar) :
    (ciGST n t lam₁ lam₂ β σBar).lower z =
      QnPlus z (max 0 (qGST n lam₁ lam₂ β t)) - ((σBar * t : ℝ) : EReal) := by
  unfold ciGST; rfl

@[simp] lemma ciGST_upper (n : ℕ) (t lam₁ lam₂ β σBar : ℝ) (z : Fin n → RStar) :
    (ciGST n t lam₁ lam₂ β σBar).upper z = if 0 < qGST n lam₁ lam₂ β t then
      QnMinus z (qGST n lam₁ lam₂ β t) + ((σBar * t : ℝ) : EReal) else ⊤ := by
  unfold ciGST; rfl

lemma ciGST_lower_of_pos (n : ℕ) (t : ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ β σBar : ℝ)
    (z : Fin n → RStar) :
    (ciGST n t lam₁ lam₂ β σBar).lower z =
      QnPlus z (qGST n lam₁ lam₂ β t) - ((σBar * t : ℝ) : EReal) := by
  rw [ciGST_lower, max_eq_right (qGST_nonneg n hlam₁ lam₂ β t)]

lemma ciGST_upper_of_pos (n : ℕ) (t : ℝ) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (lam₂ β σBar : ℝ)
    (z : Fin n → RStar) :
    (ciGST n t lam₁ lam₂ β σBar).upper z =
      QnMinus z (qGST n lam₁ lam₂ β t) + ((σBar * t : ℝ) : EReal) := by
  simp [qGST_pos n hlam₁ lam₂ β t]

/-- Quantile level $(1 - \epsilon_1)\{1 - \Phi(t)\} + 3\sqrt{(1 - \epsilon_1)\log(16/\alpha)/n}$
for $\widehat{\mathrm{CI}}_{n,\sigma,\epsilon_1,\alpha}^{(3)}(t)$ (`eq:gaussian-general-CI-a`). -/
def qGeneral3 (n : ℕ) (ε₁ α t : ℝ) : ℝ :=
  (1 - ε₁) * gaussianQ t + 3 * Real.sqrt ((1 - ε₁) * Real.log (16 / α) / n)

lemma qGeneral3_def (n : ℕ) (ε₁ α t : ℝ) :
    qGeneral3 n ε₁ α t =
      (1 - ε₁) * gaussianQ t + 3 * Real.sqrt ((1 - ε₁) * Real.log (16 / α) / n) := by
  unfold qGeneral3; rfl

lemma qGeneral3_eq_qGST (n : ℕ) (ε₁ α t : ℝ) :
    qGeneral3 n ε₁ α t = qGST n (1 - ε₁) (18 * (1 - ε₁)) (α / 4) t := by
  rw [qGeneral3_def, qGST_def, show (4 : ℝ) / (α / 4) = 16 / α by ring,
    show 18 * (1 - ε₁) * Real.log (16 / α) / (2 * (n : ℝ)) =
      9 * ((1 - ε₁) * Real.log (16 / α) / n) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
    show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma qGeneral3_pos (n : ℕ) {ε₁ : ℝ} (hε₁ : ε₁ < 1) (α t : ℝ) : 0 < qGeneral3 n ε₁ α t :=
  (qGeneral3_eq_qGST n ε₁ α t).symm ▸ qGST_pos n (sub_pos.mpr hε₁) _ _ _

/-- Confidence interval $\widehat{\mathrm{CI}}_{n,\sigma,\epsilon_1,\alpha}^{(3)}(t)$ for known
`σ, ε₁, ε₂` (`eq:gaussian-general-CI-a`). -/
def ciGeneral3 (n : ℕ) (σ ε₁ α t : ℝ) : ConfidenceInterval n where
  lower z := QnPlus z (max 0 (qGeneral3 n ε₁ α t)) - ((σ * t : ℝ) : EReal)
  upper z := if 0 < qGeneral3 n ε₁ α t then
      QnMinus z (qGeneral3 n ε₁ α t) + ((σ * t : ℝ) : EReal) else ⊤
  measurable_lower := (measurable_QnPlus (le_max_left 0 _)).sub measurable_const
  measurable_upper := by
    split_ifs with hq
    · exact (measurable_QnMinus hq).add measurable_const
    · exact measurable_const

lemma ciGeneral3_def (n : ℕ) (σ ε₁ α t : ℝ) :
    (ciGeneral3 n σ ε₁ α t).lower =
        (fun z ↦ QnPlus z (max 0 (qGeneral3 n ε₁ α t)) - ((σ * t : ℝ) : EReal)) ∧
      (ciGeneral3 n σ ε₁ α t).upper = fun z ↦ if 0 < qGeneral3 n ε₁ α t then
        QnMinus z (qGeneral3 n ε₁ α t) + ((σ * t : ℝ) : EReal) else ⊤ := by
  unfold ciGeneral3; exact ⟨rfl, rfl⟩

@[simp] lemma ciGeneral3_lower (n : ℕ) (σ ε₁ α t : ℝ) (z : Fin n → RStar) :
    (ciGeneral3 n σ ε₁ α t).lower z =
      QnPlus z (max 0 (qGeneral3 n ε₁ α t)) - ((σ * t : ℝ) : EReal) := by
  unfold ciGeneral3; rfl

@[simp] lemma ciGeneral3_upper (n : ℕ) (σ ε₁ α t : ℝ) (z : Fin n → RStar) :
    (ciGeneral3 n σ ε₁ α t).upper z = if 0 < qGeneral3 n ε₁ α t then
      QnMinus z (qGeneral3 n ε₁ α t) + ((σ * t : ℝ) : EReal) else ⊤ := by
  unfold ciGeneral3; rfl

lemma ciGeneral3_eq_ciGST (n : ℕ) (σ ε₁ α t : ℝ) :
    ciGeneral3 n σ ε₁ α t = ciGST n t (1 - ε₁) (18 * (1 - ε₁)) (α / 4) σ := by
  have hl : (ciGeneral3 n σ ε₁ α t).lower =
      (ciGST n t (1 - ε₁) (18 * (1 - ε₁)) (α / 4) σ).lower := by ext z; simp [qGeneral3_eq_qGST]
  have hu : (ciGeneral3 n σ ε₁ α t).upper =
      (ciGST n t (1 - ε₁) (18 * (1 - ε₁)) (α / 4) σ).upper := by ext z; simp [qGeneral3_eq_qGST]
  rcases h1 : ciGeneral3 n σ ε₁ α t with ⟨l1, u1, _, _⟩
  rcases h2 : ciGST n t (1 - ε₁) (18 * (1 - ε₁)) (α / 4) σ with ⟨l2, u2, _, _⟩
  rw [h1, h2] at hl hu; cases hl; cases hu; rfl

lemma ciGeneral3_lower_of_lt_one (n : ℕ) (σ : ℝ) {ε₁ : ℝ} (hε₁ : ε₁ < 1) (α t : ℝ)
    (z : Fin n → RStar) :
    (ciGeneral3 n σ ε₁ α t).lower z = QnPlus z (qGeneral3 n ε₁ α t) - ((σ * t : ℝ) : EReal) := by
  rw [ciGeneral3_lower, max_eq_right (qGeneral3_pos n hε₁ α t).le]

lemma ciGeneral3_upper_of_lt_one (n : ℕ) (σ : ℝ) {ε₁ : ℝ} (hε₁ : ε₁ < 1) (α t : ℝ)
    (z : Fin n → RStar) :
    (ciGeneral3 n σ ε₁ α t).upper z = QnMinus z (qGeneral3 n ε₁ α t) + ((σ * t : ℝ) : EReal) := by
  simp [qGeneral3_pos n hε₁ α t]

end GSTIntervals

/-! ### 2. Known `σ, ε₁, ε₂` Upper Bound (`prop:all-param-known-2`, Appendix C.1.1) -/

section KnownSigmaAndEps

/-- Rate constant $C_\alpha \ge 1$ depending only on $\alpha$ in Proposition
`prop:all-param-known-2` and Lemma `lemma:sigma-ub-2`. -/
def cGeneral (α : ℝ) : ℝ := 60000 * max 1 (Real.sqrt (Real.log (48 / α)))

lemma cGeneral_def (α : ℝ) :
    cGeneral α = 60000 * max 1 (Real.sqrt (Real.log (48 / α))) := by
  unfold cGeneral; rfl

lemma one_le_cGeneral {α : ℝ} : 1 ≤ cGeneral α := by
  rw [cGeneral_def]; linarith [le_max_left (1 : ℝ) (Real.sqrt (Real.log (48 / α)))]

private lemma mul_max_le_cGeneral {β k : ℝ} (hk : k ≤ 60000) :
    k * max 1 (Real.sqrt (Real.log (48 / β))) ≤ cGeneral β := by
  rw [cGeneral_def]; nlinarith [le_max_left (1 : ℝ) (Real.sqrt (Real.log (48 / β)))]

/-- Explicit universal sample-size constant $C > 0$ for Appendices C.1.1 and C.2.1. -/
def cUnivGeneral : ℝ := 150000000

lemma cUnivGeneral_def : cUnivGeneral = 150000000 := by unfold cUnivGeneral; rfl

lemma cUnivGeneral_pos : 0 < cUnivGeneral := by rw [cUnivGeneral_def]; norm_num

/-- Threshold choice $t_{n,\epsilon_1,\epsilon_2,\alpha}$ for known $\sigma, \epsilon_1, \epsilon_2$
(`prop:all-param-known-2`(b)). -/
def tGeneral (n : ℕ) (ε₁ ε₂ α : ℝ) : ℝ :=
  Real.sqrt (max 0 ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / α))) / 2))

lemma tGeneral_def (n : ℕ) (ε₁ ε₂ α : ℝ) :
    tGeneral n ε₁ ε₂ α =
      Real.sqrt
        (max 0 ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / α))) / 2)) := by
  unfold tGeneral; rfl

lemma tGeneral_nonneg (n : ℕ) (ε₁ ε₂ α : ℝ) : 0 ≤ tGeneral n ε₁ ε₂ α := by
  rw [tGeneral_def]; exact Real.sqrt_nonneg _

lemma prop_all_param_known_2_a_bad {n : ℕ} (hn : 1 ≤ n) {σ β ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / β) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciGeneral3 n σ ε₁ β t).set z}ᶜ ≤ ENNReal.ofReal β := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  obtain ⟨hlog16, _⟩ := log_sixteen_div_le_four_logb hβ0 hβ1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog16_pos : 0 < Real.log (16 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have h12_dkw : ε₁ + ε₂ ≤ 1 - Real.log (4 / (β / 4)) / n := by
    rw [show (4 : ℝ) / (β / 4) = 16 / β by ring]
    exact h12.trans (sub_le_sub_left (div_le_div_of_nonneg_right hlog16 hn_pos.le) 1)
  have h12_sum : ε₁ + ε₂ ≤ 1 := by linarith [div_pos hlog16_pos hn_pos]
  have hε₁_lt1 : ε₁ < 1 := by linarith [div_pos hlog16_pos hn_pos]
  let r := 3 * Real.sqrt ((1 - ε₁) * Real.log (4 / (β / 4)) / n)
  have hr_eq : r = 3 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) := by
    dsimp [r]; rw [show (4 : ℝ) / (β / 4) = 16 / β by ring]
  have hsub : {z : Fin n → RStar | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciGeneral3 n σ ε₁ β t).set z}ᶜ ⊆
      ({z | ∃ x : ℝ, r ≤ |empCdf z x - M.real (RStar.ofReal '' Set.Iic x)|} ∪
        {z | Zmax z ≤ (θ : EReal)}) ∪
      ({z | ∃ x : ℝ, r ≤ |empSurv z x - M.real (RStar.ofReal '' Set.Ioi x)|} ∪
        {z | (θ : EReal) ≤ Zmin z}) := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop] at hz
    rcases hz with ⟨t, ht0, hnot⟩
    rw [ConfidenceInterval.mem_set_iff, ciGeneral3_lower_of_lt_one n σ hε₁_lt1 β t z,
      ciGeneral3_upper_of_lt_one n σ hε₁_lt1 β t z, sub_coe_le_coe_iff, coe_le_add_coe_iff,
      not_and_or, not_le, not_le] at hnot
    rcases hnot with hhi | hlo
    · right
      rcases subset_union_Zmin_of_QnPlus (n := n) (qGeneral3 n ε₁ β) (fun s ↦ θ + σ * s)
        (θ := θ) (fun s _ ↦ (qGeneral3_pos n hε₁_lt1 β s).le)
        (fun s hs ↦ le_add_of_nonneg_right (mul_nonneg hσ.le hs)) ⟨t, ht0, hhi⟩ with
        ⟨s, _, hsurv⟩ | hzmin
      · have hms := (realisable_normal_Ioi_bounds hσ hε₁ hε₂ h12_sum hM s).2
        have hq := qGeneral3_def n ε₁ β s; rw [hr_eq]
        exact Or.inl ⟨θ + σ * s, (by linarith : _ ≤ empSurv z (θ + σ * s) -
          M.real (RStar.ofReal '' Set.Ioi (θ + σ * s))).trans (le_abs_self _)⟩
      · exact Or.inr (Set.mem_ofPred_eq.mpr hzmin.le)
    · left
      rcases subset_union_Zmax_of_QnMinus (n := n) (qGeneral3 n ε₁ β) (fun s ↦ θ - σ * s)
        (θ := θ) (fun s _ ↦ qGeneral3_pos n hε₁_lt1 β s)
        (fun s hs ↦ sub_le_self θ (mul_nonneg hσ.le hs)) ⟨t, ht0, hlo.le⟩ with
        ⟨s, _, hcdf⟩ | hzmax
      · have hmc := (realisable_normal_Iic_bounds hσ hε₁ hε₂ h12_sum hM (-s)).2
        rw [show θ + σ * (-s) = θ - σ * s by ring, neg_neg] at hmc
        have hq := qGeneral3_def n ε₁ β s; rw [hr_eq]
        exact Or.inl ⟨θ - σ * s, (by linarith : _ ≤ empCdf z (θ - σ * s) -
          M.real (RStar.ofReal '' Set.Iic (θ - σ * s))).trans (le_abs_self _)⟩
      · exact Or.inr hzmax
  obtain ⟨hdkw1, hdkw2⟩ :=
    dkw_missing_exists hn (by positivity : 0 < β / 4) (by linarith) hM h12_dkw
  simpa [show 4 * (β / 4) = β by ring] using union4_ofReal_le _ (by positivity : 0 ≤ β / 4) hsub
    hdkw1 (realisableModel_Zmax_le_theta hn (θ := θ) hβ0 hβ1 hM h12
      (by rw [← ofReal_measureReal, normalDist_Ioi_self θ hσ]))
    hdkw2 (realisableModel_Zmin_ge_theta hn (θ := θ) hβ0 hβ1 hM h12
      (by rw [← ofReal_measureReal, normalDist_Iio_self θ hσ]))

/-- Proposition `prop:all-param-known-2`(a) (Appendix C.1.1): simultaneous coverage at least
$1 - \alpha$ across all $t \ge 0$ for $\widehat{\mathrm{CI}}_{n,\sigma,\epsilon_1,\alpha}^{(3)}(t)$
when $\epsilon_1 + \epsilon_2 \le 1 - 4\log_2(8/\alpha)/n$. -/
theorem prop_all_param_known_2_a {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciGeneral3 n σ ε₁ α t).set z} :=
  let _ := realisableModel.isProbabilityMeasure hM
  ofReal_one_sub_le_measure_of_compl_le _ hα0.le
    (prop_all_param_known_2_a_bad hn hσ hα0 hα1 hε₁ hε₂ h12 θ hM)

/-- Membership of $\widehat{\mathrm{CI}}_{n,\sigma,\epsilon_1,\alpha}^{(3)}(t)$ (for any $t \ge 0$)
in $\widehat{\mathcal{CI}}_{n,\alpha}(\{\sigma\}, \{(\epsilon_1, \epsilon_2)\})$. -/
lemma ciGeneral3_mem_ciClassGaussian {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ t : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n) (ht : 0 ≤ t) :
    ciGeneral3 n σ ε₁ α t ∈ ciClassGaussian n α {σ} {(ε₁, ε₂)} := by
  rw [mem_ciClassGaussian_iff]
  rintro θ σ' rfl ε₁' ε₂' hpair M hM; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact (prop_all_param_known_2_a hn hσ hα0 hα1 hε₁ hε₂ h12 θ hM).trans
    (measure_mono fun _ hz ↦ hz t ht)

/-- Adaptive missing-data minimax rate factor
$1/\sqrt{n(1-\epsilon_1)} + \log((1-\epsilon_1)/(1-\epsilon_1-\epsilon_2)) /
\sqrt{1 \vee \log(n\epsilon_2^2/(1-\epsilon_1))}$. -/
def generalRate (n : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  1 / Real.sqrt (n * (1 - ε₁)) +
    Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))

lemma generalRate_def (n : ℕ) (ε₁ ε₂ : ℝ) :
    generalRate n ε₁ ε₂ = 1 / Real.sqrt (n * (1 - ε₁)) +
      Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))) := by
  unfold generalRate; rfl

lemma generalRate_nonneg {n : ℕ} {ε₁ ε₂ : ℝ} (_hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ < 1) :
    0 ≤ generalRate n ε₁ ε₂ := by
  have := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith) :
    1 ≤ (1 - ε₁) / (1 - ε₁ - ε₂))
  rw [generalRate_def]; positivity

lemma generalRate_ge_left {n : ℕ} {ε₁ ε₂ : ℝ} (_hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ < 1) :
    1 / Real.sqrt (n * (1 - ε₁)) ≤ generalRate n ε₁ ε₂ := by
  rw [generalRate_def]
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg
    ((one_le_div (by linarith)).mpr (by linarith) : 1 ≤ (1 - ε₁) / (1 - ε₁ - ε₂)))
    (Real.sqrt_nonneg _))

lemma generalRate_ge_right (n : ℕ) (ε₁ ε₂ : ℝ) :
    Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))) ≤
      generalRate n ε₁ ε₂ := by
  rw [generalRate_def]; exact le_add_of_nonneg_left (by positivity)

/-- Parameterised threshold
$\sqrt{m \vee (\log(n\epsilon_2^2/(1-\epsilon_1)) - \log\log(16/\beta))/2}$
unifying $t_{n,\epsilon_1,\epsilon_2,\alpha}$ (`m = 0`) and $t'_{n,\epsilon_1,\epsilon_2,\alpha}$
(`m = 1`). -/
def tStarGeneral (n : ℕ) (β ε₁ ε₂ m : ℝ) : ℝ :=
  Real.sqrt (max m ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / β))) / 2))

lemma tStarGeneral_def (n : ℕ) (β ε₁ ε₂ m : ℝ) :
    tStarGeneral n β ε₁ ε₂ m =
      Real.sqrt
        (max m ((Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / β))) / 2)) := by
  unfold tStarGeneral; rfl

/-- Regime predicate for Case 4 of Proposition `prop:all-param-known-2`(b). -/
def condCase4 (n : ℕ) (β ε₁ ε₂ : ℝ) : Prop :=
  1 / 80 < ε₂ / (1 - ε₁) ∧
    (Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / β))) / 200 <
      Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))

lemma condCase4_def (n : ℕ) (β ε₁ ε₂ : ℝ) :
    condCase4 n β ε₁ ε₂ ↔ 1 / 80 < ε₂ / (1 - ε₁) ∧
      (Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / β))) / 200 <
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := by
  unfold condCase4; rfl

/-- Good event $Q_n^- - Q_n^+ + 2\sigma t_* \le C_\beta \sigma \cdot \mathrm{generalRate}$ for
Appendices C.1.1 and C.2.1. -/
def qDiffGood (n : ℕ) (σ β ε₁ ε₂ m : ℝ) (z : Fin n → RStar) : Prop :=
  let tStar := tStarGeneral n β ε₁ ε₂ m
  QnMinus z (qGeneral3 n ε₁ β tStar) - QnPlus z (qGeneral3 n ε₁ β tStar) +
      ((2 * σ * tStar : ℝ) : EReal) ≤
    ((cGeneral β * σ * generalRate n ε₁ ε₂ : ℝ) : EReal)

lemma qDiffGood_def (n : ℕ) (σ β ε₁ ε₂ m : ℝ) (z : Fin n → RStar) :
    qDiffGood n σ β ε₁ ε₂ m z ↔
      QnMinus z (qGeneral3 n ε₁ β (tStarGeneral n β ε₁ ε₂ m)) -
          QnPlus z (qGeneral3 n ε₁ β (tStarGeneral n β ε₁ ε₂ m)) +
          ((2 * σ * tStarGeneral n β ε₁ ε₂ m : ℝ) : EReal) ≤
        ((cGeneral β * σ * generalRate n ε₁ ε₂ : ℝ) : EReal) := by
  unfold qDiffGood; rfl

private lemma qDiff_le_of_cdf_ratio {n : ℕ} {θ σ β ε₁ ε₂ tStar b : ℝ}
    (hσ : 0 < σ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ < 1)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) (ht0 : 0 ≤ tStar)
    (hcond : 1 + 18 * Real.exp (tStar ^ 2) * Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁))) ≤
      ((1 - ε₁ - ε₂) / (1 - ε₁)) * (gaussianQ (tStar - b) / gaussianQ tStar))
    {z : Fin n → RStar}
    (hcdf_z : |empCdf z (θ + σ * (b - tStar)) -
        M.real (RStar.ofReal '' Set.Iic (θ + σ * (b - tStar)))| <
      3 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n))
    (hsurv_z : |empSurv z (θ + σ * (tStar - b)) -
        M.real (RStar.ofReal '' Set.Ioi (θ + σ * (tStar - b)))| <
      3 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n)) :
    QnMinus z (qGeneral3 n ε₁ β tStar) - QnPlus z (qGeneral3 n ε₁ β tStar) +
      ((2 * σ * tStar : ℝ) : EReal) ≤ ((2 * σ * b : ℝ) : EReal) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have h1e_pos : 0 < 1 - ε₁ := by linarith
  have hqt_pos : 0 < gaussianQ tStar := gaussianQ_pos tStar
  have hexpQ : 1 / 3 ≤ Real.exp (tStar ^ 2) * gaussianQ tStar := by
    have h1 := mul_le_mul_of_nonneg_left (one_third_exp_neg_sq_le_gaussianQ ht0)
      (Real.exp_pos (tStar ^ 2)).le
    rwa [← mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
  have hrad_eq : (1 - ε₁) * Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁))) =
      Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) := by
    nth_rw 1 [← Real.sqrt_sq h1e_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [h1e_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hcond (mul_pos h1e_pos hqt_pos).le
  have hrhs_eq : ((1 - ε₁ - ε₂) / (1 - ε₁)) * (gaussianQ (tStar - b) / gaussianQ tStar) *
      ((1 - ε₁) * gaussianQ tStar) = (1 - ε₁ - ε₂) * gaussianQ (tStar - b) := by
    field_simp [h1e_pos.ne', hqt_pos.ne']
  have hlhs_ge : (1 - ε₁) * gaussianQ tStar + 6 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) ≤
      (1 + 18 * Real.exp (tStar ^ 2) * Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁)))) *
        ((1 - ε₁) * gaussianQ tStar) := by
    have h6 : 6 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) ≤ 18 * (Real.exp (tStar ^ 2) *
        gaussianQ tStar) * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) := by
      nlinarith [Real.sqrt_nonneg ((1 - ε₁) * Real.log (16 / β) / n)]
    rw [add_mul, one_mul, show 18 * Real.exp (tStar ^ 2) *
      Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁))) * ((1 - ε₁) * gaussianQ tStar) =
      18 * (Real.exp (tStar ^ 2) * gaussianQ tStar) *
        ((1 - ε₁) * Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁)))) by ring, hrad_eq]
    linarith
  have hgap : qGeneral3 n ε₁ β tStar + 3 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) ≤
      (1 - ε₁ - ε₂) * gaussianQ (tStar - b) := by rw [qGeneral3_def]; linarith
  have hM_lo1 := (realisable_normal_Iic_bounds hσ hε₁ hε₂ h12.le hM (b - tStar)).1
  rw [neg_sub] at hM_lo1
  have hM_lo2 := (realisable_normal_Ioi_bounds hσ hε₁ hε₂ h12.le hM (tStar - b)).1
  let p := qGeneral3 n ε₁ β tStar; have hp_pos : 0 < p := qGeneral3_pos n (by linarith) β tStar
  have hcdf_gt : p < empCdf z (θ + σ * (b - tStar)) := by linarith [(abs_lt.mp hcdf_z).1]
  have hsurv_gt : p < empSurv z (θ + σ * (tStar - b)) := by linarith [(abs_lt.mp hsurv_z).1]
  have hp_lt_pHat : p < pHat z := hsurv_gt.trans_le (empSurv_le_pHat z _)
  have hobs : (obsSet z).Nonempty := by
    by_contra hem
    have hp0 : pHat z = 0 := by
      rw [pHat_def, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)]; simp
    linarith
  obtain ⟨qM, qP, hqM, hqP⟩ := exists_coe_QnMinus_QnPlus hobs p
  have hqM_le :=
    (QnMinus_le_coe_iff hp_pos (θ + σ * (b - tStar))).mpr (Or.inl ⟨hp_lt_pHat.le, hcdf_gt.le⟩)
  have hqP_gt :=
    (coe_lt_QnPlus_iff hp_pos.le (θ + σ * (tStar - b))).mpr (Or.inl ⟨hp_lt_pHat, hsurv_gt⟩)
  rw [hqM, EReal.coe_le_coe_iff] at hqM_le; rw [hqP, EReal.coe_lt_coe_iff] at hqP_gt
  rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma denom_inv_one_add_le {β X d : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hd0 : 0 ≤ d)
    (hd_sq : (Real.log X - Real.log (Real.log (16 / β))) / 2 ≤ d ^ 2) :
    1 / (1 + d) ≤
      2 * max 1 (Real.sqrt (Real.log (48 / β))) / Real.sqrt (max 1 (Real.log X)) := by
  let L := Real.log (16 / β); obtain ⟨_, hll⟩ := log_sixteen_div_le_four_logb hβ0 hβ1
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have hll_le : Real.log L ≤ Real.log (48 / β) :=
    ((Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)).trans
      (Real.log_le_log (by positivity) (by gcongr; norm_num))
  have hden_pos : 0 < Real.sqrt (max 1 (Real.log X)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  by_cases hX : Real.log X ≤ 2 * Real.log L
  · have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans ((one_le_div hden_pos).mpr
      ((Real.sqrt_le_sqrt (max_le (by linarith) (by linarith))).trans
        ((Real.sqrt_mul zero_le_two _).trans_le
          (mul_le_mul hsq2 (le_max_right 1 _) (Real.sqrt_nonneg _) zero_le_two))))
  · push Not at hX; have hlogX_gt1 : 1 ≤ Real.log X := by linarith
    have hd_ge : Real.sqrt (Real.log X) / 2 ≤ d := by
      have hsq : (Real.sqrt (Real.log X) / 2) ^ 2 ≤ d ^ 2 := by
        rw [div_pow, Real.sq_sqrt (zero_le_one.trans hlogX_gt1)]; linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.log X) / 2), ← Real.sqrt_sq hd0]
      exact Real.sqrt_le_sqrt hsq
    rw [max_eq_right hlogX_gt1,
      div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hlogX_gt1))]
    nlinarith [le_max_left (1 : ℝ) (Real.sqrt (Real.log (48 / β))), Real.sqrt_nonneg (Real.log X)]

private lemma rate2_bound_of_inv_add {n : ℕ} {β ε₁ ε₂ tStar b c k : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht0 : 0 ≤ tStar)
    (ht_sq : (Real.log (n * ε₂ ^ 2 / (1 - ε₁)) - Real.log (Real.log (16 / β))) / 2 ≤ tStar ^ 2)
    (hk0 : 0 ≤ k) (hk : k ≤ 60000) (hc0 : 0 ≤ c)
    (hb : 2 * b ≤ (k / 2) * c * (1 / (1 + tStar)))
    (hc_le : c ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))) :
    2 * b ≤ cGeneral β * generalRate n ε₁ ε₂ := by
  have hden := denom_inv_one_add_le hβ0 hβ1 ht0 ht_sq
  have hr2_nn : 0 ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
      Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))) :=
    div_nonneg (hc0.trans hc_le) (Real.sqrt_nonneg _)
  have h2b : 2 * b ≤ k * max 1 (Real.sqrt (Real.log (48 / β))) *
      (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))) :=
    hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hden (by positivity)
      (mul_nonneg (by positivity) (hc0.trans hc_le))).trans_eq (by ring))
  exact h2b.trans ((mul_le_mul_of_nonneg_right (mul_max_le_cGeneral hk) hr2_nn).trans
    (mul_le_mul_of_nonneg_left (generalRate_ge_right n ε₁ ε₂) (zero_le_one.trans one_le_cGeneral)))

private lemma cases123_bound {n : ℕ} (_hn : 1 ≤ n) {β ε₁ ε₂ m : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (_hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ < 1)
    (hN : 6400 * Real.exp 2 * Real.log (16 / β) ≤ n * (1 - ε₁))
    (hm : m = 0 ∨ m = 1) (hnot4 : ¬ condCase4 n β ε₁ ε₂) :
    let tStar := tStarGeneral n β ε₁ ε₂ m
    ∃ b : ℝ, 0 ≤ b ∧ 2 * b ≤ cGeneral β * generalRate n ε₁ ε₂ ∧
      1 + 18 * Real.exp (tStar ^ 2) * Real.sqrt (Real.log (16 / β) / (n * (1 - ε₁))) ≤
        ((1 - ε₁ - ε₂) / (1 - ε₁)) * (gaussianQ (tStar - b) / gaussianQ tStar) := by
  intro tStar
  let L := Real.log (16 / β); let N := (n : ℝ) * (1 - ε₁); let u := Real.sqrt (L / N)
  let x := ε₂ / (1 - ε₁); let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁)
  have h1e_pos : 0 < 1 - ε₁ := by linarith
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have hll : 1 < Real.log L := (log_sixteen_div_le_four_logb hβ0 hβ1).2
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hL_pos hN_pos)
  have hm0 : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hm1 : m ≤ 1 := by rcases hm with rfl | rfl <;> norm_num
  have hexp_u_le : Real.exp m * u ≤ 1 / 80 := by
    have hsq_e : (Real.exp 1 * u) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hL_pos hN_pos).le, ← Real.exp_nat_mul,
        show (2 : ℕ) * (1 : ℝ) = 2 by norm_num, mul_div_assoc', div_le_iff₀ hN_pos]; linarith
    have heu_le : Real.exp 1 * u ≤ 1 / 80 := by by_contra hlt; push Not at hlt; nlinarith
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm1) hu_pos.le).trans heu_le
  have hx0 : 0 ≤ x := div_nonneg hε₂ h1e_pos.le
  have hx1 : x < 1 := (div_lt_one h1e_pos).mpr (by linarith)
  have h1mx_eq : (1 - ε₁ - ε₂) / (1 - ε₁) = 1 - x := by dsimp [x]; field_simp [h1e_pos.ne']
  have hinv_eq : (1 - ε₁) / (1 - ε₁ - ε₂) = (1 - x)⁻¹ := by rw [← inv_div, h1mx_eq]
  have hx_le_log : x ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := by
    rw [hinv_eq, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hx1)]
  have hsqe_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hcG_nn : 0 ≤ cGeneral β := zero_le_one.trans one_le_cGeneral
  by_cases hcase1 : x ≤ Real.exp m * u
  · have hdiff_le : (Real.log X - Real.log L) / 2 ≤ m := by
      by_cases hε₂0 : ε₂ = 0
      · rw [show X = 0 by simp [X, hε₂0], Real.log_zero]; linarith
      · have hε₂_pos : 0 < ε₂ := lt_of_le_of_ne hε₂ (Ne.symm hε₂0)
        have hX_pos : 0 < X := by dsimp [X]; positivity
        have hX_le : X ≤ Real.exp (2 * m) * L :=
          (show X = N * x ^ 2 by dsimp [X, N, x]; field_simp [h1e_pos.ne']) ▸
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hcase1 2) hN_pos.le).trans_eq (by
              rw [mul_pow, Real.sq_sqrt (div_pos hL_pos hN_pos).le, ← Real.exp_nat_mul,
                Nat.cast_ofNat]; field_simp [hN_pos.ne'])
        linarith [(Real.log_le_log hX_pos hX_le).trans_eq
          (by rw [Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp])]
    have ht_eq : tStar = m := by
      dsimp [tStar]; rw [tStarGeneral_def, max_eq_left hdiff_le]
      rcases hm with rfl | rfl <;> simp
    have ht_sq : tStar ^ 2 = m := by rw [ht_eq]; rcases hm with rfl | rfl <;> norm_num
    let b := 80 * (Real.exp m * u) / (m + 1)
    refine ⟨b, by positivity, ?_, ?_⟩
    · have he1 : Real.exp m ≤ 3 :=
        (Real.exp_le_exp.mpr hm1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hL48 : Real.sqrt L ≤ max 1 (Real.sqrt (Real.log (48 / β))) :=
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by gcongr; norm_num))).trans
          (le_max_right 1 _)
      have hbm : b ≤ 80 * (Real.exp m * u) := div_le_self (by positivity) (by linarith)
      have hu_split : u = Real.sqrt L * (1 / Real.sqrt N) := by
        dsimp [u]; rw [Real.sqrt_div hL_pos.le]; ring
      have hb_le : 2 * b ≤ 480 * max 1 (Real.sqrt (Real.log (48 / β))) * (1 / Real.sqrt N) := by
        calc 2 * b ≤ 160 * (Real.exp m * u) := by linarith
          _ ≤ 160 * (3 * (max 1 (Real.sqrt (Real.log (48 / β))) * (1 / Real.sqrt N))) := by
              rw [hu_split]; gcongr
          _ = _ := by ring
      exact hb_le.trans ((mul_le_mul_of_nonneg_right (mul_max_le_cGeneral (by norm_num))
        (by positivity)).trans (mul_le_mul_of_nonneg_left (generalRate_ge_left hε₂ h12) hcG_nn))
    · have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by positivity)]; linarith
      have hcdf := gaussian_cdf_ratio_a (ht_eq ▸ hm0) (by positivity) hb1
      have hbm_eq : b * (tStar + 1) / (2 * Real.sqrt (Real.exp 1)) =
          (40 / Real.sqrt (Real.exp 1)) * (Real.exp m * u) := by
        dsimp [b]; rw [ht_eq]; field_simp [(by positivity : (0 : ℝ) < m + 1).ne', hsqe_pos.ne']
        ring
      rw [hbm_eq] at hcdf; change 1 + 18 * Real.exp (tStar ^ 2) * u ≤ _
      rw [h1mx_eq, ht_sq, mul_assoc 18]
      exact (one_add_18_le_mul_one_sub (by positivity) hexp_u_le).trans
        (mul_le_mul (by linarith) hcdf (by positivity) (sub_pos.mpr hx1).le)
  · push Not at hcase1; have hx_pos : 0 < x := lt_trans (by positivity) hcase1
    have hX_eq : X = N * x ^ 2 := by dsimp [X, N, x]; field_simp [h1e_pos.ne']
    have hX_gt : Real.exp (2 * m) * L < X := by
      have hx_sq := pow_lt_pow_left₀ (n := 2) hcase1 (by positivity) (by norm_num)
      calc Real.exp (2 * m) * L = N * (Real.exp m * u) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos hL_pos hN_pos).le, ← Real.exp_nat_mul,
              Nat.cast_ofNat]; field_simp [hN_pos.ne']
        _ < N * x ^ 2 := mul_lt_mul_of_pos_left hx_sq hN_pos
        _ = X := hX_eq.symm
    have hlogX_gt : 2 * m + Real.log L < Real.log X := by
      have h := Real.log_lt_log (by positivity) hX_gt
      rwa [Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp] at h
    have ht_sq : tStar ^ 2 = (Real.log X - Real.log L) / 2 := by
      dsimp [tStar]; rw [tStarGeneral_def, max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    have hexp_u_eq : Real.exp (tStar ^ 2) * u = x := by
      have hsq : (Real.exp (tStar ^ 2) * u) ^ 2 = x ^ 2 := by
        have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
        rw [mul_pow, Real.sq_sqrt (div_pos hL_pos hN_pos).le, ← Real.exp_nat_mul, Nat.cast_ofNat,
          ht_sq, show 2 * ((Real.log X - Real.log L) / 2) = Real.log (X / L) by
            rw [Real.log_div hX_pos.ne' hL_pos.ne']; ring,
          Real.exp_log (div_pos hX_pos hL_pos), hX_eq]; field_simp [hL_pos.ne', hN_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (tStar ^ 2) * u), hsq, Real.sqrt_sq hx0]
    by_cases hcase2 : x ≤ 1 / 80
    · let b := 80 * x / (tStar + 1); have ht0 : 0 ≤ tStar := Real.sqrt_nonneg _
      refine ⟨b, by positivity, ?_, ?_⟩
      · exact rate2_bound_of_inv_add hβ0 hβ1 ht0 ht_sq.ge (k := 320) (by norm_num) (by norm_num)
          hx0 (by change 2 * (80 * x / (tStar + 1)) ≤ _; ring_nf; rfl) hx_le_log
      · have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by positivity)]; linarith
        have hcdf := gaussian_cdf_ratio_a ht0 (by positivity) hb1
        have hbt : b * (tStar + 1) / (2 * Real.sqrt (Real.exp 1)) =
            (40 / Real.sqrt (Real.exp 1)) * x := by
          dsimp [b]; field_simp [(by positivity : (0 : ℝ) < tStar + 1).ne', hsqe_pos.ne']; ring
        rw [hbt] at hcdf; change 1 + 18 * Real.exp (tStar ^ 2) * u ≤ _
        rw [h1mx_eq, mul_assoc 18, hexp_u_eq]
        exact (one_add_18_le_mul_one_sub hx0 hcase2).trans
          (mul_le_mul_of_nonneg_left hcdf (sub_pos.mpr hx1).le)
    · push Not at hcase2
      have hcase3 : Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) ≤ (Real.log X - Real.log L) / 200 := by
        by_contra hgt; push Not at hgt; exact hnot4 (condCase4_def n β ε₁ ε₂ |>.mpr ⟨hcase2, hgt⟩)
      have ht_gt1 : 1 < tStar := by
        have hlt1 : 1 < (Real.log X - Real.log L) / 2 := by linarith
        dsimp [tStar]; rw [tStarGeneral_def, Real.lt_sqrt zero_le_one]
        simpa [one_pow] using lt_of_lt_of_le hlt1 (le_max_right m _)
      let b := 100 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / tStar
      have hlog_pos : 0 < Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := lt_of_lt_of_le hx_pos hx_le_log
      have hbt : b ≤ tStar := by
        dsimp [b]; rw [div_le_iff₀ (zero_lt_one.trans ht_gt1)]; linarith [sq tStar]
      refine ⟨b, by positivity, ?_, ?_⟩
      · have hinv_t : 1 / tStar ≤ 2 * (1 / (1 + tStar)) := by
          rw [mul_one_div, div_le_div_iff₀ (zero_lt_one.trans ht_gt1) (by positivity)]; linarith
        refine rate2_bound_of_inv_add hβ0 hβ1 (zero_lt_one.trans ht_gt1).le ht_sq.ge (k := 800)
          (by norm_num) (by norm_num) hlog_pos.le ?_ le_rfl
        calc 2 * b = 200 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) * (1 / tStar) := by dsimp [b]; ring
          _ ≤ 200 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) * (2 * (1 / (1 + tStar))) := by gcongr
          _ = _ := by ring
      · have hcdf := gaussian_cdf_ratio_b (by positivity) hbt
        have htb_eq : tStar * b / 2 = (50 : ℕ) * Real.log ((1 - x)⁻¹) := by
          dsimp [b]; rw [hinv_eq]; field_simp [(zero_lt_one.trans ht_gt1).ne']; ring
        rw [htb_eq, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr (sub_pos.mpr hx1))] at hcdf
        change 1 + 18 * Real.exp (tStar ^ 2) * u ≤ _
        rw [h1mx_eq, mul_assoc 18, hexp_u_eq]
        have hmul := mul_le_mul_of_nonneg_left hcdf (sub_pos.mpr hx1).le
        have hpow_simp : (1 - x) * ((1 / Real.sqrt 2) * ((1 - x)⁻¹) ^ 50) =
            (1 / Real.sqrt 2) * ((1 - x)⁻¹) ^ 49 := by
          rw [show (1 - x) * ((1 / Real.sqrt 2) * ((1 - x)⁻¹) ^ 50) =
            (1 / Real.sqrt 2) * (((1 - x) * (1 - x)⁻¹) * ((1 - x)⁻¹) ^ 49) by ring,
            mul_inv_cancel₀ (sub_pos.mpr hx1).ne', one_mul]
        rw [hpow_simp] at hmul; exact (inv_one_sub_pow_49_ge hcase2.le hx1).trans hmul

lemma qDiff_cases123_bad {n : ℕ} (hn : 1 ≤ n) {σ β ε₁ ε₂ m : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - Real.log (16 / β) / n)
    (hN : 6400 * Real.exp 2 * Real.log (16 / β) ≤ n * (1 - ε₁))
    (hm : m = 0 ∨ m = 1) (hnot4 : ¬ condCase4 n β ε₁ ε₂)
    (θ : ℝ) {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M) {z | qDiffGood n σ β ε₁ ε₂ m z}ᶜ ≤ ENNReal.ofReal (β / 2) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog16_pos : 0 < Real.log (16 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have h12_lt1 : ε₁ + ε₂ < 1 := by linarith [div_pos hlog16_pos hn_pos]
  obtain ⟨b, _, hb_rate, hcond⟩ := cases123_bound hn hβ0 hβ1 hε₁ hε₂ h12_lt1 hN hm hnot4
  have h12_dkw : ε₁ + ε₂ ≤ 1 - Real.log (4 / (β / 4)) / n := by
    rwa [show (4 : ℝ) / (β / 4) = 16 / β by ring]
  obtain ⟨hdkw1, hdkw2⟩ :=
    dkw_missing_exists hn (by positivity : 0 < β / 4) (by linarith) hM h12_dkw
  let r := 3 * Real.sqrt ((1 - ε₁) * Real.log (4 / (β / 4)) / n)
  have hr_eq : r = 3 * Real.sqrt ((1 - ε₁) * Real.log (16 / β) / n) := by
    dsimp [r]; rw [show (4 : ℝ) / (β / 4) = 16 / β by ring]
  have hsub : {z : Fin n → RStar | qDiffGood n σ β ε₁ ε₂ m z}ᶜ ⊆
      {z | ∃ x : ℝ, r ≤ |empCdf z x - M.real (RStar.ofReal '' Set.Iic x)|} ∪
        {z | ∃ x : ℝ, r ≤ |empSurv z x - M.real (RStar.ofReal '' Set.Ioi x)|} := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hgood
    let tStar := tStarGeneral n β ε₁ ε₂ m
    have hc := hgood.1 (θ + σ * (b - tStar)); have hs := hgood.2 (θ + σ * (tStar - b))
    rw [hr_eq] at hc hs
    exact hz (qDiffGood_def n σ β ε₁ ε₂ m z |>.mpr
      ((qDiff_le_of_cdf_ratio hσ hε₁ hε₂ h12_lt1 hM (Real.sqrt_nonneg _) hcond hc hs).trans
        (EReal.coe_le_coe_iff.mpr (by nlinarith))))
  exact compl_union_ofReal_le _ hsub hdkw1 hdkw2 (by positivity) (by positivity) (by linarith)

private lemma qDiff_le_of_Zmin_Zmax {n : ℕ} {z : Fin n → RStar} {θ σ p t R B : ℝ} (hp : 0 < p)
    (hmax_le : Zmax z ≤ ((θ + σ * R : ℝ) : EReal))
    (hmin_ge : ((θ - σ * R : ℝ) : EReal) ≤ Zmin z)
    (hdet : σ * (2 * R + 2 * t) ≤ B) :
    QnMinus z p - QnPlus z p + ((2 * σ * t : ℝ) : EReal) ≤ (B : EReal) := by
  obtain ⟨hobs, hall_max⟩ := (Zmax_le_coe_iff z (θ + σ * R)).mp hmax_le
  obtain ⟨_, hall_min⟩ := (coe_le_Zmin_iff z (θ - σ * R)).mp hmin_ge
  obtain ⟨qM, qP, hqM, hqP⟩ := exists_coe_QnMinus_QnPlus hobs p
  have hqM_le : QnMinus z p ≤ ((θ + σ * R : ℝ) : EReal) := by
    rw [QnMinus_le_coe_iff hp]
    by_cases hph : p ≤ pHat z
    · refine Or.inl ⟨hph, hph.trans_eq ?_⟩
      rw [pHat_def, empCdf_def, obsSet_def]; congr 3; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨hi, hall_max i (mem_obsSet.mpr hi)⟩, fun hi ↦ hi.1⟩
    · exact Or.inr ⟨lt_of_not_ge hph, hmax_le⟩
  have hqP_ge : θ - σ * R ≤ qP := by
    by_contra hlt; push Not at hlt
    have hsurv_eq : empSurv z qP = pHat z := by
      rw [empSurv_def, pHat_def, obsSet_def]; congr 3; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, hlt.trans_le (hall_min i (mem_obsSet.mpr hi))⟩⟩
    have hlt_qp : (qP : EReal) < QnPlus z p := by
      rw [coe_lt_QnPlus_iff hp.le]
      by_cases hph : p < pHat z
      · exact Or.inl ⟨hph, hsurv_eq ▸ hph⟩
      · exact Or.inr ⟨le_of_not_gt hph, (EReal.coe_lt_coe_iff.mpr hlt).trans_le hmin_ge⟩
    rw [hqP] at hlt_qp; exact lt_irrefl _ hlt_qp
  rw [hqM, EReal.coe_le_coe_iff] at hqM_le
  rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma qDiff_case4_bad {n : ℕ} (hn : 1 ≤ n) {σ β ε₁ ε₂ m : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβ_lo : 50000000 / (n * (1 - ε₁)) ≤ β)
    (_hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - Real.log (16 / β) / n)
    (hm : m = 0 ∨ m = 1) (h4 : condCase4 n β ε₁ ε₂)
    (θ : ℝ) {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M) {z | qDiffGood n σ β ε₁ ε₂ m z}ᶜ ≤ ENNReal.ofReal (β / 2) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let tStar := tStarGeneral n β ε₁ ε₂ m
  let L := Real.log (16 / β); let N := (n : ℝ) * (1 - ε₁); let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have h12_lt1 : ε₁ + ε₂ < 1 := by linarith [div_pos hL_pos hn_pos, hM.2.1]
  have h1e_pos : 0 < 1 - ε₁ := by linarith [hM.2.1]
  have hN_pos : 0 < N := mul_pos hn_pos h1e_pos
  have hN_ge : 50000000 / β ≤ N := by rw [div_le_iff₀ hβ0]; linarith [(div_le_iff₀ hN_pos).mp hβ_lo]
  have h4' : 1 / 80 < ε₂ / (1 - ε₁) ∧ (Real.log X - Real.log L) / 200 <
      Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := condCase4_def n β ε₁ ε₂ |>.mp h4
  have hX_gt_N : N / 6400 < X := by
    have := pow_lt_pow_left₀ (n := 2) h4'.1 (by norm_num) (by norm_num)
    rw [show X = N * (ε₂ / (1 - ε₁)) ^ 2 by dsimp [X, N]; field_simp [h1e_pos.ne']]; nlinarith
  have hX_ge_β : 7812.5 / β < X := by linarith [show 7812.5 / β = (50000000 / β) / 6400 by ring]
  have hX_gt_7000 : 7812.5 < X := lt_of_le_of_lt (by rw [le_div_iff₀ hβ0]; linarith) hX_ge_β
  have hL2_le_X : L ^ 2 ≤ X := by
    have hl4 := log_sq_le_four_mul (by rw [one_le_div hβ0]; linarith : (1 : ℝ) ≤ 16 / β)
    have h64 : 4 * (16 / β) ≤ 7812.5 / β := by
      rw [show 4 * (16 / β) = 64 / β by ring]; gcongr; norm_num
    linarith
  have h2logL_le : 2 * Real.log L ≤ Real.log X :=
    (Real.log_le_log (pow_pos hL_pos 2) hL2_le_X).trans_eq' (by rw [Real.log_pow, Nat.cast_ofNat])
  have hlogX_gt4 : 4 < Real.log X := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have he4 : Real.exp 4 < 7812.5 := by
      rw [show Real.exp 4 = ((Real.exp 1) ^ 2) ^ 2 by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num]
      nlinarith [sq_nonneg ((Real.exp 1) ^ 2)]
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) (he4.trans hX_gt_7000)
  have hm1 : m ≤ 1 := by rcases hm with rfl | rfl <;> norm_num
  have ht_le : tStar ≤ Real.sqrt (Real.log X / 2) := by
    dsimp [tStar]; rw [tStarGeneral_def]
    have h1L : 1 < L := by
      by_contra hle; push Not at hle
      linarith [Real.log_nonpos hL_pos.le hle, (log_sixteen_div_le_four_logb hβ0 hβ1).2]
    have hlogL_pos : 0 < Real.log L := Real.log_pos h1L
    rw [max_eq_right (by linarith)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog12N : Real.log (12 * n * (1 - ε₁) / β) ≤ 3 * Real.log X := by
    have h12_lt_X : 12 / β ≤ X := by linarith [show 12 / β ≤ 7812.5 / β by gcongr; norm_num]
    have hprod : 12 * (n : ℝ) * (1 - ε₁) / β ≤ X ^ 3 := by
      calc 12 * (n : ℝ) * (1 - ε₁) / β = (12 / β) * N := by dsimp [N]; ring
        _ ≤ X * X ^ 2 := mul_le_mul h12_lt_X (by nlinarith) hN_pos.le (by linarith)
        _ = X ^ 3 := by ring
    exact (Real.log_le_log (by positivity) hprod).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  let rad := Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / β))
  have hbound_det : 2 * rad + 2 * tStar ≤ cGeneral β * generalRate n ε₁ ε₂ := by
    have hrad_le : rad ≤ 3 * Real.sqrt (Real.log X) :=
      (Real.sqrt_le_sqrt (by linarith : 2 * Real.log (12 * (n : ℝ) * (1 - ε₁) / β) ≤ 9 *
        Real.log X)).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
    have ht_le' : tStar ≤ Real.sqrt (Real.log X) := ht_le.trans (Real.sqrt_le_sqrt (by linarith))
    have hsq_eq : Real.sqrt (Real.log X) = Real.log X / Real.sqrt (max 1 (Real.log X)) := by
      rw [max_eq_right (by linarith : 1 ≤ Real.log X), Real.div_sqrt]
    have hr2_nn : 0 ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log X)) :=
      div_nonneg (by linarith [h4'.2]) (Real.sqrt_nonneg _)
    have hcG : 3200 ≤ cGeneral β := by
      rw [cGeneral_def]; linarith [le_max_left (1 : ℝ) (Real.sqrt (Real.log (48 / β)))]
    have h8 : 2 * rad + 2 * tStar ≤
        3200 * (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log X))) := by
      calc 2 * rad + 2 * tStar ≤ 8 * (Real.log X / Real.sqrt (max 1 (Real.log X))) := by
            rw [← hsq_eq]; linarith
        _ ≤ 8 * (400 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (max 1 (Real.log X))) := by
            have : Real.log X ≤ 400 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := by linarith [h4'.2]
            gcongr
        _ = _ := by ring
    exact h8.trans ((mul_le_mul_of_nonneg_right hcG hr2_nn).trans
      (mul_le_mul_of_nonneg_left (generalRate_ge_right n ε₁ ε₂)
        (zero_le_one.trans one_le_cGeneral)))
  obtain ⟨hzmax, hzmin⟩ := max_min_2_bounds hn hσ hβ0 hβ1 hM h12
  let p := qGeneral3 n ε₁ β tStar; have hp_pos : 0 < p := qGeneral3_pos n (by linarith) β tStar
  have hsub : {z : Fin n → RStar | qDiffGood n σ β ε₁ ε₂ m z}ᶜ ⊆
      {z | ((θ + σ * rad : ℝ) : EReal) < Zmax z} ∪
        {z | Zmin z < ((θ - σ * rad : ℝ) : EReal)} := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
    by_contra hgood; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hgood
    exact hz (qDiffGood_def n σ β ε₁ ε₂ m z |>.mpr
      (qDiff_le_of_Zmin_Zmax hp_pos hgood.1 hgood.2
        (mul_le_mul_of_nonneg_left hbound_det hσ.le |>.trans_eq (by ring))))
  exact compl_union_ofReal_le _ hsub hzmax hzmin (by positivity) (by positivity) (by linarith)

lemma qDiff_master_bad {n : ℕ} (hn : 1 ≤ n) {σ β ε₁ ε₂ m : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβ_lo : 50000000 / (n * (1 - ε₁)) ≤ β)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - Real.log (16 / β) / n)
    (hm : m = 0 ∨ m = 1) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M) {z | qDiffGood n σ β ε₁ ε₂ m z}ᶜ ≤ ENNReal.ofReal (β / 2) := by
  by_cases h4 : condCase4 n β ε₁ ε₂
  · exact qDiff_case4_bad hn hσ hβ0 hβ1 hβ_lo hε₁ hε₂ h12 hm h4 θ hM
  · refine qDiff_cases123_bad hn hσ hβ0 hβ1 hε₁ hε₂ h12 ?_ hm h4 θ hM
    have hn_pos : (0 : ℝ) < n := by positivity
    have hL_pos : 0 < Real.log (16 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
    have hN_pos : 0 < (n : ℝ) * (1 - ε₁) := mul_pos hn_pos (by linarith [div_pos hL_pos hn_pos])
    have hN_ge : 50000000 / β ≤ (n : ℝ) * (1 - ε₁) := by
      rw [div_le_iff₀ hβ0]; linarith [(div_le_iff₀ hN_pos).mp hβ_lo]
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hL_le : Real.log (16 / β) ≤ 16 / β :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc 6400 * Real.exp 2 * Real.log (16 / β) ≤ 6400 * 8 * (16 / β) := by gcongr
      _ ≤ 50000000 / β := by rw [show 6400 * 8 * (16 / β) = 819200 / β by ring]; gcongr; norm_num
      _ ≤ n * (1 - ε₁) := hN_ge

/-- Explicit-constant form of Proposition `prop:all-param-known-2`(b) using `cUnivGeneral`. -/
theorem prop_all_param_known_2_b_explicit {n : ℕ} (hn : 1 ≤ n) {σ α ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα_lo : cUnivGeneral / (n * (1 - ε₁)) ≤ α) (hα1 : α ≤ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n) (θ : ℝ)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂) :
    ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | (ciGeneral3 n σ ε₁ α (tGeneral n ε₁ ε₂ α)).length z ≤
        ENNReal.ofReal (cGeneral α * σ *
          (1 / Real.sqrt (n * (1 - ε₁)) +
            Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
              Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))))} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  obtain ⟨hlog16, _⟩ := log_sixteen_div_le_four_logb hα0 hα1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_pos : 0 < Real.log (16 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have h12_16 : ε₁ + ε₂ ≤ 1 - Real.log (16 / α) / n :=
    h12.trans (sub_le_sub_left (div_le_div_of_nonneg_right hlog16 hn_pos.le) 1)
  have hε₁_lt1 : ε₁ < 1 := by linarith [div_pos hL_pos hn_pos]
  have hN_pos : 0 < (n : ℝ) * (1 - ε₁) := mul_pos hn_pos (sub_pos.mpr hε₁_lt1)
  have h50 : 50000000 / ((n : ℝ) * (1 - ε₁)) ≤ α :=
    (by rw [cUnivGeneral_def]; gcongr; norm_num : 50000000 / _ ≤ cUnivGeneral / _).trans hα_lo
  have hbad := qDiff_master_bad hn hσ hα0 hα1 h50 hε₁ hε₂ h12_16 (Or.inl rfl) θ hM
  refine (ofReal_one_sub_le_measure_of_compl_le _ (by positivity) hbad).trans (measure_mono ?_)
  intro z hz
  change qDiffGood n σ α ε₁ ε₂ 0 z at hz
  rw [qDiffGood_def, tStarGeneral_def, ← tGeneral_def] at hz
  obtain ⟨qM, qP, hqM, hqP⟩ :=
    exists_coe_QnMinus_QnPlus (obsSet_nonempty_of_qDiff_le (qGeneral3_pos n hε₁_lt1 _ _) hz) _
  rw [hqM, hqP, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
  change (ciGeneral3 n σ ε₁ α (tGeneral n ε₁ ε₂ α)).length z ≤
    ENNReal.ofReal (cGeneral α * σ * generalRate n ε₁ ε₂)
  rw [ConfidenceInterval.length_def, ciGeneral3_lower_of_lt_one n σ hε₁_lt1,
    ciGeneral3_upper_of_lt_one n σ hε₁_lt1, hqP, hqM, ← EReal.coe_sub, ← EReal.coe_add,
    intervalLength_coe_coe]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Proposition `prop:all-param-known-2`(b) (Appendix C.1.1): adaptive length bound at level
$1 - \alpha/2$ for
$\widehat{\mathrm{CI}}_{n,\sigma,\epsilon_1,\alpha}^{(3)}(t_{n,\epsilon_1,\epsilon_2,\alpha})$. -/
theorem prop_all_param_known_2_b :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ α ε₁ ε₂ : ℝ}, 0 < σ → 0 < α →
      C / (n * (1 - ε₁)) ≤ α → α ≤ 1 → 0 ≤ ε₁ → 0 ≤ ε₂ →
      ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n → ∀ (θ : ℝ) {M : Measure RStar},
      M ∈ realisableModel (normalDist θ σ) ε₁ ε₂ →
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciGeneral3 n σ ε₁ α (tGeneral n ε₁ ε₂ α)).length z ≤
          ENNReal.ofReal (cGeneral α * σ *
            (1 / Real.sqrt (n * (1 - ε₁)) +
              Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
                Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))))} :=
  ⟨cUnivGeneral, cUnivGeneral_pos, fun hn _ _ _ _ hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ _ hM ↦
    prop_all_param_known_2_b_explicit hn hσ hα0 hα_lo hα1 hε₁ hε₂ h12 θ hM⟩

end KnownSigmaAndEps

end Papers.arxiv_2609_28336
