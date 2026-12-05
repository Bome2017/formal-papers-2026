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
public import Papers.arxiv_2609_28336.GaussianWarmupAdaptive
public import Papers.arxiv_2609_28336.GaussianWarmupKnown
public import Papers.arxiv_2609_28336.GaussianWarmupSigma
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues

/-!
# Warm-Up Confidence Intervals for Unknown `σ` and `ε` and General Models

This module completes the warm-up confidence interval analysis of Ma, Verchand, Gao, and Samworth
(`arXiv:2609.28336v1`, Section 2.2.1, Appendix B.4, Appendix C.3.1, and Appendix C.4.1),
re-exporting `GaussianWarmupAdaptive`, `GaussianWarmupKnown`, and `GaussianWarmupSigma` and proving:

- `prop_unknown_eps_sigma`, `prop_unknown_eps_sigma_adaptive`: simultaneous coverage and adaptive
  length bounds when both $\sigma \le \sigma_{\max}$ and $\epsilon$ are unknown
  (`prop:unknown-eps-sigma`).
- `prop_known_sigma_unknown_eps_general`, `prop_known_sigma_unknown_eps_general_adaptive`:
  general-model upper bounds for known $\sigma$ and unknown $(\epsilon_1, \epsilon_2)$
  (`main.tex:1639`, Appendix C.3.1).
- `prop_all_unknown_ub`, `prop_all_unknown_ub_adaptive`: general-model upper bounds for unknown
  $(\sigma, \epsilon_1, \epsilon_2)$ (`main.tex:1781`, Appendix C.4.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

private lemma prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G B : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : Gᶜ ⊆ B) (hB : μ B ≤ ENNReal.ofReal γ) : ENNReal.ofReal (1 - γ) ≤ μ G := by
  have hc : μ Gᶜ ≤ ENNReal.ofReal γ := (measure_mono hsub).trans hB
  rw [prob_compl_eq_one_sub hG] at hc; rw [ENNReal.ofReal_sub 1 hγ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hc).trans_eq (add_comm _ _))


private lemma union_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B : Set Ω} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) :
    μ (A ∪ B) ≤ ENNReal.ofReal (a + b) :=
  (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add ha hb).symm)


private lemma real_exp_bounds :
    Real.sqrt (Real.exp 1) ≤ 33 / 20 ∧ Real.exp 2 < 9 ∧ Real.exp 4 < 81 ∧
      (400 : ℝ) < Real.exp 6 := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  refine ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩, ?_, ?_, ?_⟩
  · rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  · rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  · rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (400 : ℝ) < (2718 / 1000) ^ 6).trans (pow_lt_pow_left₀
      ((by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
      (by norm_num) (by norm_num))


private lemma one_lt_log_four_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 < Real.log (4 / β) ∧ Real.log (4 / β) ≤ max 1 (Real.log (16 / β)) := by
  have hl4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  exact ⟨hl4.trans_le (Real.log_le_log (by norm_num) ((le_div_iff₀ hβ0).mpr (by linarith))),
    (Real.log_le_log (by positivity)
      (by gcongr; norm_num : 4 / β ≤ 16 / β)).trans (le_max_right _ _)⟩

private lemma eps_le_log_one_div_one_sub {ε : ℝ} (hlt1 : ε < 1) : ε ≤ Real.log (1 / (1 - ε)) := by
  have hexp : Real.exp ε ≤ 1 / (1 - ε) := (le_div_iff₀ (by linarith)).mpr
    ((mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-ε)] : 1 - ε ≤ Real.exp (-ε))
      (Real.exp_pos ε).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  simpa using Real.log_le_log (Real.exp_pos ε) hexp

private lemma log_one_div_one_sub_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hlt1 : ε < 1) :
    0 ≤ Real.log (1 / (1 - ε)) :=
  hε0.trans (eps_le_log_one_div_one_sub hlt1)

private lemma eps_lt_one_and_mm {n : ℕ} (hn : 1 ≤ n) {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / β) / n) :
    ε < 1 ∧ ε ≤ 1 - Real.log (8 / β) / n ∧ ε ≤ Real.log (1 / (1 - ε)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h8 : (1 : ℝ) < 8 / β := by rw [one_lt_div hβ0]; linarith
  have hle_b : Real.log (8 / β) ≤ Real.logb 2 (8 / β) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_pos h8, Real.log_two_lt_d9]
  have h4pos : 0 < 4 * Real.logb 2 (8 / β) / n := by
    have := (Real.log_pos h8).trans_le hle_b; positivity
  have hlt1 : ε < 1 := by linarith
  have hmm : Real.log (8 / β) / n ≤ 4 * Real.logb 2 (8 / β) / n :=
    div_le_div_of_nonneg_right (by linarith [Real.log_pos h8]) hn_pos.le
  exact ⟨hlt1, by linarith, eps_le_log_one_div_one_sub hlt1⟩


/-! ### Section 5: Unknown `σ, ε` and General-Model Corollaries (`prop:unknown-eps-sigma`) -/

private lemma four_n_div_le_pow4 {n : ℕ} {α A : ℝ} (hα0 : 0 < α) (hA1 : 1 < A)
    (h4α : 4 / α ≤ n) (hn_ge : 40000 * A ^ 2 ≤ n) :
    4 * (n : ℝ) / α ≤ (2 * n / A) ^ 4 := by
  have hn_pos : (0 : ℝ) < n := (div_pos (by norm_num) hα0).trans_le h4α
  have hA_pos : 0 < A := zero_lt_one.trans hA1
  have hA2_le : A ^ 2 ≤ n := by nlinarith
  have hA4_le : A ^ 4 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg A]
  have h4n_sq : 4 * (n : ℝ) / α ≤ n ^ 2 := by
    rw [show 4 * (n : ℝ) / α = (4 / α) * n by ring, sq]
    exact mul_le_mul_of_nonneg_right h4α hn_pos.le
  have h1 : (n : ℝ) ^ 2 ≤ (n / A) ^ 4 := by
    rw [div_pow, le_div_iff₀ (pow_pos hA_pos 4), show (n : ℝ) ^ 4 = n ^ 2 * n ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hA4_le (sq_nonneg _)
  have h2 : (n / A : ℝ) ^ 4 ≤ (2 * n / A) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hA_pos.le) 4
  exact h4n_sq.trans (h1.trans h2)

private lemma unknown_eps_sigma_length_prob {n : ℕ} (hn : 1 ≤ n) {θ σ σ_max α ε : ℝ}
    (hσ : 0 < σ) (hσ_max : σ ≤ σ_max) (hαC : 3000000 / (n : ℝ) ≤ α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ENNReal.ofReal (1 - α / 2) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | ∃ t : ℝ, 0 ≤ t ∧ (ciWarmup n σ_max α t).length z ≤
          ENNReal.ofReal (3999 * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε)
            (Real.sqrt (Real.log (1 / (1 - ε))) - 1))} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  obtain ⟨hε_lt1, hε_mm, _⟩ := eps_lt_one_and_mm hn hα0 hα1 hε1
  have hσ_max_pos : 0 < σ_max := hσ.trans_le hσ_max; let A := Real.log (4 / α)
  obtain ⟨hA_gt1, hA_le_M⟩ := one_lt_log_four_div hα0 hα1
  have hn_large : cWarmup α ≤ n := cWarmup_le_of_div_le hn hα0 hα1 hαC
  have hn_ge_40000A : 40000 * A ^ 2 ≤ n := by
    have := cWarmup_def α ▸ hn_large; nlinarith [sq_le_sq' (by linarith) hA_le_M]
  let w := Real.sqrt (A / n)
  let R := max (Real.sqrt (A / n) + ε) (Real.sqrt (Real.log (1 / (1 - ε))) - 1)
  have hR_nn : 0 ≤ R := le_trans (add_nonneg (Real.sqrt_nonneg _) hε0) (le_max_left _ _)
  have hG_meas : MeasurableSet
      {z : Fin n → RStar | (ciWarmup n σ_max α 0).length z ≤ ENNReal.ofReal (3999 * σ_max * R) ∨
        (ciWarmup n σ_max α (12 * Real.sqrt (Real.log (1 / (1 - ε))))).length z ≤
          ENNReal.ofReal (3999 * σ_max * R)} :=
    ((ciWarmup n σ_max α 0).measurable_length measurableSet_Iic).union
      ((ciWarmup n σ_max α _).measurable_length measurableSet_Iic)
  suffices hsub : ∃ B : Set (Fin n → RStar),
      (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (α / 2) ∧
        ∀ z ∉ B, ∃ t : ℝ, (t = 0 ∨ t = 12 * Real.sqrt (Real.log (1 / (1 - ε)))) ∧
          (ciWarmup n σ_max α t).length z ≤ ENNReal.ofReal (3999 * σ_max * R) by
    obtain ⟨B, hB_prob, hB_good⟩ := hsub
    refine (prob_ge_one_sub_of_compl_le (Measure.pi fun _ : Fin n ↦ M) hG_meas (by positivity)
      (fun z hz ↦ by
        by_contra hnot; obtain ⟨t, ht_eq, ht_le⟩ := hB_good z hnot
        apply hz; rcases ht_eq with rfl | rfl <;> [exact Or.inl ht_le; exact Or.inr ht_le])
      hB_prob).trans (measure_mono fun z hz ↦ ?_)
    rcases hz with h0 | ht
    · exact ⟨0, le_rfl, h0⟩
    · exact ⟨_, mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ht⟩
  rcases le_or_gt ε (1 / 20) with hε20 | hε20
  · let b := 28 * Real.sqrt (A / (2 * n)) + 8 * ε
    have hA_div_n : A / n ≤ 1 / 40000 := by
      have hA_le_A2 : A ≤ A ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith
    have hsq_1200 : Real.sqrt (A / (2 * n)) ≤ 1 / 200 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : A / (2 * n) = (A / n) / 2 := by ring
      linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    have hrat := gaussian_cdf_ratio_a (t := 0) (b := b) le_rfl (by dsimp [b]; positivity) hb1
    have hcond : 1 + 6 * Real.exp ((0 : ℝ) ^ 2) * Real.sqrt (A / (2 * n)) ≤
        (1 - ε) * (gaussianQ (0 - b) / gaussianQ 0) := by
      have hdiv_ge : b / 4 ≤ b / (2 * Real.sqrt (Real.exp 1)) := by
        gcongr; linarith [real_exp_bounds.1]
      have h1 : 1 + 6 * Real.sqrt (A / (2 * n)) ≤ (1 - ε) * (1 + b / 4) := by
        have hsq_nn : 0 ≤ Real.sqrt (A / (2 * n)) := Real.sqrt_nonneg _
        dsimp [b]; nlinarith
      rw [sq, zero_mul, Real.exp_zero, mul_one]
      have hrat0 : 1 + b / (2 * Real.sqrt (Real.exp 1)) ≤ gaussianQ (0 - b) / gaussianQ 0 := by
        convert hrat using 2; ring
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    obtain ⟨B, hB_prob, hB_good⟩ :=
      warmup_good_event_of_cdf_cond hn hσ hα0 (by linarith) hε0 hε_lt1.le hM le_rfl hcond
    refine ⟨B, hB_prob, fun z hz ↦ ⟨0, Or.inl rfl, ?_⟩⟩
    obtain ⟨hobs, hlen⟩ := hB_good z hz
    obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n α 0)
    rw [ConfidenceInterval.length_def, ciWarmup_lower, ciWarmup_upper, mul_zero, EReal.coe_zero,
      sub_zero, add_zero, hqm, hqp, intervalLength_coe_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_le : Real.sqrt (A / (2 * n)) ≤ w := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
    have hlen' : (QnMinus z (qWarmup n α 0)).toReal - (QnPlus z (qWarmup n α 0)).toReal ≤
        2 * σ * b := by linarith
    have hwR : w + ε ≤ R := le_max_left _ _
    have hle_b : 2 * σ * b ≤ 56 * σ_max * (w + ε) := by
      have : 2 * σ * b ≤ 2 * σ_max * b := by
        have : 0 ≤ b := by dsimp [b]; positivity
        nlinarith
      have : 2 * σ_max * b ≤ 56 * σ_max * (w + ε) := by dsimp [b]; nlinarith
      linarith
    nlinarith
  · have hlog1e_pos : 0 < Real.log (1 / (1 - ε)) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    let s := Real.sqrt (Real.log (1 / (1 - ε)))
    have hs_bridge : s ≤ 40 * R := by
      rcases le_or_gt s 2 with hs2 | hs2
      · exact (by linarith : s ≤ 40 * ε).trans (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_max_left _ _)) (by norm_num))
      · exact (by linarith : s ≤ 2 * (s - 1)).trans (by linarith [le_max_right (w + ε) (s - 1)])
    rcases le_or_gt (288 * Real.log (1 / (1 - ε))) (Real.log (2 * n / A)) with hcase | hcase
    · let t := 12 * s
      have ht_ge2 : 2 ≤ t := by
        have hs2 : 1 / 6 ≤ s := Real.le_sqrt_of_sq_le (by
          have := eps_le_log_one_div_one_sub hε_lt1; linarith)
        dsimp [t]; linarith
      have hexp_t : Real.exp (t ^ 2 / 2) = (1 / (1 - ε)) ^ 72 := by
        have hsq : t ^ 2 / 2 = (72 : ℕ) * Real.log (1 / (1 - ε)) := by
          dsimp [t, s]; rw [mul_pow, Real.sq_sqrt hlog1e_pos.le]; norm_num; ring
        rw [hsq, Real.exp_nat_mul, Real.exp_log (by positivity)]
      have hrat_lb : (1 / (1 - ε)) ^ 71 ≤ (1 - ε) * (gaussianQ (t - t) / gaussianQ t) := by
        rw [sub_self, gaussianQ_zero]
        have hq := gaussianQ_le_half_exp (by linarith : 0 ≤ t)
        have hqt_pos : 0 < gaussianQ t := gaussianQ_pos t
        have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
        calc (1 / (1 - ε)) ^ 71 = (1 - ε) * (1 / (1 - ε)) ^ 72 := by field_simp [h1e_pos.ne']
          _ = (1 - ε) * Real.exp (t ^ 2 / 2) := by rw [hexp_t]
          _ = (1 - ε) * ((1 / 2) / ((1 / 2) * Real.exp (-t ^ 2 / 2))) := by
              rw [show (1 / 2 : ℝ) / ((1 / 2) * Real.exp (-t ^ 2 / 2)) =
                (Real.exp (-t ^ 2 / 2))⁻¹ by field_simp, ← Real.exp_neg,
                show -(-t ^ 2 / 2) = t ^ 2 / 2 by ring]
          _ ≤ (1 - ε) * ((1 / 2) / gaussianQ t) := by gcongr
      have hpow71 : (8 : ℝ) ≤ (1 / (1 - ε)) ^ 71 := by
        have h19 : 20 / 19 ≤ 1 / (1 - ε) := by rw [le_div_iff₀ (by linarith)]; nlinarith
        exact (by norm_num : (8 : ℝ) ≤ (20 / 19 : ℝ) ^ 71).trans
          (pow_le_pow_left₀ (by positivity) h19 71)
      have hsqrt_le : Real.exp (t ^ 2) * Real.sqrt (A / (2 * n)) ≤ 1 := by
        have h2t : t ^ 2 = 144 * Real.log (1 / (1 - ε)) := by
          dsimp [t, s]; rw [mul_pow, Real.sq_sqrt hlog1e_pos.le]; ring
        have hsq : Real.exp (2 * t ^ 2) ≤ 2 * n / A := by
          rw [show 2 * t ^ 2 = 288 * Real.log (1 / (1 - ε)) by linarith,
            ← Real.exp_log (by positivity : 0 < 2 * (n : ℝ) / A)]; exact Real.exp_le_exp.mpr hcase
        have hprod : (Real.exp (t ^ 2) * Real.sqrt (A / (2 * n))) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, one_pow]; push_cast
          have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ A / (2 * n))
          have hA_ne : A ≠ 0 := (zero_lt_one.trans hA_gt1).ne'
          have hcancel : (2 * (n : ℝ) / A) * (A / (2 * n)) = 1 := by
            field_simp [hA_ne, (by positivity : (n : ℝ) ≠ 0)]
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hprod
      have hcond : 1 + 6 * Real.exp (t ^ 2) * Real.sqrt (A / (2 * n)) ≤
          (1 - ε) * (gaussianQ (t - t) / gaussianQ t) := by linarith
      obtain ⟨B, hB_prob, hB_good⟩ :=
        warmup_good_event_of_cdf_cond hn hσ hα0 (by linarith) hε0 hε_lt1.le hM (by linarith) hcond
      refine ⟨B, hB_prob, fun z hz ↦ ⟨t, Or.inr rfl, ?_⟩⟩
      obtain ⟨hobs, hlen⟩ := hB_good z hz
      obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n α t)
      rw [ConfidenceInterval.length_def, ciWarmup_lower, ciWarmup_upper, hqm, hqp, ← EReal.coe_sub,
        ← EReal.coe_add, intervalLength_coe_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : (QnMinus z (qWarmup n α t)).toReal - (QnPlus z (qWarmup n α t)).toReal ≤ 0 := by
        linarith
      calc (QnMinus z (qWarmup n α t)).toReal + σ_max * t -
            ((QnPlus z (qWarmup n α t)).toReal - σ_max * t)
          = ((QnMinus z (qWarmup n α t)).toReal - (QnPlus z (qWarmup n α t)).toReal) +
              2 * σ_max * t := by ring
        _ ≤ 2 * σ_max * t := by linarith
        _ = 24 * σ_max * s := by dsimp [t]; ring
        _ ≤ 3999 * σ_max * R := by nlinarith [hs_bridge]
    · obtain ⟨hZmax, hZmin⟩ := max_min_bounds hn hσ hα0 hα1 hM hε_mm
      let rad := σ * Real.sqrt (2 * Real.log (4 * n / α))
      refine ⟨{z | ((θ + rad : ℝ) : EReal) < Zmax z} ∪ {z | Zmin z < ((θ - rad : ℝ) : EReal)},
        (union_prob_le (Measure.pi fun _ : Fin n ↦ M) (by positivity) (by positivity)
          hZmax hZmin).trans (ENNReal.ofReal_le_ofReal (by linarith)),
        fun z hz ↦ ⟨0, Or.inl rfl, ?_⟩⟩
      rw [Set.mem_union, not_or] at hz
      have hzmax : Zmax z ≤ ((θ + rad : ℝ) : EReal) := not_lt.mp hz.1
      have hzmin : ((θ - rad : ℝ) : EReal) ≤ Zmin z := not_lt.mp hz.2
      have hobs : (obsSet z).Nonempty := ((Zmax_le_coe_iff z _).mp hzmax).1
      obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n α 0)
      rw [ConfidenceInterval.length_def, ciWarmup_lower, ciWarmup_upper, mul_zero, EReal.coe_zero,
        sub_zero, add_zero, hqm, hqp, intervalLength_coe_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hqm_le : (QnMinus z (qWarmup n α 0)).toReal ≤ θ + rad := by
        have h := (QnMinus_le_Zmax z (zero_lt_qWarmup n α 0)).trans hzmax
        rwa [hqm, EReal.coe_le_coe_iff] at h
      have hqp_ge : θ - rad ≤ (QnPlus z (qWarmup n α 0)).toReal := by
        have h := hzmin.trans (Zmin_le_QnPlus z (zero_lt_qWarmup n α 0).le)
        rwa [hqp, EReal.coe_le_coe_iff] at h
      have hn_pos : (0 : ℝ) < n := by positivity
      have h4α : 4 / α ≤ n := (div_le_iff₀ hα0).mpr (by
        have := (div_le_iff₀ hn_pos).mp hαC; linarith)
      have h4n_pow : 4 * (n : ℝ) / α ≤ (2 * n / A) ^ 4 :=
        four_n_div_le_pow4 hα0 hA_gt1 h4α hn_ge_40000A
      have hlog4n : Real.log (4 * n / α) ≤ 1152 * Real.log (1 / (1 - ε)) := by
        have hpos4 : 0 < 4 * (n : ℝ) / α := div_pos (by positivity) hα0
        have hlog1 : Real.log (4 * n / α) ≤ Real.log ((2 * n / A) ^ 4) :=
          Real.log_le_log hpos4 h4n_pow
        have hlog2 : Real.log ((2 * n / A) ^ 4) = 4 * Real.log (2 * n / A) := by
          rw [Real.log_pow]; ring
        have hlog3 : Real.log (2 * n / A) ≤ 288 * Real.log (1 / (1 - ε)) := hcase.le
        linarith
      have h2rad : 2 * rad ≤ 96 * σ_max * s := by
        have h1 : Real.sqrt (2 * Real.log (4 * n / α)) ≤ 48 * s :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [mul_pow, Real.sq_sqrt hlog1e_pos.le]; linarith⟩
        calc 2 * rad = 2 * σ * Real.sqrt (2 * Real.log (4 * n / α)) := by dsimp [rad]; ring
          _ ≤ 2 * σ_max * (48 * s) :=
            mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by positivity)
          _ = 96 * σ_max * s := by ring
      have hfin : (QnMinus z (qWarmup n α 0)).toReal - (QnPlus z (qWarmup n α 0)).toReal ≤
          3999 * σ_max * R := by
        have h1 : (QnMinus z (qWarmup n α 0)).toReal - (QnPlus z (qWarmup n α 0)).toReal ≤
            2 * rad := by linarith
        have h2 : 96 * σ_max * s ≤ 3840 * σ_max * R :=
          (mul_le_mul_of_nonneg_left hs_bridge (by positivity)).trans_eq (by ring)
        have h3 : 3840 * σ_max * R ≤ 3999 * σ_max * R := by gcongr; norm_num
        linarith
      exact hfin

/-- Proposition `prop:unknown-eps-sigma` (`main.tex:1212`) for `ciWarmupInter`. -/
theorem prop_unknown_eps_sigma :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε : ℝ} (_ : 0 < σ) (_ : σ ≤ σ_max) (_ : 0 < α)
      (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupInter n σ_max α).set z}) ∧
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε : ℝ} (_ : 0 < σ)
      (_ : σ ≤ σ_max) (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε)
      (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupInter n σ_max α).length z ≤
            ENNReal.ofReal (C' * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε)
              (Real.sqrt (Real.log (1 / (1 - ε))) - 1))}) := by
  refine ⟨fun {n} hn {θ σ σ_max α ε} hσ hσ_max hα0 hα1 hε0 hε1 {M} hM ↦
    (cov_inter_and_adaptive hσ_max (prop_all_param_known_a hn hσ hα0 hα1 hε0 hε1 hM)).1,
    ⟨3000000, 4000, by norm_num, by norm_num,
      fun {n} hn {θ σ σ_max α ε} hσ hσ_max hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩⟩
  refine (unknown_eps_sigma_length_prob hn hσ hσ_max hαC hα1 hε0 hε1 hM).trans (measure_mono ?_)
  rintro z ⟨t, ht0, hlen⟩
  have hmax_nn : 0 ≤ max (Real.sqrt (Real.log (4 / α) / n) + ε)
      (Real.sqrt (Real.log (1 / (1 - ε))) - 1) :=
    le_trans (add_nonneg (Real.sqrt_nonneg _) hε0) (le_max_left _ _)
  have hσ_max_pos : 0 < σ_max := hσ.trans_le hσ_max
  exact (ciWarmupInter_length_le n σ_max α ht0 z).trans
    (hlen.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))

/-- Proposition `prop:unknown-eps-sigma` (`main.tex:1212`) for `ciWarmupAdaptive`. -/
theorem prop_unknown_eps_sigma_adaptive :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε : ℝ} (_ : 0 < σ) (_ : σ ≤ σ_max) (_ : 0 < α)
      (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupAdaptive n σ_max α).set z}) ∧
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε : ℝ} (_ : 0 < σ)
      (_ : σ ≤ σ_max) (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε)
      (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupAdaptive n σ_max α).length z ≤
            ENNReal.ofReal (C' * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε)
              (Real.sqrt (Real.log (1 / (1 - ε))) - 1))}) := by
  refine ⟨fun {n} hn {θ σ σ_max α ε} hσ hσ_max hα0 hα1 hε0 hε1 {M} hM ↦
    (cov_inter_and_adaptive hσ_max (prop_all_param_known_a hn hσ hα0 hα1 hε0 hε1 hM)).2,
    ⟨3000000, 4000, by norm_num, by norm_num,
      fun {n} hn {θ σ σ_max α ε} hσ hσ_max hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩⟩
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  obtain ⟨hA_gt1, _⟩ := one_lt_log_four_div hα0 hα1
  have hσ_max_pos : 0 < σ_max := hσ.trans_le hσ_max
  refine (unknown_eps_sigma_length_prob hn hσ hσ_max hαC hα1 hε0 hε1 hM).trans (measure_mono ?_)
  rintro z ⟨t, ht0, hlen⟩
  let R := max (Real.sqrt (Real.log (4 / α) / n) + ε) (Real.sqrt (Real.log (1 / (1 - ε))) - 1)
  have hsq_le : 1 / Real.sqrt n ≤ R := by
    have h1 : 1 / Real.sqrt n ≤ Real.sqrt (Real.log (4 / α) / n) := by
      rw [one_div, ← Real.sqrt_inv, show (n : ℝ)⁻¹ = 1 / n by ring]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hA_gt1.le (by positivity))
    exact h1.trans ((le_add_of_nonneg_right hε0).trans (le_max_left _ _))
  have hR_nn : 0 ≤ R := (by positivity : 0 ≤ 1 / Real.sqrt n).trans hsq_le
  refine (ciWarmupAdaptive_length_le hn hσ_max_pos.le ht0 z).trans
    ((add_le_add hlen le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_mul_one_div σ_max]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_refl _) (by positivity))
    (mul_le_mul_of_nonneg_left hsq_le hσ_max_pos.le)).trans_eq (by ring)

/-- General-model upper bound for known $\sigma$ and unknown $(\epsilon_1, \epsilon_2)$
(`main.tex:1639`, Appendix C.3.1), using `ciWarmupInter`. -/
theorem prop_known_sigma_unknown_eps_general :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε₁ ε₂ : ℝ} (_ : 0 < σ) (_ : 0 < α) (_ : α ≤ 1)
      (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupInter n σ α).set z}) ∧
    (∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε₁ ε₂ : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂)
      (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupInter n σ α).length z ≤
            ENNReal.ofReal (cWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε₁ - ε₂)) /
                  Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2)))))}) := by
  obtain ⟨hcov, C, hC, hlen⟩ := prop_known_sigma_unknown_epsilon
  exact ⟨fun {n} hn {θ σ α ε₁ ε₂} hσ hα0 hα1 h1 h2 h12 {M} hM ↦
      hcov hn hσ hα0 hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM),
    ⟨C, hC, fun {n} hn {θ σ α ε₁ ε₂} hσ hαC hα1 h1 h2 h12 {M} hM ↦ by
      simpa only [sub_sub] using hlen hn hσ hαC hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM)⟩⟩

/-- General-model upper bound for known $\sigma$ and unknown $(\epsilon_1, \epsilon_2)$
(`main.tex:1639`, Appendix C.3.1), using `ciWarmupAdaptive`. -/
theorem prop_known_sigma_unknown_eps_general_adaptive :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε₁ ε₂ : ℝ} (_ : 0 < σ) (_ : 0 < α) (_ : α ≤ 1)
      (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupAdaptive n σ α).set z}) ∧
    (∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε₁ ε₂ : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂)
      (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupAdaptive n σ α).length z ≤
            ENNReal.ofReal (cWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε₁ - ε₂)) /
                  Real.sqrt (max 1 (Real.log (n * (ε₁ + ε₂) ^ 2)))))}) := by
  obtain ⟨hcov, C, hC, hlen⟩ := prop_known_sigma_unknown_epsilon_adaptive
  exact ⟨fun {n} hn {θ σ α ε₁ ε₂} hσ hα0 hα1 h1 h2 h12 {M} hM ↦
      hcov hn hσ hα0 hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM),
    ⟨C, hC, fun {n} hn {θ σ α ε₁ ε₂} hσ hαC hα1 h1 h2 h12 {M} hM ↦ by
      simpa only [sub_sub] using hlen hn hσ hαC hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM)⟩⟩

/-- General-model upper bound for unknown $(\sigma, \epsilon_1, \epsilon_2)$ (`main.tex:1781`,
Appendix C.4.1), using `ciWarmupInter`. -/
theorem prop_all_unknown_ub :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε₁ ε₂ : ℝ} (_ : 0 < σ) (_ : σ ≤ σ_max) (_ : 0 < α)
      (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupInter n σ_max α).set z}) ∧
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε₁ ε₂ : ℝ} (_ : 0 < σ)
      (_ : σ ≤ σ_max) (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂)
      (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupInter n σ_max α).length z ≤
            ENNReal.ofReal (C' * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε₁ + ε₂)
              (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1))}) := by
  obtain ⟨hcov, C, C', hC, hC', hlen⟩ := prop_unknown_eps_sigma
  exact ⟨fun {n} hn {θ σ σ_max α ε₁ ε₂} hσ hsm hα0 hα1 h1 h2 h12 {M} hM ↦
      hcov hn hσ hsm hα0 hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM),
    ⟨C, C', hC, hC', fun {n} hn {θ σ σ_max α ε₁ ε₂} hσ hsm hαC hα1 h1 h2 h12 {M} hM ↦ by
      simpa only [add_assoc, sub_sub] using hlen hn hσ hsm hαC hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM)⟩⟩

/-- General-model upper bound for unknown $(\sigma, \epsilon_1, \epsilon_2)$ (`main.tex:1781`,
Appendix C.4.1), using `ciWarmupAdaptive`. -/
theorem prop_all_unknown_ub_adaptive :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε₁ ε₂ : ℝ} (_ : 0 < σ) (_ : σ ≤ σ_max) (_ : 0 < α)
      (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupAdaptive n σ_max α).set z}) ∧
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ σ_max α ε₁ ε₂ : ℝ} (_ : 0 < σ)
      (_ : σ ≤ σ_max) (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε₁) (_ : 0 ≤ ε₂)
      (_ : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupAdaptive n σ_max α).length z ≤
            ENNReal.ofReal (C' * σ_max * max (Real.sqrt (Real.log (4 / α) / n) + ε₁ + ε₂)
              (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1))}) := by
  obtain ⟨hcov, C, C', hC, hC', hlen⟩ := prop_unknown_eps_sigma_adaptive
  exact ⟨fun {n} hn {θ σ σ_max α ε₁ ε₂} hσ hsm hα0 hα1 h1 h2 h12 {M} hM ↦
      hcov hn hσ hsm hα0 hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM),
    ⟨C, C', hC, hC', fun {n} hn {θ σ σ_max α ε₁ ε₂} hσ hsm hαC hα1 h1 h2 h12 {M} hM ↦ by
      simpa only [add_assoc, sub_sub] using hlen hn hσ hsm hαC hα1 (add_nonneg h1 h2) h12
        (realisableModel_subset_mnar_zero h1 h2 (by linarith [hM.2.2.1]) hM)⟩⟩

end Papers.arxiv_2609_28336

end
