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
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues
import Papers.arxiv_2609_28336.RStarDkw

/-!
# Warm-Up Minimax Length Rate for Known Scale Parameter

This module formalizes the minimax length upper bounds for the warm-up confidence intervals when
the noise scale $\sigma$ is known (Appendix B.1–B.2 of Ma, Verchand, Gao, and Samworth,
`arXiv:2609.28336v1`):

- `cWarmup`, `tWarmup`: explicit $\alpha$-dependent constant and rate-optimal threshold.
- `prop_all_param_known_b`: length rate $O_\alpha(\sigma (1/\sqrt{n} +
  \log(1/(1-\epsilon))/\sqrt{\max(1, \log(n\epsilon^2))}))$ for known $(\sigma, \epsilon)$
  (`prop:all-param-known`(b)).
- `prop_known_sigma_unknown_epsilon`, `prop_known_sigma_unknown_epsilon_adaptive`: adaptive length
  guarantees for `ciWarmupInter` and `ciWarmupAdaptive` when $\sigma$ is known and $\epsilon$ is
  unknown (`prop:known-sigma-unknown-epsilon`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Section 3: Minimax Length Rate for Known `σ` (`prop:all-param-known`(b), `B.2`) -/

/-- Explicit rate factor $C_\alpha = 40000 \max(1, \log(16/\alpha))^2 \ge 1$ depending only on
$\alpha$. -/
def cWarmup (α : ℝ) : ℝ := 40000 * max 1 (Real.log (16 / α)) ^ 2

lemma cWarmup_def (α : ℝ) : cWarmup α = 40000 * max 1 (Real.log (16 / α)) ^ 2 := by
  unfold cWarmup; rfl

lemma one_le_cWarmup (α : ℝ) : 1 ≤ cWarmup α := by
  rw [cWarmup_def]
  nlinarith [le_max_left 1 (Real.log (16 / α)), sq_nonneg (max 1 (Real.log (16 / α)) - 1)]

/-- Rate-optimal tuning parameter
$t_{n,\epsilon,\alpha} = \sqrt{\max(0, (\log(n\epsilon^2) - \log\log(4/\alpha)) / 2)}$. -/
def tWarmup (n : ℕ) (ε α : ℝ) : ℝ :=
  Real.sqrt (max 0 ((Real.log (n * ε ^ 2) - Real.log (Real.log (4 / α))) / 2))

lemma tWarmup_def (n : ℕ) (ε α : ℝ) :
    tWarmup n ε α =
      Real.sqrt (max 0 ((Real.log (n * ε ^ 2) - Real.log (Real.log (4 / α))) / 2)) := by
  unfold tWarmup; rfl

private abbrev warmupRate (n : ℕ) (ε : ℝ) : ℝ :=
  1 / Real.sqrt n + Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))

private def warmupGoodBound (n : ℕ) (σ β t bound : ℝ) (M : Measure RStar) : Prop :=
  ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (β / 2) ∧
    ∀ z ∉ B, (obsSet z).Nonempty ∧
      (QnMinus z (qWarmup n β t)).toReal - (QnPlus z (qWarmup n β t)).toReal + 2 * σ * t ≤ bound

private lemma mul_max_log_le_cWarmup_sub_one {K β : ℝ} (hK : K ≤ 39999) :
    K * max 1 (Real.log (16 / β)) ≤ cWarmup β - 1 := by
  rw [cWarmup_def]
  nlinarith [le_max_left 1 (Real.log (16 / β)), sq_nonneg (max 1 (Real.log (16 / β)) - 1)]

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


private lemma prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G B : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : Gᶜ ⊆ B) (hB : μ B ≤ ENNReal.ofReal γ) : ENNReal.ofReal (1 - γ) ≤ μ G := by
  have hc : μ Gᶜ ≤ ENNReal.ofReal γ := (measure_mono hsub).trans hB
  rw [prob_compl_eq_one_sub hG] at hc; rw [ENNReal.ofReal_sub 1 hγ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hc).trans_eq (add_comm _ _))

private lemma compl_prob_le_of_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hG_prob : ENNReal.ofReal (1 - γ) ≤ μ G) : μ Gᶜ ≤ ENNReal.ofReal γ := by
  rw [prob_compl_eq_one_sub hG, tsub_le_iff_right]
  calc 1 = ENNReal.ofReal (1 - γ + γ) := by rw [sub_add_cancel, ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ := ENNReal.ofReal_add (by linarith) hγ
    _ ≤ μ G + ENNReal.ofReal γ := add_le_add hG_prob le_rfl
    _ = ENNReal.ofReal γ + μ G := add_comm _ _

private lemma union_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B : Set Ω} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) :
    μ (A ∪ B) ≤ ENNReal.ofReal (a + b) :=
  (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add ha hb).symm)

private lemma measure_le_ofReal_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} {r : ℝ} (hr : μ.real S ≤ r) : μ S ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_toReal (measure_ne_top μ S) ▸ measureReal_def μ S ▸ ENNReal.ofReal_le_ofReal hr

private lemma exp_dkw_warmup {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ4 : β ≤ 4) :
    Real.exp (-2 * (n : ℝ) * Real.sqrt (Real.log (4 / β) / (2 * n)) ^ 2) = β / 4 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn : 0 ≤ Real.log (4 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  rw [Real.sq_sqrt (by positivity), show -2 * (n : ℝ) * (Real.log (4 / β) / (2 * n)) =
    -Real.log (4 / β) by field_simp [hn0], Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Event bound on empirical quantile separation from a Gaussian CDF ratio lower bound. -/
lemma warmup_good_event_of_cdf_cond {n : ℕ} (hn : 1 ≤ n) {θ σ β ε t_star b : ℝ}
    (hσ : 0 < σ) (hβ0 : 0 < β) (hβ4 : β ≤ 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) (ht0 : 0 ≤ t_star)
    (hcond : 1 + 6 * Real.exp (t_star ^ 2) * Real.sqrt (Real.log (4 / β) / (2 * n)) ≤
      (1 - ε) * (gaussianQ (t_star - b) / gaussianQ t_star)) :
    ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (β / 2) ∧
      ∀ z ∉ B, (obsSet z).Nonempty ∧
        (QnMinus z (qWarmup n β t_star)).toReal - (QnPlus z (qWarmup n β t_star)).toReal +
          2 * σ * t_star ≤ 2 * σ * b := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ := Measure.pi fun _ : Fin n ↦ M; let δ := Real.sqrt (Real.log (4 / β) / (2 * n))
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _; have hexp_δ := exp_dkw_warmup hn hβ0 hβ4
  have hqt_pos : 0 < gaussianQ t_star := gaussianQ_pos t_star
  have hmills : (1 : ℝ) ≤ 3 * Real.exp (t_star ^ 2) * gaussianQ t_star := by
    have : Real.exp (t_star ^ 2) * Real.exp (-t_star ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [one_third_exp_neg_sq_le_gaussianQ ht0, Real.exp_pos (t_star ^ 2)]
  have hq_le : qWarmup n β t_star ≤ (1 - ε) * gaussianQ (t_star - b) - δ := by
    have hmul := mul_le_mul_of_nonneg_right hcond hqt_pos.le
    rw [mul_assoc (1 - ε), div_mul_cancel₀ _ hqt_pos.ne'] at hmul
    have := mul_le_mul_of_nonneg_left hmills hδ0; rw [qWarmup_def]; dsimp [δ] at this ⊢; linarith
  have hM_lb := (mem_realisableModel_iff_measure (normalDist θ σ) le_rfl hε0
    (by linarith)).mp hM |>.2
  let s₁ := θ + σ * (b - t_star); let s₂ := θ + σ * (t_star - b)
  have hM_s1 : (1 - ε) * gaussianQ (t_star - b) ≤ M.real (RStar.ofReal '' Set.Iic s₁) := by
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) ((hM_lb (Set.Iic s₁) measurableSet_Iic).1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ← measureReal_def,
      normalDist_real_Iic θ hσ s₁, show (s₁ - θ) / σ = -(t_star - b) by
        dsimp [s₁]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']; ring,
      gaussianQ_neg, sub_sub_cancel, sub_zero] at hto; exact hto
  have hM_s2 : (1 - ε) * gaussianQ (t_star - b) ≤ M.real (RStar.ofReal '' Set.Ioi s₂) := by
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) ((hM_lb (Set.Ioi s₂) measurableSet_Ioi).1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ← measureReal_def,
      normalDist_real_Ioi θ hσ s₂, show (s₂ - θ) / σ = t_star - b by
        dsimp [s₂]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne'], sub_zero] at hto
    exact hto
  refine ⟨{z | ∃ s, δ ≤ M.real (RStar.ofReal '' Set.Iic s) - empCdf z s} ∪
      {z | ∃ s, δ ≤ M.real (RStar.ofReal '' Set.Ioi s) - empSurv z s}, ?_, fun z hz ↦ ?_⟩
  · have hc := measure_le_ofReal_of_measureReal_le μ
      ((dkw_rStar_one_sided_cdf hn M hδ0).2.trans_eq hexp_δ)
    have hs := measure_le_ofReal_of_measureReal_le μ
      ((dkw_rStar_one_sided_surv hn M hδ0).2.trans_eq hexp_δ)
    exact (union_prob_le μ (by positivity) (by positivity) hc hs).trans_eq (by ring_nf)
  · rw [Set.mem_union, not_or] at hz
    have hcdf_gt : qWarmup n β t_star < empCdf z s₁ := by
      linarith [show ¬ δ ≤ M.real (RStar.ofReal '' Set.Iic s₁) - empCdf z s₁ from fun h ↦
        hz.1 ⟨s₁, h⟩]
    have hsurv_gt : qWarmup n β t_star < empSurv z s₂ := by
      linarith [show ¬ δ ≤ M.real (RStar.ofReal '' Set.Ioi s₂) - empSurv z s₂ from fun h ↦
        hz.2 ⟨s₂, h⟩]
    have hpHat_gt : qWarmup n β t_star < pHat z := hsurv_gt.trans_le (empSurv_le_pHat z s₂)
    have hobs : (obsSet z).Nonempty := by
      by_contra hem; have hp0 : pHat z = 0 := by
        rw [pHat_def, Finset.not_nonempty_iff_eq_empty.mp hem]; simp
      linarith [zero_lt_qWarmup n β t_star]
    have hqm := (QnMinus_le_coe_iff (zero_lt_qWarmup n β t_star) s₁).mpr
      (Or.inl ⟨hpHat_gt.le, hcdf_gt.le⟩)
    have hqp := (coe_lt_QnPlus_iff (zero_lt_qWarmup n β t_star).le s₂).mpr
      (Or.inl ⟨hpHat_gt, hsurv_gt⟩)
    obtain ⟨hqm_coe, hqp_coe⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n β t_star)
    rw [hqm_coe, EReal.coe_le_coe_iff] at hqm; rw [hqp_coe, EReal.coe_lt_coe_iff] at hqp
    exact ⟨hobs, by dsimp [s₁, s₂] at hqm hqp; linarith⟩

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

/-- Sample-size lower bound `cWarmup β ≤ n` implied by `3000000 / n ≤ β`. -/
lemma cWarmup_le_of_div_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (h : 3000000 / (n : ℝ) ≤ β) : cWarmup β ≤ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx_ge : (16 : ℝ) ≤ 16 / β := (le_div_iff₀ hβ0).mpr (by linarith)
  let u := Real.sqrt (16 / β); let v := Real.sqrt u
  have hu_ge : 4 ≤ u := (show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]) ▸ Real.sqrt_le_sqrt hx_ge
  have hv2 : v ^ 2 = u := Real.sq_sqrt (by positivity)
  have hu2 : u ^ 2 = 16 / β := Real.sq_sqrt (by positivity)
  have hlog_le : Real.log (16 / β) ≤ 4 * v := by
    rw [← show v ^ 4 = 16 / β by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2, hu2], Real.log_pow]
    push_cast; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < v)]
  have hlog_ge1 : 1 ≤ Real.log (16 / β) := by
    have hle : Real.exp 1 ≤ 16 / β := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx_ge
    simpa using Real.log_le_log (Real.exp_pos 1) hle
  have hsq_le : max 1 (Real.log (16 / β)) ^ 2 ≤ 4 * (16 / β) := by
    rw [max_eq_right hlog_ge1]
    calc Real.log (16 / β) ^ 2 ≤ (4 * v) ^ 2 := sq_le_sq' (by linarith) hlog_le
      _ = 16 * u := by rw [mul_pow, hv2]; ring
      _ ≤ 4 * (16 / β) := by rw [← hu2]; nlinarith
  have hbn : 3000000 ≤ β * n := (div_le_iff₀ hn_pos).mp h
  rw [cWarmup_def]
  exact ((mul_le_mul_of_nonneg_left hsq_le (by norm_num)).trans_eq (by ring :
    40000 * (4 * (16 / β)) = 2560000 / β)).trans ((div_le_iff₀ hβ0).mpr (by linarith))

private lemma denom_inv_le_of_tWarmup {n : ℕ} {ε β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hne_gt : Real.log (4 / β) < n * ε ^ 2) :
    let t_star := Real.sqrt ((Real.log (n * ε ^ 2) - Real.log (Real.log (4 / β))) / 2)
    (1 ≤ t_star →
      1 / t_star ≤ 4 * max 1 (Real.log (16 / β)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) ∧
    1 / (1 + t_star) ≤
      2 * max 1 (Real.log (16 / β)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2))) := by
  intro t_star; let A := Real.log (4 / β); let B := Real.log (n * ε ^ 2)
  let M_log := max 1 (Real.log (16 / β))
  obtain ⟨hA_gt1, hA_le_M⟩ := one_lt_log_four_div hβ0 hβ1
  have hB_gt_A : Real.log A < B := Real.log_lt_log (by positivity) hne_gt
  have ht_pos : 0 < t_star := Real.sqrt_pos.mpr (by linarith)
  have hlogA_le : Real.log A ≤ M_log :=
    (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hA_gt1)] :
      Real.log A ≤ A).trans hA_le_M
  have hM1 : 1 ≤ M_log := le_max_left _ _
  have h2_bound : 1 / (1 + t_star) ≤ 2 * M_log / Real.sqrt (max 1 B) := by
    rcases le_or_gt B (max 1 (2 * Real.log A)) with hBle | hBgt
    · have hmaxB : max 1 B ≤ 2 * M_log :=
        max_le (by linarith) (hBle.trans (max_le (by linarith) (by linarith)))
      have hsqB : Real.sqrt (max 1 B) ≤ 2 * M_log :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      calc 1 / (1 + t_star) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        _ = Real.sqrt (max 1 B) / Real.sqrt (max 1 B) :=
            (div_self (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).ne').symm
        _ ≤ 2 * M_log / Real.sqrt (max 1 B) := by gcongr
    · have hB1 : 1 < B := lt_of_le_of_lt (le_max_left _ _) hBgt
      have hB2A : 2 * Real.log A < B := lt_of_le_of_lt (le_max_right _ _) hBgt
      have ht_ge : Real.sqrt B / 2 ≤ t_star := by
        rw [show Real.sqrt B / 2 = Real.sqrt (B / 4) by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [max_eq_right hB1.le]
      calc 1 / (1 + t_star) ≤ 1 / (Real.sqrt B / 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 2 / Real.sqrt B := by ring
        _ ≤ 2 * M_log / Real.sqrt B := by gcongr; linarith
  refine ⟨fun ht1 ↦ ?_, h2_bound⟩
  have hle : 1 / t_star ≤ 2 * (1 / (1 + t_star)) := by
    rw [mul_one_div, div_le_div_iff₀ ht_pos (by positivity)]; linarith
  exact hle.trans ((mul_le_mul_of_nonneg_left h2_bound zero_le_two).trans_eq (by ring))

private lemma exp_tWarmup_mul_sqrt {n : ℕ} (hn : 1 ≤ n) {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε0 : 0 ≤ ε) (hne_gt : Real.log (4 / β) < n * ε ^ 2) :
    let t_star := Real.sqrt ((Real.log (n * ε ^ 2) - Real.log (Real.log (4 / β))) / 2)
    6 * Real.exp (t_star ^ 2) * Real.sqrt (Real.log (4 / β) / (2 * n)) = 3 * Real.sqrt 2 * ε := by
  intro t_star; let A := Real.log (4 / β)
  have hA_pos : 0 < A := zero_lt_one.trans (one_lt_log_four_div hβ0 hβ1).1
  have hne_pos : 0 < n * ε ^ 2 := hA_pos.trans hne_gt; have hn_pos : (0 : ℝ) < n := by positivity
  have hB_gt_A : Real.log A < Real.log (n * ε ^ 2) := Real.log_lt_log hA_pos hne_gt
  have h2t : (2 : ℕ) * t_star ^ 2 = Real.log (n * ε ^ 2 / A) := by
    rw [Real.sq_sqrt (by linarith), Real.log_div hne_pos.ne' hA_pos.ne']; push_cast; ring
  have hexp_eq : Real.exp (t_star ^ 2) = Real.sqrt (n * ε ^ 2 / A) := by
    rw [← show Real.exp (t_star ^ 2) ^ 2 = n * ε ^ 2 / A by
      rw [← Real.exp_nat_mul, h2t, Real.exp_log (div_pos hne_pos hA_pos)],
      Real.sqrt_sq (Real.exp_pos _).le]
  have hprod : (n * ε ^ 2 / A) * (A / (2 * n)) = (ε / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [hA_pos.ne', hn_pos.ne']
  rw [hexp_eq, mul_assoc, ← Real.sqrt_mul (div_nonneg hne_pos.le hA_pos.le), hprod,
    Real.sqrt_sq (div_nonneg hε0 (Real.sqrt_nonneg 2)), mul_div_assoc',
    div_eq_iff (Real.sqrt_pos.mpr two_pos).ne']
  nlinarith [Real.mul_self_sqrt zero_le_two]

private lemma warmupRate_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 0 ≤ warmupRate n ε :=
  add_nonneg (by positivity) (div_nonneg (log_one_div_one_sub_nonneg hε0 hε1) (Real.sqrt_nonneg _))

private lemma rate_term_scale {n : ℕ} {σ β ε K : ℝ} (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε_lt1 : ε < 1)
    (hK : K ≤ cWarmup β - 1) :
    K * σ * (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) ≤
      (cWarmup β - 1) * σ * warmupRate n ε := by
  have hlog_nn := div_nonneg (log_one_div_one_sub_nonneg hε0 hε_lt1)
    (Real.sqrt_nonneg (max 1 (Real.log (n * ε ^ 2))))
  have hc_nn : 0 ≤ cWarmup β - 1 := sub_nonneg.mpr (one_le_cWarmup β)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hσ.le) hlog_nn).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (mul_nonneg hc_nn hσ.le))

/-- Empirical quantile separation bound in the small-signal regime
`n * ε ^ 2 ≤ c_u * log (4 / β)`. -/
lemma warmup_small_ne_ub {n : ℕ} (hn : 1 ≤ n) {θ σ β ε t_star c_u : ℝ} (hσ : 0 < σ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε_lt1 : ε < 1) (ht0 : 0 ≤ t_star)
    (ht_le1 : t_star ≤ 1) (hc_u : 1 ≤ c_u) (hle_u : n * ε ^ 2 ≤ c_u * Real.log (4 / β))
    (hcu_le : c_u ≤ 9) (hn_large : cWarmup β ≤ n)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (β / 2) ∧
      ∀ z ∉ B, (obsSet z).Nonempty ∧
        (QnMinus z (qWarmup n β t_star)).toReal - (QnPlus z (qWarmup n β t_star)).toReal +
          2 * σ * t_star ≤
          (cWarmup β - 1) * σ *
            (1 / Real.sqrt n +
              Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) := by
  let A := Real.log (4 / β); obtain ⟨hA_gt1, hA_le_M⟩ := one_lt_log_four_div hβ0 hβ1
  let u := Real.sqrt (c_u * A / n); let b := 50 * u
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hn_ge : 40000 * A ^ 2 ≤ n := (mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith) hA_le_M) (by norm_num)).trans (cWarmup_def β ▸ hn_large)
  have hu_le : u ≤ 3 / 200 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by nlinarith)⟩
  have hε_le_u : ε ≤ u :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith))
  have hcond : 1 + 6 * Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n)) ≤
      (1 - ε) * (gaussianQ (t_star - b) / gaussianQ t_star) := by
    have hrat := gaussian_cdf_ratio_a (t := t_star) (b := b) ht0 (by positivity)
      (by dsimp [b]; linarith)
    have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hexpt_le : Real.exp (t_star ^ 2) ≤ 3 * Real.sqrt c_u := by
      have : t_star ^ 2 ≤ 1 := by nlinarith
      have : Real.exp (t_star ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
      have : (1 : ℝ) ≤ Real.sqrt c_u := Real.one_le_sqrt.mpr hc_u
      nlinarith [Real.exp_one_lt_d9]
    have hsq_rel : Real.sqrt c_u * Real.sqrt (A / (2 * n)) = u / Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity), show c_u * (A / (2 * n)) = (c_u * A / n) / 2 by ring,
        Real.sqrt_div (by positivity)]
    have hlhs : 1 + 6 * Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n)) ≤ 1 + (90 / 7) * u := by
      have h1 : Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n)) ≤ 3 * (u / Real.sqrt 2) := by
        calc Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n))
            ≤ 3 * Real.sqrt c_u * Real.sqrt (A / (2 * n)) := by gcongr
          _ = 3 * (u / Real.sqrt 2) := by rw [mul_assoc, hsq_rel]
      have h2 : 3 * (u / Real.sqrt 2) ≤ 3 * (u / (7 / 5)) := by gcongr
      linarith
    have h15 : 15 * u ≤ b * (t_star + 1) / (2 * Real.sqrt (Real.exp 1)) := by
      have hden : 15 * (2 * Real.sqrt (Real.exp 1)) ≤ 50 * (t_star + 1) := by
        nlinarith [real_exp_bounds.1]
      have hdiv := mul_le_mul_of_nonneg_left hden hu0
      rw [le_div_iff₀ (by positivity)]; dsimp [b]; linarith
    have hu_ineq : 1 + (90 / 7) * u ≤ (1 - u) * (1 + 15 * u) := by nlinarith
    have h_mid : 1 + (90 / 7) * u ≤
        (1 - u) * (1 + b * (t_star + 1) / (2 * Real.sqrt (Real.exp 1))) :=
      hu_ineq.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    exact hlhs.trans (h_mid.trans (mul_le_mul (by linarith) hrat (by positivity) (by linarith)))
  obtain ⟨B, hB_prob, hB_good⟩ :=
    warmup_good_event_of_cdf_cond hn hσ hβ0 (by linarith) hε0 hε_lt1.le hM ht0 hcond
  refine ⟨B, hB_prob, fun z hz ↦ ⟨(hB_good z hz).1, ?_⟩⟩
  have hsqA_le : Real.sqrt A ≤ max 1 (Real.log (16 / β)) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hA_le_M
  have hlog1e_nn := div_nonneg (log_one_div_one_sub_nonneg hε0 hε_lt1)
    (Real.sqrt_nonneg (max 1 (Real.log (n * ε ^ 2))))
  have h100c : 100 * Real.sqrt c_u * Real.sqrt A ≤ 300 * max 1 (Real.log (16 / β)) := by
    have : Real.sqrt c_u ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [Real.sqrt_nonneg A]
  refine (hB_good z hz).2.trans ?_
  calc 2 * σ * b = (100 * Real.sqrt c_u * Real.sqrt A) * σ * (1 / Real.sqrt n) := by
        dsimp [b, u]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]; ring
    _ ≤ (cWarmup β - 1) * σ * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (h100c.trans (mul_max_log_le_cWarmup_sub_one (K := 300) (by norm_num))) hσ.le)
          (by positivity)
    _ ≤ (cWarmup β - 1) * σ * warmupRate n ε :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlog1e_nn)
          (mul_nonneg (sub_nonneg.mpr (one_le_cWarmup β)) hσ.le)

private lemma case4_log_bound {n : ℕ} {β ε : ℝ} (hβ0 : 0 < β) (hA1 : 1 < Real.log (4 / β))
    (hn_ge : 40000 * Real.log (4 / β) ^ 2 ≤ n) (hε20 : 1 / 20 < ε) (hε1 : ε < 1) :
    let A := Real.log (4 / β); let B_log := Real.log (n * ε ^ 2)
    4 + 2 * Real.log A < B_log ∧
      2 * Real.log (4 * n / β) ≤ 9 * A ^ 2 * B_log := by
  intro A B_log
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < 40000 * Real.log (4 / β) ^ 2 := by positivity
    linarith
  have hε2 : (1 / 400 : ℝ) < ε ^ 2 := by nlinarith
  have hB_gt4 : 4 + 2 * Real.log A < B_log := by
    have hlog := Real.log_lt_log (by positivity) (by nlinarith [real_exp_bounds.2.2.1] :
      Real.exp 4 * A ^ 2 < n * ε ^ 2)
    rw [Real.log_mul (Real.exp_pos 4).ne' (by positivity), Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hne_pos : 0 < n * ε ^ 2 := by positivity
  have hn_lt : (n : ℝ) < Real.exp 6 * (n * ε ^ 2) := by
    have h1 : (1 : ℝ) < 400 * ε ^ 2 := by linarith
    calc (n : ℝ) = n * 1 := (mul_one _).symm
      _ ≤ n * (400 * ε ^ 2) := mul_le_mul_of_nonneg_left h1.le hn_pos.le
      _ < n * (Real.exp 6 * ε ^ 2) := mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right real_exp_bounds.2.2.2 (by positivity)) hn_pos
      _ = Real.exp 6 * (n * ε ^ 2) := by ring
  have hprod : 4 * (n : ℝ) / β < Real.exp (A + 6 + B_log) := by
    rw [show 4 * (n : ℝ) / β = (4 / β) * n by ring, ← Real.exp_log (by positivity : 0 < 4 / β),
      Real.exp_add, Real.exp_add, Real.exp_log hne_pos, mul_assoc]
    exact mul_lt_mul_of_pos_left hn_lt (Real.exp_pos A)
  have hlog_lt : Real.log (4 * n / β) ≤ A + 6 + B_log :=
    (Real.log_le_log (by positivity) hprod.le).trans_eq (Real.log_exp _)
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1.le
  have hAA2 : A ≤ A ^ 2 := le_self_pow₀ hA1.le (by norm_num)
  have hlogA_nn : 0 ≤ Real.log A := (Real.log_pos hA1).le
  have hB1 : 1 ≤ B_log := by linarith
  have hAB : A ≤ A ^ 2 * B_log :=
    hAA2.trans (le_mul_of_one_le_right (by positivity) hB1)
  have h6B : 6 ≤ 2 * A ^ 2 * B_log := by nlinarith
  have h2B : B_log ≤ A ^ 2 * B_log := le_mul_of_one_le_left (by positivity) hA2
  exact ⟨hB_gt4, by linarith⟩

/-- Empirical quantile separation bound in the large-signal regime `log (4 / β) < n * ε ^ 2`. -/
lemma warmup_cases234_ub {n : ℕ} (hn : 1 ≤ n) {θ σ β ε : ℝ} (hσ : 0 < σ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / β) / n)
    (hn_large : cWarmup β ≤ n) (hne_gt : Real.log (4 / β) < n * ε ^ 2)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (β / 2) ∧
      ∀ z ∉ B, (obsSet z).Nonempty ∧
        (QnMinus z (qWarmup n β (tWarmup n ε β))).toReal -
          (QnPlus z (qWarmup n β (tWarmup n ε β))).toReal + 2 * σ * tWarmup n ε β ≤
          (cWarmup β - 1) * σ *
            (1 / Real.sqrt n +
              Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) := by
  obtain ⟨hε_lt1, hε_mm, _⟩ := eps_lt_one_and_mm hn hβ0 hβ1 hε1
  let A := Real.log (4 / β); let B_log := Real.log (n * ε ^ 2)
  let t_star := Real.sqrt ((B_log - Real.log A) / 2)
  obtain ⟨hA_gt1, hA_le_M⟩ := one_lt_log_four_div hβ0 hβ1
  have hB_gt_A : Real.log A < B_log := Real.log_lt_log (by positivity) hne_gt
  have ht_eq : tWarmup n ε β = t_star := by rw [tWarmup_def, max_eq_right (by linarith)]
  rcases le_or_gt ε (1 / 20) with hε20 | hε20
  · let b := 20 * ε / (t_star + 1)
    have hcond : 1 + 6 * Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n)) ≤
        (1 - ε) * (gaussianQ (t_star - b) / gaussianQ t_star) := by
      have ht_nn : 0 ≤ t_star := Real.sqrt_nonneg _
      have hb1 : b ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hrat := gaussian_cdf_ratio_a (t := t_star) (b := b) ht_nn (by positivity) hb1
      rw [show b * (t_star + 1) = 20 * ε from div_mul_cancel₀ _ (by positivity)] at hrat
      have h10e : 6 * ε ≤ 20 * ε / (2 * Real.sqrt (Real.exp 1)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [real_exp_bounds.1]
      have hsq2 : Real.sqrt 2 ≤ 29 / 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [exp_tWarmup_mul_sqrt hn hβ0 hβ1 hε0 hne_gt]
      exact (by nlinarith : 1 + 3 * Real.sqrt 2 * ε ≤ (1 - ε) * (1 + 6 * ε)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    obtain ⟨B, hB_prob, hB_good⟩ := warmup_good_event_of_cdf_cond hn hσ hβ0 (by linarith) hε0
      (by linarith) hM (Real.sqrt_nonneg _) hcond
    refine ⟨B, hB_prob, fun z hz ↦ ⟨(hB_good z hz).1, ?_⟩⟩; rw [ht_eq]
    have hlog_eps := eps_le_log_one_div_one_sub (by linarith : ε < 1)
    have hinv2 := (denom_inv_le_of_tWarmup hβ0 hβ1 hne_gt).2
    have h2b : 2 * σ * b ≤ 80 * max 1 (Real.log (16 / β)) * σ *
        (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) := by
      calc 2 * σ * b = (40 * σ * ε) * (1 / (1 + t_star)) := by dsimp [b]; ring
        _ ≤ (40 * σ * Real.log (1 / (1 - ε))) *
              (2 * max 1 (Real.log (16 / β)) / Real.sqrt (max 1 B_log)) :=
            mul_le_mul (by nlinarith) hinv2 (by positivity) (by nlinarith)
        _ = _ := by ring
    exact ((hB_good z hz).2.trans h2b).trans (rate_term_scale hσ hε0 (by linarith)
      (mul_max_log_le_cWarmup_sub_one (K := 80) (by norm_num)))
  · have hn_ge_A2 : 40000 * A ^ 2 ≤ n := (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith) hA_le_M) (by norm_num)).trans (cWarmup_def β ▸ hn_large)
    rcases le_or_gt (30 * Real.log (1 / (1 - ε))) (t_star ^ 2) with hcase3 | hcase4
    · have ht1 : 1 ≤ t_star := Real.one_le_sqrt.mpr (by
        have h100 : 100 * A ^ 2 < n * ε ^ 2 := by
          nlinarith [show (1 / 400 : ℝ) < ε ^ 2 by nlinarith]
        have hlog := Real.log_lt_log (by positivity)
          (by nlinarith [real_exp_bounds.2.1] : Real.exp 2 * A < n * ε ^ 2)
        rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp] at hlog; linarith)
      have hlog_pos : 0 < Real.log (1 / (1 - ε)) :=
        (log_one_div_one_sub_nonneg hε0 hε_lt1).lt_of_ne'
          (by have := eps_le_log_one_div_one_sub hε_lt1; linarith)
      let b := 30 * Real.log (1 / (1 - ε)) / t_star
      have hcond : 1 + 6 * Real.exp (t_star ^ 2) * Real.sqrt (A / (2 * n)) ≤
          (1 - ε) * (gaussianQ (t_star - b) / gaussianQ t_star) := by
        have hrat := gaussian_cdf_ratio_b (div_nonneg (by positivity) (by linarith) : 0 ≤ b)
          ((div_le_iff₀ (zero_lt_one.trans_le ht1)).mpr (by rwa [← sq]))
        have htb : t_star * b / 2 = (15 : ℕ) * Real.log (1 / (1 - ε)) := by
          dsimp [b]; field_simp [(zero_lt_one.trans_le ht1).ne']; ring
        rw [htb, Real.exp_nat_mul, Real.exp_log (by positivity)] at hrat
        have hmul14 : (1 - ε) * ((1 / Real.sqrt 2) * (1 / (1 - ε)) ^ 15) =
            (1 / Real.sqrt 2) * (1 / (1 - ε)) ^ 14 := by field_simp [(sub_pos.mpr hε_lt1).ne']
        have h19 : 1 + (20 / 19 : ℝ) * ε ≤ 1 / (1 - ε) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        have hpow14 : 1 + (280 / 19 : ℝ) * ε ≤ (1 / (1 - ε)) ^ 14 := by
          have hp := one_add_mul_le_pow (a := (20 / 19 : ℝ) * ε) (by linarith) 14; push_cast at hp
          exact (by linarith : 1 + (280 / 19 : ℝ) * ε ≤ (1 + (20 / 19 : ℝ) * ε) ^ 14).trans
            (pow_le_pow_left₀ (by linarith) h19 14)
        have hsq2_lt : Real.sqrt 2 ≤ 71 / 50 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hpoly : 1 + 3 * Real.sqrt 2 * ε ≤ (1 / Real.sqrt 2) * (1 / (1 - ε)) ^ 14 := by
          rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
          nlinarith [Real.mul_self_sqrt zero_le_two]
        rw [exp_tWarmup_mul_sqrt hn hβ0 hβ1 (by linarith) hne_gt]
        exact hpoly.trans (hmul14 ▸ mul_le_mul_of_nonneg_left hrat (by linarith))
      obtain ⟨B, hB_prob, hB_good⟩ := warmup_good_event_of_cdf_cond hn hσ hβ0 (by linarith)
        (by linarith) hε_lt1.le hM (Real.sqrt_nonneg _) hcond
      refine ⟨B, hB_prob, fun z hz ↦ ⟨(hB_good z hz).1, ?_⟩⟩; rw [ht_eq]
      have hinv1 := (denom_inv_le_of_tWarmup hβ0 hβ1 hne_gt).1 ht1
      have h2b : 2 * σ * b ≤ 240 * max 1 (Real.log (16 / β)) * σ *
          (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) := by
        calc 2 * σ * b = (60 * σ * Real.log (1 / (1 - ε))) * (1 / t_star) := by dsimp [b]; ring
          _ ≤ (60 * σ * Real.log (1 / (1 - ε))) *
                (4 * max 1 (Real.log (16 / β)) / Real.sqrt (max 1 B_log)) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = _ := by ring
      exact ((hB_good z hz).2.trans h2b).trans (rate_term_scale hσ (by linarith) hε_lt1
        (mul_max_log_le_cWarmup_sub_one (K := 240) (by norm_num)))
    · have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
      obtain ⟨hZmax, hZmin⟩ := max_min_bounds hn hσ hβ0 hβ1 hM hε_mm
      let rad := σ * Real.sqrt (2 * Real.log (4 * n / β))
      have hprob := (union_prob_le (Measure.pi fun _ : Fin n ↦ M) (by positivity) (by positivity)
        hZmax hZmin).trans_eq (show ENNReal.ofReal (β / 4 + β / 4) = ENNReal.ofReal (β / 2) by
          ring_nf)
      refine ⟨{z | ((θ + rad : ℝ) : EReal) < Zmax z} ∪ {z | Zmin z < ((θ - rad : ℝ) : EReal)},
        hprob, fun z hz ↦ ?_⟩
      rw [Set.mem_union, not_or] at hz
      have hzmax : Zmax z ≤ ((θ + rad : ℝ) : EReal) := not_lt.mp hz.1
      have hzmin : ((θ - rad : ℝ) : EReal) ≤ Zmin z := not_lt.mp hz.2
      have hobs : (obsSet z).Nonempty := ((Zmax_le_coe_iff z _).mp hzmax).1
      obtain ⟨hqm_coe, hqp_coe⟩ :=
        Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n β (tWarmup n ε β))
      have hqm_le := (QnMinus_le_Zmax z (zero_lt_qWarmup n β (tWarmup n ε β))).trans hzmax
      have hqp_ge := hzmin.trans (Zmin_le_QnPlus z (zero_lt_qWarmup n β (tWarmup n ε β)).le)
      rw [hqm_coe, EReal.coe_le_coe_iff] at hqm_le; rw [hqp_coe, EReal.coe_le_coe_iff] at hqp_ge
      obtain ⟨hB_gt4, h4nb_le⟩ := case4_log_bound hβ0 hA_gt1 hn_ge_A2 hε20 hε_lt1
      have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
      have hlog1e_lb : B_log / 120 < Real.log (1 / (1 - ε)) := by
        rw [Real.sq_sqrt (by linarith)] at hcase4; linarith
      have hrad_le : Real.sqrt (2 * Real.log (4 * n / β)) ≤ 3 * A * Real.sqrt B_log :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [show (3 * A * Real.sqrt B_log) ^ 2 = 9 * A ^ 2 * Real.sqrt B_log ^ 2 by ring,
            Real.sq_sqrt (by linarith)]; exact h4nb_le⟩
      have hlhs_le : 2 * rad + 2 * σ * t_star ≤ 8 * A * σ * Real.sqrt B_log := by
        have h1 := mul_le_mul_of_nonneg_left hrad_le (mul_nonneg zero_le_two hσ.le)
        have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith) :
          t_star ≤ Real.sqrt B_log) (mul_nonneg zero_le_two hσ.le)
        have hA_mul : σ * Real.sqrt B_log ≤ A * σ * Real.sqrt B_log := by
          calc σ * Real.sqrt B_log = 1 * (σ * Real.sqrt B_log) := (one_mul _).symm
            _ ≤ A * (σ * Real.sqrt B_log) := by gcongr
            _ = A * σ * Real.sqrt B_log := by ring
        dsimp [rad]; linarith
      have h120 : Real.sqrt B_log ≤ 120 * (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) := by
        rw [max_eq_right (by linarith : 1 ≤ B_log), ← mul_div_assoc,
          le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), Real.mul_self_sqrt (by linarith)]; linarith
      have h8_le : 8 * A * σ * Real.sqrt B_log ≤ 960 * max 1 (Real.log (16 / β)) * σ *
          (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) := by
        have hcoef : 8 * A * σ ≤ 8 * max 1 (Real.log (16 / β)) * σ := by gcongr
        exact (mul_le_mul hcoef h120 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
      have hle_lhs : (QnMinus z (qWarmup n β (tWarmup n ε β))).toReal -
          (QnPlus z (qWarmup n β (tWarmup n ε β))).toReal + 2 * σ * tWarmup n ε β ≤
          2 * rad + 2 * σ * t_star := by rw [ht_eq] at hqm_le hqp_ge ⊢; linarith
      exact ⟨hobs, hle_lhs.trans (hlhs_le.trans (h8_le.trans (rate_term_scale hσ
        (by linarith) hε_lt1 (mul_max_log_le_cWarmup_sub_one (K := 960) (by norm_num)))))⟩

private lemma warmup_master_ub {n : ℕ} (hn : 1 ≤ n) {θ σ β ε : ℝ} (hσ : 0 < σ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / β) / n)
    (hn_large : cWarmup β ≤ n)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    warmupGoodBound n σ β (tWarmup n ε β) ((cWarmup β - 1) * σ * warmupRate n ε) M := by
  rcases le_or_gt (n * ε ^ 2) (Real.log (4 / β)) with hne_le | hne_gt
  · obtain ⟨hε_lt1, _, _⟩ := eps_lt_one_and_mm hn hβ0 hβ1 hε1
    obtain ⟨hA_gt1, _⟩ := one_lt_log_four_div hβ0 hβ1
    have ht0 : tWarmup n ε β = 0 := by
      rw [tWarmup_def]
      have hle : Real.log (n * ε ^ 2) ≤ Real.log (Real.log (4 / β)) := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)) with h0 | hpos
        · rw [← h0, Real.log_zero]; exact (Real.log_pos hA_gt1).le
        · exact Real.log_le_log hpos hne_le
      rw [max_eq_left (by linarith), Real.sqrt_zero]
    rw [ht0]; exact warmup_small_ne_ub hn hσ hβ0 hβ1 hε0 hε_lt1 le_rfl zero_le_one le_rfl
      (by linarith) (by norm_num) hn_large hM
  · exact warmup_cases234_ub hn hσ hβ0 hβ1 hε0 hε1 hn_large hne_gt hM

/-- High-probability length bound on `ciWarmup n σ α (tWarmup n ε α)` with factor
`cWarmup α - 1`. -/
lemma ciWarmup_tWarmup_length_prob {n : ℕ} (hn : 1 ≤ n) {θ σ α ε : ℝ} (hσ : 0 < σ)
    (hαC : 3000000 / n ≤ α) (hα1 : α ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ENNReal.ofReal (1 - α / 2) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciWarmup n σ α (tWarmup n ε α)).length z ≤
          ENNReal.ofReal ((cWarmup α - 1) * σ *
            (1 / Real.sqrt n +
              Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))))} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  obtain ⟨B, hB_prob, hB_good⟩ :=
    warmup_master_ub hn hσ hα0 hα1 hε0 hε1 (cWarmup_le_of_div_le hn hα0 hα1 hαC) hM
  refine prob_ge_one_sub_of_compl_le _
    ((ciWarmup n σ α (tWarmup n ε α)).measurable_length measurableSet_Iic)
    (by positivity) (fun z hz ↦ ?_) hB_prob
  by_contra hnotB; obtain ⟨hobs, hle⟩ := hB_good z hnotB
  obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n α (tWarmup n ε α))
  apply hz; change (ciWarmup n σ α (tWarmup n ε α)).length z ≤ _
  rw [ConfidenceInterval.length_def, ciWarmup_lower, ciWarmup_upper, hqm, hqp,
    ← EReal.coe_sub, ← EReal.coe_add, intervalLength_coe_coe]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Part (b) of Proposition `prop:all-param-known` (`main.tex:987`). -/
theorem prop_all_param_known_b :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmup n σ α (tWarmup n ε α)).length z ≤
            ENNReal.ofReal (cWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))))} := by
  refine ⟨3000000, by norm_num, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  obtain ⟨hε_lt1, _, _⟩ := eps_lt_one_and_mm hn hα0 hα1 hε1
  refine (ciWarmup_tWarmup_length_prob hn hσ hαC hα1 hε0 hε1 hM).trans (measure_mono fun z hz ↦ ?_)
  have hnn : 0 ≤ σ * warmupRate n ε := mul_nonneg hσ.le (warmupRate_nonneg hε0 hε_lt1)
  exact hz.trans (ENNReal.ofReal_le_ofReal (by dsimp [warmupRate] at hnn ⊢; linarith))

/-- Simultaneous coverage for `ciWarmup` at `σ` implies coverage for `ciWarmupInter` and
`ciWarmupAdaptive` at any upper bound `S ≥ σ`. -/
lemma cov_inter_and_adaptive {n : ℕ} {θ σ S α : ℝ} (hS : σ ≤ S)
    {μ : Measure (Fin n → RStar)}
    (hcov : ENNReal.ofReal (1 - α) ≤ μ {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciWarmup n σ α t).set z}) :
    ENNReal.ofReal (1 - α) ≤ μ {z | θ ∈ (ciWarmupInter n S α).set z} ∧
      ENNReal.ofReal (1 - α) ≤ μ {z | θ ∈ (ciWarmupAdaptive n S α).set z} :=
  ⟨hcov.trans (measure_mono fun z hz ↦ by
      change θ ∈ (ciWarmupInter n S α).set z; rw [ciWarmupInter_set_eq]
      exact Set.mem_iInter₂.mpr fun t ht ↦ ciWarmup_set_mono_sigma hS ht z (hz t ht)),
    hcov.trans (measure_mono fun z hz ↦ by
      change θ ∈ (ciWarmupAdaptive n S α).set z; rw [ciWarmupAdaptive_def]
      exact ciWarmup_set_mono_sigma hS (tHatWarmup_nonneg n S α z) z
        (hz _ (tHatWarmup_nonneg n S α z)))⟩

/-- Proposition `prop:known-sigma-unknown-epsilon` (`main.tex:1093`) for `ciWarmupInter`. -/
theorem prop_known_sigma_unknown_epsilon :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ) (_ : 0 < α) (_ : α ≤ 1) (_ : 0 ≤ ε)
      (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupInter n σ α).set z}) ∧
    (∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupInter n σ α).length z ≤
            ENNReal.ofReal (cWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))))}) := by
  refine ⟨fun {n} hn {θ σ α ε} hσ hα0 hα1 hε0 hε1 {M} hM ↦
    (cov_inter_and_adaptive le_rfl (prop_all_param_known_a hn hσ hα0 hα1 hε0 hε1 hM)).1, ?_⟩
  obtain ⟨C, hC, hb⟩ := prop_all_param_known_b
  exact ⟨C, hC, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦
    (hb hn hσ hαC hα1 hε0 hε1 hM).trans (measure_mono fun z hz ↦
      (ciWarmupInter_length_le n σ α (tWarmup_def n ε α ▸ Real.sqrt_nonneg _) z).trans hz)⟩

/-- Proposition `prop:known-sigma-unknown-epsilon` (`main.tex:1093`) for `ciWarmupAdaptive`. -/
theorem prop_known_sigma_unknown_epsilon_adaptive :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ) (_ : 0 < α) (_ : α ≤ 1) (_ : 0 ≤ ε)
      (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmupAdaptive n σ α).set z}) ∧
    (∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmupAdaptive n σ α).length z ≤
            ENNReal.ofReal (cWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))))}) := by
  refine ⟨fun {n} hn {θ σ α ε} hσ hα0 hα1 hε0 hε1 {M} hM ↦
    (cov_inter_and_adaptive le_rfl (prop_all_param_known_a hn hσ hα0 hα1 hε0 hε1 hM)).2,
    ⟨3000000, by norm_num, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩⟩
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  obtain ⟨hε_lt1, _, _⟩ := eps_lt_one_and_mm hn hα0 hα1 hε1
  refine (ciWarmup_tWarmup_length_prob hn hσ hαC hα1 hε0 hε1 hM).trans (measure_mono fun z hz ↦ ?_)
  have hR_nn : 0 ≤ (cWarmup α - 1) * σ * warmupRate n ε :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_cWarmup α)) hσ.le) (warmupRate_nonneg hε0 hε_lt1)
  refine (ciWarmupAdaptive_length_le hn hσ.le (tWarmup_def n ε α ▸ Real.sqrt_nonneg _) z).trans
    ((add_le_add hz le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add hR_nn (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have hlog_nn := div_nonneg (log_one_div_one_sub_nonneg hε0 hε_lt1)
    (Real.sqrt_nonneg (max 1 (Real.log (n * ε ^ 2))))
  have := mul_nonneg hσ.le hlog_nn
  dsimp [warmupRate]; rw [div_eq_mul_one_div σ]; linarith


end Papers.arxiv_2609_28336

end
