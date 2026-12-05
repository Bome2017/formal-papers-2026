module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_20172.RobbinsIteratedLog

import PaperLib.Probability.Concentration.HartmanWintner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Remark 3 Sharpness and Sub-Iterated-Logarithm Antithetic Regret

Formalizes Remark 3 (`Bounded_CR_content_revised.tex`,
lines 197–227) of `arXiv:2604.20172v3`: zero regret on constant-mean paths, `O(ln ln ln n)` regret
and `R_n / ln ln V_n → 0` on the slow antithetic sequence `a_k = b / √k`, and sharpness of the
leading constant `1` in `limsup R_n / ln ln V_n = 1`.

## Main declarations

* `robbinsMixture_regret_const_mean`
* `exists_antithetic_sqrt_subiterLog_regret`
* `one_le_limsup_log_optimalWealth_div_log_log_of_lilEvent`
* `limsup_robbinsMixture_regret_div_log_log_eq_one_of_lilEvent`
* `ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_isTestSupermartingale`
* `ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_supermartingale_succ`
* `ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_iid`
* `ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_infinitePi`
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * sqrt x := by
  have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  have h2 := log_sqrt hx.le
  linarith

private lemma limsup_ereal_le_of_eventually_le {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ c + ε) :
    Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤ (c : EReal) := by
  have hle : ∀ ε > 0, Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤ ((c + ε : ℝ) : EReal) :=
    fun ε hε ↦ Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
      ((h ε hε).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)
  induction hL : Filter.limsup (fun n ↦ (f n : EReal)) atTop using EReal.rec with
  | bot => exact bot_le
  | top =>
    have := hle 1 zero_lt_one; rw [hL] at this
    exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hgt ↦ ?_)
    have := hle ((r - c) / 2) (by linarith); rw [hL, EReal.coe_le_coe_iff] at this; linarith

/-! ### Remark 3: Zero-path, slow-growth antithetic path, and sharpness of constant 1 -/

/-- **Remark 3 (`\label{rem:regret-sharpness}`, constant zero-deviation path)**: if `X_i = m₀`
for all `i`, then `V_n = 0` and `R_n = 0` for all `n`. -/
theorem robbinsMixture_regret_const_mean {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i = m₀) (n : ℕ) :
    intrinsicVariance X m₀ n = 0 ∧ regret (robbinsMixtureWealth X m₀) X m₀ n = 0 := by
  have hV : intrinsicVariance X m₀ n = 0 := by
    rw [intrinsicVariance_def]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hX i]
  exact ⟨hV, robbinsMixture_regret_of_intrinsicVariance_zero hm0 hm1 hV⟩

private lemma robbinsMixtureWealth_le_of_forall {X : ℕ → ℝ} {m₀ c : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (h : ∀ lam ∈ betInterval m₀, singleBetWealth X m₀ lam n ≤ c) :
    robbinsMixtureWealth X m₀ n ≤ c := by
  have hint2 : IntegrableOn (fun lam ↦ c * robbinsPrior m₀ lam) (betInterval m₀) := by
    have h0 := robbinsPrior_integrableOn_betInterval hm0 hm1
    rw [IntegrableOn] at h0 ⊢; exact h0.const_mul c
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  exact (setIntegral_mono_on (singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n)
    hint2 measurableSet_Icc fun lam hlam ↦
      mul_le_mul_of_nonneg_right (h lam hlam) (robbinsPrior_nonneg hm0 hm1 hlam)).trans_eq
    (by rw [integral_const_mul, robbinsPrior_integral_betInterval hm0 hm1, mul_one])

private lemma regret_robbinsMixture_nonneg {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regret (robbinsMixtureWealth X m₀) X m₀ n := by
  have hle := robbinsMixtureWealth_le_of_forall hm0 hm1 (X := X) (n := n)
    fun _ hlam ↦ singleBetWealth_le_optimalWealth hlam
  rw [regret_def]; linarith [log_le_log (robbinsMixtureWealth_pos hm0 hm1 hX) hle]

private noncomputable def antitheticSqrtSeq (m₀ b : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then m₀ + b / sqrt (((i / 2 : ℕ) : ℝ) + 1)
  else m₀ - b / sqrt (((i / 2 : ℕ) : ℝ) + 1)

private lemma antitheticSqrtSeq_even (m₀ b : ℝ) (k : ℕ) :
    antitheticSqrtSeq m₀ b (2 * k) = m₀ + b / sqrt ((k : ℝ) + 1) := by
  have h0 : (2 * k) % 2 = 0 := by omega
  have hd : (2 * k) / 2 = k := by omega
  simp [antitheticSqrtSeq, h0, hd]

private lemma antitheticSqrtSeq_odd (m₀ b : ℝ) (k : ℕ) :
    antitheticSqrtSeq m₀ b (2 * k + 1) = m₀ - b / sqrt ((k : ℝ) + 1) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [antitheticSqrtSeq, h1, hd]

private lemma antitheticSqrtSeq_mem_Icc {m₀ b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (i : ℕ) :
    antitheticSqrtSeq m₀ b i ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ sqrt (((i / 2 : ℕ) : ℝ) + 1) :=
    one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg (i / 2)))
  have ha_le : b / sqrt (((i / 2 : ℕ) : ℝ) + 1) ≤ betaLow m₀ :=
    ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hb0.le h1)).trans hb1
  have ha_nn : 0 ≤ b / sqrt (((i / 2 : ℕ) : ℝ) + 1) := by positivity
  have hbl := betaLow_le_left m₀; have hbr := betaLow_le_one_sub m₀
  dsimp only [antitheticSqrtSeq]; split_ifs <;> constructor <;> linarith

private lemma singleBetWealth_antitheticSqrtSeq_even (m₀ b lam : ℝ) (k : ℕ) :
    singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam (2 * k) =
      ∏ j ∈ range k, (1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, singleBetWealth_succ,
      singleBetWealth_succ, ih, prod_range_succ, antitheticSqrtSeq_even, antitheticSqrtSeq_odd]
    rw [← show (b / sqrt ((k : ℝ) + 1)) ^ 2 = b ^ 2 / ((k : ℝ) + 1) by
      rw [div_pow, sq_sqrt (by positivity)]]
    ring

private lemma singleBetWealth_antitheticSqrtSeq_le {m₀ b lam : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀)
    (hlam : lam ∈ betInterval m₀) (k : ℕ) :
    singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam (2 * k) ≤ 1 ∧
      singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam (2 * k + 1) ≤ 2 := by
  have hbl := betaLow_pos hm0 hm1
  have habs_lam : |lam| ≤ 1 / betaLow m₀ := by
    rw [mem_betInterval_iff] at hlam
    exact abs_le.mpr ⟨by linarith [one_div_le_one_div_of_le hbl (betaLow_le_left m₀)],
      hlam.2.trans (one_div_le_one_div_of_le hbl (betaLow_le_one_sub m₀))⟩
  have hsq_lam : lam ^ 2 ≤ (1 / betaLow m₀) ^ 2 :=
    (sq_abs lam).symm ▸ sq_le_sq' (by linarith [abs_nonneg lam]) habs_lam
  have hfac_bounds : ∀ j : ℕ, 0 ≤ 1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)) ∧
      1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)) ≤ 1 := fun j ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hdiv_le : b ^ 2 / ((j : ℝ) + 1) ≤ betaLow m₀ ^ 2 :=
      ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right (sq_nonneg b) hj1)).trans
        (sq_le_sq' (by linarith) hb1)
    have hprod_le : lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)) ≤ 1 :=
      (mul_le_mul hsq_lam hdiv_le (by positivity) (by positivity)).trans_eq
        (by field_simp [hbl.ne'])
    have hnn : 0 ≤ lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith⟩
  have heven : singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam (2 * k) ≤ 1 := by
    rw [singleBetWealth_antitheticSqrtSeq_even]
    simpa only [prod_const_one] using
      Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ (hfac_bounds j).1)
        fun j _ ↦ (hfac_bounds j).2
  have hstep_le : 1 - lam * (antitheticSqrtSeq m₀ b (2 * k) - m₀) ≤ 2 := by
    rw [antitheticSqrtSeq_even, add_sub_cancel_left]
    have h1 : (1 : ℝ) ≤ sqrt ((k : ℝ) + 1) :=
      one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have ha_le : b / sqrt ((k : ℝ) + 1) ≤ betaLow m₀ :=
      ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hb0.le h1)).trans hb1
    have hmul : |lam * (b / sqrt ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hb0.le (sqrt_nonneg _))]
      exact (mul_le_mul habs_lam ha_le (by positivity) (by positivity)).trans_eq
        (one_div_mul_cancel hbl.ne')
    linarith [neg_abs_le (lam * (b / sqrt ((k : ℝ) + 1)))]
  refine ⟨heven, ?_⟩
  rw [singleBetWealth_succ]
  exact (mul_le_mul heven hstep_le
    (one_sub_mul_nonneg hm0 hm1 hlam (antitheticSqrtSeq_mem_Icc hb0 hb1 (2 * k)))
    zero_le_one).trans (by norm_num)

private lemma singleBetWealth_antitheticSqrtSeq_le_two {m₀ b lam : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀)
    (hlam : lam ∈ betInterval m₀) (n : ℕ) :
    singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam n ≤ 2 := by
  have hpair := singleBetWealth_antitheticSqrtSeq_le hm0 hm1 hb0 hb1 hlam (n / 2)
  rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with hn | hn
  · rw [hn]; linarith [hpair.1]
  · rw [hn]; exact hpair.2

private lemma robbinsMixtureWealth_antitheticSqrtSeq_le_two {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (n : ℕ) :
    robbinsMixtureWealth (antitheticSqrtSeq m₀ b) m₀ n ≤ 2 :=
  robbinsMixtureWealth_le_of_forall hm0 hm1
    fun _ hlam ↦ singleBetWealth_antitheticSqrtSeq_le_two hm0 hm1 hb0 hb1 hlam n

private lemma optimalWealth_antitheticSqrtSeq_le_two {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (n : ℕ) :
    optimalWealth (antitheticSqrtSeq m₀ b) m₀ n ≤ 2 := by
  rw [optimalWealth_def]
  refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact singleBetWealth_antitheticSqrtSeq_le_two hm0 hm1 hb0 hb1 hlam n

private lemma log_succ_le_harmonic_sum (k : ℕ) :
    log ((k : ℝ) + 1) ≤ ∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2) hk1)
    rw [log_div (by positivity) hk1.ne'] at h
    have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']; ring
    linarith

private lemma harmonic_sum_succ_le_one_add_log (k : ℕ) :
    ∑ j ∈ range (k + 1), (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + log ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h := log_le_sub_one_of_pos (div_pos hk1 hk2)
    rw [log_div hk1.ne' hk2.ne'] at h
    have heq : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) := by
      field_simp [hk2.ne']; ring
    linarith

private lemma intrinsicVariance_antitheticSqrtSeq_even (m₀ b : ℝ) (k : ℕ) :
    intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ (2 * k) =
      2 * b ^ 2 * ∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, intrinsicVariance_succ,
      intrinsicVariance_succ, ih, sum_range_succ, antitheticSqrtSeq_even,
      antitheticSqrtSeq_odd]
    have hev : (m₀ + b / sqrt ((k : ℝ) + 1) - m₀) ^ 2 = b ^ 2 / ((k : ℝ) + 1) := by
      rw [add_sub_cancel_left, div_pow, sq_sqrt (by positivity)]
    have hodd : (m₀ - b / sqrt ((k : ℝ) + 1) - m₀) ^ 2 = b ^ 2 / ((k : ℝ) + 1) := by
      rw [show m₀ - b / sqrt ((k : ℝ) + 1) - m₀ = -(b / sqrt ((k : ℝ) + 1)) by ring, neg_sq,
        div_pow, sq_sqrt (by positivity)]
    rw [hev, hodd]; ring

private lemma intrinsicVariance_antitheticSqrtSeq_ge_log_succ (m₀ b : ℝ) (n : ℕ) :
    2 * b ^ 2 * log (((n / 2 : ℕ) : ℝ) + 1) ≤
      intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n := by
  have h1 := mul_le_mul_of_nonneg_left (log_succ_le_harmonic_sum (n / 2))
    (by positivity : 0 ≤ 2 * b ^ 2)
  rw [← intrinsicVariance_antitheticSqrtSeq_even m₀ b (n / 2)] at h1
  exact h1.trans (intrinsicVariance_mono (antitheticSqrtSeq m₀ b) m₀ (by omega))

private lemma intrinsicVariance_antitheticSqrtSeq_ge_two_mul_log (m₀ b : ℝ) (n : ℕ)
    (hn : 2 ≤ n) :
    2 * b ^ 2 * log ((n : ℝ) / 2) ≤ intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
    have : (n : ℝ) ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
    linarith
  exact (mul_le_mul_of_nonneg_left (log_le_log hn_pos hle) (by positivity)).trans
    (intrinsicVariance_antitheticSqrtSeq_ge_log_succ m₀ b n)

private lemma intrinsicVariance_antitheticSqrtSeq_le (m₀ b : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n ≤ 2 * b ^ 2 * (1 + log (n : ℝ)) := by
  have hmono : intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n ≤
      intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ (2 * (n / 2 + 1)) :=
    intrinsicVariance_mono (antitheticSqrtSeq m₀ b) m₀ (by omega)
  rw [intrinsicVariance_antitheticSqrtSeq_even m₀ b (n / 2 + 1)] at hmono
  have hcast : ((n / 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : n / 2 + 1 ≤ n)
  have hlog := log_le_log (by positivity : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) + 1) hcast
  exact hmono.trans ((mul_le_mul_of_nonneg_left
    ((harmonic_sum_succ_le_one_add_log (n / 2)).trans (add_le_add_right hlog 1))
    (by positivity : 0 ≤ 2 * b ^ 2)))

private lemma antitheticSqrtSeq_tendsto_intrinsicVariance (m₀ : ℝ) {b : ℝ} (hb0 : 0 < b) :
    Tendsto (intrinsicVariance (antitheticSqrtSeq m₀ b) m₀) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  have hbase : Tendsto (fun n : ℕ ↦ 2 * b ^ 2 * log ((n : ℝ) / 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbase.eventually_ge_atTop M)
  exact Filter.eventually_atTop.mpr ⟨max N 2, fun n hn ↦
    (hN n ((le_max_left _ _).trans hn)).trans
      (intrinsicVariance_antitheticSqrtSeq_ge_two_mul_log m₀ b n ((le_max_right _ _).trans hn))⟩

private lemma hasDerivAt_robbinsAntideriv' {m₀ lam : ℝ} (hm1 : m₀ < 1)
    (hlam : lam ∈ Set.Ioc 0 (1 / (1 - m₀))) :
    HasDerivAt (fun x ↦ robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * x)))))
      (robbinsPrior m₀ lam) lam := by
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hu0 : 0 < (1 - m₀) * lam := mul_pos hm1_pos hlam.1
  have hu1 : (1 - m₀) * lam ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlam.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')
  obtain ⟨_, hl1, _⟩ := six_point_six_exp_div_gt hu0 hu1
  let c : ℝ := 6.6 * exp 1 / (1 - m₀)
  have hdu : HasDerivAt (fun x : ℝ ↦ 6.6 * exp 1 / ((1 - m₀) * x)) (c * -(lam ^ 2)⁻¹) lam :=
    ((hasDerivAt_inv hlam.1.ne').const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [c]; rw [div_mul_eq_div_div, div_eq_mul_inv])
  have hlog1 : HasDerivAt (fun x ↦ log (6.6 * exp 1 / ((1 - m₀) * x))) (-1 / lam) lam :=
    (hdu.log (div_pos (by positivity) hu0).ne').congr_deriv
      (by dsimp only [c]; field_simp [hm1_pos.ne', hlam.1.ne'])
  refine (((hlog1.log (by linarith)).const_mul 2).inv (by positivity)).const_mul
    robbinsConstant |>.congr_deriv ?_
  rw [robbinsPrior_of_pos hlam.1]; field_simp [hlam.1.ne']

private lemma robbinsPrior_integral_Ioo_ge {m₀ r : ℝ} (hm1 : m₀ < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / (1 - m₀)) :
    robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * r)))) ≤
      ∫ lam in Set.Ioo 0 r, robbinsPrior m₀ lam := by
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  let F : ℝ → ℝ := fun x ↦ robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * x))))
  let a : ℕ → ℝ := fun k ↦ r / (k + 2 : ℝ)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ div_pos hr0 (by positivity)
  have ha_lt_r : ∀ k : ℕ, a k < r := fun k ↦ div_lt_self hr0 (by norm_cast; omega)
  have hsub_full : ∀ k : ℕ, Set.Icc (a k) r ⊆ Set.Ioc 0 (1 / (1 - m₀)) := fun k _ hx ↦
    ⟨(ha_pos k).trans_le hx.1, hx.2.trans hr1⟩
  have hint_r : IntegrableOn (robbinsPrior m₀) (Set.Ioo 0 r) :=
    (robbinsPrior_integrableOn_pos hm1).mono_set fun _ hx ↦ ⟨hx.1, hx.2.trans_le hr1⟩
  have hnn_r : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 r)] robbinsPrior m₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (robbinsPrior_pos_of_mem_Ioc hm1 ⟨hx.1, hx.2.le.trans hr1⟩).le
  have hle : ∀ k : ℕ, F r - F (a k) ≤ ∫ lam in Set.Ioo 0 r, robbinsPrior m₀ lam := fun k ↦ by
    have hlog_pos : ∀ x ∈ Set.Icc (a k) r,
        1 < log (6.6 * exp 1 / ((1 - m₀) * x)) ∧
          0 < log (log (6.6 * exp 1 / ((1 - m₀) * x))) := fun x hx ↦ by
      have hx' := hsub_full k hx
      exact (six_point_six_exp_div_gt (mul_pos hm1_pos hx'.1)
        ((mul_le_mul_of_nonneg_left hx'.2 hm1_pos.le).trans_eq
          (mul_one_div_cancel hm1_pos.ne'))).2
    have hcont : ContinuousOn (robbinsPrior m₀) (Set.Icc (a k) r) := by
      have hl1 : ContinuousOn (fun x ↦ log (6.6 * exp 1 / ((1 - m₀) * x))) (Set.Icc (a k) r) :=
        ContinuousOn.log (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun x hx ↦ (mul_pos hm1_pos ((ha_pos k).trans_le hx.1)).ne')
          fun x hx ↦ (div_pos (by positivity) (mul_pos hm1_pos ((ha_pos k).trans_le hx.1))).ne'
      refine ((continuousOn_const (c := robbinsConstant)).div
        (((continuousOn_const.mul continuousOn_id).mul hl1).mul
          ((hl1.log fun x hx ↦ by linarith [(hlog_pos x hx).1]).pow 2))
        fun x hx ↦ (mul_pos (mul_pos (mul_pos (by norm_num) ((ha_pos k).trans_le hx.1))
          (zero_lt_one.trans (hlog_pos x hx).1)) (sq_pos_of_pos (hlog_pos x hx).2)).ne').congr
        fun x hx ↦ robbinsPrior_of_pos ((ha_pos k).trans_le hx.1)
    have hftc : ∫ x in Set.Ioo (a k) r, robbinsPrior m₀ x = F r - F (a k) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ha_lt_r k).le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ hasDerivAt_robbinsAntideriv' hm1
            (hsub_full k (Set.uIcc_of_le (ha_lt_r k).le ▸ hx)))
          (hcont.intervalIntegrable_of_Icc (ha_lt_r k).le)]
    rw [← hftc]
    have hsub_k : Set.Ioo (a k) r ⊆ Set.Ioo 0 r := fun _ hx ↦ ⟨(ha_pos k).trans hx.1, hx.2⟩
    exact setIntegral_mono_set hint_r hnn_r hsub_k.eventuallySubset
  have hF_tendsto : Tendsto (fun k ↦ F (a k)) atTop (𝓝 0) := by
    have harg : Tendsto (fun k : ℕ ↦ 6.6 * exp 1 / ((1 - m₀) * a k)) atTop atTop := by
      rw [show (fun k : ℕ ↦ 6.6 * exp 1 / ((1 - m₀) * a k)) =
          fun k : ℕ ↦ (6.6 * exp 1 / ((1 - m₀) * r)) * (k + 2 : ℝ) from by
        ext k; simp only [a]
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm1_pos.ne', hr0.ne', hk2]]
      exact Tendsto.const_mul_atTop (div_pos (by positivity) (mul_pos hm1_pos hr0))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp harg)))
  exact le_of_tendsto (by simpa only [sub_zero] using tendsto_const_nhds.sub hF_tendsto)
    (Eventually.of_forall hle)

private lemma singleBetWealth_antitheticSqrtSeq_ge_of_Ioo {m₀ b lam : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (n : ℕ)
    (hlam_pos : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (hlam_sq : lam ^ 2 ≤ 1 / (4 * (1 + intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n))) :
    (1 / 2 : ℝ) * exp (-(1 / 4)) ≤ singleBetWealth (antitheticSqrtSeq m₀ b) m₀ lam n := by
  set X := antitheticSqrtSeq m₀ b
  set V := intrinsicVariance X m₀ n
  set k := n / 2
  have hV_nn : 0 ≤ V := intrinsicVariance_nonneg X m₀ n
  have hfac_lb : ∀ j ∈ range k,
      0 < 1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)) ∧
        -(2 * (lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)))) ≤
          log (1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1))) := fun j _ ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hb_half : b ≤ 1 / 2 := hb1.trans (betaLow_le_half m₀)
    have hdiv_le : b ^ 2 / ((j : ℝ) + 1) ≤ 1 / 4 :=
      ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right (sq_nonneg b) hj1)).trans
        (by nlinarith)
    set u : ℝ := lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1))
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      have hsq : lam ^ 2 ≤ 1 / 4 := by nlinarith
      dsimp only [u]; nlinarith
    have hlog := log_one_sub_ge_sub_sq (abs_le.mpr ⟨by linarith, hu_le⟩)
    have hu_sq : u ^ 2 ≤ u := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have hev_pos : 0 < singleBetWealth X m₀ lam (2 * k) := by
    rw [singleBetWealth_antitheticSqrtSeq_even]; exact prod_pos fun j hj ↦ (hfac_lb j hj).1
  have hev_log : -(1 / 4 : ℝ) ≤ log (singleBetWealth X m₀ lam (2 * k)) := by
    rw [singleBetWealth_antitheticSqrtSeq_even, Real.log_prod fun j hj ↦ (hfac_lb j hj).1.ne']
    have hsum_lb := sum_le_sum fun j hj ↦ (hfac_lb j hj).2
    have hsum_eq : ∑ j ∈ range k, -(2 * (lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)))) =
        -(lam ^ 2 * intrinsicVariance X m₀ (2 * k)) := by
      rw [intrinsicVariance_antitheticSqrtSeq_even]
      have heq : ∀ j ∈ range k, -(2 * (lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1)))) =
          -(lam ^ 2 * (2 * b ^ 2)) * (1 / ((j : ℝ) + 1)) := fun j _ ↦ by ring
      rw [sum_congr rfl heq, ← mul_sum]; ring
    have hlamV : lam ^ 2 * V ≤ 1 / 4 := by
      calc lam ^ 2 * V ≤ (1 / (4 * (1 + V))) * V := mul_le_mul_of_nonneg_right hlam_sq hV_nn
        _ = V / (4 * (1 + V)) := by ring
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmul_le : lam ^ 2 * intrinsicVariance X m₀ (2 * k) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (intrinsicVariance_mono X m₀ (by omega))
        (sq_nonneg lam)).trans hlamV
    linarith
  have hev_ge : exp (-(1 / 4)) ≤ singleBetWealth X m₀ lam (2 * k) :=
    (exp_le_exp.mpr hev_log).trans_eq (exp_log hev_pos)
  rcases (by omega : n = 2 * k ∨ n = 2 * k + 1) with hn | hn
  · rw [hn]; linarith [exp_pos (-(1 / 4 : ℝ))]
  · rw [hn, singleBetWealth_succ]
    dsimp only [X]
    rw [antitheticSqrtSeq_even, add_sub_cancel_left]
    have h1 : (1 : ℝ) ≤ sqrt ((k : ℝ) + 1) :=
      one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have ha_le : b / sqrt ((k : ℝ) + 1) ≤ 1 / 2 :=
      ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hb0.le h1)).trans
        (hb1.trans (betaLow_le_half m₀))
    have hstep : 1 / 2 ≤ 1 - lam * (b / sqrt ((k : ℝ) + 1)) := by
      have hmul : lam * (b / sqrt ((k : ℝ) + 1)) ≤ 1 / 4 := by nlinarith
      linarith
    exact (mul_le_mul hev_ge hstep (by norm_num)
      ((exp_pos _).le.trans hev_ge)).trans_eq' (mul_comm _ _)

private lemma robbinsMixtureWealth_antitheticSqrtSeq_ge {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (n : ℕ) :
    ((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant) /
        (2 * log (log (14 * exp 1 / betaLow m₀ *
          (1 + sqrt (intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n))))) ≤
      robbinsMixtureWealth (antitheticSqrtSeq m₀ b) m₀ n := by
  set X := antitheticSqrtSeq m₀ b
  set V := intrinsicVariance X m₀ n
  have hV_nn : 0 ≤ V := intrinsicVariance_nonneg X m₀ n
  set r : ℝ := 1 / (2 * sqrt (1 + V))
  have hsq1V_ge : 1 ≤ sqrt (1 + V) := one_le_sqrt.mpr (by linarith)
  have hsq1V_pos : 0 < sqrt (1 + V) := zero_lt_one.trans_le hsq1V_ge
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos two_pos hsq1V_pos)
  have hr_le_half : r ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hr_le_end : r ≤ 1 / (1 - m₀) :=
    hr_le_half.trans ((by rw [lt_div_iff₀ hm1_pos]; linarith : (1 / 2 : ℝ) < 1 / (1 - m₀)).le)
  have hsub_pos : Set.Ioo 0 r ⊆ Set.Ioo 0 (1 / (1 - m₀)) :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_le hr_le_end⟩
  have hsub_bet : Set.Ioo 0 r ⊆ betInterval m₀ := fun _ hx ↦ by
    rw [mem_betInterval_iff]
    exact ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).le.trans hx.1.le, hx.2.le.trans hr_le_end⟩
  have hbl := betaLow_pos hm0 hm1
  set c₀ : ℝ := (1 / 2 : ℝ) * exp (-(1 / 4))
  have hint_pos : IntegrableOn (robbinsPrior m₀) (Set.Ioo 0 r) :=
    (robbinsPrior_integrableOn_pos hm1).mono_set hsub_pos
  have hint_c : IntegrableOn (fun lam ↦ c₀ * robbinsPrior m₀ lam) (Set.Ioo 0 r) := by
    have h := hint_pos; rw [IntegrableOn] at h ⊢; exact h.const_mul c₀
  have hint_mix := singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n
  have hw_lb : ∀ lam ∈ Set.Ioo 0 r, c₀ ≤ singleBetWealth X m₀ lam n := fun lam hlam ↦ by
    have hlam_sq : lam ^ 2 ≤ 1 / (4 * (1 + V)) := by
      have h1 : lam ^ 2 ≤ r ^ 2 := by nlinarith [hlam.1, hlam.2]
      have h2 : r ^ 2 = 1 / (4 * (1 + V)) := by
        dsimp only [r]; rw [div_pow, one_pow, mul_pow, sq_sqrt (by linarith)]; ring
      linarith
    exact singleBetWealth_antitheticSqrtSeq_ge_of_Ioo hm0 hm1 hb0 hb1 n hlam.1
      (hlam.2.le.trans hr_le_half) hlam_sq
  have hmono1 : c₀ * ∫ lam in Set.Ioo 0 r, robbinsPrior m₀ lam ≤
      ∫ lam in Set.Ioo 0 r, singleBetWealth X m₀ lam n * robbinsPrior m₀ lam := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_c (hint_mix.mono_set hsub_bet) measurableSet_Ioo
      fun lam hlam ↦ mul_le_mul_of_nonneg_right (hw_lb lam hlam)
        (robbinsPrior_nonneg hm0 hm1 (hsub_bet hlam))
  have hmono2 : ∫ lam in Set.Ioo 0 r, singleBetWealth X m₀ lam n * robbinsPrior m₀ lam ≤
      robbinsMixtureWealth X m₀ n := by
    rw [robbinsMixtureWealth_def, mixtureWealth_def]
    refine setIntegral_mono_set hint_mix ?_ hsub_bet.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
    exact mul_nonneg
      (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ antitheticSqrtSeq_mem_Icc hb0 hb1 i) hlam)
      (robbinsPrior_nonneg hm0 hm1 hlam)
  obtain ⟨hexp_lt, _, hl2_pos⟩ := six_point_six_exp_div_gt (mul_pos hm1_pos hr_pos)
    ((mul_le_mul_of_nonneg_left hr_le_end hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne'))
  have harg_le : 6.6 * exp 1 / ((1 - m₀) * r) ≤ 14 * exp 1 / betaLow m₀ * (1 + sqrt V) := by
    have h1 : 6.6 * exp 1 / ((1 - m₀) * r) = 13.2 * exp 1 / (1 - m₀) * sqrt (1 + V) := by
      dsimp only [r]; field_simp [hm1_pos.ne', hsq1V_pos.ne']; ring
    have hsq_le : sqrt (1 + V) ≤ 1 + sqrt V := by
      have h : sqrt (1 + V) ^ 2 ≤ (1 + sqrt V) ^ 2 := by
        rw [sq_sqrt (by linarith)]; nlinarith [sqrt_nonneg V, sq_sqrt hV_nn]
      nlinarith [sqrt_nonneg V]
    have hcoeff : 13.2 * exp 1 / (1 - m₀) ≤ 14 * exp 1 / betaLow m₀ :=
      (div_le_div_of_nonneg_right (by linarith [exp_pos 1]) hm1_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hbl (betaLow_le_one_sub m₀))
    rw [h1]; exact mul_le_mul hcoeff hsq_le (sqrt_nonneg _) (by positivity)
  have hl2_le := (iterLog_mono hexp_lt harg_le).1
  have hdiv_ge : robbinsConstant / (2 * log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)))) ≤
      robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * r)))) :=
    div_le_div_of_nonneg_left robbinsConstant_pos.le (by linarith) (by linarith)
  have hfinal := mul_le_mul_of_nonneg_left
    (hdiv_ge.trans (robbinsPrior_integral_Ioo_ge hm1 hr_pos hr_le_end)) (show 0 ≤ c₀ by positivity)
  have heq_lhs : ((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant) /
      (2 * log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)))) =
      c₀ * (robbinsConstant / (2 * log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))))) := by
    dsimp only [c₀]; ring
  exact heq_lhs.trans_le (hfinal.trans (hmono1.trans hmono2))

private lemma exp_exp_one_lt_robbinsArg {m₀ : ℝ} (V : ℝ) (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    exp (exp 1) < 14 * exp 1 / betaLow m₀ * (1 + sqrt V) := by
  have hbl := betaLow_pos hm0 hm1
  have h1 : 14 * exp 1 ≤ 14 * exp 1 / betaLow m₀ :=
    (le_div_iff₀ hbl).mpr (mul_le_of_le_one_right (by positivity)
      ((betaLow_le_half m₀).trans (by norm_num)))
  have hexp3 : exp (exp 1) < 14 * exp 1 := by
    have h3 : exp (exp 1) < exp 3 := exp_lt_exp.mpr (exp_one_lt_d9.trans (by norm_num))
    have h3' : exp 3 = exp 1 * exp 1 * exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    nlinarith [exp_pos 1, exp_one_lt_d9]
  exact hexp3.trans_le
    (h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [sqrt_nonneg V])))

private lemma regret_antitheticSqrtSeq_le {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (n : ℕ) :
    regret (robbinsMixtureWealth (antitheticSqrtSeq m₀ b) m₀)
        (antitheticSqrtSeq m₀ b) m₀ n ≤
      log (8 * exp (1 / 4) / robbinsConstant) +
        log (log (log (14 * exp 1 / betaLow m₀ *
          (1 + sqrt (intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n))))) := by
  set X := antitheticSqrtSeq m₀ b
  set B : ℝ := 14 * exp 1 / betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))
  have hl1 : exp 1 < log B :=
    (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) (exp_exp_one_lt_robbinsArg _ hm0 hm1))
  have hl2_pos : 0 < log (log B) := zero_lt_one.trans ((log_exp 1).symm.trans_lt
    (log_lt_log (exp_pos 1) hl1))
  have hnum_pos : 0 < (1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant :=
    mul_pos (mul_pos (by norm_num) (exp_pos _)) robbinsConstant_pos
  have hden_pos : 0 < 2 * log (log B) := mul_pos two_pos hl2_pos
  have hW_log := log_le_log (div_pos hnum_pos hden_pos)
    (robbinsMixtureWealth_antitheticSqrtSeq_ge hm0 hm1 hb0 hb1 n)
  have hopt_log := log_le_log (optimalWealth_pos (X := X) hm0 hm1 n)
    (optimalWealth_antitheticSqrtSeq_le_two hm0 hm1 hb0 hb1 n)
  have hlog_split :
      log (((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant) / (2 * log (log B))) =
        log ((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant / 2) - log (log (log B)) := by
    rw [log_div hnum_pos.ne' hden_pos.ne', log_mul two_ne_zero hl2_pos.ne',
      log_div hnum_pos.ne' two_ne_zero]
    ring
  have hconst_eq :
      log 2 - log ((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant / 2) =
        log (8 * exp (1 / 4) / robbinsConstant) := by
    rw [← log_div two_ne_zero (div_pos hnum_pos two_pos).ne']
    congr 1
    rw [show (2 : ℝ) / ((1 / 2 : ℝ) * exp (-(1 / 4)) * robbinsConstant / 2) =
        8 * (exp (-(1 / 4)))⁻¹ / robbinsConstant by ring, ← exp_neg, neg_neg]
  rw [regret_def]; rw [hlog_split] at hW_log; linarith

private lemma iterLog3_robbinsArg_le {A x : ℝ} (hA : exp (exp 1) < A) (hx : exp 1 < x)
    (hAx : log A ≤ 2 * x) :
    log (log A) ≤ log 2 + log x ∧ log (log (log A)) ≤ log 2 + 2 * sqrt (log x) := by
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hlx : 1 < log x := one_lt_log_of_exp_one_lt hx
  have hlA : 1 < log A :=
    (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1)
      ((exp_lt_exp.mpr (one_lt_exp_iff.mpr zero_lt_one)).trans hA))
  have hll : log (log A) ≤ log 2 + log x :=
    (log_le_log (zero_lt_one.trans hlA) hAx).trans_eq (log_mul two_ne_zero hx_pos.ne')
  have h2 : log 2 + log x ≤ 2 * log x := by linarith [log_two_lt_d9]
  have hlll : log (log (log A)) ≤ log 2 + 2 * sqrt (log x) :=
    ((log_le_log (log_pos hlA) (hll.trans h2)).trans_eq
      (log_mul two_ne_zero (zero_lt_one.trans hlx).ne')).trans
      (by linarith [log_le_two_mul_sqrt (zero_lt_one.trans hlx)])
  exact ⟨hll, hlll⟩

private lemma eventually_regret_antitheticSqrtSeq_le_mul_log_log_log {m₀ b ε : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      regret (robbinsMixtureWealth (antitheticSqrtSeq m₀ b) m₀)
          (antitheticSqrtSeq m₀ b) m₀ n ≤
        (4 / 3 + ε) * log (log (log (n : ℝ))) := by
  set X := antitheticSqrtSeq m₀ b
  have hv : villeEvent (robbinsMixtureWealth X m₀) (1 / 2) := fun n _ ↦ by
    have := robbinsMixtureWealth_antitheticSqrtSeq_le_two hm0 hm1 hb0 hb1 n; linarith
  obtain ⟨C, hville⟩ := robbinsMixture_regret_ville m₀ ⟨hm0, hm1⟩
  let C_rem : ℝ := |C + 5 * log 2|
  let K₁ : ℝ := 14 * exp 1 / betaLow m₀ * (2 + 4 * b ^ 2)
  have hK₁_pos : 0 < K₁ := by have := betaLow_pos hm0 hm1; positivity
  let T₀ : ℝ := max 1 (max (|log K₁|) (((C_rem + 16 / 3) / ε) ^ 2))
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (exp (exp T₀)))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn_gt : exp (exp (exp T₀)) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hexpT₀_gt1 : 1 < exp T₀ := one_lt_exp_iff.mpr (zero_lt_one.trans_le hT₀_ge1)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn_gt; linarith [exp_pos (exp (exp T₀))]
  set L₁ : ℝ := log (n : ℝ); set L₂ : ℝ := log L₁; set L₃ : ℝ := log L₂
  have hL₁_gt : exp (exp T₀) < L₁ :=
    (log_exp _).symm.trans_lt (log_lt_log (exp_pos _) hn_gt)
  have hL₁_gt1 : 1 < L₁ := (one_lt_exp_iff.mpr (zero_lt_one.trans hexpT₀_gt1)).trans hL₁_gt
  have hL₂_gt : exp T₀ < L₂ := (log_exp _).symm.trans_lt (log_lt_log (exp_pos _) hL₁_gt)
  have hL₃_gt : T₀ < L₃ := (log_exp _).symm.trans_lt (log_lt_log (exp_pos _) hL₂_gt)
  have hL₃_pos : 0 < L₃ := zero_lt_one.trans (hT₀_ge1.trans_lt hL₃_gt)
  set V := intrinsicVariance X m₀ n
  have hV_nn : 0 ≤ V := intrinsicVariance_nonneg X m₀ n
  have hV_ub := intrinsicVariance_antitheticSqrtSeq_le m₀ b n hn1
  have hbl := betaLow_pos hm0 hm1
  set A : ℝ := 14 * exp 1 / betaLow m₀ * (1 + sqrt V)
  have harg_le : A ≤ K₁ * L₁ := by
    have hsq_le : sqrt V ≤ 1 + V := by
      have : sqrt V ^ 2 ≤ (1 + V) ^ 2 := by rw [sq_sqrt hV_nn]; nlinarith
      nlinarith [sqrt_nonneg V]
    have h1V_le : 1 + sqrt V ≤ (2 + 4 * b ^ 2) * L₁ := by
      have h1 : 1 + sqrt V ≤ 2 + 2 * b ^ 2 + 2 * b ^ 2 * L₁ := by linarith
      nlinarith [hL₁_gt1, sq_nonneg b]
    exact (mul_le_mul_of_nonneg_left h1V_le (by positivity)).trans_eq (by dsimp only [K₁]; ring)
  have hlogK₁_le : log K₁ ≤ L₂ := by
    have h1 : |log K₁| ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : L₃ ≤ L₂ := by
      linarith [log_le_sub_one_of_pos (zero_lt_one.trans (hexpT₀_gt1.trans hL₂_gt))]
    exact (le_abs_self (log K₁)).trans (h1.trans (hL₃_gt.le.trans h2))
  have hlogA_le : log A ≤ 2 * L₂ :=
    (log_le_log (by positivity) harg_le).trans_eq
      (log_mul hK₁_pos.ne' (zero_lt_one.trans hL₁_gt1).ne') |>.trans (by linarith)
  obtain ⟨hllA_le, hlllA_le⟩ := iterLog3_robbinsArg_le
    (exp_exp_one_lt_robbinsArg V hm0 hm1) ((exp_le_exp.mpr hT₀_ge1).trans_lt hL₂_gt) hlogA_le
  have hreg := hville (1 / 2) ⟨by norm_num, by norm_num⟩ X n hn1
    (fun i _ ↦ antitheticSqrtSeq_mem_Icc hb0 hb1 i) hv
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hreg
  have h1 : ((C_rem + 16 / 3) / ε) ^ 2 ≤ L₃ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL₃_gt.le
  have h2 : (C_rem + 16 / 3) / ε ≤ sqrt L₃ :=
    (sqrt_sq (by positivity)).symm.trans_le (sqrt_le_sqrt h1)
  have hmul : (C_rem + 16 / 3) * sqrt L₃ ≤ ε * L₃ := by
    calc (C_rem + 16 / 3) * sqrt L₃ ≤ (ε * sqrt L₃) * sqrt L₃ :=
          mul_le_mul_of_nonneg_right (((div_le_iff₀ hε).mp h2).trans_eq (mul_comm _ _))
            (sqrt_nonneg L₃)
      _ = ε * L₃ := by rw [mul_assoc, mul_self_sqrt hL₃_pos.le]
  rw [add_mul] at hmul
  have hsq1 : 1 ≤ sqrt L₃ := one_le_sqrt.mpr (hT₀_ge1.trans_lt hL₃_gt).le
  have hc_mul : C + 5 * log 2 ≤ C_rem * sqrt L₃ :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hsq1)
  linarith

private lemma tendsto_regret_antitheticSqrtSeq_div_log_log {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) :
    Tendsto
      (fun n ↦ regret (robbinsMixtureWealth (antitheticSqrtSeq m₀ b) m₀)
        (antitheticSqrtSeq m₀ b) m₀ n /
        log (log (intrinsicVariance (antitheticSqrtSeq m₀ b) m₀ n)))
      atTop (𝓝 0) := by
  set X := antitheticSqrtSeq m₀ b
  have hbl := betaLow_pos hm0 hm1
  have hV_top := antitheticSqrtSeq_tendsto_intrinsicVariance m₀ hb0
  have hL_top : Tendsto (fun n ↦ log (log (intrinsicVariance X m₀ n))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp hV_top)
  let C₁ : ℝ := log (8 * exp (1 / 4) / robbinsConstant)
  let M : ℝ := 28 * exp 1 / betaLow m₀
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let L₀ : ℝ := max 1 (max ((2 * |C₁ + log 2| + 1) / ε) ((4 / ε) ^ 2))
  have hev := (hV_top.eventually_gt_atTop (max (exp (exp 1)) (exp (|log M|)))).and
    (hL_top.eventually_ge_atTop L₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hVn, hLn⟩ := hN n hn
  set V := intrinsicVariance X m₀ n; set L := log (log V)
  have hV_ee : exp (exp 1) < V := (le_max_left _ _).trans_lt hVn
  have hV_pos : 0 < V := (exp_pos _).trans hV_ee
  have hV_ge1 : 1 ≤ V := by linarith [one_lt_exp_iff.mpr (exp_pos 1)]
  have hlogV_ee : exp 1 < log V := (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hV_ee)
  have hL_pos : 0 < L := zero_lt_one.trans (one_lt_log_of_exp_one_lt hlogV_ee)
  have hlogM_le : log M ≤ log V :=
    (le_abs_self (log M)).trans ((log_exp _).symm.trans_lt
      (log_lt_log (exp_pos _) ((le_max_right _ _).trans_lt hVn))).le
  have harg_le : 14 * exp 1 / betaLow m₀ * (1 + sqrt V) ≤ M * V := by
    have hsq_le : sqrt V ≤ V := by
      have : sqrt V ^ 2 ≤ V ^ 2 := by rw [sq_sqrt hV_pos.le]; nlinarith
      nlinarith [sqrt_nonneg V]
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 + sqrt V ≤ 2 * V)
      (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hlogA_le : log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)) ≤ 2 * log V :=
    (log_le_log (by positivity) harg_le).trans_eq (log_mul hM_pos.ne' hV_pos.ne') |>.trans
      (by linarith)
  have hlll_le := (iterLog3_robbinsArg_le (exp_exp_one_lt_robbinsArg V hm0 hm1) hlogV_ee
    hlogA_le).2
  have hreg_nn := regret_robbinsMixture_nonneg (n := n) hm0 hm1
    fun i _ ↦ antitheticSqrtSeq_mem_Icc hb0 hb1 i
  have hreg_ub : regret (robbinsMixtureWealth X m₀) X m₀ n ≤ C₁ + log 2 + 2 * sqrt L :=
    (regret_antitheticSqrtSeq_le hm0 hm1 hb0 hb1 n).trans (by dsimp only [C₁]; linarith)
  have hL_ge_c := ((le_max_left _ _).trans (le_max_right _ _)).trans hLn
  have hsqrtL_ge : 4 / ε ≤ sqrt L := (sqrt_sq (by positivity : 0 ≤ 4 / ε)).symm.trans_le
    (sqrt_le_sqrt (((le_max_right _ _).trans (le_max_right _ _)).trans hLn))
  have hc_lt : C₁ + log 2 < (ε / 2) * L := by
    have h1 := (div_le_iff₀ hε).mp hL_ge_c
    linarith [le_abs_self (C₁ + log 2)]
  have hs_le : 2 * sqrt L ≤ (ε / 2) * L := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hsqrtL_ge) (sqrt_nonneg L)
    linarith [show (ε * sqrt L) * sqrt L = ε * L by rw [mul_assoc, mul_self_sqrt hL_pos.le]]
  have hdiv_lt : regret (robbinsMixtureWealth X m₀) X m₀ n / L < ε := by
    rw [div_lt_iff₀ hL_pos]; linarith
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hreg_nn hL_pos.le)]

/-- **Remark 3 (`\label{rem:regret-sharpness}`, slow-growth antithetic sequence
`a_k = b / √k`)**: for every `m₀ ∈ (0, 1)` and `0 < b ≤ β_l`, the antithetic `[0, 1]`-valued
sequence `X_{2j} = m₀ + b / √(j + 1)`, `X_{2j+1} = m₀ - b / √(j + 1)` keeps every fixed-bet
wealth `W_{2k}(λ) ≤ 1` and `W_{2k+1}(λ) ≤ 2`, hence keeps `robbinsMixtureWealth X m₀ n ≤ 2`
(belonging to `villeEvent` at `α = 1 / 2` and `lilEvent`), has logarithmic variance growth
`V_n ~ 2 b^2 ln n`, and achieves `R_n = O(ln ln ln n)` (`R_n ≤ (4 / 3 + o(1)) ln ln ln n`) and
`R_n / ln ln V_n → 0` (strictly better than `ln ln V_n`). -/
theorem exists_antithetic_sqrt_subiterLog_regret {m₀ b : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hb0 : 0 < b) (hb1 : b ≤ betaLow m₀) :
    ∃ X : ℕ → ℝ,
      (∀ k, X (2 * k) = m₀ + b / sqrt ((k : ℝ) + 1) ∧
        X (2 * k + 1) = m₀ - b / sqrt ((k : ℝ) + 1)) ∧
      (∀ i, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ lam ∈ betInterval m₀, ∀ k,
        singleBetWealth X m₀ lam (2 * k) =
          ∏ j ∈ range k, (1 - lam ^ 2 * (b ^ 2 / ((j : ℝ) + 1))) ∧
        singleBetWealth X m₀ lam (2 * k) ≤ 1 ∧
        singleBetWealth X m₀ lam (2 * k + 1) ≤ 2) ∧
      (∀ n, robbinsMixtureWealth X m₀ n ≤ 2) ∧
      villeEvent (robbinsMixtureWealth X m₀) (1 / 2) ∧
      lilEvent (robbinsMixtureWealth X m₀) X m₀ ∧
      (∀ n, 2 * b ^ 2 * log (((n / 2 : ℕ) : ℝ) + 1) ≤ intrinsicVariance X m₀ n) ∧
      (∀ n : ℕ, 2 ≤ n → 2 * b ^ 2 * log ((n : ℝ) / 2) ≤ intrinsicVariance X m₀ n) ∧
      (∀ n : ℕ, 1 ≤ n → intrinsicVariance X m₀ n ≤ 2 * b ^ 2 * (1 + log (n : ℝ))) ∧
      Tendsto (intrinsicVariance X m₀) atTop atTop ∧
      (∀ ε > 0, ∀ᶠ n in atTop,
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤ (4 / 3 + ε) * log (log (log (n : ℝ)))) ∧
      Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth X m₀) X m₀ n /
          log (log (log (n : ℝ))) : ℝ) : EReal))
        atTop ≤ ((4 / 3 : ℝ) : EReal) ∧
      Tendsto
        (fun n ↦ regret (robbinsMixtureWealth X m₀) X m₀ n /
          log (log (intrinsicVariance X m₀ n)))
        atTop (𝓝 0) := by
  let X := antitheticSqrtSeq m₀ b
  have hV_top := antitheticSqrtSeq_tendsto_intrinsicVariance m₀ hb0
  have hw_le := robbinsMixtureWealth_antitheticSqrtSeq_le_two hm0 hm1 hb0 hb1
  have hv : villeEvent (robbinsMixtureWealth X m₀) (1 / 2) :=
    fun n _ ↦ (hw_le n).trans_eq (by norm_num)
  have hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀ :=
    ⟨hV_top, limsupBoundedEvent_iff_exists_forall_le.mpr ⟨2, hw_le⟩⟩
  have hlimsup_lll :
      Filter.limsup
          (fun n ↦ ((regret (robbinsMixtureWealth X m₀) X m₀ n /
            log (log (log (n : ℝ))) : ℝ) : EReal))
          atTop ≤ ((4 / 3 : ℝ) : EReal) := by
    refine limsup_ereal_le_of_eventually_le fun ε hε ↦ ?_
    have hL3_pos : ∀ᶠ n : ℕ in atTop, 0 < log (log (log (n : ℝ))) :=
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop 0
    filter_upwards [eventually_regret_antitheticSqrtSeq_le_mul_log_log_log hm0 hm1 hb0 hb1 hε,
      hL3_pos] with n hreg hpos
    exact (div_le_iff₀ hpos).mpr hreg
  refine ⟨X, fun k ↦ ⟨antitheticSqrtSeq_even m₀ b k, antitheticSqrtSeq_odd m₀ b k⟩,
    antitheticSqrtSeq_mem_Icc hb0 hb1,
    fun lam hlam k ↦ ⟨singleBetWealth_antitheticSqrtSeq_even m₀ b lam k,
      singleBetWealth_antitheticSqrtSeq_le hm0 hm1 hb0 hb1 hlam k⟩,
    hw_le, hv, hlil, intrinsicVariance_antitheticSqrtSeq_ge_log_succ m₀ b,
    intrinsicVariance_antitheticSqrtSeq_ge_two_mul_log m₀ b,
    intrinsicVariance_antitheticSqrtSeq_le m₀ b, hV_top,
    fun _ hε ↦ eventually_regret_antitheticSqrtSeq_le_mul_log_log_log hm0 hm1 hb0 hb1 hε,
    hlimsup_lll, tendsto_regret_antitheticSqrtSeq_div_log_log hm0 hm1 hb0 hb1⟩

private lemma frequently_lt_of_lt_limsup_ereal {u : ℕ → ℝ} {b : ℝ}
    (h : (b : EReal) < Filter.limsup (fun n ↦ (u n : EReal)) atTop) :
    ∃ᶠ n in atTop, b < u n :=
  (Filter.frequently_lt_of_lt_limsup ⟨⊥, fun _ _ ↦ bot_le⟩ h).mono fun _ hn ↦
    EReal.coe_lt_coe_iff.mp hn

private lemma coe_le_limsup_ereal_of_forall_lt_frequently {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ᶠ n in atTop, c - ε < u n) :
    (c : EReal) ≤ Filter.limsup (fun n ↦ (u n : EReal)) atTop := by
  have hle : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤ Filter.limsup (fun n ↦ (u n : EReal)) atTop :=
    fun ε hε ↦ Filter.le_limsup_of_frequently_le'
      ((h ε hε).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  induction hL : Filter.limsup (fun n ↦ (u n : EReal)) atTop using EReal.rec with
  | bot => exact absurd (hL ▸ hle 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hlt ↦ ?_)
    have := hle ((c - r) / 2) (by linarith); rw [hL, EReal.coe_le_coe_iff] at this; linarith

/-- **Remark 3 (`\label{rem:regret-sharpness}`, oracle log-wealth lower bound)**: on any
`[0, 1]`-valued path in `lilEvent` satisfying the sharp self-normalized LIL equality
`limsup |S_n| / √(2 V_n ln ln V_n) = 1`, the oracle's log-wealth satisfies
`limsup ln W^*_n / ln ln V_n ≥ 1`. -/
theorem one_le_limsup_log_optimalWealth_div_log_log_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀)
    (hsharp :
      Filter.limsup
        (fun n ↦ ((|partialDrift X m₀ n| /
          sqrt (2 * intrinsicVariance X m₀ n *
            log (log (intrinsicVariance X m₀ n))) : ℝ) : EReal))
        atTop = 1) :
    (1 : EReal) ≤
      Filter.limsup
        (fun n ↦ ((log (optimalWealth X m₀ n) /
          log (log (intrinsicVariance X m₀ n)) : ℝ) : EReal))
        atTop := by
  refine coe_le_limsup_ereal_of_forall_lt_frequently fun ε hε ↦ ?_
  set θ : ℝ := min (ε / 2) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ_le : θ ≤ 1 / 2 := min_le_right _ _
  set δ₁ : ℝ := θ / 4; set δ₂ : ℝ := (3 / 8) * θ
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < 1 := by dsimp only [δ₁]; linarith
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hlt_1 : ((1 - δ₁ : ℝ) : EReal) <
      Filter.limsup
        (fun n ↦ ((|partialDrift X m₀ n| /
          sqrt (2 * intrinsicVariance X m₀ n *
            log (log (intrinsicVariance X m₀ n))) : ℝ) : EReal))
        atTop := by
    rw [hsharp, ← EReal.coe_one]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hfreq := frequently_lt_of_lt_limsup_ereal hlt_1
  have hslln := (tendsto_order.mp
    (tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent hm0 hm1 hX hlil)).2 δ₂ hδ₂_pos
  have hV_ee := hlil.1.eventually_gt_atTop (exp (exp 1))
  refine (hfreq.and_eventually (hslln.and hV_ee)).mono fun n ⟨hlil_n, hslln_n, hVn⟩ ↦ ?_
  set S := partialDrift X m₀ n; set V := intrinsicVariance X m₀ n; set L := log (log V)
  have hV_pos : 0 < V := (exp_pos _).trans hVn
  have hL_pos : 0 < L := zero_lt_one.trans ((log_exp 1).symm.trans_lt
    (log_lt_log (exp_pos 1) ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hVn))))
  have hsq_lt : (1 - δ₁) ^ 2 < (|S| / sqrt (2 * V * L)) ^ 2 := sq_lt_sq' (by linarith) hlil_n
  have hden_pos : 0 < (2 / 3) * (|S| / V) + 1 := by
    have := div_nonneg (abs_nonneg S) hV_pos.le; positivity
  have hden2_pos : 0 < (2 / 3) * δ₂ + 1 := by positivity
  have hratio_lt : (1 - δ₁) ^ 2 / ((2 / 3) * δ₂ + 1) <
      (|S| / sqrt (2 * V * L)) ^ 2 / ((2 / 3) * (|S| / V) + 1) := by
    rw [div_lt_div_iff₀ hden2_pos hden_pos]
    calc (1 - δ₁) ^ 2 * ((2 / 3) * (|S| / V) + 1)
        ≤ (1 - δ₁) ^ 2 * ((2 / 3) * δ₂ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith : (2 / 3) * (|S| / V) + 1 ≤ (2 / 3) * δ₂ + 1)
            (sq_nonneg _)
      _ < (|S| / sqrt (2 * V * L)) ^ 2 * ((2 / 3) * δ₂ + 1) :=
          mul_lt_mul_of_pos_right hsq_lt hden2_pos
  have hpoly : 1 - ε < (1 - δ₁) ^ 2 / ((2 / 3) * δ₂ + 1) := by
    rw [lt_div_iff₀ hden2_pos]
    have hmul : (1 - ε) * ((2 / 3) * δ₂ + 1) < (1 - θ) * ((2 / 3) * δ₂ + 1) :=
      mul_lt_mul_of_pos_right (by linarith [min_le_left (ε / 2) (1 / 2)]) hden2_pos
    have halg : (1 - δ₁) ^ 2 - (1 - θ) * ((2 / 3) * δ₂ + 1) =
        (1 / 4) * θ + (5 / 16) * θ ^ 2 := by dsimp only [δ₁, δ₂]; ring
    linarith [show 0 < (1 / 4) * θ + (5 / 16) * θ ^ 2 by positivity]
  have hid : (|S| / sqrt (2 * V * L)) ^ 2 / ((2 / 3) * (|S| / V) + 1) =
      (S ^ 2 / ((4 / 3) * |S| + 2 * V)) / L := by
    rw [div_pow, sq_abs, sq_sqrt (by positivity)]
    have hd1 : (2 / 3) * (|S| / V) + 1 ≠ 0 := hden_pos.ne'
    have hd2 : (4 / 3) * |S| + 2 * V ≠ 0 := by positivity
    field_simp [hV_pos.ne', hL_pos.ne', hd1, hd2]; ring
  have hopt_lb := div_le_div_of_nonneg_right
    (lowerBoundOptimalLogWealth (n := n) hm0 hm1 fun i _ ↦ hX i) hL_pos.le
  linarith

/-- **Remark 3 (`\label{rem:regret-sharpness}`, pathwise sharpness of constant `1`)**: on any
`[0, 1]`-valued path in `lilEvent` satisfying the sharp self-normalized LIL equality
`limsup |S_n| / √(2 V_n ln ln V_n) = 1`, we have `limsup R_n / ln ln V_n = 1`. -/
theorem limsup_robbinsMixture_regret_div_log_log_eq_one_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀)
    (hsharp :
      Filter.limsup
        (fun n ↦ ((|partialDrift X m₀ n| /
          sqrt (2 * intrinsicVariance X m₀ n *
            log (log (intrinsicVariance X m₀ n))) : ℝ) : EReal))
        atTop = 1) :
    Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth X m₀) X m₀ n /
          log (log (intrinsicVariance X m₀ n)) : ℝ) : EReal))
        atTop = 1 := by
  refine le_antisymm
    (limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent hm0 hm1 hX hlil) ?_
  refine coe_le_limsup_ereal_of_forall_lt_frequently fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hlil.2
  let C : ℝ := max M 1
  have hopt_ls := one_le_limsup_log_optimalWealth_div_log_log_of_lilEvent hm0 hm1 hX hlil hsharp
  have hfreq := frequently_lt_of_lt_limsup_ereal
    (((EReal.coe_lt_coe_iff.mpr (by linarith : 1 - ε / 2 < 1)).trans_eq EReal.coe_one).trans_le
      hopt_ls)
  have hV_big := hlil.1.eventually_gt_atTop (exp (exp (max 1 (2 * log C / ε))))
  refine (hfreq.and_eventually hV_big).mono fun n ⟨hopt_n, hVn⟩ ↦ ?_
  set L := log (log (intrinsicVariance X m₀ n))
  have hL_ge : max 1 (2 * log C / ε) < L := (log_exp _).symm.trans_lt
    (log_lt_log (exp_pos _) ((log_exp _).symm.trans_lt (log_lt_log (exp_pos _) hVn)))
  have hL_pos : 0 < L := zero_lt_one.trans ((le_max_left _ _).trans_lt hL_ge)
  have hlogC_lt : log C / L < ε / 2 := by
    rw [div_lt_iff₀ hL_pos]
    linarith [(div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL_ge)]
  have hlogW := log_le_log (robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i)
    ((hM n).trans (le_max_left M 1))
  have hdivW := div_le_div_of_nonneg_right hlogW hL_pos.le
  rw [regret_def, sub_div]; linarith

/-- **Remark 3 (`\label{rem:regret-sharpness}`, stochastic almost-sure sharpness)**: under any
probability measure `P` making `robbinsMixtureWealth` a test supermartingale on `[0, 1]`-valued
data with `V_n → ∞` almost surely and sharp self-normalized LIL equality
`limsup |S_n| / √(2 V_n ln ln V_n) = 1` almost surely, `limsup R_n / ln ln V_n = 1` holds
`P`-almost surely. -/
theorem ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_isTestSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop)
    (hsharp :
      ∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
            sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
              log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
          atTop = 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth (fun i ↦ X i ω) m₀)
          (fun i ↦ X i ω) m₀ n /
          log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) : ℝ) : EReal))
        atTop = 1 := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  obtain ⟨hae_lil, _⟩ := ae_lilEvent_of_isTestSupermartingale_robbinsMixture hW hV
  exact (hae_X.and (hae_lil.and hsharp)).mono fun ω ⟨hXω, hlil, hsharpω⟩ ↦
    limsup_robbinsMixture_regret_div_log_log_eq_one_of_lilEvent hm0 hm1 hXω hlil hsharpω

/-- Almost-sure sharpness of the `ln ln V_n` regret constant `1` assuming `[0, 1]`-supported data
make `(W_n)_{n ≥ 1}` a supermartingale with `V_n → ∞` a.s. and sharp self-normalized LIL equality
`limsup |S_n| / √(2 V_n ln ln V_n) = 1` a.s. -/
theorem ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_supermartingale_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ' : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun k ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ (k + 1)) ℱ' P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop)
    (hsharp :
      ∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
            sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
              log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
          atTop = 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth (fun i ↦ X i ω) m₀)
          (fun i ↦ X i ω) m₀ n /
          log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) : ℝ) : EReal))
        atTop = 1 := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] fun ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n := fun n _ ↦
    hae_X.mono fun ω hXω ↦ (robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le
  have hae_lil : ∀ᵐ ω ∂P,
      lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ :=
    (hV.and (ae_limsupBoundedEvent_of_supermartingale_succ hW hnn)).mono fun _ h ↦ h
  exact (hae_X.and (hae_lil.and hsharp)).mono fun ω ⟨hXω, hlil, hsharpω⟩ ↦
    limsup_robbinsMixture_regret_div_log_log_eq_one_of_lilEvent hm0 hm1 hXω hlil hsharpω

private noncomputable def iidFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) : Filtration ℕ mΩ where
  seq n := ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ lt_of_lt_of_le hi hmn
  le' _ := iSup₂_le fun i _ ↦ (hX i).comap_le

private lemma isTestSupermartingale_robbinsMixtureWealth_of_iid
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_meas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ ω, X 0 ω ∂P = m₀) :
    IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n)
      (iidFiltration mΩ X hX_meas) P := by
  let ℱ := iidFiltration mΩ X hX_meas
  have hX_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦ by
    have hle : MeasurableSpace.comap (X n) inferInstance ≤ ℱ (n + 1) :=
      le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance) (Nat.lt_succ_self n)
    exact ((comap_measurable (X n)).mono hle le_rfl).stronglyMeasurable
  have hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀ := fun n ↦ by
    have hind_n : Indep (MeasurableSpace.comap (X n) inferInstance) (ℱ n) P := by
      have hdisj := indep_iSup_of_disjoint (fun i ↦ (hX_meas i).comap_le)
        ((iIndepFun_iff_iIndep (fun _ ↦ inferInstance) X P).mp hind)
        (S := ({n} : Set ℕ)) (T := Set.Iio n) (Set.disjoint_singleton_left.mpr (lt_irrefl n))
      rw [_root_.iSup_singleton] at hdisj
      exact hdisj
    have hce : P[X n | ℱ n] =ᵐ[P] fun _ ↦ ∫ ω, X n ω ∂P :=
      condExp_indep_eq (hX_meas n).comap_le (ℱ.le n)
        (comap_measurable (X n)).stronglyMeasurable hind_n
    filter_upwards [hce] with ω hω
    rw [hω, (hident n).integral_eq, hmean]
  exact isTestSupermartingale_robbinsMixtureWealth hm0 hm1 hX_sm hX_range hX_cond

private lemma tendsto_log_div_log_of_tendsto_div {f g : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : Tendsto g atTop atTop)
    (hfg : Tendsto (fun n ↦ f n / g n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ log (f n) / log (g n)) atTop (𝓝 1) := by
  have hlog_fg : Tendsto (fun n ↦ log (f n / g n)) atTop (𝓝 (log c)) :=
    (continuousAt_log hc.ne').tendsto.comp hfg
  have hlog_g : Tendsto (fun n ↦ log (g n)) atTop atTop := tendsto_log_atTop.comp hg
  have hdiv0 : Tendsto (fun n ↦ log (f n / g n) / log (g n) + 1) atTop (𝓝 (0 + 1)) :=
    (hlog_fg.div_atTop hlog_g).add tendsto_const_nhds
  rw [zero_add] at hdiv0
  refine hdiv0.congr' ?_
  filter_upwards [hfg.eventually (lt_mem_nhds hc), hg.eventually_gt_atTop 1,
    hlog_g.eventually_gt_atTop 0] with n hq hg1 hlg
  have hg_pos : 0 < g n := zero_lt_one.trans hg1
  have hf_pos : 0 < f n := by
    have hmul := mul_pos hq hg_pos
    rwa [div_mul_cancel₀ _ hg_pos.ne'] at hmul
  rw [log_div hf_pos.ne' hg_pos.ne', sub_div, div_self hlg.ne']
  ring

private lemma ae_tendsto_intrinsicVariance_and_log_log_ratio_of_iid
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ ω, X 0 ω ∂P = m₀)
    (hvar : 0 < ProbabilityTheory.variance (X 0) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ intrinsicVariance (fun i ↦ X i ω) m₀ n / (n : ℝ))
        atTop (𝓝 (ProbabilityTheory.variance (X 0) P)) ∧
      Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop ∧
      Tendsto (fun n ↦ log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) /
        log (log (n : ℝ))) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun x ↦ (x - m₀) ^ 2
  have hg_meas : Measurable g := (measurable_id.sub measurable_const).pow_const 2
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_int : Integrable (Y 0) P := by
    refine Integrable.of_bound ((hg_meas.comp (hX_meas 0)).aestronglyMeasurable)
      ((1 + |m₀|) ^ 2) ?_
    filter_upwards [hX_range 0] with ω hω
    dsimp only [Y, g]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (X 0 ω - m₀)]
    have habs : |X 0 ω - m₀| ≤ 1 + |m₀| :=
      (abs_sub (X 0 ω) m₀).trans (by linarith [abs_le.mpr ⟨by linarith [hω.1], hω.2⟩])
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hY_pair : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := fun _ _ hij ↦
    (hind.indepFun hij).comp hg_meas hg_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦ (hident i).comp hg_meas
  have hY_mean : ∫ ω, Y 0 ω ∂P = ProbabilityTheory.variance (X 0) P := by
    rw [variance_eq_integral (hX_meas 0).aemeasurable, hmean]
  filter_upwards [strong_law_ae_real Y hY_int hY_pair hY_ident] with ω hω
  rw [hY_mean] at hω
  have hV_div : Tendsto (fun n : ℕ ↦ intrinsicVariance (fun i ↦ X i ω) m₀ n / (n : ℝ))
      atTop (𝓝 (ProbabilityTheory.variance (X 0) P)) := by
    refine hω.congr fun n ↦ ?_
    simp only [Y, g, intrinsicVariance_def]
  have hV_top : Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop :=
    (hV_div.pos_mul_atTop hvar tendsto_natCast_atTop_atTop).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'⟩)
  have hlog1 : Tendsto (fun n ↦
      log (intrinsicVariance (fun i ↦ X i ω) m₀ n) / log (n : ℝ)) atTop (𝓝 1) :=
    tendsto_log_div_log_of_tendsto_div hvar tendsto_natCast_atTop_atTop hV_div
  have hlog2 : Tendsto (fun n ↦
      log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) /
        log (log (n : ℝ))) atTop (𝓝 1) :=
    tendsto_log_div_log_of_tendsto_div zero_lt_one
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hlog1
  exact ⟨hV_div, hV_top, hlog2⟩

private lemma limsup_abs_partialDrift_div_eq_one_of_hw {S V : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v)
    (hV_div : Tendsto (fun n : ℕ ↦ V n / (n : ℝ)) atTop (𝓝 v))
    (hV_top : Tendsto V atTop atTop)
    (hlog2 : Tendsto (fun n ↦ log (log (V n)) / log (log (n : ℝ))) atTop (𝓝 1))
    (hle1 : Filter.limsup
      (fun n ↦ ((|S n| / sqrt (2 * V n * log (log (V n))) : ℝ) : EReal)) atTop ≤ 1)
    (hhw : Filter.limsup
      (fun n ↦ ((S n / sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) : ℝ) : EReal))
      atTop = 1) :
    Filter.limsup
      (fun n ↦ ((|S n| / sqrt (2 * V n * log (log (V n))) : ℝ) : EReal)) atTop = 1 := by
  refine le_antisymm hle1 (coe_le_limsup_ereal_of_forall_lt_frequently fun ε hε ↦ ?_)
  set δ : ℝ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 3 := min_le_left _ _
  have hlt1 : ((1 - δ : ℝ) : EReal) < Filter.limsup
      (fun n ↦ ((S n / sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) : ℝ) : EReal))
      atTop := by
    rw [hhw, ← EReal.coe_one]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hfreq := frequently_lt_of_lt_limsup_ereal hlt1
  have hn_ee : ∀ᶠ n : ℕ in atTop, exp (exp 1) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp (exp 1))
  have hV_ee : ∀ᶠ n : ℕ in atTop, exp (exp 1) < V n :=
    hV_top.eventually_gt_atTop (exp (exp 1))
  have hratio_sq : Tendsto (fun n : ℕ ↦
      (2 * v * (n : ℝ) * log (log (n : ℝ))) / (2 * V n * log (log (V n)))) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦
        (v / (V n / (n : ℝ))) / (log (log (V n)) / log (log (n : ℝ))))
        atTop (𝓝 ((v / v) / 1)) :=
      (tendsto_const_nhds.div hV_div hv.ne').div hlog2 one_ne_zero
    rw [div_self hv.ne', div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hn_ee, hV_ee] with n hnee hVee
    have hn_pos : (0 : ℝ) < n := (exp_pos _).trans hnee
    have hV_pos : 0 < V n := (exp_pos _).trans hVee
    have hln_pos : 0 < log (log (n : ℝ)) := zero_lt_one.trans ((log_exp 1).symm.trans_lt
      (log_lt_log (exp_pos 1) ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hnee))))
    have hlV_pos : 0 < log (log (V n)) := zero_lt_one.trans ((log_exp 1).symm.trans_lt
      (log_lt_log (exp_pos 1) ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hVee))))
    field_simp [hn_pos.ne', hV_pos.ne', hln_pos.ne', hlV_pos.ne']
  have hratio : Tendsto (fun n : ℕ ↦
      sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) /
        sqrt (2 * V n * log (log (V n)))) atTop (𝓝 1) := by
    have hsq := (continuous_sqrt.tendsto 1).comp hratio_sq
    rw [sqrt_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [hn_ee, hV_ee] with n hnee _
    have hn_pos : (0 : ℝ) < n := (exp_pos _).trans hnee
    have hln_pos : 0 < log (log (n : ℝ)) := zero_lt_one.trans ((log_exp 1).symm.trans_lt
      (log_lt_log (exp_pos 1) ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hnee))))
    exact Real.sqrt_div (show 0 ≤ 2 * v * (n : ℝ) * log (log (n : ℝ)) by positivity) _
  have hratio_gt := hratio.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))
  refine (hfreq.and_eventually (hn_ee.and (hV_ee.and hratio_gt))).mono
    fun n ⟨hS_gt, hnee, _, hr_gt⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := (exp_pos _).trans hnee
  have hln_pos : 0 < log (log (n : ℝ)) := zero_lt_one.trans ((log_exp 1).symm.trans_lt
    (log_lt_log (exp_pos 1) ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hnee))))
  have hd0_pos : 0 < sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) := sqrt_pos.mpr (by positivity)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have habs_gt : 1 - δ < |S n| / sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) :=
    hS_gt.trans_le (div_le_div_of_nonneg_right (le_abs_self _) hd0_pos.le)
  have h1 : (1 - δ) * (1 - δ) <
      (1 - δ) * (sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) /
        sqrt (2 * V n * log (log (V n)))) :=
    mul_lt_mul_of_pos_left hr_gt h1δ_pos
  have h2 : (1 - δ) * (sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) /
        sqrt (2 * V n * log (log (V n)))) <
      (|S n| / sqrt (2 * v * (n : ℝ) * log (log (n : ℝ)))) *
        (sqrt (2 * v * (n : ℝ) * log (log (n : ℝ))) /
          sqrt (2 * V n * log (log (V n)))) :=
    mul_lt_mul_of_pos_right habs_gt (h1δ_pos.trans hr_gt)
  have hprod := h1.trans h2
  rw [div_mul_div_cancel₀ hd0_pos.ne'] at hprod
  have hquad : 1 - ε < (1 - δ) * (1 - δ) := by nlinarith
  exact hquad.trans hprod

/-- **Remark 3 (`\label{rem:regret-sharpness}`, unconditional i.i.d. stochastic sharpness)**:
whenever `X` is an i.i.d. sequence of measurable `[0, 1]`-valued random variables with
`∫ ω, X 0 ω ∂P = m₀ ∈ (0, 1)` and positive variance `0 < Var[X 0; P]`, the regret of the
modified Robbins mixture attains `limsup R_n / ln ln V_n = 1` `P`-almost surely. -/
theorem ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_iid
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_meas : ∀ n, Measurable (X n))
    (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ ω, X 0 ω ∂P = m₀)
    (hvar : 0 < ProbabilityTheory.variance (X 0) P) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth (fun i ↦ X i ω) m₀)
          (fun i ↦ X i ω) m₀ n /
          log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) : ℝ) : EReal))
        atTop = 1 := by
  have hW := isTestSupermartingale_robbinsMixtureWealth_of_iid hm0 hm1 hX_meas hind hident
    hX_range hmean
  have hV_info := ae_tendsto_intrinsicVariance_and_log_log_ratio_of_iid hX_meas hind hident
    hX_range hmean hvar
  have hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop :=
    hV_info.mono fun _ h ↦ h.2.1
  have hle1 : ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
          sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
            log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
        atTop ≤ 1 :=
    (ae_slln_lil_and_regret_of_isTestSupermartingale_robbinsMixture hm0 hm1 hX_range hW hV).2.2.1
  have hhw := hind.ae_hartman_wintner hident hvar.ne'
  have hsharp :
      ∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
            sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
              log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
          atTop = 1 := by
    filter_upwards [hV_info, hle1, hhw] with ω ⟨hV_div, hV_top, hlog2⟩ hle1ω hhwω
    have hhw_ereal :
        Filter.limsup
          (fun n ↦ ((partialDrift (fun i ↦ X i ω) m₀ n /
            sqrt (2 * ProbabilityTheory.variance (X 0) P * (n : ℝ) *
              log (log (n : ℝ))) : ℝ) : EReal))
          atTop = 1 := by
      have hhw_tmp := hhwω.2.2.1
      rw [hmean] at hhw_tmp
      exact hhw_tmp
    exact limsup_abs_partialDrift_div_eq_one_of_hw hvar hV_div hV_top hlog2 hle1ω hhw_ereal
  exact ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_isTestSupermartingale
    hm0 hm1 hX_range hW hV hsharp

/-- **Remark 3 (`\label{rem:regret-sharpness}`, product-measure specialization)**: for any
probability measure `Q` supported on `[0, 1]` with mean `m₀ ∈ (0, 1)` and positive variance,
`limsup R_n / ln ln V_n = 1` holds `Q^ℕ`-almost surely. -/
theorem ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_infinitePi
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1)
    {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hmean : ∫ x, x ∂Q = m₀)
    (hvar : 0 < ProbabilityTheory.variance (fun x : ℝ ↦ x) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth ω m₀) ω m₀ n /
          log (log (intrinsicVariance ω m₀ n)) : ℝ) : EReal))
        atTop = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hind : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    Measure.identDistrib_eval_infinitePi Q i 0
  have hmap : ∀ n, P.map (X n) = Q := fun n ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) n
  have hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    rw [ae_iff,
      show {ω : ℕ → ℝ | ¬ X n ω ∈ Set.Icc (0 : ℝ) 1} = X n ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (hX_meas n) measurableSet_Icc.compl, hmap n]
    exact ae_iff.mp hQ
  have hmean_X : ∫ ω, X 0 ω ∂P = m₀ := by
    change ∫ ω, id (X 0 ω) ∂P = m₀
    rw [← integral_map (hX_meas 0).aemeasurable measurable_id.aestronglyMeasurable, hmap 0]
    exact hmean
  have hId0 : IdentDistrib (X 0) (fun x : ℝ ↦ x) P Q :=
    ⟨(hX_meas 0).aemeasurable, measurable_id.aemeasurable,
      by rw [hmap 0]; exact Measure.map_id.symm⟩
  have hvar_X : 0 < ProbabilityTheory.variance (X 0) P := by
    rw [hId0.variance_eq]
    exact hvar
  exact ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_iid hm0 hm1 hX_meas hind hident
    hX_range hmean_X hvar_X

end Papers.arxiv_2604_20172

