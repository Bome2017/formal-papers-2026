module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.AllPairsExtension
public import Papers.arxiv_2609_08783.ClosePairEstimators
public import Papers.arxiv_2609_08783.ClosePairLower
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ModelAndDesign
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Direct Close-Pair Benchmark: Minimax Rate and Optimal Bandwidth

Formalizes the minimax risk rate `n^{-8/(d+4)}` and exact optimal bandwidth characterization
`δ_n^{pair} ≍ n^{-(d-4)/(d(d+4))}` of Proposition B.4 (`prop:raw-close-pair`,
`eq:direct-pair-minimax-family`, `eq:direct-pair-optimal-bandwidth`, `m.tex:2550--2591,
2874--2882`) of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`).

## Main declarations

* `Papers.«arxiv-2609.08783».closePairOptExp`, `closePairRateExp`: optimal close-pair bandwidth
  exponent `(d - 4) / (d (d + 4))` and saturation rate exponent `8 / (d + 4)`.
* `Papers.«arxiv-2609.08783».prop_raw_close_pair_minimax`: minimax risk `≍ n^{-8/(d+4)}` over
  `𝔅_n` and sufficiency of `δ_n ≍ n^{-(d-4)/(d(d+4))}`.
* `Papers.«arxiv-2609.08783».prop_raw_close_pair_opt_bw_necessary`: necessity of
  `δ_n ≍ n^{-(d-4)/(d(d+4))}` among admissible bandwidths achieving `O(n^{-8/(d+4)})`.
* `Papers.«arxiv-2609.08783».prop_raw_close_pair`: unified Proposition B.4 combining the sharp
  generic rate, minimax rate, and optimal bandwidth sufficiency and necessity.

## Source correspondence

* `m.tex`, Appendix B.2 (`prop:raw-close-pair`, lines 2550--2591 and 2874--2882).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Close-pair minimax and optimal-bandwidth exponents (`m.tex:2572--2588`) -/

/-- Optimal bandwidth exponent `(d - 4) / (d (d + 4))` for the direct close-pair estimator
(`eq:direct-pair-optimal-bandwidth`, `m.tex:2585--2587`). -/
noncomputable def closePairOptExp (d : ℕ) : ℝ :=
  ((d : ℝ) - 4) / ((d : ℝ) * ((d : ℝ) + 4))

lemma closePairOptExp_def (d : ℕ) :
    closePairOptExp d = ((d : ℝ) - 4) / ((d : ℝ) * ((d : ℝ) + 4)) := by rfl

/-- Saturation rate exponent `8 / (d + 4)` for the direct close-pair estimator
(`eq:direct-pair-minimax-family`, `m.tex:2580`). -/
noncomputable def closePairRateExp (d : ℕ) : ℝ :=
  8 / ((d : ℝ) + 4)

lemma closePairRateExp_def (d : ℕ) :
    closePairRateExp d = 8 / ((d : ℝ) + 4) := by rfl

lemma closePairOptExp_pos {d : ℕ} (hd4 : 4 < d) : 0 < closePairOptExp d := by
  have hd_gt4 : (4 : ℝ) < d := by exact_mod_cast hd4
  rw [closePairOptExp_def]
  exact div_pos (sub_pos.mpr hd_gt4) (by positivity)

lemma closePairRateExp_pos (d : ℕ) : 0 < closePairRateExp d := by
  rw [closePairRateExp_def]; positivity

private lemma one_sub_d_mul_closePairOptExp {d : ℕ} (hd : 0 < d) :
    1 - (d : ℝ) * closePairOptExp d = closePairRateExp d := by
  rw [closePairOptExp_def, closePairRateExp_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd_ne, hd4_ne]; ring

private lemma four_div_d_add_four_closePairOptExp {d : ℕ} (hd : 0 < d) :
    4 / (d : ℝ) + 4 * closePairOptExp d = closePairRateExp d := by
  rw [closePairOptExp_def, closePairRateExp_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd_ne, hd4_ne]; ring

private lemma mul_rpow_neg_optExp_pow_d {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) ^ (-closePairOptExp d)) ^ d = (n : ℝ) ^ (closePairRateExp d) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : 1 + -closePairOptExp d * (d : ℝ) ≠ 0 := by
    rw [show (1 : ℝ) + -closePairOptExp d * (d : ℝ) = 1 - (d : ℝ) * closePairOptExp d by ring,
      one_sub_d_mul_closePairOptExp hd]
    exact (closePairRateExp_pos d).ne'
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-closePairOptExp d)), ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_one_add' hn_pos.le hne]
  congr 1
  rw [← one_sub_d_mul_closePairOptExp hd]; ring

private lemma rpow_neg_four_div_d_mul_optExp_pow_four {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(4 : ℝ) / d) * ((n : ℝ) ^ (-closePairOptExp d)) ^ 4 =
      (n : ℝ) ^ (-closePairRateExp d) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-closePairOptExp d)) 4, ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_add hn_pos]
  congr 1; rw [← four_div_d_add_four_closePairOptExp hd]; ring

private lemma cellScale_pow4_bounds {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0)
    {n : ℕ} (hn1 : 1 ≤ n) (hlam_n : lam0 ≤ (n : ℝ)) :
    ((lam0 / 2) ^ ((1 : ℝ) / d)) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / d) ≤ (cellScale d lam0 n) ^ 4 ∧
      (cellScale d lam0 n) ^ 4 ≤
        ((2 * lam0) ^ ((1 : ℝ) / d)) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / d) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  obtain ⟨hH_lo, hH_hi⟩ := cellScale_asymp hd hlam hlam_n
  have hpow : ((n : ℝ) ^ (-(1 : ℝ) / d)) ^ 4 = (n : ℝ) ^ (-(4 : ℝ) / d) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / d)) 4, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · calc ((lam0 / 2) ^ ((1 : ℝ) / d)) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / d)
        = ((lam0 / 2) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) ^ 4 := by rw [mul_pow, hpow]
      _ ≤ (cellScale d lam0 n) ^ 4 := pow_le_pow_left₀ (by positivity) hH_lo 4
  · calc (cellScale d lam0 n) ^ 4
        ≤ ((2 * lam0) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) ^ 4 :=
          pow_le_pow_left₀ (cellScale_pos d lam0 n).le hH_hi 4
      _ = ((2 * lam0) ^ ((1 : ℝ) / d)) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / d) := by rw [mul_pow, hpow]

/-! ### 2. Minimax rate and optimal bandwidth characterization (`m.tex:2570--2591, 2874--2882`) -/

private lemma prop_raw_close_pair_from_sharp (c : ModelConstants) (hd4 : 4 < c.d)
    {lam0 δ₀ m₀ c_lo C_upp : ℝ} (hlam : 0 < lam0) (hδ₀ : 0 < δ₀) (hm₀ : 1 ≤ m₀)
    (hc_lo : 0 < c_lo) (hC_upp : 0 < C_upp) {N_sh : ℕ}
    (hsharp : ∀ n : ℕ, N_sh ≤ n → ∀ δ ∈ closePairBandwidthSet δ₀ m₀ n c.d,
      c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) ≤
        sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
      sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
        C_upp * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4)) :
    ∃ c_mm > 0, ∃ C_mm > 0, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n →
        let 𝔅_n := closePairBandwidthSet δ₀ m₀ n c.d
        let riskEst := fun δ : ℝ => sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
        𝔅_n.Nonempty ∧
          c_mm * (n : ℝ) ^ (-closePairRateExp c.d) ≤ sInf (riskEst '' 𝔅_n) ∧
          sInf (riskEst '' 𝔅_n) ≤ C_mm * (n : ℝ) ^ (-closePairRateExp c.d)) ∧
      (∀ {δ_n : ℕ → ℝ} {c_bw C_bw : ℝ}, 0 < c_bw → 0 < C_bw →
        (∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
            δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) →
        ∃ c_opt > 0, ∃ C_opt > 0, ∀ᶠ n : ℕ in atTop,
          δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
          c_opt * (n : ℝ) ^ (-closePairRateExp c.d) ≤
            sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
          sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C_opt * (n : ℝ) ^ (-closePairRateExp c.d)) ∧
      (∀ {δ_n : ℕ → ℝ} {C : ℝ}, 0 < C →
        (∀ᶠ n : ℕ in atTop,
          δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                (dyadicScaleExp lam0 n) (δ_n n)
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (n : ℝ) ^ (-closePairRateExp c.d)) →
        ∃ c_bw > 0, ∃ C_bw > 0, ∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
            δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) := by
  have hd : 0 < c.d := Nat.lt_trans (by omega) hd4
  have ha_pos : 0 < closePairOptExp c.d := closePairOptExp_pos hd4
  have hr_pos : 0 < closePairRateExp c.d := closePairRateExp_pos c.d
  let c_H4 : ℝ := ((lam0 / 2) ^ ((1 : ℝ) / c.d)) ^ 4
  let C_H4 : ℝ := ((2 * lam0) ^ ((1 : ℝ) / c.d)) ^ 4
  have hc_H4 : 0 < c_H4 := by positivity
  have hC_H4 : 0 < C_H4 := by positivity
  let c_mm : ℝ := c_lo * min 1 c_H4
  let C_mm : ℝ := C_upp * (1 + C_H4)
  have hc_mm : 0 < c_mm := mul_pos hc_lo (lt_min zero_lt_one hc_H4)
  have hC_mm : 0 < C_mm := by positivity
  have ht_opt : Tendsto (fun n : ℕ => (n : ℝ) ^ (-closePairOptExp c.d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha_pos).comp tendsto_natCast_atTop_atTop
  have ht_rate : Tendsto (fun n : ℕ => (n : ℝ) ^ (closePairRateExp c.d)) atTop atTop :=
    (tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop
  have hev_mem : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-closePairOptExp c.d) ∈ closePairBandwidthSet δ₀ m₀ n c.d := by
    filter_upwards [eventually_ge_atTop 1, ht_opt.eventually (Iic_mem_nhds hδ₀),
      ht_rate.eventually (eventually_ge_atTop m₀)] with n hn1 hle_δ hm_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [mem_closePairBandwidthSet_iff]
    refine ⟨Real.rpow_pos_of_pos hn_pos _, hle_δ, ?_⟩
    rwa [mul_rpow_neg_optExp_pow_d hd hn1]
  obtain ⟨N_mem, hNmem⟩ := eventually_atTop.mp hev_mem
  let N₀ : ℕ := max N_sh (max N_mem (max 1 (Nat.ceil lam0)))
  have hH_pow4 : ∀ n : ℕ, max 1 (Nat.ceil lam0) ≤ n →
      c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) ≤ (cellScale c.d lam0 n) ^ 4 ∧
      (cellScale c.d lam0 n) ^ 4 ≤ C_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) := fun n hn => by
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hlam_n : lam0 ≤ (n : ℝ) :=
      (Nat.le_ceil lam0).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    exact cellScale_pow4_bounds hd hlam hn1 hlam_n
  have hbal_lo : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      min 1 c_H4 * (n : ℝ) ^ (-closePairRateExp c.d) ≤
        ((n : ℝ) * δ ^ c.d)⁻¹ + c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4 := by
    intro n hn1 δ hδ0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let δ_star : ℝ := (n : ℝ) ^ (-closePairOptExp c.d)
    have hδs_pos : 0 < δ_star := Real.rpow_pos_of_pos hn_pos _
    have h1_eq : ((n : ℝ) * δ_star ^ c.d)⁻¹ = (n : ℝ) ^ (-closePairRateExp c.d) := by
      rw [mul_rpow_neg_optExp_pow_d hd hn1, ← Real.rpow_neg hn_pos.le]
    have h2_eq : (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ_star ^ 4 =
        (n : ℝ) ^ (-closePairRateExp c.d) :=
      rpow_neg_four_div_d_mul_optExp_pow_four hd hn1
    rcases le_total δ δ_star with hle | hge
    · calc min 1 c_H4 * (n : ℝ) ^ (-closePairRateExp c.d)
          ≤ 1 * (n : ℝ) ^ (-closePairRateExp c.d) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ((n : ℝ) * δ_star ^ c.d)⁻¹ := by rw [one_mul, h1_eq]
        _ ≤ ((n : ℝ) * δ ^ c.d)⁻¹ :=
            inv_anti₀ (mul_pos hn_pos (pow_pos hδ0 c.d))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hle c.d) hn_pos.le)
        _ ≤ ((n : ℝ) * δ ^ c.d)⁻¹ + c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4 :=
            le_add_of_nonneg_right (by positivity)
    · calc min 1 c_H4 * (n : ℝ) ^ (-closePairRateExp c.d)
          ≤ c_H4 * (n : ℝ) ^ (-closePairRateExp c.d) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = c_H4 * ((n : ℝ) ^ (-(4 : ℝ) / c.d) * δ_star ^ 4) := by rw [h2_eq]
        _ ≤ c_H4 * ((n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδs_pos.le hge 4) (by positivity))
              hc_H4.le
        _ = c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4 := by ring
        _ ≤ ((n : ℝ) * δ ^ c.d)⁻¹ + c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4 :=
            le_add_of_nonneg_left (by positivity)
  refine ⟨c_mm, hc_mm, C_mm, hC_mm, N₀, ?_, ?_, ?_⟩
  · intro n hn
    have hn_sh : N_sh ≤ n := le_trans (le_max_left _ _) hn
    have hn_mem : N_mem ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_H : max 1 (Nat.ceil lam0) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_H
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let 𝔅_n := closePairBandwidthSet δ₀ m₀ n c.d
    let riskEst := fun δ : ℝ => sSup ((fun θ : RegressionParam c.d =>
      ∫ ω : SampleSpace c.d n,
        (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
          (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
          ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
    let δ_star : ℝ := (n : ℝ) ^ (-closePairOptExp c.d)
    have hδs_mem : δ_star ∈ 𝔅_n := hNmem n hn_mem
    have hne : (riskEst '' 𝔅_n).Nonempty := ⟨riskEst δ_star, δ_star, hδs_mem, rfl⟩
    have hbdd_below : BddBelow (riskEst '' 𝔅_n) := ⟨0, by
      rintro _ ⟨δ, _, rfl⟩
      exact (sSup_inTheta_bounds c (fun {n} => directPairClippedEst c hd
        (dyadicScaleExp lam0 n) δ) n
        (measurable_directPairClippedEst c hd (dyadicScaleExp lam0 n) n δ)
        (fun ω => by rw [directPairClippedEst_def]; exact clipInterval_mem_Icc c.vMin_le_vMax _)).2⟩
    refine ⟨⟨δ_star, hδs_mem⟩, le_csInf hne ?_, ?_⟩
    · rintro _ ⟨δ, hδ_mem, rfl⟩
      have hsh := (hsharp n hn_sh δ hδ_mem).1
      have hH_lo := (hH_pow4 n hn_H).1
      have hδ_pos := ((mem_closePairBandwidthSet_iff _ _ _ _ _).mp hδ_mem).1
      have hbal := hbal_lo n hn1 δ hδ_pos
      calc c_mm * (n : ℝ) ^ (-closePairRateExp c.d)
          = c_lo * (min 1 c_H4 * (n : ℝ) ^ (-closePairRateExp c.d)) := by dsimp [c_mm]; ring
        _ ≤ c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ ^ 4) :=
            mul_le_mul_of_nonneg_left hbal hc_lo.le
        _ ≤ c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc_lo.le
            exact mul_le_mul_of_nonneg_right hH_lo (by positivity)
        _ ≤ riskEst δ := hsh
    · have hsh := (hsharp n hn_sh δ_star hδs_mem).2
      have hH_hi := (hH_pow4 n hn_H).2
      have h1_eq : ((n : ℝ) * δ_star ^ c.d)⁻¹ = (n : ℝ) ^ (-closePairRateExp c.d) := by
        rw [mul_rpow_neg_optExp_pow_d hd hn1, ← Real.rpow_neg hn_pos.le]
      have h2_eq : (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ_star ^ 4 =
          (n : ℝ) ^ (-closePairRateExp c.d) :=
        rpow_neg_four_div_d_mul_optExp_pow_four hd hn1
      have hup_s : riskEst δ_star ≤ C_mm * (n : ℝ) ^ (-closePairRateExp c.d) := by
        calc riskEst δ_star
            ≤ C_upp * (((n : ℝ) * δ_star ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ_star ^ 4) :=
              hsh
          _ ≤ C_upp * (((n : ℝ) * δ_star ^ c.d)⁻¹ +
                C_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * δ_star ^ 4) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC_upp.le
              exact mul_le_mul_of_nonneg_right hH_hi (by positivity)
          _ = C_mm * (n : ℝ) ^ (-closePairRateExp c.d) := by
              rw [h1_eq, mul_assoc C_H4, h2_eq]; dsimp [C_mm]; ring
      exact (csInf_le hbdd_below ⟨δ_star, hδs_mem, rfl⟩).trans hup_s
  · intro δ_n c_bw C_bw hc_bw hC_bw hbw
    let c_opt : ℝ := c_lo * min 1 c_H4
    let C_opt : ℝ := C_upp * (c_bw⁻¹ ^ c.d + C_H4 * C_bw ^ 4)
    refine ⟨c_opt, mul_pos hc_lo (lt_min zero_lt_one hc_H4), C_opt, by positivity, ?_⟩
    filter_upwards [hbw, eventually_ge_atTop N₀,
      ht_opt.eventually (Iic_mem_nhds (div_pos hδ₀ hC_bw)),
      ht_rate.eventually (eventually_ge_atTop (m₀ / c_bw ^ c.d))] with
        n hbw_n hn hδ_top hm_bot
    have hn_sh : N_sh ≤ n := le_trans (le_max_left _ _) hn
    have hn_H : max 1 (Nat.ceil lam0) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_H
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hδn_pos : 0 < δ_n n :=
      lt_of_lt_of_le (mul_pos hc_bw (Real.rpow_pos_of_pos hn_pos _)) hbw_n.1
    have hcbw_pow_ne : c_bw ^ c.d ≠ 0 := (pow_pos hc_bw c.d).ne'
    have hμ_ge : m₀ ≤ (n : ℝ) * (δ_n n) ^ c.d := by
      calc m₀ = c_bw ^ c.d * (m₀ / c_bw ^ c.d) := by field_simp [hcbw_pow_ne]
        _ ≤ c_bw ^ c.d * (n : ℝ) ^ (closePairRateExp c.d) :=
            mul_le_mul_of_nonneg_left hm_bot (by positivity)
        _ = (n : ℝ) * (c_bw * (n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d := by
            rw [mul_pow, ← mul_rpow_neg_optExp_pow_d hd hn1]; ring
        _ ≤ (n : ℝ) * (δ_n n) ^ c.d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbw_n.1 c.d) hn_pos.le
    have hδn_le : δ_n n ≤ δ₀ := hbw_n.2.trans (by
      calc C_bw * (n : ℝ) ^ (-closePairOptExp c.d)
          ≤ C_bw * (δ₀ / C_bw) := mul_le_mul_of_nonneg_left hδ_top hC_bw.le
        _ = δ₀ := mul_div_cancel₀ _ hC_bw.ne')
    have hmem : δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d :=
      (mem_closePairBandwidthSet_iff _ _ _ _ _).mpr ⟨hδn_pos, hδn_le, hμ_ge⟩
    have hsh := hsharp n hn_sh (δ_n n) hmem
    obtain ⟨hH_lo, hH_hi⟩ := hH_pow4 n hn_H
    refine ⟨hmem, ?_, ?_⟩
    · calc c_opt * (n : ℝ) ^ (-closePairRateExp c.d)
          = c_lo * (min 1 c_H4 * (n : ℝ) ^ (-closePairRateExp c.d)) := by dsimp [c_opt]; ring
        _ ≤ c_lo * (((n : ℝ) * (δ_n n) ^ c.d)⁻¹ + c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) *
              (δ_n n) ^ 4) := mul_le_mul_of_nonneg_left (hbal_lo n hn1 (δ_n n) hδn_pos) hc_lo.le
        _ ≤ c_lo * (((n : ℝ) * (δ_n n) ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * (δ_n n) ^ 4) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc_lo.le
            exact mul_le_mul_of_nonneg_right hH_lo (by positivity)
        _ ≤ _ := hsh.1
    · have hp_lo : c_bw ^ c.d * (n : ℝ) ^ (closePairRateExp c.d) ≤ (n : ℝ) * (δ_n n) ^ c.d := by
        calc c_bw ^ c.d * (n : ℝ) ^ (closePairRateExp c.d)
            = (n : ℝ) * (c_bw * (n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d := by
              rw [mul_pow, ← mul_rpow_neg_optExp_pow_d hd hn1]; ring
          _ ≤ (n : ℝ) * (δ_n n) ^ c.d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbw_n.1 c.d) hn_pos.le
      have h1_ub : ((n : ℝ) * (δ_n n) ^ c.d)⁻¹ ≤
          c_bw⁻¹ ^ c.d * (n : ℝ) ^ (-closePairRateExp c.d) := by
        calc ((n : ℝ) * (δ_n n) ^ c.d)⁻¹
            ≤ (c_bw ^ c.d * (n : ℝ) ^ (closePairRateExp c.d))⁻¹ :=
              inv_anti₀ (mul_pos (pow_pos hc_bw c.d) (Real.rpow_pos_of_pos hn_pos _)) hp_lo
          _ = c_bw⁻¹ ^ c.d * (n : ℝ) ^ (-closePairRateExp c.d) := by
              rw [mul_inv, ← inv_pow, ← Real.rpow_neg hn_pos.le]
      have h2_ub : (cellScale c.d lam0 n) ^ 4 * (δ_n n) ^ 4 ≤
          (C_H4 * C_bw ^ 4) * (n : ℝ) ^ (-closePairRateExp c.d) := by
        calc (cellScale c.d lam0 n) ^ 4 * (δ_n n) ^ 4
            ≤ (C_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d)) *
                (C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) ^ 4 :=
              mul_le_mul hH_hi (pow_le_pow_left₀ hδn_pos.le hbw_n.2 4) (by positivity)
                (by positivity)
          _ = (C_H4 * C_bw ^ 4) * ((n : ℝ) ^ (-(4 : ℝ) / c.d) *
                ((n : ℝ) ^ (-closePairOptExp c.d)) ^ 4) := by rw [mul_pow]; ring
          _ = (C_H4 * C_bw ^ 4) * (n : ℝ) ^ (-closePairRateExp c.d) := by
              rw [rpow_neg_four_div_d_mul_optExp_pow_four hd hn1]
      calc sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c hd (dyadicScaleExp lam0 n) (δ_n n)
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
          ≤ C_upp * (((n : ℝ) * (δ_n n) ^ c.d)⁻¹ +
              (cellScale c.d lam0 n) ^ 4 * (δ_n n) ^ 4) := hsh.2
        _ ≤ C_upp * (c_bw⁻¹ ^ c.d * (n : ℝ) ^ (-closePairRateExp c.d) +
              (C_H4 * C_bw ^ 4) * (n : ℝ) ^ (-closePairRateExp c.d)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1_ub h2_ub) hC_upp.le
        _ = C_opt * (n : ℝ) ^ (-closePairRateExp c.d) := by dsimp [C_opt]; ring
  · intro δ_n C hC hrate
    let c_bw : ℝ := (c_lo / C) ^ ((1 : ℝ) / c.d)
    let C_bw : ℝ := (C / (c_lo * c_H4)) ^ ((1 : ℝ) / 4)
    refine ⟨c_bw, Real.rpow_pos_of_pos (div_pos hc_lo hC) _,
      C_bw, Real.rpow_pos_of_pos (div_pos hC (mul_pos hc_lo hc_H4)) _, ?_⟩
    filter_upwards [hrate, eventually_ge_atTop (max N_sh (max 1 (Nat.ceil lam0)))] with
      n ⟨hmem, hr_ub⟩ hn
    have hn_sh : N_sh ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlam_n : lam0 ≤ (n : ℝ) :=
      (Nat.le_ceil lam0).trans (Nat.cast_le.mpr
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
    have hH4_lo : c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) ≤ (cellScale c.d lam0 n) ^ 4 :=
      (cellScale_pow4_bounds hd hlam hn1 hlam_n).1
    have hsh := (hsharp n hn_sh (δ_n n) hmem).1
    have hboth : c_lo * (((n : ℝ) * (δ_n n) ^ c.d)⁻¹ +
        c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * (δ_n n) ^ 4) ≤ C * (n : ℝ) ^ (-closePairRateExp c.d) :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hH4_lo
        (by positivity))) hc_lo.le).trans (hsh.trans hr_ub)
    have hδn_pos : 0 < δ_n n := ((mem_closePairBandwidthSet_iff _ _ _ _ _).mp hmem).1
    have h1_le : c_lo * ((n : ℝ) * (δ_n n) ^ c.d)⁻¹ ≤ C * (n : ℝ) ^ (-closePairRateExp c.d) := by
      have : 0 ≤ c_lo * (c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * (δ_n n) ^ 4) := by positivity
      linarith
    have h2_le : c_lo * (c_H4 * (n : ℝ) ^ (-(4 : ℝ) / c.d) * (δ_n n) ^ 4) ≤
        C * (n : ℝ) ^ (-closePairRateExp c.d) := by
      have : 0 ≤ c_lo * ((n : ℝ) * (δ_n n) ^ c.d)⁻¹ := by positivity
      linarith
    have hd_pos : (0 : ℝ) < c.d := Nat.cast_pos.mpr hd
    refine ⟨?_, ?_⟩
    · have hp_inv : (c_lo / C) * (n : ℝ) ^ (closePairRateExp c.d) ≤
          (n : ℝ) * (δ_n n) ^ c.d := by
        have hdiv : ((n : ℝ) * (δ_n n) ^ c.d)⁻¹ ≤
            (C / c_lo) * (n : ℝ) ^ (-closePairRateExp c.d) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo]; linarith [h1_le]
        calc (c_lo / C) * (n : ℝ) ^ (closePairRateExp c.d)
            = ((C / c_lo) * (n : ℝ) ^ (-closePairRateExp c.d))⁻¹ := by
              rw [mul_inv, inv_div, ← Real.rpow_neg hn_pos.le, neg_neg]
          _ ≤ (n : ℝ) * (δ_n n) ^ c.d := by
              rw [← inv_inv ((n : ℝ) * (δ_n n) ^ c.d)]
              exact inv_anti₀ (inv_pos.mpr (mul_pos hn_pos (pow_pos hδn_pos c.d))) hdiv
      have hd_pow : (c_lo / C) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d ≤
          (δ_n n) ^ c.d := by
        have hmul : (n : ℝ) * ((c_lo / C) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d) ≤
            (n : ℝ) * (δ_n n) ^ c.d := by
          calc (n : ℝ) * ((c_lo / C) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d)
              = (c_lo / C) * ((n : ℝ) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ c.d) := by ring
            _ = (c_lo / C) * (n : ℝ) ^ (closePairRateExp c.d) := by
                rw [mul_rpow_neg_optExp_pow_d hd hn1]
            _ ≤ (n : ℝ) * (δ_n n) ^ c.d := hp_inv
        exact (mul_le_mul_iff_right₀ hn_pos).mp hmul
      have hrpow_le := Real.rpow_le_rpow (by positivity) hd_pow (div_nonneg zero_le_one hd_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ _) c.d,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (δ_n n) c.d,
        ← Real.rpow_mul hδn_pos.le] at hrpow_le
      simpa [c_bw, hd_pos.ne'] using hrpow_le
    · have h4_pow : (δ_n n) ^ 4 ≤ (C / (c_lo * c_H4)) *
          ((n : ℝ) ^ (-closePairOptExp c.d)) ^ 4 := by
        have hdiv : (n : ℝ) ^ (-(4 : ℝ) / c.d) * (δ_n n) ^ 4 ≤
            (C / (c_lo * c_H4)) * (n : ℝ) ^ (-closePairRateExp c.d) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_lo hc_H4)]
          linarith [h2_le]
        rw [← rpow_neg_four_div_d_mul_optExp_pow_four hd hn1] at hdiv
        have h4pos : 0 < (n : ℝ) ^ (-(4 : ℝ) / c.d) := Real.rpow_pos_of_pos hn_pos _
        calc (δ_n n) ^ 4
            = ((n : ℝ) ^ (-(4 : ℝ) / c.d))⁻¹ *
                ((n : ℝ) ^ (-(4 : ℝ) / c.d) * (δ_n n) ^ 4) := by field_simp [h4pos.ne']
          _ ≤ ((n : ℝ) ^ (-(4 : ℝ) / c.d))⁻¹ * ((C / (c_lo * c_H4)) *
                ((n : ℝ) ^ (-(4 : ℝ) / c.d) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ 4)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (C / (c_lo * c_H4)) * ((n : ℝ) ^ (-closePairOptExp c.d)) ^ 4 := by
              field_simp [h4pos.ne']
      have hrpow_le := Real.rpow_le_rpow (by positivity) h4_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (δ_n n) 4, ← Real.rpow_mul hδn_pos.le,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ _) 4,
        ← Real.rpow_mul (by positivity)] at hrpow_le
      simpa [C_bw] using hrpow_le

/-- Minimax risk `≍ n^{-8/(d+4)}` over `𝔅_n` and sufficiency of the optimal bandwidth
`δ_n^{pair} ≍ n^{-(d-4)/(d(d+4))}` (`prop:raw-close-pair`, `eq:direct-pair-minimax-family`,
`eq:direct-pair-optimal-bandwidth`, `m.tex:2570--2588, 2874--2882`). -/
theorem prop_raw_close_pair_minimax (c : ModelConstants) (hd4 : 4 < c.d)
    (hv : c.vMin < c.vMax) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ δ₀ > 0, ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∃ c_mm > 0, ∃ C_mm > 0, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n →
        let 𝔅_n := closePairBandwidthSet δ₀ m₀ n c.d
        let riskEst := fun δ : ℝ => sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
        𝔅_n.Nonempty ∧
          c_mm * (n : ℝ) ^ (-closePairRateExp c.d) ≤ sInf (riskEst '' 𝔅_n) ∧
          sInf (riskEst '' 𝔅_n) ≤ C_mm * (n : ℝ) ^ (-closePairRateExp c.d)) ∧
      (∀ {δ_n : ℕ → ℝ} {c_bw C_bw : ℝ}, 0 < c_bw → 0 < C_bw →
        (∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
            δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) →
        ∃ c_opt > 0, ∃ C_opt > 0, ∀ᶠ n : ℕ in atTop,
          δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
          c_opt * (n : ℝ) ^ (-closePairRateExp c.d) ≤
            sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
          sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C_opt * (n : ℝ) ^ (-closePairRateExp c.d)) := by
  have hd : 0 < c.d := Nat.lt_trans (by omega) hd4
  obtain ⟨δ₀, hδ₀, _, m₀, hm₀, c_lo, hc_lo, C_upp, hC_upp, N_sh, hsharp⟩ :=
    prop_raw_close_pair_sharp c hd hv hlam
  obtain ⟨c_mm, hc_mm, C_mm, hC_mm, N₀, h1, h2, _⟩ :=
    prop_raw_close_pair_from_sharp c hd4 hlam hδ₀ hm₀ hc_lo hC_upp hsharp
  exact ⟨δ₀, hδ₀, m₀, hm₀, c_mm, hc_mm, C_mm, hC_mm, N₀, h1, h2⟩

/-- Necessary condition for optimal close-pair minimax rate (`eq:direct-pair-optimal-bandwidth`,
`m.tex:2585--2587, 2874--2882`): any admissible sequence attaining `O(n^{-8/(d+4)})` satisfies
`δ_n ≍ n^{-(d-4)/(d(d+4))}`. -/
theorem prop_raw_close_pair_opt_bw_necessary (c : ModelConstants) (hd4 : 4 < c.d)
    (hv : c.vMin < c.vMax) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ δ₀ > 0, ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ {δ_n : ℕ → ℝ} {C : ℝ}, 0 < C →
      (∀ᶠ n : ℕ in atTop,
        δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
        sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) (δ_n n)
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C * (n : ℝ) ^ (-closePairRateExp c.d)) →
      ∃ c_bw > 0, ∃ C_bw > 0, ∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
          δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d) := by
  have hd : 0 < c.d := Nat.lt_trans (by omega) hd4
  obtain ⟨δ₀, hδ₀, _, m₀, hm₀, c_lo, hc_lo, _, hC_upp, N_sh, hsharp⟩ :=
    prop_raw_close_pair_sharp c hd hv hlam
  obtain ⟨_, _, _, _, _, _, _, h3⟩ :=
    prop_raw_close_pair_from_sharp c hd4 hlam hδ₀ hm₀ hc_lo hC_upp hsharp
  exact ⟨δ₀, hδ₀, m₀, hm₀, h3⟩

/-- Unified close-pair minimax benchmark (`prop:raw-close-pair`, `m.tex:2550--2591`): a single
choice of `(δ₀, m₀)` satisfies the two-sided sharp rate (`eq:direct-pair-generic-sharp-rate`), the
minimax saturation rate `n^{-8/(d+4)}` (`eq:direct-pair-minimax-family`), and both sufficiency and
necessity of `δ_n ≍ n^{-(d-4)/(d(d+4))}` (`eq:direct-pair-optimal-bandwidth`). -/
theorem prop_raw_close_pair (c : ModelConstants) (hd4 : 4 < c.d)
    (hv : c.vMin < c.vMax) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ m₀ : ℝ, 1 ≤ m₀ ∧
      ∃ c_lo > 0, ∃ C_upp > 0, ∃ c_mm > 0, ∃ C_mm > 0, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n → ∀ δ ∈ closePairBandwidthSet δ₀ m₀ n c.d,
        c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) ≤
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
        sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C_upp * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4)) ∧
      (∀ n : ℕ, N₀ ≤ n →
        let 𝔅_n := closePairBandwidthSet δ₀ m₀ n c.d
        let riskEst := fun δ : ℝ => sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (directPairClippedEst c (Nat.lt_trans (by omega) hd4) (dyadicScaleExp lam0 n) δ
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
        𝔅_n.Nonempty ∧
          c_mm * (n : ℝ) ^ (-closePairRateExp c.d) ≤ sInf (riskEst '' 𝔅_n) ∧
          sInf (riskEst '' 𝔅_n) ≤ C_mm * (n : ℝ) ^ (-closePairRateExp c.d)) ∧
      (∀ {δ_n : ℕ → ℝ} {c_bw C_bw : ℝ}, 0 < c_bw → 0 < C_bw →
        (∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
            δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) →
        ∃ c_opt > 0, ∃ C_opt > 0, ∀ᶠ n : ℕ in atTop,
          δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
          c_opt * (n : ℝ) ^ (-closePairRateExp c.d) ≤
            sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
          sSup ((fun θ : RegressionParam c.d =>
              ∫ ω : SampleSpace c.d n,
                (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                  (dyadicScaleExp lam0 n) (δ_n n)
                  (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                  ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C_opt * (n : ℝ) ^ (-closePairRateExp c.d)) ∧
      (∀ {δ_n : ℕ → ℝ} {C : ℝ}, 0 < C →
        (∀ᶠ n : ℕ in atTop,
          δ_n n ∈ closePairBandwidthSet δ₀ m₀ n c.d ∧
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c (Nat.lt_trans (by omega) hd4)
                (dyadicScaleExp lam0 n) (δ_n n)
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (n : ℝ) ^ (-closePairRateExp c.d)) →
        ∃ c_bw > 0, ∃ C_bw > 0, ∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-closePairOptExp c.d) ≤ δ_n n ∧
            δ_n n ≤ C_bw * (n : ℝ) ^ (-closePairOptExp c.d)) := by
  have hd : 0 < c.d := Nat.lt_trans (by omega) hd4
  obtain ⟨δ₀, hδ₀, hδ₀_le1, m₀, hm₀, c_lo, hc_lo, C_upp, hC_upp, N_sh, hsharp⟩ :=
    prop_raw_close_pair_sharp c hd hv hlam
  obtain ⟨c_mm, hc_mm, C_mm, hC_mm, N₁, h1, h2, h3⟩ :=
    prop_raw_close_pair_from_sharp c hd4 hlam hδ₀ hm₀ hc_lo hC_upp hsharp
  exact ⟨δ₀, hδ₀, hδ₀_le1, m₀, hm₀, c_lo, hc_lo, C_upp, hC_upp, c_mm, hc_mm, C_mm, hC_mm,
    max N_sh N₁, fun n hn => hsharp n (le_trans (le_max_left _ _) hn),
    fun n hn => h1 n (le_trans (le_max_right _ _) hn), h2, h3⟩

/-- Unconditional joint-hypothesis non-vacuity witness instantiating all four headline theorems
(`main_feasible_rate`, `main_sharp_piecewise`, `allPairs_optimal_rate`, and `prop_raw_close_pair`)
on a concrete non-degenerate parameter class `Θ(β_b, β_g, d)` with `d = 5 > 4`, `β_b = 9/8`,
`β_g = 1/20 ≤ β_g^⋆`, `vMin = 1 < 2 = vMax`, canonical basis `canonicalPolyBasis`, and bandwidth
sequence `ε_n = n^{-lrOptExp β_b d}`. -/
theorem headline_theorems_nonvacuous :
    ∃ (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) (_ : 0 < lam0)
      (q : ℕ) (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
      (_ : 4 * c.β_b < c.d) (_ : 4 < c.d) (_ : c.vMin < c.vMax),
      (∃ θ : RegressionParam c.d, InTheta c θ) ∧
      (∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
        ∀ θ : RegressionParam c.d, InTheta c θ →
          ∫ ω : SampleSpace c.d n,
            (feasibleVarEst c hd lam0 ψ κ v0 c₀ ((n : ℝ) ^ (-lrOptExp c.β_b c.d))
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) ∧
      (∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
        ∀ θ : RegressionParam c.d, InTheta c θ →
          ∫ ω : SampleSpace c.d n,
            (sharpVarEst c hd lam0 ψ κ v0 c₀ ((n : ℝ) ^ (-lrOptExp c.β_b c.d))
              (fun _ _ => 0) n (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            if c.β_g ≤ betaStar c.β_b c.d then
              C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)
            else
              C * (n : ℝ) ^ (-hoifRateExp c.β_b c.d)) ∧
      (∃ N_max : ℕ, q + 2 ≤ N_max ∧ ∃ κ > 0, ∃ v0 > 0, ∃ C > 0,
        ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
          ∫ ω : SampleSpace c.d n,
            (allPairsClippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ
              ((n : ℝ) ^ (-lrOptExp c.β_b c.d)) v0 1
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) ∧
      (∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∃ c_mm > 0, ∃ C_mm > 0, ∃ N₀ : ℕ,
        ∀ n : ℕ, N₀ ≤ n →
          let 𝔅_n := closePairBandwidthSet δ₀ m₀ n c.d
          let riskEst := fun δ : ℝ => sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ})
          𝔅_n.Nonempty ∧
            c_mm * (n : ℝ) ^ (-closePairRateExp c.d) ≤ sInf (riskEst '' 𝔅_n) ∧
            sInf (riskEst '' 𝔅_n) ≤ C_mm * (n : ℝ) ^ (-closePairRateExp c.d)) := by
  obtain ⟨c, hd4, hbd, hv, hreg, hΘ⟩ := exists_modelConstants_lowReg
  have hd : 0 < c.d := Nat.lt_trans (by omega) hd4
  let ψ := canonicalPolyBasis c.d (ellSmooth c.β_b)
  have heps : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ (n : ℝ) ^ (-lrOptExp c.β_b c.d) ∧
        (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ (1 : ℝ) * (n : ℝ) ^ (-lrOptExp c.β_b c.d) :=
    Filter.Eventually.of_forall fun n => by rw [one_mul]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨κ1, hκ1, v1, hv1, c1, hc1, hfeas⟩ :=
    main_feasible_rate c hd zero_lt_one ψ hbd
  obtain ⟨C1, hC1, h1⟩ := hfeas zero_lt_one zero_lt_one heps
  obtain ⟨κ2, hκ2, v2, hv2, c2, hc2, C2, hC2, h2⟩ :=
    main_sharp_piecewise c hd zero_lt_one ψ hbd zero_lt_one zero_lt_one heps
      (fun _ _ => 0) (fun _ => ⊥) (fun _ => bot_le)
      (fun hgt => False.elim ((not_lt_of_ge hreg) hgt))
      (fun hgt => False.elim ((not_lt_of_ge hreg) hgt))
      (fun hgt => False.elim ((not_lt_of_ge hreg) hgt))
  obtain ⟨N_max, hN, κ3, hκ3, v3, hv3, hall⟩ :=
    allPairs_optimal_rate c hd zero_lt_one ψ hbd
  obtain ⟨C3, hC3, h3⟩ := hall zero_lt_one zero_lt_one zero_lt_one heps
  obtain ⟨δ₀, hδ₀, hδ₀1, m₀, hm₀, _, _, _, _, c_mm, hc_mm, C_mm, hC_mm, N₀, _, h4, _, _⟩ :=
    prop_raw_close_pair c hd4 hv zero_lt_one
  refine ⟨c, hd, 1, zero_lt_one, polyDim c.d (ellSmooth c.β_b), ψ, hbd, hd4, hv, hΘ,
    ⟨κ1, hκ1, v1, hv1, c1, hc1, C1, hC1, h1⟩,
    ⟨κ2, hκ2, v2, hv2, c2, hc2, C2, hC2, h2⟩,
    ⟨N_max, hN, κ3, hκ3, v3, hv3, C3, hC3, h3.mono fun _ hm θ hθ => (hm θ hθ).1⟩,
    ⟨δ₀, hδ₀, hδ₀1, m₀, hm₀, c_mm, hc_mm, C_mm, hC_mm, N₀, h4⟩⟩

end Papers.arxiv_2609_08783

