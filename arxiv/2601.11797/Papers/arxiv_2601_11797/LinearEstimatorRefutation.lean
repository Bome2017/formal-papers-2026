module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11797.LinearEstimatorMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Linear Estimator Variance-Proxy and Achievability Refutations (`arXiv:2601.11797v2`)

Formalizes the Case-2 refutations of the linear estimator variance-proxy bounds and `k(n) = ⌊√n⌋`
achievability claims from Sections 3–4 of Li–Sangwan–Li–Mazumdar (*The Noisy Quantitative Group
Testing Problem*, `arXiv:2601.11797v2`), together with the joint standing-hypothesis non-vacuity
witness, under standard Lean axioms. Moment computations live in `LinearEstimatorMoments`.

## Main declarations

* `Papers.arxiv_2601_11797.claimedNoiselessLinearVp_lt_variance_rowDiff`,
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_noiseless`: variance-proxy
  refutation in the noiseless model (`main.tex:482`).
* `Papers.arxiv_2601_11797.claimedGaussianLinearVp_lt_variance_rowDiff`,
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_gaussian`: variance-proxy
  refutation in the additive Gaussian model (`main.tex:801`).
* `Papers.arxiv_2601_11797.claimedZChannelLinearVp_lt_variance_rowDiff`,
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_zChannel`: variance-proxy
  refutation in the Z-channel model (`main.tex:1033`).
* `Papers.arxiv_2601_11797.refute_noiseless_linear_estimator_achievability`,
  `Papers.arxiv_2601_11797.refute_gaussian_linear_estimator_achievability`,
  `Papers.arxiv_2601_11797.refute_zChannel_linear_estimator_achievability`: constant lower
  bounds on the error probability at the claimed test counts for `k(n) = ⌊√n⌋`
  (`thm:noiselessQGT`, `thm:gaussianQGT` item 3, `thm:ZchannelQGT` item 3,
  `main.tex:347-354, 372-377, 401-409`).
* `Papers.arxiv_2601_11797.linearEstimator_refutation_standing_hypotheses_inhabited`: joint
  non-vacuity witness for all standing hypotheses (`n = 2500`, `k = 50`, `m = 100`, `p = 1/2`,
  `σ = 1`).
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

section VarianceProxyRefutations

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 :=
  lt_trans (by norm_num) Real.log_three_gt_d9

private lemma not_hasSubgaussianMGF_of_variance_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {m vp : ℝ} (hm : ∫ ω, Z ω ∂P = m) (hvp0 : 0 ≤ vp)
    (hlt : vp < Var[Z; P]) :
    ¬ HasSubgaussianMGF (fun ω ↦ Z ω - m) (Real.toNNReal vp) P := by
  intro hsg
  have hsq : ∫ ω, (Z ω - m) ^ 2 ∂P ≤ (Real.toNNReal vp : ℝ) := hsg.integral_sq_le
  have hmeas : AEMeasurable Z P := by
    simpa [sub_add_cancel] using hsg.aestronglyMeasurable.aemeasurable.add_const m
  have hvar : Var[Z; P] = ∫ ω, (Z ω - m) ^ 2 ∂P := by
    rw [variance_eq_integral hmeas, hm]
  rw [Real.coe_toNNReal vp hvp0] at hsq
  linarith only [hsq, hvar, hlt]

/-- For all `k ≥ 4`, `claimedNoiselessLinearVp k` is strictly smaller than `Var[z_t]`. -/
theorem claimedNoiselessLinearVp_lt_variance_rowDiff {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hk : 4 ≤ k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D)
    (t : Fin m) :
    claimedNoiselessLinearVp k <
      Var[fun A : Matrix (Fin m) (Fin n) ℝ ↦
          A t i * noiselessObs A D t - A t j * noiselessObs A D t;
        bernoulliMatrixMeasure m n] := by
  rw [variance_rowDiff_noiseless hD hi hj t, claimedNoiselessLinearVp_def]
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hkR (by positivity)
  have hfrac : (2 * (k : ℝ) - 1) / (4 * Real.log 3) < (2 * (k : ℝ) - 1) / 4 :=
    div_lt_div_of_pos_left (by linarith only [hkR]) (by norm_num)
      (by linarith only [one_lt_log_three])
  linarith only [hkR, hk2, hfrac]

/-- Refutation of the noiseless variance-proxy bound (`main.tex:482`). -/
theorem not_hasSubgaussianMGF_rowDiff_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hk : 4 ≤ k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D)
    (t : Fin m) :
    ¬ HasSubgaussianMGF
      (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        (A t i * noiselessObs A D t - A t j * noiselessObs A D t) - 1 / 4)
      (Real.toNNReal (claimedNoiselessLinearVp k)) (bernoulliMatrixMeasure m n) := by
  have hvp0 : 0 ≤ claimedNoiselessLinearVp k := by
    rw [claimedNoiselessLinearVp_def]
    have : 0 ≤ 2 * (k : ℝ) - 1 := by linarith only [show (4 : ℝ) ≤ k by exact_mod_cast hk]
    have : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three; positivity
  exact not_hasSubgaussianMGF_of_variance_gt (integral_rowDiff_noiseless hD hi hj t) hvp0
    (claimedNoiselessLinearVp_lt_variance_rowDiff hD hk hi hj t)

/-- For all `(k : ℝ) ≥ 8 * σ^2 + 4`, `claimedGaussianLinearVp k σ` is strictly smaller than the
true variance of `z_t` in the Gaussian model. -/
theorem claimedGaussianLinearVp_lt_variance_rowDiff {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {σ : ℝ} (hk : 8 * σ ^ 2 + 4 ≤ (k : ℝ))
    {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    claimedGaussianLinearVp k σ <
      Var[fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
          p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t;
        (bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)] := by
  rw [variance_rowDiff_gaussian hD hi hj σ t, claimedGaussianLinearVp_def]
  have hkR : (4 : ℝ) ≤ k := by linarith only [hk, sq_nonneg σ]
  have hk2 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hkR (by positivity)
  have hfrac : (2 * (k : ℝ) - 1) / (4 * Real.log 3) < (2 * (k : ℝ) - 1) / 4 :=
    div_lt_div_of_pos_left (by linarith only [hkR]) (by norm_num)
      (by linarith only [one_lt_log_three])
  linarith only [hk, hkR, hk2, hfrac, sq_nonneg σ]

/-- Refutation of the additive Gaussian variance-proxy bound (`main.tex:801`). -/
theorem not_hasSubgaussianMGF_rowDiff_gaussian {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {σ : ℝ} (hk : 8 * σ ^ 2 + 4 ≤ (k : ℝ))
    {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    ¬ HasSubgaussianMGF
      (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
        (p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t) - 1 / 4)
      (Real.toNNReal (claimedGaussianLinearVp k σ))
      ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) := by
  have hvp0 : 0 ≤ claimedGaussianLinearVp k σ := by
    rw [claimedGaussianLinearVp_def]
    have : 0 ≤ 2 * (k : ℝ) - 1 := by linarith only [hk, sq_nonneg σ]
    have : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three; positivity
  exact not_hasSubgaussianMGF_of_variance_gt (integral_rowDiff_gaussian hD hi hj σ t) hvp0
    (claimedGaussianLinearVp_lt_variance_rowDiff hD hk hi hj t)

private lemma claimedZChannelLinearVp_pos {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < claimedZChannelLinearVp k p := by
  rw [claimedZChannelLinearVp_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog1 : 0 < Real.log ((1 + p) / (1 - p)) :=
    Real.log_pos ((one_lt_div h1p).mpr (by linarith only [hp0]))
  have hlog2 : 0 < Real.log ((3 + p) / (1 - p)) :=
    Real.log_pos ((one_lt_div h1p).mpr (by linarith only [hp0]))
  have h2k : 0 < 2 * (k : ℝ) - 1 := by linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  positivity

private lemma claimedZChannelLinearVp_lt_k {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : claimedZChannelLinearVp k p < (k : ℝ) := by
  rw [claimedZChannelLinearVp_def]; have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog1_low : 2 * p / (1 + p) ≤ Real.log ((1 + p) / (1 - p)) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos h1p (by linarith only [hp0] : 0 < 1 + p))
    rw [← inv_div (1 + p) (1 - p), Real.log_inv, inv_div] at hinv
    have hid : 1 - (1 - p) / (1 + p) = 2 * p / (1 + p) := by
      field_simp [show 1 + p ≠ 0 by linarith only [hp0]]; ring
    linarith only [hinv, hid]
  have hterm1 : p / (2 * Real.log ((1 + p) / (1 - p))) ≤ (1 + p) / 4 := by
    have h1 : p / (2 * Real.log ((1 + p) / (1 - p))) ≤ p / (2 * (2 * p / (1 + p))) :=
      div_le_div_of_nonneg_left hp0.le (by positivity) (by linarith only [hlog1_low])
    have h2 : p / (2 * (2 * p / (1 + p))) = (1 + p) / 4 := by
      field_simp [hp0.ne', show 1 + p ≠ 0 by linarith only [hp0]]; ring
    linarith only [h1, h2]
  have hlog3_lt : 1 < Real.log ((3 + p) / (1 - p)) :=
    one_lt_log_three.trans
      (Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ h1p]; linarith only [hp0]))
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h2k : 0 < 2 * (k : ℝ) - 1 := by linarith only [hkR]
  have hterm2 : (2 * (k : ℝ) - 1) * (1 + p) / (4 * Real.log ((3 + p) / (1 - p))) <
      (2 * (k : ℝ) - 1) * 2 / 4 :=
    (div_lt_div_of_pos_left (by positivity) (by norm_num)
      (by linarith only [hlog3_lt])).trans
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [hp1]) h2k) (by norm_num))
  linarith only [hterm1, hterm2, hp1]

private lemma zChannel_k_lower_of_bound {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hk : 9 / (1 - p) ^ 2 ≤ (k : ℝ)) : 9 ≤ (1 - p) ^ 2 * (k : ℝ) ∧ 1 ≤ k := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p2 : (1 - p) ^ 2 ≤ 1 := by nlinarith only [hp0, hp1]
  have hmul : 9 ≤ (1 - p) ^ 2 * (k : ℝ) :=
    (div_le_iff₀ (sq_pos_of_pos h1p)).mp hk |>.trans_eq (mul_comm _ _)
  have hk9 : (9 : ℝ) ≤ k := hmul.trans (mul_le_of_le_one_left (Nat.cast_nonneg k) h1p2)
  exact ⟨hmul, by exact_mod_cast (by linarith only [hk9] : (1 : ℝ) ≤ k)⟩

/-- For `0 < p < 1` and `(k : ℝ) ≥ 9 / (1 - p)^2`, `claimedZChannelLinearVp k p` is strictly
smaller than the true variance of `δ_t` in the Z-channel model. -/
theorem claimedZChannelLinearVp_lt_variance_rowDiff {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hk : 9 / (1 - (p : ℝ)) ^ 2 ≤ (k : ℝ)) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    claimedZChannelLinearVp k p <
      Var[fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
          q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t;
        (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)] := by
  obtain ⟨hmul, hk1⟩ := zChannel_k_lower_of_bound hp0.le hp1 hk
  have h9k : 9 * (k : ℝ) ≤ (1 - (p : ℝ)) ^ 2 * (k : ℝ) ^ 2 := calc
    9 * (k : ℝ) ≤ ((1 - (p : ℝ)) ^ 2 * (k : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg k)
    _ = (1 - (p : ℝ)) ^ 2 * (k : ℝ) ^ 2 := by ring
  have hge_sq := mul_le_mul_of_nonneg_left
    (by linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk1] :
      (k : ℝ) ^ 2 / 8 ≤ ((k : ℝ) ^ 2 + k) / 8 - 1 / 16) (sq_nonneg (1 - (p : ℝ)))
  rw [← mul_div_assoc] at hge_sq
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_lt_var : (k : ℝ) < (1 - (p : ℝ)) ^ 2 * (((k : ℝ) ^ 2 + k) / 8 - 1 / 16) := by
    linarith only [h9k, hge_sq, hk_pos]
  exact (claimedZChannelLinearVp_lt_k hk1 hp0 hp1).trans
    (hk_lt_var.trans_le (le_variance_rowDiff_zChannel hD hi hj p t))

/-- Refutation of the Z-channel variance-proxy bound (`main.tex:1033`). -/
theorem not_hasSubgaussianMGF_rowDiff_zChannel {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hk : 9 / (1 - (p : ℝ)) ^ 2 ≤ (k : ℝ)) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    ¬ HasSubgaussianMGF
      (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) -
          (1 - (p : ℝ)) / 4)
      (Real.toNNReal (claimedZChannelLinearVp k p))
      ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)) :=
  not_hasSubgaussianMGF_of_variance_gt (integral_rowDiff_zChannel hD hi hj p t)
    (claimedZChannelLinearVp_pos (zChannel_k_lower_of_bound hp0.le hp1 hk).2 hp0 hp1).le
    (claimedZChannelLinearVp_lt_variance_rowDiff hD hp0 hp1 hk hi hj t)

end VarianceProxyRefutations

section AchievabilityRefutations

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  linarith only [show 0 ≤ (a - b) ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 + 5 * (a + b) ^ 2) by positivity]

private lemma linear_error_ge_of_rowDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k m : ℕ} (hm : 1 ≤ m) {D : Finset (Fin n)} {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D)
    {dec : (Fin n → ℝ) → Finset (Fin n)} (hdec : IsTopKSelector n k dec)
    {score : Ω → Fin n → ℝ} {Y : Fin m → Ω → ℝ} {μ_row v K₁ : ℝ}
    (hY : iIndepFun Y P) (mY : ∀ t, Measurable (Y t)) (hL4 : ∀ t, MemLp (Y t) 4 P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hv : 0 < v) (hK₁ : 0 < K₁)
    (hvar : ∀ t, ∫ ω, Y t ω ^ 2 ∂P = v) (hfour : ∀ t, ∫ ω, Y t ω ^ 4 ∂P ≤ K₁ * v ^ 2)
    (hμ0 : 0 ≤ μ_row) (hgap : ∀ ω, score ω i - score ω j = (∑ t : Fin m, Y t ω) + (m : ℝ) * μ_row)
    (hbudget : 16 * (K₁ + 3) * ((m : ℝ) * μ_row) ^ 2 ≤ (m : ℝ) * v) :
    1 / (16 * (K₁ + 3)) ≤ P.real {ω | dec (score ω) ≠ D} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hsub : {ω | ∑ t : Fin m, Y t ω < -((m : ℝ) * μ_row)} ⊆ {ω | dec (score ω) ≠ D} :=
    fun ω hω ↦ hdec.ne_of_lt hi hj (by linarith only [hgap ω, Set.mem_ofPred.mp hω])
  exact (measureReal_sum_lt_neg_ge_of_iIndepFun hm hY mY hL4 hmean hv hK₁ hvar hfour
    (mul_nonneg (Nat.cast_nonneg m) hμ0) hbudget).trans
    (measureReal_mono hsub (measure_ne_top P _))

private lemma achievability_wrap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {sc : ∀ n, Finset (Fin n) → Ω n → Fin n → ℝ} {k : ℕ → ℕ} {C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hstep : ∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
      ∀ dec : (Fin n → ℝ) → Finset (Fin n), IsTopKSelector n (k n) dec →
        C₀ ≤ (P n).real {ω | dec (sc n D ω) ≠ D}) :
    (∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
      ∀ dec : (Fin n → ℝ) → Finset (Fin n), IsTopKSelector n (k n) dec →
        C₀ ≤ (P n).real {ω | dec (sc n D ω) ≠ D}) ∧
    (∀ (D : ∀ n, Finset (Fin n)) (dec : ∀ n, (Fin n → ℝ) → Finset (Fin n)),
      (∀ᶠ n in atTop, D n ∈ sparseSubsets n (k n) ∧ IsTopKSelector n (k n) (dec n)) →
      ¬ Tendsto (fun n : ℕ ↦ (P n).real {ω | dec n (sc n (D n) ω) ≠ D n}) atTop (𝓝 0)) := by
  refine ⟨hstep, fun D dec hv hf ↦ ?_⟩
  have hge : ∀ᶠ n in atTop, C₀ ≤ (P n).real {ω | dec n (sc n (D n) ω) ≠ D n} := by
    filter_upwards [hstep, hv] with n hn ⟨hDn, hdecn⟩; exact hn (D n) hDn (dec n) hdecn
  obtain ⟨n, hlt, hle⟩ := ((hf.eventually (gt_mem_nhds hC₀)).and hge).exists
  linarith only [hlt, hle]

private lemma integral_sub_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Y : Ω → ℝ} {m : ℝ} (mY : Measurable Y)
    (hm : ∫ ω, Z ω ∂P = m) (hZY : ∀ ω, Z ω = Y ω + m) :
    ∫ ω, Y ω ^ 2 ∂P = Var[Z; P] := by
  have mZ : Measurable Z := (show Z = fun ω ↦ Y ω + m from funext hZY) ▸ mY.add_const m
  rw [variance_eq_integral mZ.aemeasurable, hm]; congr 1 with ω; rw [hZY ω]; ring

private lemma sqrt_floor_bounds {n : ℕ} (hn : 16 ≤ n) :
    let k := Nat.floor (Real.sqrt n)
    4 ≤ k ∧ k < n ∧ (1 : ℝ) < Real.log n ∧ 1 < Real.log ((k : ℝ) * ((n : ℝ) - k)) ∧
      Real.log ((k : ℝ) * ((n : ℝ) - k)) ≤ 2 * Real.log n := by
  intro k
  have hk4 : 4 ≤ k := Nat.le_floor <| Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h4n : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hn16]) (Nat.cast_nonneg n)
  have hsq_le : Real.sqrt n ≤ (n : ℝ) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [h4n]⟩
  have h2k_le : 2 * k ≤ n := by
    exact_mod_cast (by linarith only [(Nat.floor_le (Real.sqrt_nonneg n)).trans hsq_le] :
      (2 * k : ℝ) ≤ n)
  have hkn : k < n := by omega
  have hnkR : (8 : ℝ) ≤ (n : ℝ) - k := by
    rw [← Nat.cast_sub hkn.le]; exact_mod_cast (by omega : 8 ≤ n - k)
  have hkn_prod : (4 : ℝ) < (k : ℝ) * ((n : ℝ) - k) :=
    lt_of_lt_of_le (by norm_num) (mul_le_mul hk4R hnkR (by positivity) (by positivity))
  have hprod_le : (k : ℝ) * ((n : ℝ) - k) ≤ (n : ℝ) ^ 2 := by
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    rw [sq]; exact mul_le_mul hk_le (by linarith only [hk_le]) (sub_nonneg.mpr hk_le)
      (Nat.cast_nonneg n)
  exact ⟨hk4, hkn,
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < n))),
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (Real.exp_one_lt_three.trans (by linarith only [hkn_prod])),
    (Real.log_le_log (by linarith only [hkn_prod]) hprod_le).trans_eq
      (by rw [Real.log_pow]; norm_num)⟩

private lemma exists_mem_and_notMem {n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hk1 : 1 ≤ k) (hkn : k < n) : ∃ i ∈ D, ∃ j ∉ D, True := by
  have hDc : D.card = k := mem_sparseSubsets_iff.mp hD
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  obtain ⟨j, hj⟩ := show (Finset.univ \ D).Nonempty by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hDc]; omega
  exact ⟨i, hi, j, (Finset.mem_sdiff.mp hj).2, trivial⟩

private lemma ceil_tests_bounds {n k : ℕ} {tests vp A C_vp C_b : ℝ} (hk : 1 ≤ k)
    (hlog_n : 1 < Real.log n) (hlog_gt : 1 < Real.log ((k : ℝ) * ((n : ℝ) - k)))
    (hlog_le : Real.log ((k : ℝ) * ((n : ℝ) - k)) ≤ 2 * Real.log n)
    (hA : 0 < A) (hvp_pos : 0 < vp) (hvp_le : vp ≤ C_vp * k)
    (htests : tests = A * vp * Real.log ((k : ℝ) * ((n : ℝ) - k)))
    (hCb : 2 * A * C_vp + 1 ≤ C_b) :
    1 ≤ Nat.ceil tests ∧ (Nat.ceil tests : ℝ) ≤ C_b * (k : ℝ) * Real.log n := by
  have htests_pos : 0 < tests := by rw [htests]; positivity
  have hk_log : (1 : ℝ) ≤ (k : ℝ) * Real.log n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) hlog_n.le
  have hct : tests ≤ 2 * A * C_vp * (k : ℝ) * Real.log n := by
    rw [htests]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hvp_le hA.le)
      hlog_le (zero_le_one.trans hlog_gt.le)
      ((mul_pos hA hvp_pos).le.trans (mul_le_mul_of_nonneg_left hvp_le hA.le))).trans_eq (by ring)
  refine ⟨Nat.ceil_pos.mpr htests_pos, ?_⟩
  calc (Nat.ceil tests : ℝ) ≤ tests + 1 := (Nat.ceil_lt_add_one htests_pos.le).le
    _ ≤ 2 * A * C_vp * (k : ℝ) * Real.log n + (k : ℝ) * Real.log n := add_le_add hct hk_log
    _ = (2 * A * C_vp + 1) * (k : ℝ) * Real.log n := by ring
    _ ≤ C_b * (k : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (Nat.cast_nonneg k))
        (Real.log_natCast_nonneg n)

private lemma achievability_budget_helper {k m n : ℕ} {K₁ C_b q v : ℝ} (hK₁ : 0 < K₁)
    (hm_le : (m : ℝ) ≤ C_b * (k : ℝ) * Real.log n)
    (hk_ge : 8 * (K₁ + 3) * C_b * Real.log n ≤ (k : ℝ))
    (hv_low : (k : ℝ) ^ 2 * q ^ 2 / 8 ≤ v) :
    16 * (K₁ + 3) * ((m : ℝ) * (q / 4)) ^ 2 ≤ (m : ℝ) * v := by
  have hm_bound : 8 * (K₁ + 3) * (m : ℝ) ≤ (k : ℝ) ^ 2 := calc
    8 * (K₁ + 3) * (m : ℝ) ≤ 8 * (K₁ + 3) * (C_b * (k : ℝ) * Real.log n) := by gcongr
    _ = (8 * (K₁ + 3) * C_b * Real.log n) * (k : ℝ) := by ring
    _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk_ge (Nat.cast_nonneg k)
    _ = (k : ℝ) ^ 2 := by ring
  calc 16 * (K₁ + 3) * ((m : ℝ) * (q / 4)) ^ 2 = (m : ℝ) * ((K₁ + 3) * (m : ℝ) * q ^ 2) := by ring
    _ ≤ (m : ℝ) * (((k : ℝ) ^ 2 / 8) * q ^ 2) := by gcongr; linarith only [hm_bound]
    _ = (m : ℝ) * ((k : ℝ) ^ 2 * q ^ 2 / 8) := by ring
    _ ≤ (m : ℝ) * v := by gcongr

private lemma abs_sub_mul_sum_le_card {n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    {f : Fin n → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    |a * (∑ s ∈ D, f s) - b * (∑ s ∈ D, f s)| ≤ k := by
  have hnn : 0 ≤ ∑ s ∈ D, f s := Finset.sum_nonneg fun s _ ↦ (hf s).1
  have hle : ∑ s ∈ D, f s ≤ k :=
    (Finset.sum_le_sum fun s _ ↦ (hf s).2).trans_eq (by simp [mem_sparseSubsets_iff.mp hD])
  rw [show a * (∑ s ∈ D, f s) - b * (∑ s ∈ D, f s) = (a - b) * ∑ s ∈ D, f s by ring,
    abs_mul, abs_of_nonneg hnn]
  exact (mul_le_mul (binary_sub_abs_le_one ha hb) hle hnn zero_le_one).trans_eq (one_mul _)

private lemma zChannel_var_lb {k : ℕ} (hk4 : 4 ≤ k) (p : unitInterval) :
    (k : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 / 8 ≤
      (k : ℝ) * (1 - (p : ℝ)) / 4 + (k : ℝ) * ((k : ℝ) - 1) * (1 - (p : ℝ)) ^ 2 / 8 -
        (1 - (p : ℝ)) ^ 2 / 16 := by
  set qR := 1 - (p : ℝ)
  have hid : (k : ℝ) * qR / 4 + (k : ℝ) * ((k : ℝ) - 1) * qR ^ 2 / 8 - qR ^ 2 / 16 =
      qR ^ 2 * (((k : ℝ) ^ 2 + k) / 8 - 1 / 16) + (k : ℝ) * (p : ℝ) * qR / 4 := by
    dsimp [qR]; ring
  have hq2 := mul_le_mul_of_nonneg_left
    (by linarith only [show (4 : ℝ) ≤ k by exact_mod_cast hk4] :
      (k : ℝ) ^ 2 / 8 ≤ ((k : ℝ) ^ 2 + k) / 8 - 1 / 16) (sq_nonneg qR)
  have hkp : 0 ≤ (k : ℝ) * (p : ℝ) * qR / 4 := by
    have := p.2.1; have := sub_nonneg.mpr p.2.2; positivity
  linarith only [hid, hq2, hkp]

private lemma noiseless_rowDiff_sub_memLp_four {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hk1 : 1 ≤ k) (i j : Fin n) (t : Fin m) :
    let Y : BMat m n → ℝ :=
      fun A ↦ A t i * noiselessObs A D t - A t j * noiselessObs A D t - 1 / 4
    MemLp Y 4 (bernoulliMatrixMeasure m n) ∧
    ∫ A, Y A ^ 4 ∂bernoulliMatrixMeasure m n ≤ 16 * (k : ℝ) ^ 4 := by
  intro Y
  have hY_ae : ∀ᵐ A ∂bernoulliMatrixMeasure m n, |Y A| ≤ 2 * (k : ℝ) := by
    filter_upwards [ae_isBinaryMatrix_bernoulli] with A hA
    rw [isBinaryMatrix_iff] at hA
    have h01 : ∀ s, 0 ≤ A t s ∧ A t s ≤ 1 := fun s ↦ by rcases hA t s with h0 | h0 <;> simp [h0]
    have hzt := abs_sub_mul_sum_le_card hD (hA t i) (hA t j) h01
    simp only [Y, noiselessObs_apply] at hzt ⊢
    have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    exact (abs_sub _ _).trans (by linarith only [hzt, hkR, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num])
  have mY : Measurable Y := by
    simp only [Y, noiselessObs_apply]
    exact ((Matrix.measurable_apply.mul (Finset.measurable_sum D fun _ _ ↦
      Matrix.measurable_apply)).sub (Matrix.measurable_apply.mul
      (Finset.measurable_sum D fun _ _ ↦ Matrix.measurable_apply))).sub measurable_const
  have hL4 : MemLp Y 4 (bernoulliMatrixMeasure m n) := MemLp.of_bound mY.aestronglyMeasurable
    (2 * (k : ℝ)) (by filter_upwards [hY_ae] with A hA; simpa [Real.norm_eq_abs] using hA)
  refine ⟨hL4, (integral_mono_ae (integrable_pow_four_of_memLp hL4)
    (integrable_const _) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])⟩
  filter_upwards [hY_ae] with A hA
  exact (show Y A ^ 4 ≤ |Y A| ^ 4 by rw [← abs_pow]; exact le_abs_self _).trans
    ((pow_le_pow_left₀ (abs_nonneg _) hA 4).trans_eq (by ring))

/-- Case-2 refutation of `thm:noiselessQGT` (`main.tex:347-354`) at `k(n) = ⌊√n⌋`: at the
claimed test count `m(n) = ⌈claimedNoiselessLinearTests n k(n)⌉`, every `k`-top selector has
error probability bounded below by a positive absolute constant `C₀ > 0`. -/
theorem refute_noiseless_linear_estimator_achievability :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ᶠ n : ℕ in atTop,
        let k := Nat.floor (Real.sqrt n)
        let m := Nat.ceil (claimedNoiselessLinearTests n k)
        ∀ D ∈ sparseSubsets n k, ∀ dec : (Fin n → ℝ) → Finset (Fin n),
          IsTopKSelector n k dec →
            C₀ ≤ (bernoulliMatrixMeasure m n).real
              {A | dec (linearScore A (noiselessObs A D)) ≠ D}) ∧
      (∀ (D : ∀ n, Finset (Fin n)) (dec : ∀ n, (Fin n → ℝ) → Finset (Fin n)),
        (∀ᶠ n in atTop, D n ∈ sparseSubsets n (Nat.floor (Real.sqrt n)) ∧
          IsTopKSelector n (Nat.floor (Real.sqrt n)) (dec n)) →
        ¬ Tendsto (fun n : ℕ ↦
          let k := Nat.floor (Real.sqrt n)
          let m := Nat.ceil (claimedNoiselessLinearTests n k)
          (bernoulliMatrixMeasure m n).real
            {A | dec n (linearScore A (noiselessObs A (D n))) ≠ D n}) atTop (𝓝 0)) := by
  let K₁ : ℝ := 8192; let C₀ : ℝ := 1 / (16 * (K₁ + 3))
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, achievability_wrap
    (P := fun n ↦ bernoulliMatrixMeasure
      (Nat.ceil (claimedNoiselessLinearTests n (Nat.floor (Real.sqrt n)))) n)
    (k := fun n ↦ Nat.floor (Real.sqrt n))
    (sc := fun _ D (A : BMat _ _) ↦ linearScore A (noiselessObs A D)) (C₀ := C₀) hC₀ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_const_mul_log_le_sqrt (8 * (K₁ + 3) * 49)
  filter_upwards [eventually_ge_atTop (max 16 N₀)] with n hn
  obtain ⟨hn16, hnN₀⟩ := max_le_iff.mp hn
  obtain ⟨hk4, hkn, hlog_n, hlog_gt, hlog_le⟩ := sqrt_floor_bounds hn16
  set k := Nat.floor (Real.sqrt n)
  set m := Nat.ceil (claimedNoiselessLinearTests n k)
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hvp_pos : 0 < claimedNoiselessLinearVp k := by
    have h2k : 0 < 2 * (k : ℝ) - 1 := by linarith only [hkR]
    have hlog3 : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three
    rw [claimedNoiselessLinearVp_def]; positivity
  have hvp_le : claimedNoiselessLinearVp k ≤ (3 / 4 : ℝ) * k := by
    rw [claimedNoiselessLinearVp_def]
    have hfr := div_le_div_of_nonneg_left (by linarith only [hkR] : 0 ≤ 2 * (k : ℝ) - 1)
      (by norm_num) (by linarith only [one_lt_log_three] : (4 : ℝ) ≤ 4 * Real.log 3)
    linarith only [hfr]
  obtain ⟨hm1, hm_le⟩ := ceil_tests_bounds (by omega : 1 ≤ k) hlog_n hlog_gt hlog_le
    (by norm_num : (0 : ℝ) < 32) hvp_pos hvp_le (claimedNoiselessLinearTests_eq n k)
    (C_b := 49) (by norm_num)
  intro D hD dec hdec; obtain ⟨i, hi, j, hj, _⟩ := exists_mem_and_notMem hD (by omega) hkn
  let P := bernoulliMatrixMeasure m n
  let g : (Fin n → ℝ) → ℝ := fun r ↦ (r i - r j) * (∑ s ∈ D, r s) - 1 / 4
  have mg : Measurable g := by fun_prop
  let Y : Fin m → BMat m n → ℝ := fun t A ↦ g (A t)
  have hY_eq : ∀ t A, Y t A =
      (A t i * noiselessObs A D t - A t j * noiselessObs A D t) - 1 / 4 :=
    fun t A ↦ by simp only [Y, g, noiselessObs_apply]; ring
  have hY : iIndepFun Y P := by
    dsimp only [P]; rw [bernoulliMatrixMeasure_def m n]
    exact (iIndepFun_rows_matrixBernoulliMeasure halfUnitInterval).comp (fun _ ↦ g) (fun _ ↦ mg)
  have mY : ∀ t, Measurable (Y t) := fun t ↦ mg.comp (measurable_row_matrix t)
  have hmean : ∀ t, ∫ A, Y t A ∂P = 0 := fun t ↦ by
    dsimp only [P]; simp_rw [hY_eq t]
    rw [integral_sub (f := fun A : BMat m n ↦
          A t i * noiselessObs A D t - A t j * noiselessObs A D t)
        (g := fun _ ↦ (1 / 4 : ℝ))
        ((integrable_noiseless_row_score D i t).sub (integrable_noiseless_row_score D j t))
        (integrable_const _),
      integral_rowDiff_noiseless hD hi hj t, integral_const, probReal_univ, one_smul, sub_self]
  let v : ℝ := ((k : ℝ) ^ 2 + k) / 8 - 1 / 16
  have hk16 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [sq]; exact (by norm_num : (16 : ℝ) ≤ 4 * 4).trans (mul_self_le_mul_self (by norm_num) hkR)
  have hfour : ∀ t, ∫ A, Y t A ^ 4 ∂P ≤ K₁ * v ^ 2 := fun t ↦ by
    have hv2 : (k : ℝ) ^ 4 / 64 ≤ v ^ 2 := (show (k : ℝ) ^ 4 / 64 = ((k : ℝ) ^ 2 / 8) ^ 2
      by ring).symm ▸ pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith only [hkR]) 2
    have h4 := (noiseless_rowDiff_sub_memLp_four hD (by omega) i j t).2
    simp_rw [← hY_eq t] at h4
    exact h4.trans (by dsimp [K₁]; linarith only [hv2, show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity])
  exact linear_error_ge_of_rowDiff hm1 hi hj hdec hY mY
    (fun t ↦ by simpa only [← hY_eq t] using
      (noiseless_rowDiff_sub_memLp_four hD (by omega) i j t).1) hmean
    (v := v) (K₁ := K₁) (μ_row := 1 / 4)
    (by dsimp [v]; linarith only [hk16, hkR]) (by norm_num)
    (fun t ↦ (integral_sub_sq_eq_variance (mY t) (integral_rowDiff_noiseless hD hi hj t)
      fun A ↦ by rw [hY_eq t]; ring).trans (variance_rowDiff_noiseless hD hi hj t))
    hfour (by norm_num)
    (fun A ↦ by simp_rw [linearScore_apply, hY_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring)
    (achievability_budget_helper (k := k) (m := m) (n := n) (K₁ := K₁) (C_b := 49) (q := 1)
      (v := v) (by norm_num) hm_le (hN₀ n hnN₀) (by dsimp [v]; linarith only [hkR]))

private lemma gaussian_rowDiff_sub_moments {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hk4 : 4 ≤ k) {i j : Fin n} (σ : ℝ) (t : Fin m) :
    let P := (bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
    let Y : GProd m n → ℝ :=
      fun q ↦ (q.1 t i * gaussianObs q.1 q.2 D t - q.1 t j * gaussianObs q.1 q.2 D t) - 1 / 4
    let v : ℝ := ((k : ℝ) ^ 2 + k) / 8 - 1 / 16 + σ ^ 2 / 2
    MemLp Y 4 P ∧ ∫ q, Y q ^ 4 ∂P ≤ 8192 * v ^ 2 := by
  intro P Y v
  let Y₀ : BMat m n → ℝ :=
    fun A ↦ A t i * noiselessObs A D t - A t j * noiselessObs A D t - 1 / 4
  have hY₀ := noiseless_rowDiff_sub_memLp_four hD (by omega) i j t
  have hY_eq : Y = fun q ↦ Y₀ q.1 + (q.1 t i - q.1 t j) * q.2 t := by
    ext ⟨A, N⟩; simp only [Y, Y₀, gaussianObs_apply, noiselessObs_apply]; ring
  have m_prod : Measurable (fun q : GProd m n ↦ (q.1 t i - q.1 t j) * q.2 t) :=
    ((Matrix.measurable_apply.comp measurable_fst).sub
      (Matrix.measurable_apply.comp measurable_fst)).mul
      ((measurable_pi_apply t).comp measurable_snd)
  have hL4 : MemLp Y 4 P := by
    rw [hY_eq]
    refine (hY₀.1.comp_measurePreserving
      (measurePreserving_fst (ν := gaussianNoiseMeasure m σ))).add
      (((memLp_eval_gaussian σ t 4).comp_measurePreserving
        (measurePreserving_snd (μ := bernoulliMatrixMeasure m n))).of_le
        m_prod.aestronglyMeasurable ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli] with q hA
    rw [isBinaryMatrix_iff] at hA
    dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (binary_sub_abs_le_one (hA t i) (hA t j))
  have hY₀_4 :=
    ((measurePreserving_fst (ν := gaussianNoiseMeasure m σ)).integrable_comp_of_integrable
      (integrable_pow_four_of_memLp hY₀.1)).const_mul 8
  have hN_4 :=
    ((measurePreserving_snd (μ := bernoulliMatrixMeasure m n)).integrable_comp_of_integrable
      (integrable_pow_four_of_memLp (memLp_eval_gaussian σ t 4))).const_mul 8
  have h_ae : (fun q ↦ Y q ^ 4) ≤ᵐ[P] fun q ↦ 8 * Y₀ q.1 ^ 4 + 8 * q.2 t ^ 4 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli] with q hA
    rw [isBinaryMatrix_iff] at hA
    have hsub : (q.1 t i - q.1 t j) ^ 4 ≤ 1 := by
      have := pow_le_one₀ (abs_nonneg _) (binary_sub_abs_le_one (hA t i) (hA t j)) (n := 4)
      rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
    have h2 : ((q.1 t i - q.1 t j) * q.2 t) ^ 4 ≤ q.2 t ^ 4 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) hsub
    rw [hY_eq]; linarith only [add_pow_four_le (Y₀ q.1) ((q.1 t i - q.1 t j) * q.2 t), h2]
  have hI4 : ∫ q : GProd m n, Y q ^ 4 ∂P ≤
      (∫ q : GProd m n, 8 * Y₀ q.1 ^ 4 ∂P) + ∫ q : GProd m n, 8 * q.2 t ^ 4 ∂P := by
    refine (integral_mono_ae (integrable_pow_four_of_memLp hL4) (hY₀_4.add hN_4) h_ae).trans_eq ?_
    exact integral_add (f := fun q : GProd m n ↦ 8 * Y₀ q.1 ^ 4)
      (g := fun q : GProd m n ↦ 8 * q.2 t ^ 4) hY₀_4 hN_4
  have hY₀_val : ∫ q : GProd m n, 8 * Y₀ q.1 ^ 4 ∂P ≤ 8 * (16 * (k : ℝ) ^ 4) := by
    rw [integral_const_mul, integral_fun_fst (fun A ↦ Y₀ A ^ 4), probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left hY₀.2 (by norm_num)
  have hN4_val : ∫ q : GProd m n, 8 * q.2 t ^ 4 ∂P = 24 * σ ^ 4 := by
    have hlaw : ∫ N : Fin m → ℝ, N t ^ 4 ∂gaussianNoiseMeasure m σ = 3 * σ ^ 4 := by
      rw [← Function.comp_def (fun x : ℝ ↦ x ^ 4) (fun N : Fin m → ℝ ↦ N t),
        (hasLaw_eval_gaussianNoiseMeasure σ t).integral_comp (f := fun x : ℝ ↦ x ^ 4)
          (measurable_id.pow_const 4).aestronglyMeasurable,
        integral_pow_four_gaussianReal_zero, Real.coe_toNNReal _ (sq_nonneg σ)]; ring
    rw [integral_const_mul, integral_fun_snd (fun N : Fin m → ℝ ↦ N t ^ 4),
      probReal_univ, one_smul, hlaw]; ring
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hv2 : (k : ℝ) ^ 4 / 64 + σ ^ 4 / 4 ≤ v ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (by dsimp [v]; linarith only [hkR] : (k : ℝ) ^ 2 / 8 + σ ^ 2 / 2 ≤ v) 2
    have hks : 0 ≤ (k : ℝ) ^ 2 * σ ^ 2 / 8 := by positivity
    linarith only [hsq, hks]
  exact ⟨hL4, by linarith only [hI4, hY₀_val, hN4_val, hv2, show (0 : ℝ) ≤ σ ^ 4 by positivity]⟩

/-- Case-2 refutation of `thm:gaussianQGT` item 3 (`main.tex:372-377`) at `k(n) = ⌊√n⌋`: for
every `σ > 0`, at `m(n) = ⌈claimedGaussianLinearTests n k(n) σ⌉`, every `k`-top selector has
error probability bounded below by a universal positive constant `C₀ > 0`. -/
theorem refute_gaussian_linear_estimator_achievability :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ σ : ℝ, 0 < σ →
      (∀ᶠ n : ℕ in atTop,
        let k := Nat.floor (Real.sqrt n)
        let m := Nat.ceil (claimedGaussianLinearTests n k σ)
        ∀ D ∈ sparseSubsets n k, ∀ dec : (Fin n → ℝ) → Finset (Fin n),
          IsTopKSelector n k dec →
            C₀ ≤ ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).real
              {q | dec (linearScore q.1 (gaussianObs q.1 q.2 D)) ≠ D}) ∧
      (∀ (D : ∀ n, Finset (Fin n)) (dec : ∀ n, (Fin n → ℝ) → Finset (Fin n)),
        (∀ᶠ n in atTop, D n ∈ sparseSubsets n (Nat.floor (Real.sqrt n)) ∧
          IsTopKSelector n (Nat.floor (Real.sqrt n)) (dec n)) →
        ¬ Tendsto (fun n : ℕ ↦
          let k := Nat.floor (Real.sqrt n)
          let m := Nat.ceil (claimedGaussianLinearTests n k σ)
          ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).real
            {q | dec n (linearScore q.1 (gaussianObs q.1 q.2 (D n))) ≠ D n})
          atTop (𝓝 0)) := by
  let K₁ : ℝ := 8192; let C₀ : ℝ := 1 / (16 * (K₁ + 3))
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun σ hσ ↦ achievability_wrap
    (P := fun n ↦
      let m := Nat.ceil (claimedGaussianLinearTests n (Nat.floor (Real.sqrt n)) σ)
      (bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ))
    (k := fun n ↦ Nat.floor (Real.sqrt n))
    (sc := fun _ D q ↦ linearScore q.1 (gaussianObs q.1 q.2 D)) (C₀ := C₀) hC₀ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_const_mul_log_le_sqrt (max (32 * σ ^ 2) (8 * (K₁ + 3) * 51))
  filter_upwards [eventually_ge_atTop (max 16 N₀)] with n hn
  obtain ⟨hn16, hnN₀⟩ := max_le_iff.mp hn
  obtain ⟨hk4, hkn, hlog_n, hlog_gt, hlog_le⟩ := sqrt_floor_bounds hn16
  set k := Nat.floor (Real.sqrt n)
  set m := Nat.ceil (claimedGaussianLinearTests n k σ)
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk_sig : 32 * σ ^ 2 ≤ (k : ℝ) := (le_mul_of_one_le_right (by positivity) hlog_n.le).trans
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hlog_n.le))
      (hN₀ n hnN₀))
  have hvp_pos : 0 < claimedGaussianLinearVp k σ := by
    have h2k : 0 < 2 * (k : ℝ) - 1 := by linarith only [hkR]
    have hlog3 : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three
    rw [claimedGaussianLinearVp_def]; positivity
  have hvp_le : claimedGaussianLinearVp k σ ≤ (25 / 32 : ℝ) * k := by
    rw [claimedGaussianLinearVp_def]
    have hfr := div_le_div_of_nonneg_left (by linarith only [hkR] : 0 ≤ 2 * (k : ℝ) - 1)
      (by norm_num) (by linarith only [one_lt_log_three] : (4 : ℝ) ≤ 4 * Real.log 3)
    linarith only [hfr, hk_sig]
  obtain ⟨hm1, hm_le⟩ := ceil_tests_bounds (by omega : 1 ≤ k) hlog_n hlog_gt hlog_le
    (by norm_num : (0 : ℝ) < 32) hvp_pos hvp_le (claimedGaussianLinearTests_eq n k σ)
    (C_b := 51) (by norm_num)
  intro D hD dec hdec; obtain ⟨i, hi, j, hj, _⟩ := exists_mem_and_notMem hD (by omega) hkn
  let P := (bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
  let g : (Fin n → ℝ) × ℝ → ℝ := fun r ↦ (r.1 i - r.1 j) * ((∑ s ∈ D, r.1 s) + r.2) - 1 / 4
  have mg : Measurable g := by fun_prop
  obtain ⟨hY, mY⟩ := iIndepFun_prod_row_comp
    (bernoulliMatrixMeasure_def m n ▸ iIndepFun_rows_matrixBernoulliMeasure halfUnitInterval)
    (iIndepFun_gaussianNoiseMeasure σ) measurable_row_matrix measurable_pi_apply mg
  let Y : Fin m → GProd m n → ℝ := fun t q ↦ g (q.1 t, q.2 t)
  have hY_eq : ∀ t q, Y t q =
      (q.1 t i * gaussianObs q.1 q.2 D t - q.1 t j * gaussianObs q.1 q.2 D t) - 1 / 4 :=
    fun t ⟨A, N⟩ ↦ by simp only [Y, g, gaussianObs_apply]; ring
  have hmean : ∀ t, ∫ q, Y t q ∂P = 0 := fun t ↦ by
    simp_rw [hY_eq t]
    rw [integral_sub (integrable_gaussian_rowDiff D i j σ t) (integrable_const _),
      integral_rowDiff_gaussian hD hi hj σ t, integral_const, probReal_univ, one_smul, sub_self]
  let v : ℝ := ((k : ℝ) ^ 2 + k) / 8 - 1 / 16 + σ ^ 2 / 2
  have hk16 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [sq]; exact (by norm_num : (16 : ℝ) ≤ 4 * 4).trans (mul_self_le_mul_self (by norm_num) hkR)
  have hY_fn : ∀ t, (fun q : GProd m n ↦ g (q.1 t, q.2 t)) =
      fun q : GProd m n ↦
        (q.1 t i * gaussianObs q.1 q.2 D t - q.1 t j * gaussianObs q.1 q.2 D t) - 1 / 4 :=
    fun t ↦ funext (hY_eq t)
  have hmom : ∀ t, MemLp (fun q : GProd m n ↦ g (q.1 t, q.2 t)) 4 P ∧
      ∫ q : GProd m n, g (q.1 t, q.2 t) ^ 4 ∂P ≤ K₁ * v ^ 2 := fun t ↦ by
    obtain ⟨h1, h2⟩ := gaussian_rowDiff_sub_moments hD hk4 (i := i) (j := j) σ t
    refine ⟨?_, ?_⟩
    · dsimp only [P]; rw [hY_fn t]; exact h1
    · dsimp only [P, K₁, v]; simp_rw [← hY_eq t] at h2; dsimp only [Y] at h2; exact h2
  exact linear_error_ge_of_rowDiff hm1 hi hj hdec hY mY (fun t ↦ (hmom t).1) hmean
    (v := v) (K₁ := K₁) (μ_row := 1 / 4)
    (by dsimp [v]; linarith only [hk16, hkR, sq_nonneg σ]) (by norm_num)
    (fun t ↦ (integral_sub_sq_eq_variance (mY t) (integral_rowDiff_gaussian hD hi hj σ t)
      fun q ↦ by simp only [g, gaussianObs_apply]; ring).trans
      (variance_rowDiff_gaussian hD hi hj σ t))
    (fun t ↦ (hmom t).2) (by norm_num)
    (fun q ↦ by simp only [linearScore_apply, Y, hY_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring)
    (achievability_budget_helper (k := k) (m := m) (n := n) (K₁ := K₁) (C_b := 51) (q := 1)
      (v := v) (by norm_num) hm_le
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hlog_n.le))
        (hN₀ n hnN₀))
      (by dsimp [v]; linarith only [hkR, sq_nonneg σ]))

private lemma claimedZChannelLinearTests_eq (n k : ℕ) (p : ℝ) :
    claimedZChannelLinearTests n k p =
      32 / (1 - p) ^ 2 * claimedZChannelLinearVp k p * Real.log ((k : ℝ) * (n - k)) := by
  rw [claimedZChannelLinearTests_def, claimedZChannelLinearVp_def]; congr 1
  rw [mul_add]; field_simp; ring

private lemma binary_unit_interval_bounds {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a ∧ a ≤ 1 := by
  rcases ha with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma zChannel_rowDiff_ae_bound {m n k : ℕ} {D : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ D) (j : Fin n) (p : unitInterval)
    (hk_qR : 4 ≤ (k : ℝ) * (1 - (p : ℝ))) (t : Fin m) :
    let qR : ℝ := 1 - (p : ℝ)
    let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
    let R : ZProd m n → ℝ := fun q ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
    let μR : ℝ := ((k : ℝ) - 1) * qR / 2
    let Y : ZProd m n → ℝ :=
      fun q ↦ (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) - qR / 4
    (fun q ↦ Y q ^ 4) ≤ᵐ[P] fun q ↦ 8 * (R q - μR) ^ 4 + 8 * ((k : ℝ) * qR) ^ 4 := by
  intro qR P R μR Y
  have hqR_pos : 0 < qR := by
    by_contra! hle
    linarith only [hk_qR, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hle]
  have hqR_le1 : qR ≤ 1 := sub_le_self _ p.2.1
  have hk4 : (4 : ℝ) ≤ k := hk_qR.trans (mul_le_of_le_one_right (Nat.cast_nonneg k) hqR_le1)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli,
    Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)] with q hA hZ
  rw [isBinaryMatrix_iff] at hA hZ
  have hsumD : zChannelObs q.1 q.2 D t = q.1 t i * q.2 t i + R q := by
    rw [zChannelObs_apply, ← Finset.add_sum_erase D (fun s ↦ q.1 t s * q.2 t s) hi,
      Finset.erase_eq]
  let A_t : ℝ := (q.1 t i - q.1 t j) * (R q - μR)
  let B_t : ℝ := (q.1 t i - q.1 t j) * μR + q.1 t i * (1 - q.1 t j) * q.2 t i - qR / 4
  have hY_split : Y q = A_t + B_t := by
    dsimp only [Y, A_t, B_t]; rw [hsumD]; rcases hA t i with h0 | h0 <;> rw [h0] <;> ring
  have hsub1 := binary_sub_abs_le_one (hA t i) (hA t j)
  have hA4 : A_t ^ 4 ≤ (R q - μR) ^ 4 := by
    have hsub4 : (q.1 t i - q.1 t j) ^ 4 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hsub1 4
      rw [← abs_pow, one_pow] at h; exact (le_abs_self _).trans h
    dsimp only [A_t]; rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) hsub4
  have hB_abs : |B_t| ≤ (k : ℝ) * qR := by
    have hi01 := binary_unit_interval_bounds (hA t i)
    have hj01 := binary_unit_interval_bounds (hA t j)
    have hz01 := binary_unit_interval_bounds (hZ t i)
    have h1j01 : 0 ≤ 1 - q.1 t j ∧ 1 - q.1 t j ≤ 1 :=
      ⟨sub_nonneg.mpr hj01.2, sub_le_self _ hj01.1⟩
    have hij01 : 0 ≤ q.1 t i * (1 - q.1 t j) ∧ q.1 t i * (1 - q.1 t j) ≤ 1 :=
      ⟨mul_nonneg hi01.1 h1j01.1, by nlinarith only [hi01.1, hi01.2, h1j01.1, h1j01.2]⟩
    have hterm01 : 0 ≤ q.1 t i * (1 - q.1 t j) * q.2 t i ∧
        q.1 t i * (1 - q.1 t j) * q.2 t i ≤ 1 :=
      ⟨mul_nonneg hij01.1 hz01.1, by nlinarith only [hij01.1, hij01.2, hz01.1, hz01.2]⟩
    have hμR0 : 0 ≤ μR :=
      div_nonneg (mul_nonneg (by linarith only [hk4]) hqR_pos.le) (by norm_num)
    have h1 : |(q.1 t i - q.1 t j) * μR| ≤ μR := by
      rw [abs_mul, abs_of_nonneg hμR0]; exact mul_le_of_le_one_left hμR0 hsub1
    have h2 : |q.1 t i * (1 - q.1 t j) * q.2 t i - qR / 4| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hterm01.1, hqR_le1], by linarith only [hterm01.2, hqR_pos]⟩
    have htri := (abs_add_le ((q.1 t i - q.1 t j) * μR)
      (q.1 t i * (1 - q.1 t j) * q.2 t i - qR / 4)).trans (add_le_add h1 h2)
    rw [show (q.1 t i - q.1 t j) * μR + (q.1 t i * (1 - q.1 t j) * q.2 t i - qR / 4) = B_t
      by dsimp only [B_t]; ring] at htri
    have hμR_le : μR ≤ (k : ℝ) * qR / 2 := by dsimp only [μR]; linarith only [hqR_pos]
    linarith only [htri, hμR_le, hk_qR]
  have hB4 : B_t ^ 4 ≤ ((k : ℝ) * qR) ^ 4 :=
    (show B_t ^ 4 ≤ |B_t| ^ 4 by rw [← abs_pow]; exact le_abs_self _).trans
      (pow_le_pow_left₀ (abs_nonneg _) hB_abs 4)
  rw [hY_split]; linarith only [add_pow_four_le A_t B_t, hA4, hB4]

private lemma zChannel_rowDiff_sub_moments {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i : Fin n} (hi : i ∈ D) (j : Fin n) (p : unitInterval)
    (hk_qR : 4 ≤ (k : ℝ) * (1 - (p : ℝ))) (t : Fin m) :
    let qR : ℝ := 1 - (p : ℝ)
    let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
    let Y : ZProd m n → ℝ :=
      fun q ↦ (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) - qR / 4
    let v : ℝ := (k : ℝ) * qR / 4 + (k : ℝ) * ((k : ℝ) - 1) * qR ^ 2 / 8 - qR ^ 2 / 16
    MemLp Y 4 P ∧ ∫ q, Y q ^ 4 ∂P ≤ 8192 * v ^ 2 := by
  intro qR P Y v
  have hqR_pos : 0 < qR := by
    by_contra! hle
    linarith only [hk_qR, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hle]
  have hqR_le1 : qR ≤ 1 := sub_le_self _ p.2.1
  have hk4 : (4 : ℝ) ≤ k := hk_qR.trans (mul_le_of_le_one_right (Nat.cast_nonneg k) hqR_le1)
  have mY : Measurable Y := by
    simp only [Y, zChannelObs_apply]
    exact (((measurable_zProd_fst_entry t i).mul (Finset.measurable_sum D fun s _ ↦
      (measurable_zProd_fst_entry t s).mul (measurable_zProd_snd_entry t s))).sub
      ((measurable_zProd_fst_entry t j).mul (Finset.measurable_sum D fun s _ ↦
      (measurable_zProd_fst_entry t s).mul (measurable_zProd_snd_entry t s)))).sub
      measurable_const
  have hL4 : MemLp Y 4 P := by
    refine MemLp.of_bound mY.aestronglyMeasurable ((k : ℝ) + 1) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli,
      Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)] with q hA hZ
    rw [isBinaryMatrix_iff] at hA hZ
    have h01 : ∀ s, 0 ≤ q.1 t s * q.2 t s ∧ q.1 t s * q.2 t s ≤ 1 := fun s ↦
      have ha := binary_unit_interval_bounds (hA t s)
      have hz := binary_unit_interval_bounds (hZ t s)
      ⟨mul_nonneg ha.1 hz.1, by nlinarith only [ha.1, ha.2, hz.1, hz.2]⟩
    have hzt := abs_sub_mul_sum_le_card hD (hA t i) (hA t j) h01
    simp only [Y, zChannelObs_apply] at hzt ⊢
    have hqR_abs : |qR / 4| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith only [hqR_le1]
    simpa only [Real.norm_eq_abs] using (abs_sub _ _).trans (by linarith only [hzt, hqR_abs])
  let R : ZProd m n → ℝ := fun q ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
  let μR : ℝ := ((k : ℝ) - 1) * qR / 2
  obtain ⟨hR_Lp4, _, _, hR4⟩ := zChannel_row_moments hD hi p t
  have hR_int : Integrable (fun q ↦ 8 * (R q - μR) ^ 4) P :=
    (integrable_pow_four_of_memLp (hR_Lp4.sub (memLp_const μR))).const_mul 8
  have h_ae := zChannel_rowDiff_ae_bound (k := k) hi j p hk_qR t
  have hI4 : ∫ q, Y q ^ 4 ∂P ≤ 8 * (∫ q, (R q - μR) ^ 4 ∂P) + 8 * ((k : ℝ) * qR) ^ 4 := by
    have h1 := integral_mono_ae (g := fun q ↦ 8 * (R q - μR) ^ 4 + 8 * ((k : ℝ) * qR) ^ 4)
      (integrable_pow_four_of_memLp hL4) (hR_int.add (integrable_const _)) h_ae
    rw [integral_add hR_int (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hk_qR1 : 1 ≤ (k : ℝ) * qR := by linarith only [hk_qR]
  have hpow1 : (k : ℝ) * qR ≤ ((k : ℝ) * qR) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk_qR1 (by norm_num : 1 ≤ 4)
  have hpow2 : ((k : ℝ) * qR) ^ 2 ≤ ((k : ℝ) * qR) ^ 4 :=
    pow_le_pow_right₀ hk_qR1 (by norm_num : 2 ≤ 4)
  have hsq : (((k : ℝ) - 1) * (qR / 2)) ^ 2 ≤ ((k : ℝ) * qR) ^ 2 / 4 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith only [hk4]) (by positivity))
      (by linarith only [hqR_pos] : ((k : ℝ) - 1) * (qR / 2) ≤ (k : ℝ) * qR / 2) 2
    linarith only [h1, show ((k : ℝ) * qR / 2) ^ 2 = ((k : ℝ) * qR) ^ 2 / 4 by ring]
  have hR4_qR : ∫ q, (R q - μR) ^ 4 ∂P ≤
      (k : ℝ) * qR + 3 * (((k : ℝ) - 1) * (qR / 2)) ^ 2 := by
    have hqp : 0 < 1 - (p : ℝ) := hqR_pos
    have hlin : ((k : ℝ) - 1) * ((1 - (p : ℝ)) / 2) ≤ (k : ℝ) * qR := by
      dsimp only [qR]
      exact mul_le_mul (by linarith only) (by linarith only [hqp]) (by positivity)
        (Nat.cast_nonneg k)
    have hsq_eq : 3 * (((k : ℝ) - 1) * ((1 - (p : ℝ)) / 2)) ^ 2 =
        3 * (((k : ℝ) - 1) * (qR / 2)) ^ 2 := rfl
    linarith only [hR4, hlin, hsq_eq]
  have hR4' : ∫ q, (R q - μR) ^ 4 ∂P ≤ 2 * ((k : ℝ) * qR) ^ 4 := by
    linarith only [hR4_qR, hk_qR1, hpow1, hpow2, hsq]
  have hv_low : (k : ℝ) ^ 2 * qR ^ 2 / 8 ≤ v := zChannel_var_lb (Nat.cast_le.mp hk4) p
  have hv2 : ((k : ℝ) * qR) ^ 4 / 64 ≤ v ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hv_low 2
    linarith only [h1, show ((k : ℝ) * qR) ^ 4 / 64 = ((k : ℝ) ^ 2 * qR ^ 2 / 8) ^ 2 by ring]
  refine ⟨hL4, hI4.trans ?_⟩
  calc 8 * (∫ q, (R q - μR) ^ 4 ∂P) + 8 * ((k : ℝ) * qR) ^ 4
      ≤ 8 * (2 * ((k : ℝ) * qR) ^ 4) + 8 * ((k : ℝ) * qR) ^ 4 := by gcongr
    _ = 24 * ((k : ℝ) * qR) ^ 4 := by ring
    _ ≤ 128 * ((k : ℝ) * qR) ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 8192 * (((k : ℝ) * qR) ^ 4 / 64) := by ring
    _ ≤ 8192 * v ^ 2 := by gcongr

/-- Case-2 refutation of `thm:ZchannelQGT` item 3 (`main.tex:401-409`) at `k(n) = ⌊√n⌋`: for
every `p ∈ (0, 1)`, at `m(n) = ⌈claimedZChannelLinearTests n k(n) p⌉`, every `k`-top selector has
error probability bounded below by a universal positive constant `C₀ > 0`. -/
theorem refute_zChannel_linear_estimator_achievability :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
      (∀ᶠ n : ℕ in atTop,
        let k := Nat.floor (Real.sqrt n)
        let m := Nat.ceil (claimedZChannelLinearTests n k (p : ℝ))
        ∀ D ∈ sparseSubsets n k, ∀ dec : (Fin n → ℝ) → Finset (Fin n),
          IsTopKSelector n k dec →
            C₀ ≤ ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)).real
              {q | dec (linearScore q.1 (zChannelObs q.1 q.2 D)) ≠ D}) ∧
      (∀ (D : ∀ n, Finset (Fin n)) (dec : ∀ n, (Fin n → ℝ) → Finset (Fin n)),
        (∀ᶠ n in atTop, D n ∈ sparseSubsets n (Nat.floor (Real.sqrt n)) ∧
          IsTopKSelector n (Nat.floor (Real.sqrt n)) (dec n)) →
        ¬ Tendsto (fun n : ℕ ↦
          let k := Nat.floor (Real.sqrt n)
          let m := Nat.ceil (claimedZChannelLinearTests n k (p : ℝ))
          ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)).real
            {q | dec n (linearScore q.1 (zChannelObs q.1 q.2 (D n))) ≠ D n})
          atTop (𝓝 0)) := by
  let K₁ : ℝ := 8192; let C₀ : ℝ := 1 / (16 * (K₁ + 3))
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun p hp0 hp1 ↦ achievability_wrap
    (P := fun n ↦
      let m := Nat.ceil (claimedZChannelLinearTests n (Nat.floor (Real.sqrt n)) (p : ℝ))
      (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p))
    (k := fun n ↦ Nat.floor (Real.sqrt n))
    (sc := fun _ D q ↦ linearScore q.1 (zChannelObs q.1 q.2 D)) (C₀ := C₀) hC₀ ?_⟩
  let qR : ℝ := 1 - (p : ℝ); have hqR_pos : 0 < qR := sub_pos.mpr hp1
  let C_b : ℝ := 64 / qR ^ 2 + 1
  obtain ⟨N₀, hN₀⟩ := exists_const_mul_log_le_sqrt (max (4 / qR) (8 * (K₁ + 3) * C_b))
  filter_upwards [eventually_ge_atTop (max 16 N₀)] with n hn
  obtain ⟨hn16, hnN₀⟩ := max_le_iff.mp hn
  obtain ⟨hk4, hkn, hlog_n, hlog_gt, hlog_le⟩ := sqrt_floor_bounds hn16
  set k := Nat.floor (Real.sqrt n)
  set m := Nat.ceil (claimedZChannelLinearTests n k (p : ℝ))
  have hk_qR : 4 ≤ (k : ℝ) * qR := by
    have h2 := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hlog_n.le))
      (hN₀ n hnN₀)
    have h4 := mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (by positivity) hlog_n.le).trans h2) hqR_pos.le
    rwa [div_mul_cancel₀ _ hqR_pos.ne'] at h4
  obtain ⟨hm1, hm_le⟩ := ceil_tests_bounds (by omega : 1 ≤ k) hlog_n hlog_gt hlog_le
    (by positivity : 0 < 32 / qR ^ 2)
    (claimedZChannelLinearVp_pos (Nat.le_trans (by decide) hk4) hp0 hp1)
    (C_vp := 1)
    (by simpa [one_mul] using
      (claimedZChannelLinearVp_lt_k (Nat.le_trans (by decide) hk4) hp0 hp1).le)
    (claimedZChannelLinearTests_eq n k (p : ℝ)) (C_b := C_b) (by dsimp [C_b]; ring_nf; exact le_rfl)
  intro D hD dec hdec; obtain ⟨i, hi, j, hj, _⟩ := exists_mem_and_notMem hD (by omega) hkn
  let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
  let g : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun r ↦ (r.1 i - r.1 j) * (∑ s ∈ D, r.1 s * r.2 s) - qR / 4
  have mg : Measurable g := by fun_prop
  obtain ⟨hY, mY⟩ := iIndepFun_prod_row_comp
    (bernoulliMatrixMeasure_def m n ▸ iIndepFun_rows_matrixBernoulliMeasure halfUnitInterval)
    (zChannelNoiseMeasure_def m n p ▸
      iIndepFun_rows_matrixBernoulliMeasure (unitInterval.symm p))
    measurable_row_matrix measurable_row_matrix mg
  let Y : Fin m → ZProd m n → ℝ := fun t q ↦ g (q.1 t, q.2 t)
  have hY_eq : ∀ t q, Y t q =
      (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) - qR / 4 :=
    fun t ⟨A, Z⟩ ↦ by simp only [Y, g, zChannelObs_apply]; ring
  have hmean : ∀ t, ∫ q, Y t q ∂P = 0 := fun t ↦ by
    simp_rw [hY_eq t]
    rw [integral_sub (integrable_zChannel_rowDiff D i j p t) (integrable_const _),
      integral_rowDiff_zChannel hD hi hj p t, integral_const, probReal_univ, one_smul, sub_self]
  let v : ℝ := (k : ℝ) * qR / 4 + (k : ℝ) * ((k : ℝ) - 1) * qR ^ 2 / 8 - qR ^ 2 / 16
  have hv_low : (k : ℝ) ^ 2 * qR ^ 2 / 8 ≤ v := zChannel_var_lb hk4 p
  have hY_fn : ∀ t, (fun q : ZProd m n ↦ g (q.1 t, q.2 t)) =
      fun q : ZProd m n ↦
        (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) - qR / 4 :=
    fun t ↦ funext (hY_eq t)
  have hmom : ∀ t, MemLp (fun q : ZProd m n ↦ g (q.1 t, q.2 t)) 4 P ∧
      ∫ q : ZProd m n, g (q.1 t, q.2 t) ^ 4 ∂P ≤ K₁ * v ^ 2 := fun t ↦ by
    obtain ⟨h1, h2⟩ := zChannel_rowDiff_sub_moments hD hi j p hk_qR t
    refine ⟨?_, ?_⟩
    · dsimp only [P]; rw [hY_fn t]; exact h1
    · dsimp only [P, K₁, v]
      rw [show (fun q : ZProd m n ↦ g (q.1 t, q.2 t) ^ 4) =
          fun q : ZProd m n ↦
            ((q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) -
              (1 - (p : ℝ)) / 4) ^ 4 from
        funext fun q ↦ congrArg (· ^ 4) (hY_eq t q)]
      exact h2
  exact linear_error_ge_of_rowDiff hm1 hi hj hdec hY mY (fun t ↦ (hmom t).1) hmean
    (v := v) (K₁ := K₁) (μ_row := qR / 4)
    (lt_of_lt_of_le (by positivity) hv_low) (by norm_num)
    (fun t ↦ (integral_sub_sq_eq_variance (mY t) (integral_rowDiff_zChannel hD hi hj p t)
      fun q ↦ by simp only [g, zChannelObs_apply]; ring).trans
      (variance_rowDiff_zChannel hD hi hj p t))
    (fun t ↦ (hmom t).2) (by positivity)
    (fun q ↦ by simp only [linearScore_apply, Y, hY_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring)
    (achievability_budget_helper (k := k) (m := m) (n := n) (K₁ := K₁) (C_b := C_b) (q := qR)
      (v := v) (by norm_num) hm_le
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hlog_n.le))
        (hN₀ n hnN₀)) hv_low)

end AchievabilityRefutations

section NonVacuity

/-- Explicit non-vacuity witness confirming all standing hypotheses across the linear-estimator
refutation theorems (`n = 2500`, `k = 50 = ⌊√n⌋`, `m = 100`, `p = 1 / 2`, `σ = 1`) hold
simultaneously. -/
theorem linearEstimator_refutation_standing_hypotheses_inhabited :
    ∃ (n k m : ℕ) (p : unitInterval) (σ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (D : Finset (Fin n)) (dec : (Fin n → ℝ) → Finset (Fin n)),
      4 ≤ k ∧ k = Nat.floor (Real.sqrt n) ∧ k < n ∧ 1 ≤ m ∧
        8 * σ ^ 2 + 4 ≤ (k : ℝ) ∧ 9 / (1 - (p : ℝ)) ^ 2 ≤ (k : ℝ) ∧
        0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < σ ∧ IsBinaryMatrix A ∧
        D ∈ sparseSubsets n k ∧ IsTopKSelector n k dec ∧
        (∃ i ∈ D, ∃ j ∉ D, True) := by
  let D : Finset (Fin 2500) := (Finset.univ : Finset (Fin 50)).map
    ⟨fun x ↦ ⟨x.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let A : Matrix (Fin 100) (Fin 2500) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have h50D : ⟨50, by norm_num⟩ ∉ D := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have hval : x.1 = 50 := congrArg Fin.val hx
    have := x.isLt
    omega
  refine ⟨2500, 50, 100, halfUnitInterval, 1, A, D, Order.topKFinset 50, by norm_num,
    by rw [show ((2500 : ℕ) : ℝ) = (50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    by norm_num, by norm_num, by norm_num, by rw [coe_halfUnitInterval]; norm_num,
    by rw [coe_halfUnitInterval]; norm_num, by rw [coe_halfUnitInterval]; norm_num, by norm_num,
    by rw [isBinaryMatrix_iff]; intro i j; dsimp [A]; split_ifs <;> simp,
    by rw [mem_sparseSubsets_iff, Finset.card_map, Finset.card_fin],
    isTopKSelector_topKFinset (by norm_num),
    ⟨⟨0, by norm_num⟩, Finset.mem_map.mpr ⟨⟨0, by norm_num⟩, Finset.mem_univ _, rfl⟩,
      ⟨50, by norm_num⟩, h50D, trivial⟩⟩

end NonVacuity

end Papers.arxiv_2601_11797
