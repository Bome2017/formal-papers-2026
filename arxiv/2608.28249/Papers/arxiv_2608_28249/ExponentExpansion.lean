module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28249.LagrangeCoefficients
public import Papers.arxiv_2608_28249.SaddlePointExistence

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.Combinatorics.Analytic.Hayman
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Holomorphic Exponent $b_q(\alpha)$, Exact Taylor Expansion, and Uniform Error Bounds

Defines the holomorphic saddle-point exponent function
$b_q(\alpha) = \alpha^{-1}\log(h_q(r_q(\alpha))) - \log(2r_q(\alpha)/\alpha)$ on
`Metric.ball 0 ((1 / 64) ^ 3)`, proves analyticity, real-axis symmetry, the real saddle-point
exponent identity, the exact Taylor expansion up to $\alpha^{2^q - 1}$, stabilization of initial
coefficients for $q > K$, uniform Cauchy bounds on $b_{k,q}$, and uniform truncation estimates
for $n \alpha^{K+1} \le 1$.

## Main declarations

- `Papers.arxiv_2608_28249.bq`, `Papers.arxiv_2608_28249.bq_analyticOnNhd`,
  `Papers.arxiv_2608_28249.bq_zero`, `Papers.arxiv_2608_28249.bCoeff`,
  `Papers.arxiv_2608_28249.hasSum_bCoeff_mul_pow_bq`: holomorphic definition and convergent
  power series of $b_q(\alpha)$ on $|\alpha| < (1/64)^3$.
- `Papers.arxiv_2608_28249.exp_saddlePoint_eq_bq`: real saddle-point identity expressing
  $h_q(r)^d / r^n$ via $2^n \alpha^{-n} \exp(n b_q(\alpha))$.
- `Papers.arxiv_2608_28249.bCoeff_zero`, `Papers.arxiv_2608_28249.bCoeff_eq_neg_inv_mul`,
  `Papers.arxiv_2608_28249.bCoeff_two_pow_sub_one`,
  `Papers.arxiv_2608_28249.bq_eq_expansion`: exact Taylor coefficients of $b_q$ up to
  $2^q - 1$.
- `Papers.arxiv_2608_28249.bCoeff_indep_of_gt`, `Papers.arxiv_2608_28249.abs_bCoeff_le`,
  `Papers.arxiv_2608_28249.nat_le_rpow_iff_mul_rpow_le_one`,
  `Papers.arxiv_2608_28249.bq_truncation_error_le`: coefficient stabilization, uniform Cauchy
  bounds, and truncation error bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`):
- Section 1 (`main.tex:146-167`): Remark 2 (`bCoeff_indep_of_gt`).
- Section 2 (`main.tex:237-251`): Theorem `thm:3.4` (`bq_eq_expansion`) and Remark 3
  (`nat_le_rpow_iff_mul_rpow_le_one`, `bq_truncation_error_le`).
- Section 3 (`main.tex:525-555`): proof of `eq:{thm:3.4}:expform` (`bq`, `bq_analyticOnNhd`,
  `exp_saddlePoint_eq_bq`).

## Formalization Notes

None in this module; formalized under standard Lean axioms.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. Holomorphic Definition of $b_q(\alpha)$ and Taylor Series -/

section HolomorphicExponent

private lemma injective_pow_sub_one {q : ℕ} (hq1 : 1 ≤ q) :
    Function.Injective (fun k : ℕ ↦ (k + 1) ^ q - 1) := by
  intro a b hab
  have ha1 : 1 ≤ (a + 1) ^ q := Nat.one_le_pow q (a + 1) (Nat.succ_pos a)
  have hb1 : 1 ≤ (b + 1) ^ q := Nat.one_le_pow q (b + 1) (Nat.succ_pos b)
  have hpow : (a + 1) ^ q = (b + 1) ^ q := by dsimp at hab; omega
  exact Nat.succ_injective (Nat.pow_left_injective (by omega : q ≠ 0) hpow)

private lemma norm_tsum_inj_geom_le {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (φ : ℕ → ℕ) (hφ : Function.Injective φ) (A r : ℝ) (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpt : ∀ k : ℕ, ‖f k‖ ≤ A * r ^ φ k) :
    ‖∑' k : ℕ, f k‖ ≤ A / (1 - r) := by
  have hgeom : HasSum (fun m : ℕ ↦ A * r ^ m) (A / (1 - r)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])).mul_left A
  have hs : Summable (fun k : ℕ ↦ ‖f k‖) :=
    (hgeom.summable.comp_injective hφ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  have hsum_inj : ∑' k : ℕ, A * r ^ φ k ≤ ∑' m : ℕ, A * r ^ m := by
    refine (hgeom.summable.comp_injective hφ).tsum_le_of_sum_le fun s ↦ ?_
    have himg : ∑ k ∈ s, A * r ^ φ k = ∑ m ∈ s.image φ, A * r ^ m := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ h)]
    exact himg ▸ hgeom.summable.sum_le_tsum (s.image φ) fun _ _ ↦ by positivity
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hpt (hgeom.summable.comp_injective hφ)).trans (hsum_inj.trans_eq
      hgeom.tsum_eq))

private lemma norm_tsum_geom_le {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (A r : ℝ) (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1) (hpt : ∀ k : ℕ, ‖f k‖ ≤ A * r ^ k) :
    ‖∑' k : ℕ, f k‖ ≤ A / (1 - r) :=
  norm_tsum_inj_geom_le f id Function.injective_id A r hA hr0 hr1 hpt

private lemma norm_hq_sub_one_le_mul {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖hq q z - 1‖ ≤ (32 / 15 : ℝ) * ‖z‖ := by
  have hsub : hq q z - 1 = 2 * ∑' k : ℕ, z ^ ((k + 1) ^ q) := by
    rw [hq_eq_one_add_two_tsum hq1 (hz.trans_lt (by norm_num))]; ring
  have htsum := norm_tsum_inj_geom_le (fun k : ℕ ↦ z ^ ((k + 1) ^ q))
    (fun k : ℕ ↦ (k + 1) ^ q - 1) (injective_pow_sub_one hq1) ‖z‖ ‖z‖
    (norm_nonneg z) (norm_nonneg z) (hz.trans_lt (by norm_num)) fun k ↦ by
      have hk1 : 1 ≤ (k + 1) ^ q := Nat.one_le_pow q (k + 1) (Nat.succ_pos k)
      rw [norm_pow, ← pow_succ', Nat.sub_add_cancel hk1]
  have hden : (15 / 16 : ℝ) ≤ 1 - ‖z‖ := by linarith
  rw [hsub, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left (htsum.trans (div_le_div_of_nonneg_left (norm_nonneg z)
    (by norm_num) hden)) zero_le_two).trans_eq (by ring)

/-- Derivative of `invHq q` at `0` equals `1 / 2` for `2 ≤ q`. -/
theorem deriv_invHq_zero {q : ℕ} (hq2 : 2 ≤ q) : deriv (invHq q) 0 = 1 / 2 := by
  have htend : Tendsto (slope (invHq q) 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 128) (ε / 3073), by positivity, fun α hα0 hdist ↦ ?_⟩
    rw [dist_zero_right] at hdist
    have hne : α ≠ 0 := hα0
    have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hne
    rw [dist_eq_norm, slope_def_field, sub_zero, invHq_zero hq2, sub_zero,
      show invHq q α / α - 1 / 2 = α⁻¹ * (invHq q α - α / 2) by field_simp [hne],
      norm_mul, norm_inv]
    calc
      ‖α‖⁻¹ * ‖invHq q α - α / 2‖ ≤ ‖α‖⁻¹ * (3072 * ‖α‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_invHq_sub_half_le hq2 (hdist.le.trans (min_le_left _ _)))
          (inv_nonneg.mpr hnorm_pos.le)
      _ = 3072 * ‖α‖ := by field_simp [hnorm_pos.ne']
      _ ≤ 3072 * (ε / 3073) := by gcongr; exact hdist.le.trans (min_le_right _ _)
      _ < ε := by linarith
  exact (hasDerivAt_iff_tendsto_slope.mpr htend).deriv

private lemma hasDerivAt_invHq_zero {q : ℕ} (hq2 : 2 ≤ q) :
    HasDerivAt (invHq q) (1 / 2) 0 := by
  rw [← deriv_invHq_zero hq2]
  exact ((invHq_analyticOnNhd hq2 0
    (Metric.mem_ball_self (by norm_num))).differentiableAt).hasDerivAt

private lemma norm_two_mul_dslope_invHq_sub_one_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ ≤ 1 / 128) :
    ‖2 * dslope (invHq q) 0 α - 1‖ ≤ 6144 * ‖α‖ := by
  rcases eq_or_ne α 0 with rfl | hne
  · simp [dslope_same, deriv_invHq_zero hq2]
  · have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hne
    rw [dslope_of_ne _ hne, slope_def_field, sub_zero, invHq_zero hq2, sub_zero,
      show 2 * (invHq q α / α) - 1 = 2 * α⁻¹ * (invHq q α - α / 2) by field_simp [hne],
      norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_inv]
    calc
      2 * ‖α‖⁻¹ * ‖invHq q α - α / 2‖ ≤ 2 * ‖α‖⁻¹ * (3072 * ‖α‖ ^ 2) := by
        gcongr; exact norm_invHq_sub_half_le hq2 hα
      _ = 6144 * ‖α‖ := by field_simp [hnorm_pos.ne']; ring

/-- The holomorphic saddle-point exponent function
$b_q(\alpha) = \alpha^{-1} \log(h_q(r_q(\alpha))) - \log(2 r_q(\alpha) / \alpha)$,
regularized at $\alpha = 0$ via `dslope`. -/
noncomputable def bq (q : ℕ) (α : ℂ) : ℂ :=
  dslope (fun w ↦ Complex.log (hq q (invHq q w))) 0 α -
    Complex.log (2 * dslope (invHq q) 0 α)

/-- Definitional unfolding of `bq`. -/
theorem bq_def (q : ℕ) (α : ℂ) :
    bq q α =
      dslope (fun w ↦ Complex.log (hq q (invHq q w))) 0 α -
        Complex.log (2 * dslope (invHq q) 0 α) := by
  rfl

private lemma hq_invHq_mem_slitPlane {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 32) :
    hq q (invHq q α) ∈ Complex.slitPlane := by
  have hmem := invHq_mem_ball hq2 hα
  rw [Metric.mem_ball, dist_zero_right] at hmem
  simpa using Complex.mem_slitPlane_of_norm_lt_one
    ((norm_hq_sub_one_le_sixteenth hq2 hmem.le).trans_lt (by norm_num))

private lemma two_mul_dslope_invHq_mem_slitPlane {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    2 * dslope (invHq q) 0 α ∈ Complex.slitPlane := by
  have hbd := norm_two_mul_dslope_invHq_sub_one_le hq2 (hα.le.trans (by norm_num))
  simpa using Complex.mem_slitPlane_of_norm_lt_one
    (hbd.trans_lt (by linarith [show (6144 : ℝ) * ‖α‖ < 6144 * (1 / 64 : ℝ) ^ 3 by gcongr]))

/-- Analyticity of `bq q` on the open disk `Metric.ball 0 ((1 / 64) ^ 3)` for `2 ≤ q`. -/
theorem bq_analyticOnNhd {q : ℕ} (hq2 : 2 ≤ q) :
    AnalyticOnNhd ℂ (bq q) (Metric.ball (0 : ℂ) ((1 / 64) ^ 3)) := by
  have hsub32 : Metric.ball (0 : ℂ) ((1 / 64) ^ 3) ⊆ Metric.ball (0 : ℂ) (1 / 32) :=
    Metric.ball_subset_ball (by norm_num)
  have hinv : AnalyticOnNhd ℂ (invHq q) (Metric.ball (0 : ℂ) ((1 / 64) ^ 3)) :=
    (invHq_analyticOnNhd hq2).mono hsub32
  have hcomp : AnalyticOnNhd ℂ (fun w ↦ hq q (invHq q w)) (Metric.ball (0 : ℂ) ((1 / 64) ^ 3)) :=
    fun w hw ↦ (hq_analyticOnNhd q _ (Metric.ball_subset_ball (by norm_num)
      (invHq_mem_ball hq2 (by simpa [Metric.mem_ball, dist_zero_right] using hsub32 hw)))).comp
      (hinv w hw)
  have hlog1 := hcomp.clog fun w hw ↦ hq_invHq_mem_slitPlane hq2
    (by simpa [Metric.mem_ball, dist_zero_right] using hsub32 hw)
  have hlog2 := (analyticOnNhd_const.mul (hinv.dslope 0)).clog fun α hα ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hα
    exact two_mul_dslope_invHq_mem_slitPlane hq2 hα
  exact (hlog1.dslope 0).sub hlog2

private lemma hasDerivAt_log_hq_invHq_zero {q : ℕ} (hq2 : 2 ≤ q) :
    HasDerivAt (fun w ↦ Complex.log (hq q (invHq q w))) 1 0 := by
  have hd_hq : HasDerivAt (hq q) 2 (invHq q 0) := by
    rw [invHq_zero hq2]
    simpa [deriv_hq_zero (by omega : 1 ≤ q)] using
      (hq_analyticOnNhd q 0 (Metric.mem_ball_self one_pos)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun w ↦ hq q (invHq q w)) 1 0 := by
    simpa [Function.comp_def, show (2 : ℂ) * (1 / 2) = 1 by norm_num] using
      hd_hq.comp 0 (hasDerivAt_invHq_zero hq2)
  have hlog : HasDerivAt Complex.log 1 (hq q (invHq q 0)) := by
    rw [invHq_zero hq2, hq_zero]; simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
  simpa [Function.comp_def] using hlog.comp 0 h1

/-- Normalization at zero: `bq q 0 = 1` for `2 ≤ q`. -/
@[simp, grind =]
theorem bq_zero {q : ℕ} (hq2 : 2 ≤ q) : bq q 0 = 1 := by
  rw [bq_def, dslope_same, dslope_same, (hasDerivAt_log_hq_invHq_zero hq2).deriv,
    deriv_invHq_zero hq2]
  norm_num

/-- Real Taylor coefficients $b_{k,q}$ of $b_q(\alpha)$ around $\alpha = 0$. -/
noncomputable def bCoeff (q k : ℕ) : ℝ :=
  ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (bq q) 0).re

/-- Definitional unfolding of `bCoeff`. -/
theorem bCoeff_def (q k : ℕ) :
    bCoeff q k = ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (bq q) 0).re := by
  rfl

private lemma norm_invHq_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    ‖invHq q α‖ ≤ ‖α‖ := by
  have hα_s : ‖α‖ ≤ 1 / 262144 := hα.le.trans (by norm_num)
  have hbd := norm_invHq_sub_half_le hq2 (hα_s.trans (by norm_num))
  have htri : ‖invHq q α‖ ≤ ‖α / 2‖ + ‖invHq q α - α / 2‖ := by
    simpa [add_sub_cancel] using norm_add_le (α / 2) (invHq q α - α / 2)
  have hhalf : ‖α / 2‖ = ‖α‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hquad : 3072 * ‖α‖ ^ 2 ≤ ‖α‖ / 2 := by
    have h1 : 3072 * ‖α‖ ≤ 1 / 2 := by linarith
    nlinarith [norm_nonneg α]
  linarith

/-- Uniform bound `‖bq q α‖ ≤ 4` for `2 ≤ q` and `‖α‖ < (1 / 64) ^ 3`. -/
theorem norm_bq_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    ‖bq q α‖ ≤ 4 := by
  have hα_s : ‖α‖ ≤ 1 / 262144 := hα.le.trans (by norm_num)
  have hterm1 : ‖dslope (fun w ↦ Complex.log (hq q (invHq q w))) 0 α‖ ≤ 16 / 5 := by
    rcases eq_or_ne α 0 with rfl | hne
    · rw [dslope_same, (hasDerivAt_log_hq_invHq_zero hq2).deriv, norm_one]; norm_num
    · have hmem := invHq_mem_ball hq2 (hα.trans (by norm_num))
      rw [Metric.mem_ball, dist_zero_right] at hmem
      have hhq_bd : ‖hq q (invHq q α) - 1‖ ≤ (32 / 15 : ℝ) * ‖α‖ :=
        (norm_hq_sub_one_le_mul (by omega : 1 ≤ q) hmem.le).trans
          (mul_le_mul_of_nonneg_left (norm_invHq_le hq2 hα) (by norm_num))
      have hlog_bd : ‖Complex.log (hq q (invHq q α))‖ ≤ (16 / 5 : ℝ) * ‖α‖ := by
        have h0 := Complex.norm_log_one_add_half_le_self (hhq_bd.trans (by linarith))
        rw [add_sub_cancel] at h0; exact h0.trans (by nlinarith)
      have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hne
      rw [dslope_of_ne _ hne, slope_def_field, sub_zero, invHq_zero hq2, hq_zero,
        Complex.log_one, sub_zero, norm_div]
      exact (div_le_div_of_nonneg_right hlog_bd hpos.le).trans_eq (by field_simp [hpos.ne'])
  have hterm2 : ‖Complex.log (2 * dslope (invHq q) 0 α)‖ ≤ 3 / 64 := by
    have hbd := norm_two_mul_dslope_invHq_sub_one_le hq2 (hα_s.trans (by norm_num))
    have h0 := Complex.norm_log_one_add_half_le_self (by linarith :
      ‖2 * dslope (invHq q) 0 α - 1‖ ≤ 1 / 2)
    rw [add_sub_cancel] at h0; linarith
  rw [bq_def]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Real-axis preservation: `(bq q (α : ℂ)).im = 0` for `α ∈ (- (1 / 64) ^ 3, (1 / 64) ^ 3)`. -/
theorem bq_ofReal_im_eq_zero {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ}
    (hα : α ∈ Set.Ioo (-((1 / 64 : ℝ) ^ 3)) ((1 / 64 : ℝ) ^ 3)) :
    (bq q (α : ℂ)).im = 0 := by
  rcases eq_or_ne α 0 with rfl | hne
  · simp [bq_zero hq2]
  · have hα_abs : |α| < (1 / 64 : ℝ) ^ 3 := abs_lt.mpr hα
    have hαc : ‖(α : ℂ)‖ < (1 / 64 : ℝ) ^ 3 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have him := invHq_ofReal_im_eq_zero hq2 (hα_abs.trans (by norm_num))
    set r : ℝ := (invHq q (α : ℂ)).re
    have hr_eq : (r : ℂ) = invHq q (α : ℂ) := Complex.ext rfl (by simp [him])
    have hr16 : ‖(r : ℂ)‖ < 1 / 16 := by
      rw [hr_eq]
      simpa [Metric.mem_ball, dist_zero_right] using invHq_mem_ball hq2 (hαc.trans (by norm_num))
    have hhq_pos : 0 < (hqSeries q).evalAt r := by
      have hbd := norm_hq_sub_one_le_sixteenth hq2 hr16.le
      rw [hq_ofReal] at hbd
      have habs : |(hqSeries q).evalAt r - 1| ≤ 2 / 15 := by
        simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using hbd
      linarith [(abs_le.mp habs).1]
    have hlog1 : Complex.log (hq q (invHq q (α : ℂ))) =
        (Real.log ((hqSeries q).evalAt r) : ℂ) := by
      simpa [← hr_eq, hq_ofReal] using (Complex.ofReal_log hhq_pos.le).symm
    have hneC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have h2eq : 2 * dslope (invHq q) 0 (α : ℂ) = ((2 * r / α : ℝ) : ℂ) := by
      rw [dslope_of_ne _ hneC, slope_def_field, sub_zero, invHq_zero hq2, sub_zero, ← hr_eq]
      push_cast; ring
    have hratio_pos : 0 < 2 * r / α := by
      have hbd := norm_two_mul_dslope_invHq_sub_one_le hq2 (hαc.le.trans (by norm_num))
      rw [h2eq] at hbd
      have habs : |2 * r / α - 1| ≤ 6144 * |α| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs] at hbd
        exact hbd
      linarith [(abs_le.mp habs).1, show |α| ≤ 1 / 262144 from hα_abs.le.trans (by norm_num)]
    have hlog2 : Complex.log (2 * dslope (invHq q) 0 (α : ℂ)) = (Real.log (2 * r / α) : ℂ) := by
      rw [h2eq, Complex.ofReal_log hratio_pos.le]
    rw [bq_def, dslope_of_ne _ hneC, slope_def_field, sub_zero, invHq_zero hq2, hq_zero,
      Complex.log_one, sub_zero, hlog1, hlog2,
      show (Real.log ((hqSeries q).evalAt r) : ℂ) / (α : ℂ) - (Real.log (2 * r / α) : ℂ) =
        ((Real.log ((hqSeries q).evalAt r) / α - Real.log (2 * r / α) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]

/-- Complexification of `bCoeff q k` equals `(k! : ℂ)⁻¹ * iteratedDeriv k (bq q) 0`. -/
theorem coe_bCoeff_eq {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ) :
    (bCoeff q k : ℂ) = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (bq q) 0 := by
  have him : (iteratedDeriv k (bq q) 0).im = 0 := by
    simpa using PowerSeries.im_iteratedDeriv_ofReal_eq_zero (bq_analyticOnNhd hq2)
      (fun x hx ↦ bq_ofReal_im_eq_zero hq2 hx) k (x := 0) ⟨by norm_num, by norm_num⟩
  have hcast : ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (bq q) 0).im = 0 := by
    rw [show (k.factorial : ℂ)⁻¹ = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.im_ofReal_mul, him, mul_zero]
  rw [bCoeff_def]
  exact Complex.ext rfl hcast.symm

/-- Convergent Maclaurin expansion of `bq q α` on `‖α‖ < (1 / 64) ^ 3` for `2 ≤ q`. -/
theorem hasSum_bCoeff_mul_pow_bq {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    HasSum (fun k : ℕ ↦ (bCoeff q k : ℂ) * α ^ k) (bq q α) := by
  have hmem : α ∈ Metric.ball (0 : ℂ) ((1 / 64) ^ 3) := by
    simpa [Metric.mem_ball, dist_zero_right] using hα
  refine (PowerSeries.hasSum_taylorMk (bq_analyticOnNhd hq2) hmem).congr_fun fun k ↦ ?_
  rw [PowerSeries.coeff_mk, coe_bCoeff_eq hq2 k]

end HolomorphicExponent

/-! ### 2. Real Saddle-Point Exponent Identity -/

section SaddlePointIdentity

/-- Real series expansion of `(bq q (α : ℂ)).re` for `|α| < (1 / 64) ^ 3` and `2 ≤ q`. -/
theorem bq_ofReal_re_eq_tsum {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ}
    (hα : |α| < (1 / 64 : ℝ) ^ 3) :
    (bq q (α : ℂ)).re = ∑' k : ℕ, bCoeff q k * α ^ k := by
  have hαc : ‖(α : ℂ)‖ < (1 / 64 : ℝ) ^ 3 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  exact ((Complex.reCLM.hasSum (hasSum_bCoeff_mul_pow_bq hq2 hαc)).congr_fun fun k ↦ by
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]).tsum_eq.symm

/-- Exact exponential identity at the saddle point (`eq:thm:3.4expformproof`):
for `2 ≤ q`, `1 ≤ d`, `1 ≤ n`, `α = n / d < (1 / 64) ^ 3`, and `r = saddlePoint q α`,
`h_q(r)^d / r^n = 2^n α^{-n} exp(n Re(b_q(α)))`. -/
theorem exp_saddlePoint_eq_bq {q d n : ℕ} (hq2 : 2 ≤ q) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hα : (n : ℝ) / d < (1 / 64 : ℝ) ^ 3) :
    (hqSeries q).evalAt (saddlePoint q ((n : ℝ) / d)) ^ d /
        (saddlePoint q ((n : ℝ) / d)) ^ n =
      (2 : ℝ) ^ n * ((n : ℝ) / d) ^ (-(n : ℤ)) *
        Real.exp ((n : ℝ) * (bq q (((n : ℝ) / d : ℝ) : ℂ)).re) := by
  set α : ℝ := (n : ℝ) / d
  set r : ℝ := saddlePoint q α
  have hα0 : 0 < α := by positivity
  have hα32 : α < 1 / 32 := hα.trans (by norm_num)
  have hmem_inv := invHq_ofReal_re_mem_Ioo hq2 hα0 hα32
  have hr_eq : (invHq q (α : ℂ)).re = r :=
    saddlePoint_eq_of_tiltedMean_eq (by omega : 1 ≤ q)
      ⟨hmem_inv.1, hmem_inv.2.trans (by norm_num)⟩ (tiltedMean_invHq_re_eq hq2 hα0 hα32)
  have him : (invHq q (α : ℂ)).im = 0 :=
    invHq_ofReal_im_eq_zero hq2 (by rw [abs_of_pos hα0]; exact hα32)
  have hinv_eq : invHq q (α : ℂ) = (r : ℂ) := Complex.ext hr_eq (by simp [him])
  have hr0 : 0 < r := hr_eq ▸ hmem_inv.1
  have hhq_pos : 0 < (hqSeries q).evalAt r :=
    hq_evalAt_pos (by omega : 1 ≤ q) hr0.le (hr_eq ▸ hmem_inv.2.trans (by norm_num))
  have h2r_pos : 0 < 2 * r / α := by positivity
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hbq_re : (bq q (α : ℂ)).re = α⁻¹ * Real.log ((hqSeries q).evalAt r) -
      Real.log (2 * r / α) := by
    rw [bq_def, dslope_of_ne _ hα_ne, dslope_of_ne _ hα_ne, slope_def_field, slope_def_field]
    simp only [sub_zero, invHq_zero hq2, hq_zero, Complex.log_one]
    rw [hinv_eq, hq_def, PowerSeries.evalAt_complex_ofReal, ← Complex.ofReal_log hhq_pos.le,
      show 2 * ((r : ℂ) / (α : ℂ)) = ((2 * r / α : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h2r_pos.le,
      show (Real.log ((hqSeries q).evalAt r) : ℂ) / (α : ℂ) - (Real.log (2 * r / α) : ℂ) =
        ((α⁻¹ * Real.log ((hqSeries q).evalAt r) - Real.log (2 * r / α) : ℝ) : ℂ) by
          push_cast; ring,
      Complex.ofReal_re]
  have hmul_eq : (n : ℝ) * (bq q (α : ℂ)).re =
      (d : ℝ) * Real.log ((hqSeries q).evalAt r) - (n : ℝ) * Real.log (2 * r / α) := by
    rw [hbq_re, mul_sub]; congr 1; dsimp only [α]; field_simp [(by positivity : (n : ℝ) ≠ 0)]
  have hexp_eq : Real.exp ((n : ℝ) * (bq q (α : ℂ)).re) =
      (hqSeries q).evalAt r ^ d / (2 * r / α) ^ n := by
    rw [hmul_eq, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hhq_pos, Real.exp_log h2r_pos]
  rw [hexp_eq, zpow_neg, zpow_natCast, div_pow, div_pow, mul_pow]
  dsimp only [α]; rw [div_pow]
  have hrn0 : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
  have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hd0 : (d : ℝ) ^ n ≠ 0 := by positivity
  have hn0 : (n : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hrn0, h2n0, hd0, hn0]

end SaddlePointIdentity

/-! ### 3. Exact Taylor Coefficients of $b_q(\alpha)$ up to $2^q - 1$ -/

section ExactTaylorExpansion

private lemma iteratedDeriv_eq_of_norm_sub_le_pow {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    {m : ℕ} (hbd : ∃ C ≥ 0, ∃ r₀ ∈ Set.Ioo 0 R, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖f z - g z‖ ≤ C * ‖z‖ ^ m) :
    ∀ k < m, iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  obtain ⟨C, hC0, r₀, ⟨hr0_pos, hr0_lt⟩, hz_bd⟩ := hbd
  intro k hk
  let h : ℂ → ℂ := fun z ↦ f z - g z
  have hh : AnalyticOnNhd ℂ h (Metric.ball 0 R) := hf.sub hg
  have hderiv_sub : iteratedDeriv k h 0 = iteratedDeriv k f 0 - iteratedDeriv k g 0 :=
    iteratedDeriv_sub ((hf 0 (Metric.mem_ball_self hR)).contDiffAt.of_le le_top)
      ((hg 0 (Metric.mem_ball_self hR)).contDiffAt.of_le le_top)
  have hk_zero : iteratedDeriv k h 0 = 0 := by
    by_contra hne
    set δ : ℝ := ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0‖
    have hδ : 0 < δ := norm_pos_iff.mpr (mul_ne_zero
      (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) hne)
    let ε : ℝ := min (r₀ / 2) (min (1 / 2) (δ / (2 * (C + 1))))
    have hε_pos : 0 < ε := by positivity
    have hε_lt_r0 : ε < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr0_pos)
    have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
    have hcauchy := Complex.norm_inv_factorial_mul_iteratedDeriv_le k hε_pos
      (hε_lt_r0.trans hr0_lt) hh fun z hz ↦ by
        have hzn : ‖z‖ = ε := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simpa only [hzn] using hz_bd z
          (by rw [Metric.mem_ball, dist_zero_right, hzn]; exact hε_lt_r0)
    have hpow_eq : (C * ε ^ m) * ε⁻¹ ^ k = C * ε ^ (m - k) := by
      have hmk : m = (m - k) + k := (Nat.sub_add_cancel hk.le).symm
      conv_lhs => rw [hmk, pow_add]
      rw [inv_pow, mul_assoc, mul_assoc (ε ^ (m - k)),
        mul_inv_cancel₀ (pow_ne_zero k hε_pos.ne'), mul_one]
    have hδ_lt : C * ε ^ (m - k) < δ := by
      calc
        C * ε ^ (m - k) ≤ C * ε :=
          mul_le_mul_of_nonneg_left (pow_le_of_le_one hε_pos.le hε_le1 (Nat.sub_ne_zero_of_lt hk))
            hC0
        _ ≤ C * (δ / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC0
        _ < δ := by
          have hC1 : 0 < C + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact absurd ((hcauchy.trans_eq hpow_eq).trans_lt hδ_lt) (lt_irrefl δ)
  exact sub_eq_zero.mp (hderiv_sub.symm.trans hk_zero)

private lemma norm_log_sub_log_le {a b : ℂ} (ha : ‖a - 1‖ ≤ 1 / 8) (hb : ‖b - 1‖ ≤ 1 / 8) :
    ‖Complex.log b - Complex.log a‖ ≤ 2 * ‖b - a‖ := by
  have ha_ge : (7 / 8 : ℝ) ≤ ‖a‖ := by
    have h := norm_sub_norm_le (1 : ℂ) a; rw [norm_one, norm_sub_rev] at h; linarith
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha_re : (7 / 8 : ℝ) ≤ a.re := by
    have h := Complex.abs_re_le_norm (a - 1); rw [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_le.mp (h.trans ha)).1]
  have ha_arg : |a.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  let w : ℂ := (b - a) / a
  have hba : ‖b - a‖ ≤ 1 / 4 := by
    rw [show b - a = (b - 1) - (a - 1) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    rw [norm_div]; exact (div_le_div₀ (by norm_num) hba (by norm_num) ha_ge).trans (by norm_num)
  have hw1_re : (1 / 2 : ℝ) ≤ (1 + w).re := by
    have h := Complex.abs_re_le_norm w; rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp (h.trans hw_le)).1]
  have hw1_ne : 1 + w ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.zero_re] at this; linarith
  have hw1_arg : |(1 + w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have harg_mem : a.arg + (1 + w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.mp ha_arg; have h2 := abs_lt.mp hw1_arg; exact ⟨by linarith, by linarith⟩
  have hb_eq : b = a * (1 + w) := by dsimp only [w]; field_simp [ha_ne]; ring
  have hlog_eq : Complex.log b - Complex.log a = Complex.log (1 + w) := by
    conv_lhs => rw [hb_eq, Complex.log_mul ha_ne hw1_ne harg_mem, add_sub_cancel_left]
  rw [hlog_eq]
  calc
    ‖Complex.log (1 + w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := Complex.norm_log_one_add_half_le_self hw_le
    _ = (3 / 2 : ℝ) * (‖b - a‖ / ‖a‖) := by rw [norm_div]
    _ ≤ (3 / 2 : ℝ) * (‖b - a‖ / (7 / 8)) := by gcongr
    _ ≤ 2 * ‖b - a‖ := by linarith [norm_nonneg (b - a)]

private lemma norm_log_inv_one_sub_mul_one_add_sub_poly_le {α u : ℂ} (M : ℕ)
    (hα : ‖α‖ ≤ 1 / 2) (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log ((1 - α)⁻¹ * (1 + u)) -
        (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + u)‖ ≤
      2 * ‖α‖ ^ (M + 1) + ‖u‖ ^ 2 := by
  have h1α_mem : 1 - α ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hα.trans_lt (by norm_num))
  have h1α_re : 0 < (1 - α).re := by
    have h := Complex.abs_re_le_norm α; rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp (h.trans hα)).2]
  have h1α_ne : 1 - α ≠ 0 := Complex.slitPlane_ne_zero h1α_mem
  have hinv_re : 0 < (1 - α)⁻¹.re := by
    rw [Complex.inv_re]; exact div_pos h1α_re (Complex.normSq_pos.mpr h1α_ne)
  have hu_re : 0 < (1 + u).re := by
    have h := Complex.abs_re_le_norm u; rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp (h.trans hu)).1]
  have hu_ne : 1 + u ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.zero_re] at this; linarith
  have harg_mem : (1 - α)⁻¹.arg + (1 + u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hinv_re))
    have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re))
    exact ⟨by linarith, by linarith⟩
  have hlogM : Complex.log ((1 - α)⁻¹ * (1 + u)) =
      -Complex.log (1 - α) + Complex.log (1 + u) := by
    rw [Complex.log_mul (inv_ne_zero h1α_ne) hu_ne harg_mem,
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h1α_mem)]
  have hneg_log : ‖-Complex.log (1 - α) -
      ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1)‖ ≤ 2 * ‖α‖ ^ (M + 1) := by
    have hs := (Complex.hasSum_taylorSeries_neg_log' (hα.trans_lt (by norm_num))).congr_fun
      (g := fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1)) fun k ↦ by push_cast; ring
    have htail := hs.summable.sum_add_tsum_nat_add M
    rw [hs.tsum_eq] at htail
    have hdiff : -Complex.log (1 - α) - ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) =
        ∑' j : ℕ, (((j + M + 1 : ℕ) : ℂ)⁻¹ * α ^ (j + M + 1)) := by
      rw [← htail, add_sub_cancel_left]
    have htsum := norm_tsum_geom_le (fun j : ℕ ↦ (((j + M + 1 : ℕ) : ℂ)⁻¹ * α ^ (j + M + 1)))
      (‖α‖ ^ (M + 1)) ‖α‖ (by positivity) (norm_nonneg α) (hα.trans_lt (by norm_num)) fun j ↦ by
        rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
        have h1 : (1 : ℝ) ≤ ((j + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + M + 1)
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (by positivity)).trans_eq
          (by rw [one_mul, pow_add, pow_add, pow_one]; ring)
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖α‖ := by linarith
    rw [hdiff]
    exact htsum.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans_eq
      (by ring))
  have hlog_u : ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
    have h0 := Complex.norm_log_one_add_sub_self_le (hu.trans_lt (by norm_num))
    have hden : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    exact h0.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden (sq_nonneg _))
      zero_le_two).trans_eq (by ring))
  rw [hlogM, show -Complex.log (1 - α) + Complex.log (1 + u) -
      (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + u) =
      (-Complex.log (1 - α) - ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1)) +
        (Complex.log (1 + u) - u) by ring]
  exact (norm_add_le _ _).trans (add_le_add hneg_log hlog_u)

private lemma abs_rCoeff_le_sixteen_pow {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ) :
    |rCoeff q k| ≤ (16 : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [rCoeff_zero]
  · have h1 := abs_rCoeff_le_inv_mul hq2 hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (16 : ℝ) ^ (k - 1) ≤ 16 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    exact h1.trans ((mul_le_mul (inv_le_one_of_one_le₀ hk1) hpow
      (by positivity) zero_le_one).trans_eq (one_mul _))

private lemma norm_invHq_sub_poly_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    ‖invHq q α - (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
        ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q))‖ ≤
      2 * (16 : ℝ) ^ (2 ^ q + 1) * ‖α‖ ^ (2 ^ q + 1) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hs := hasSum_rCoeff_mul_pow_invHq hq2 (hα.trans (by norm_num))
  have hsplit := hs.summable.sum_add_tsum_nat_add (2 ^ q + 1)
  rw [hs.tsum_eq] at hsplit
  have hrange : Finset.range (2 ^ q + 1) =
      insert 0 (insert (2 ^ q) (Finset.Icc (1 : ℕ) (2 ^ q - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hpoly_eq : ∑ k ∈ Finset.range (2 ^ q + 1), (rCoeff q k : ℂ) * α ^ k =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
        ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q) := by
    rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), rCoeff_zero,
      Complex.ofReal_zero, zero_mul, zero_add]
    have hr2 : (rCoeff q (2 ^ q) : ℂ) =
        (1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ)) := by
      rw [rCoeff_two_pow hq2]; push_cast; rfl
    have hIcc : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (rCoeff q k : ℂ) * α ^ k =
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [rCoeff_eq_half hq2 hk.1 hk.2]; push_cast; rfl
    rw [hr2, hIcc]; ring
  have hdiff : invHq q α - (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
      ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q)) =
      ∑' j : ℕ, (rCoeff q (j + (2 ^ q + 1)) : ℂ) * α ^ (j + (2 ^ q + 1)) := by
    rw [← hsplit, hpoly_eq, add_sub_cancel_left]
  have hα_s : ‖α‖ ≤ 1 / 262144 := hα.le.trans (by norm_num)
  have htsum := norm_tsum_geom_le (fun j : ℕ ↦ (rCoeff q (j + (2 ^ q + 1)) : ℂ) *
      α ^ (j + (2 ^ q + 1))) ((16 * ‖α‖) ^ (2 ^ q + 1)) (16 * ‖α‖) (by positivity)
    (by positivity) (by linarith) fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact (mul_le_mul_of_nonneg_right (abs_rCoeff_le_sixteen_pow hq2 _)
        (by positivity)).trans_eq (by rw [← mul_pow, pow_add]; ring)
  rw [hdiff]
  exact (htsum.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by linarith : (1 / 2 : ℝ) ≤ 1 - 16 * ‖α‖))).trans_eq (by rw [mul_pow]; ring)

private lemma two_pow_add_one_le_two_pow {q : ℕ} (hq2 : 2 ≤ q) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ m ih => rcases eq_or_ne m 1 with rfl | _ <;> [norm_num;
      (have := ih (by omega); rw [pow_succ']; omega)]

private lemma norm_two_zpow_le_one {k : ℤ} (hk : k ≤ 0) : ‖(2 : ℂ) ^ k‖ ≤ 1 := by
  have hpow : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact zpow_le_one_of_nonpos₀ (by norm_num) hk

private lemma norm_log_two_mul_dslope_sub_poly_le {q : ℕ} (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Metric.ball (0 : ℂ) ((1 / 64) ^ 3),
      ‖Complex.log (2 * dslope (invHq q) 0 α) -
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k -
            (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q - 1))‖ ≤
        C * ‖α‖ ^ (2 ^ q) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  set c : ℂ := (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))
  have hc_norm : ‖c‖ ≤ 1 :=
    norm_two_zpow_le_one (by have := two_pow_add_one_le_two_pow hq2; omega)
  let C₁ : ℝ := 2 * 16 ^ (2 ^ q + 1)
  let C₂ : ℝ := 2 * (2 * C₁ + 4) + 3
  refine ⟨C₂, by positivity, fun α hα ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hα
  have hα_s : ‖α‖ ≤ 1 / 262144 := hα.le.trans (by norm_num)
  have hα_half : ‖α‖ ≤ 1 / 2 := hα_s.trans (by norm_num)
  have hα_one : ‖α‖ ≤ 1 := hα_half.trans (by norm_num)
  let P_ratio : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (2 ^ q - 1), z ^ k + (1 - c) * z ^ (2 ^ q - 1)
  have h_step1 : ‖2 * dslope (invHq q) 0 α - P_ratio α‖ ≤ 2 * C₁ * ‖α‖ ^ (2 ^ q) := by
    rcases eq_or_ne α 0 with rfl | hne
    · have h0 : P_ratio 0 = 1 := by
        dsimp only [P_ratio]
        have hr : Finset.range (2 ^ q - 1) = insert 0 (Finset.Icc (1 : ℕ) (2 ^ q - 2)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp), pow_zero, Finset.sum_eq_zero (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; simp [zero_pow (by omega : k ≠ 0)]),
          zero_pow (by omega : 2 ^ q - 1 ≠ 0), mul_zero, add_zero, add_zero]
      rw [dslope_same, deriv_invHq_zero hq2, h0, show 2 * (1 / 2 : ℂ) - 1 = 0 by norm_num,
        norm_zero]
      positivity
    · have hsum1 : 2 * α⁻¹ * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k =
          ∑ k ∈ Finset.range (2 ^ q - 1), α ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
            rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
          fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk.1).symm
            conv_lhs => rw [hk_eq, pow_succ]
            field_simp [hne]
      have hpow_N : α ^ (2 ^ q) = α ^ (2 ^ q - 1) * α := by
        conv_lhs => rw [show 2 ^ q = (2 ^ q - 1) + 1 by omega, pow_succ]
      have h2pow : 2 * (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ)) = c := by
        dsimp only [c]
        rw [show (q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ) = 1 + ((q : ℤ) - ((2 ^ q : ℕ) : ℤ)) by ring,
          zpow_add₀ (by norm_num), zpow_one]
      have hsum_shift : 2 * α⁻¹ *
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
            ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q)) =
          P_ratio α := by
        dsimp only [P_ratio]; rw [mul_add, hsum1, hpow_N, ← h2pow]; congr 1; field_simp [hne]
      have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hne
      rw [dslope_of_ne _ hne, slope_def_field, sub_zero, invHq_zero hq2, sub_zero,
        show 2 * (invHq q α / α) - P_ratio α = 2 * α⁻¹ * (invHq q α -
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
            ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q))) by
          rw [← hsum_shift]; ring,
        norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_inv]
      exact (mul_le_mul_of_nonneg_left (norm_invHq_sub_poly_le hq2 hα) (by positivity)).trans_eq
        (by rw [pow_succ]; field_simp [hpos.ne']; ring)
  let M_ratio : ℂ := (1 - α)⁻¹ * (1 + (-(c * α ^ (2 ^ q - 1))))
  have h1α_ne : 1 - α ≠ 0 := fun h0 ↦ by
    have : ‖α‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have h1α_ge : (1 / 2 : ℝ) ≤ ‖1 - α‖ := by
    have h := norm_sub_norm_le (1 : ℂ) α; rw [norm_one] at h; linarith
  have h_step2 : ‖P_ratio α - M_ratio‖ ≤ 4 * ‖α‖ ^ (2 ^ q) := by
    have hgeom := mul_neg_geom_sum α (2 ^ q)
    have hsum_split : ∑ k ∈ Finset.range (2 ^ q - 1), α ^ k + α ^ (2 ^ q - 1) =
        ∑ k ∈ Finset.range (2 ^ q), α ^ k := by
      conv_rhs => rw [show 2 ^ q = (2 ^ q - 1) + 1 by omega, Finset.sum_range_succ]
    have hpow_N : α ^ (2 ^ q - 1) * α = α ^ (2 ^ q) := by
      conv_rhs => rw [show 2 ^ q = (2 ^ q - 1) + 1 by omega, pow_succ]
    have hmul_eq : (P_ratio α - M_ratio) * (1 - α) = (c - 1) * α ^ (2 ^ q) := by
      have hpr : P_ratio α = ∑ k ∈ Finset.range (2 ^ q), α ^ k - c * α ^ (2 ^ q - 1) := by
        dsimp only [P_ratio]; rw [← hsum_split]; ring
      dsimp only [M_ratio]
      rw [hpr, sub_mul, sub_mul, mul_comm _ (1 - α), hgeom,
        mul_comm ((1 - α)⁻¹ * (1 + -(c * α ^ (2 ^ q - 1)))) (1 - α), ← mul_assoc,
        mul_inv_cancel₀ h1α_ne, one_mul]
      linear_combination c * hpow_N
    rw [eq_div_of_mul_eq h1α_ne hmul_eq, norm_div, norm_mul, norm_pow]
    have hc1 : ‖c - 1‖ ≤ 2 := (norm_sub_le c 1).trans (by rw [norm_one]; linarith)
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc1 (by positivity))
      (by norm_num) h1α_ge).trans_eq (by ring)
  have hM_near : ‖M_ratio - 1‖ ≤ 1 / 8 := by
    have hMeq : M_ratio - 1 = (α - c * α ^ (2 ^ q - 1)) / (1 - α) := by
      dsimp only [M_ratio]; field_simp [h1α_ne]; ring
    rw [hMeq, norm_div]
    have hpow_le : ‖α‖ ^ (2 ^ q - 1) ≤ ‖α‖ := pow_le_of_le_one (norm_nonneg α) hα_one (by omega)
    have hnum : ‖α - c * α ^ (2 ^ q - 1)‖ ≤ 2 * ‖α‖ := by
      refine (norm_sub_le α _).trans ?_; rw [norm_mul, norm_pow]
      linarith [mul_le_of_le_one_left (pow_nonneg (norm_nonneg α) (2 ^ q - 1)) hc_norm]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) h1α_ge).trans (by linarith)
  have hd_near : ‖2 * dslope (invHq q) 0 α - 1‖ ≤ 1 / 8 :=
    (norm_two_mul_dslope_invHq_sub_one_le hq2 (hα_s.trans (by norm_num))).trans (by linarith)
  have hlog_lip : ‖Complex.log (2 * dslope (invHq q) 0 α) - Complex.log M_ratio‖ ≤
      2 * (2 * C₁ + 4) * ‖α‖ ^ (2 ^ q) := by
    have hdiff_le : ‖2 * dslope (invHq q) 0 α - M_ratio‖ ≤ (2 * C₁ + 4) * ‖α‖ ^ (2 ^ q) := by
      rw [show 2 * dslope (invHq q) 0 α - M_ratio =
        (2 * dslope (invHq q) 0 α - P_ratio α) + (P_ratio α - M_ratio) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    exact (norm_log_sub_log_le hM_near hd_near).trans (by linarith)
  have hcα_le : ‖-(c * α ^ (2 ^ q - 1))‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_mul, norm_pow]
    have hpow : ‖α‖ ^ (2 ^ q - 1) ≤ ‖α‖ := pow_le_of_le_one (norm_nonneg α) hα_one (by omega)
    exact (mul_le_of_le_one_left (by positivity) hc_norm).trans (hpow.trans hα_half)
  have hlogM := norm_log_inv_one_sub_mul_one_add_sub_poly_le (2 ^ q - 1) hα_half hcα_le
  have hsum_eq : ∑ k ∈ Finset.range (2 ^ q - 1), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ hab ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ rfl
  have hsq : ‖-(c * α ^ (2 ^ q - 1))‖ ^ 2 ≤ ‖α‖ ^ (2 ^ q) := by
    rw [norm_neg, norm_mul, norm_pow]
    have h1 : ‖c‖ * ‖α‖ ^ (2 ^ q - 1) ≤ ‖α‖ ^ (2 ^ q - 1) :=
      mul_le_of_le_one_left (by positivity) hc_norm
    calc
      (‖c‖ * ‖α‖ ^ (2 ^ q - 1)) ^ 2 ≤ (‖α‖ ^ (2 ^ q - 1)) ^ 2 := by gcongr
      _ = ‖α‖ ^ (2 * (2 ^ q - 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ ‖α‖ ^ (2 ^ q) := pow_le_pow_of_le_one (norm_nonneg α) hα_one (by omega)
  rw [hsum_eq, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ q)] at hlogM
  have htri : ‖Complex.log (2 * dslope (invHq q) 0 α) -
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k - c * α ^ (2 ^ q - 1))‖ ≤
      ‖Complex.log (2 * dslope (invHq q) 0 α) - Complex.log M_ratio‖ +
        ‖Complex.log M_ratio - (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k +
          (-(c * α ^ (2 ^ q - 1))))‖ := by
    rw [show Complex.log (2 * dslope (invHq q) 0 α) -
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k - c * α ^ (2 ^ q - 1)) =
        (Complex.log (2 * dslope (invHq q) 0 α) - Complex.log M_ratio) +
          (Complex.log M_ratio - (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k +
            (-(c * α ^ (2 ^ q - 1))))) by ring]
    exact norm_add_le _ _
  have hsum_bd : 2 * (2 * C₁ + 4) * ‖α‖ ^ (2 ^ q) + (2 * ‖α‖ ^ (2 ^ q) + ‖α‖ ^ (2 ^ q)) =
      C₂ * ‖α‖ ^ (2 ^ q) := by dsimp only [C₂]; ring
  exact htri.trans (by linarith)

private lemma two_pow_add_one_le_three_pow {q : ℕ} (hq2 : 2 ≤ q) : 2 ^ q + 1 ≤ 3 ^ q := by
  induction q with
  | zero => omega
  | succ m ih => rcases eq_or_ne m 1 with rfl | _ <;> [norm_num;
      (have := ih (by omega); rw [pow_succ', pow_succ']; omega)]

private lemma injective_add_three_pow_sub {q : ℕ} (hq2 : 2 ≤ q) :
    Function.Injective (fun k : ℕ ↦ (k + 3) ^ q - (2 ^ q + 1)) := by
  intro a b hab
  have ha : 2 ^ q + 1 ≤ (a + 3) ^ q :=
    (two_pow_add_one_le_three_pow hq2).trans (Nat.pow_le_pow_left (by omega) q)
  have hb : 2 ^ q + 1 ≤ (b + 3) ^ q :=
    (two_pow_add_one_le_three_pow hq2).trans (Nat.pow_le_pow_left (by omega) q)
  have hpow : (a + 3) ^ q = (b + 3) ^ q := by dsimp at hab; omega
  have hinj := Nat.pow_left_injective (by omega : q ≠ 0) hpow
  omega

private lemma norm_hq_sub_trinomial_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖hq q z - (1 + 2 * z + 2 * z ^ (2 ^ q))‖ ≤ 4 * ‖z‖ ^ (2 ^ q + 1) := by
  have hsum := hasSum_hq_nat (by omega : 1 ≤ q) (hz.trans_lt (by norm_num))
  have hsplit := hsum.summable.sum_add_tsum_nat_add 3
  rw [hsum.tsum_eq] at hsplit
  have hfin : ∑ k ∈ Finset.range 3, (if k = 0 then (1 : ℂ) else 2) * z ^ (k ^ q) =
      1 + 2 * z + 2 * z ^ (2 ^ q) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.zero_pow (by omega : 0 < q)]
  have hdiff : hq q z - (1 + 2 * z + 2 * z ^ (2 ^ q)) =
      ∑' k : ℕ, (2 : ℂ) * z ^ ((k + 3) ^ q) := by
    rw [← hsplit, hfin, add_sub_cancel_left]
    exact tsum_congr fun k ↦ by simp [Nat.add_eq_zero_iff]
  have htsum := norm_tsum_inj_geom_le (fun k : ℕ ↦ (2 : ℂ) * z ^ ((k + 3) ^ q))
    (fun k : ℕ ↦ (k + 3) ^ q - (2 ^ q + 1)) (injective_add_three_pow_sub hq2)
    (2 * ‖z‖ ^ (2 ^ q + 1)) ‖z‖ (by positivity) (norm_nonneg z) (hz.trans_lt (by norm_num))
    fun k ↦ by
      have hk_ge : 2 ^ q + 1 ≤ (k + 3) ^ q :=
        (two_pow_add_one_le_three_pow hq2).trans (Nat.pow_le_pow_left (by omega) q)
      rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_pow]
      conv_lhs => rw [show (k + 3) ^ q = (2 ^ q + 1) + ((k + 3) ^ q - (2 ^ q + 1)) by omega]
      rw [pow_add, mul_assoc]
  rw [hdiff]
  exact htsum.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖z‖)).trans_eq (by ring))

private lemma norm_pow_sub_pow_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * R ^ (m - 1) * ‖a - b‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg a).trans ha
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k by ring]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have h1 : ‖a * (a ^ k - b ^ k)‖ ≤ R * ((k : ℝ) * R ^ (k - 1) * ‖a - b‖) := by
        rw [norm_mul]; exact mul_le_mul ha ih (norm_nonneg _) hR0
      have h2 : ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * R ^ k := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb k) (norm_nonneg _)
      have hpow : R * R ^ (k - 1) = R ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
      rw [show R * ((k : ℝ) * R ^ (k - 1) * ‖a - b‖) = (k : ℝ) * (R * R ^ (k - 1)) * ‖a - b‖ by
        ring, hpow] at hsum
      exact hsum.trans_eq (by simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring)

private lemma norm_dslope_log_hq_invHq_sub_poly_le {q : ℕ} (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Metric.ball (0 : ℂ) ((1 / 64) ^ 3),
      ‖dslope (fun w ↦ Complex.log (hq q (invHq q w))) 0 α -
          (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k +
            ((2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) -
              (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q - 1))‖ ≤
        C * ‖α‖ ^ (2 ^ q) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  set dN : ℂ := (2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) - (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))
  have hdN_norm : ‖dN‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_two_zpow_le_one (by omega))
      (norm_two_zpow_le_one (by have := two_pow_add_one_le_two_pow hq2; omega))).trans_eq
      (by norm_num))
  let C₁ : ℝ := 2 * 16 ^ (2 ^ q + 1)
  let C₃ : ℝ := 4 + 2 * C₁ + 6144 * ((2 ^ q : ℕ) : ℝ)
  let C₄ : ℝ := 2 * (C₃ + 6) + 6
  refine ⟨C₄, by positivity, fun α hα ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hα
  have hα_s : ‖α‖ ≤ 1 / 262144 := hα.le.trans (by norm_num)
  have hα_half : ‖α‖ ≤ 1 / 2 := hα_s.trans (by norm_num)
  have hα_one : ‖α‖ ≤ 1 := hα_half.trans (by norm_num)
  let P_h : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (2 ^ q), z ^ k + (1 + dN) * z ^ (2 ^ q)
  have h_log_poly : ‖Complex.log (hq q (invHq q α)) -
      (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + dN * α ^ (2 ^ q))‖ ≤
      C₄ * ‖α‖ ^ (2 ^ q + 1) := by
    have hinv_le : ‖invHq q α‖ ≤ ‖α‖ := norm_invHq_le hq2 hα
    have hinv16 : ‖invHq q α‖ ≤ 1 / 16 := hinv_le.trans (hα_s.trans (by norm_num))
    have h_tri : ‖hq q (invHq q α) - (1 + 2 * invHq q α + 2 * (invHq q α) ^ (2 ^ q))‖ ≤
        4 * ‖α‖ ^ (2 ^ q + 1) :=
      (norm_hq_sub_trinomial_le hq2 hinv16).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hinv_le _) (by norm_num))
    have h_2inv : ‖(1 + 2 * invHq q α) -
        (∑ k ∈ Finset.range (2 ^ q), α ^ k +
          (1 - (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q))‖ ≤
        2 * C₁ * ‖α‖ ^ (2 ^ q + 1) := by
      have hsum1 : 1 + 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k =
          ∑ k ∈ Finset.range (2 ^ q), α ^ k := by
        have hIcc : 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k =
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), α ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hrange : Finset.range (2 ^ q) = insert 0 (Finset.Icc (1 : ℕ) (2 ^ q - 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, hrange, Finset.sum_insert (by simp), pow_zero]
      have h2pow : 2 * ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) =
          1 - (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ)) := by
        rw [mul_sub, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
          show (q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ) = 1 + ((q : ℤ) - ((2 ^ q : ℕ) : ℤ)) by ring,
          zpow_add₀ (by norm_num), zpow_one]
      rw [show (1 + 2 * invHq q α) - (∑ k ∈ Finset.range (2 ^ q), α ^ k +
          (1 - (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q)) =
          2 * (invHq q α - (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (1 / 2 : ℂ) * α ^ k +
            ((1 / 2 : ℂ) - (2 : ℂ) ^ ((q : ℤ) - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q))) by
          rw [← hsum1, ← h2pow]; ring, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      exact (mul_le_mul_of_nonneg_left (norm_invHq_sub_poly_le hq2 hα) zero_le_two).trans_eq
        (by dsimp only [C₁]; ring)
    have h_pow : ‖2 * (invHq q α) ^ (2 ^ q) - (2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q)‖ ≤
        (6144 * ((2 ^ q : ℕ) : ℝ)) * ‖α‖ ^ (2 ^ q + 1) := by
      have h2pow : (2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q) = 2 * (α / 2) ^ (2 ^ q) := by
        rw [div_pow, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]; ring
      have hhalf_le : ‖α / 2‖ ≤ ‖α‖ := by
        rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; linarith [norm_nonneg α]
      have hdiff := norm_pow_sub_pow_le hinv_le hhalf_le (2 ^ q)
      have hinv_half := norm_invHq_sub_half_le hq2 (hα_s.trans (by norm_num))
      rw [h2pow, ← mul_sub, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      calc
        2 * ‖(invHq q α) ^ (2 ^ q) - (α / 2) ^ (2 ^ q)‖
          ≤ 2 * (((2 ^ q : ℕ) : ℝ) * ‖α‖ ^ (2 ^ q - 1) * ‖invHq q α - α / 2‖) :=
            mul_le_mul_of_nonneg_left hdiff zero_le_two
        _ ≤ 2 * (((2 ^ q : ℕ) : ℝ) * ‖α‖ ^ (2 ^ q - 1) * (3072 * ‖α‖ ^ 2)) := by gcongr
        _ = (6144 * ((2 ^ q : ℕ) : ℝ)) * (‖α‖ ^ (2 ^ q - 1) * ‖α‖ ^ 2) := by ring
        _ = (6144 * ((2 ^ q : ℕ) : ℝ)) * ‖α‖ ^ (2 ^ q + 1) := by
            rw [← pow_add, show 2 ^ q - 1 + 2 = 2 ^ q + 1 by omega]
    have h_hq_Ph : ‖hq q (invHq q α) - P_h α‖ ≤ C₃ * ‖α‖ ^ (2 ^ q + 1) := by
      have hid : hq q (invHq q α) - P_h α =
          (hq q (invHq q α) - (1 + 2 * invHq q α + 2 * (invHq q α) ^ (2 ^ q))) +
            (((1 + 2 * invHq q α) - (∑ k ∈ Finset.range (2 ^ q), α ^ k +
              (1 - (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q))) +
              (2 * (invHq q α) ^ (2 ^ q) - (2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q))) := by
        dsimp only [P_h, dN]; ring
      have hsum_bd : 4 * ‖α‖ ^ (2 ^ q + 1) +
          (2 * C₁ * ‖α‖ ^ (2 ^ q + 1) + 6144 * ((2 ^ q : ℕ) : ℝ) * ‖α‖ ^ (2 ^ q + 1)) =
          C₃ * ‖α‖ ^ (2 ^ q + 1) := by dsimp only [C₃]; ring
      rw [hid]
      exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans (by linarith)
    let M_h : ℂ := (1 - α)⁻¹ * (1 + dN * α ^ (2 ^ q))
    have h1α_ne : 1 - α ≠ 0 := fun h0 ↦ by
      have : ‖α‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have h1α_ge : (1 / 2 : ℝ) ≤ ‖1 - α‖ := by
      have h := norm_sub_norm_le (1 : ℂ) α; rw [norm_one] at h; linarith
    have h_Ph_Mh : ‖P_h α - M_h‖ ≤ 6 * ‖α‖ ^ (2 ^ q + 1) := by
      have hgeom := mul_neg_geom_sum α (2 ^ q + 1)
      have hPh_eq : P_h α = ∑ k ∈ Finset.range (2 ^ q + 1), α ^ k + dN * α ^ (2 ^ q) := by
        dsimp only [P_h]; rw [Finset.sum_range_succ]; ring
      have hmul_eq : (P_h α - M_h) * (1 - α) = -(1 + dN) * α ^ (2 ^ q + 1) := by
        dsimp only [M_h]
        rw [hPh_eq, sub_mul, add_mul, mul_comm (∑ k ∈ Finset.range (2 ^ q + 1), α ^ k) (1 - α),
          hgeom, mul_comm ((1 - α)⁻¹ * (1 + dN * α ^ (2 ^ q))) (1 - α), ← mul_assoc,
          mul_inv_cancel₀ h1α_ne, one_mul, pow_succ]
        ring
      rw [eq_div_of_mul_eq h1α_ne hmul_eq, norm_div, norm_mul, norm_neg, norm_pow]
      have h1d : ‖1 + dN‖ ≤ 3 := (norm_add_le 1 dN).trans (by rw [norm_one]; linarith)
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1d (by positivity))
        (by norm_num) h1α_ge).trans_eq (by ring)
    have hM_near : ‖M_h - 1‖ ≤ 1 / 8 := by
      have hMeq : M_h - 1 = (α + dN * α ^ (2 ^ q)) / (1 - α) := by
        dsimp only [M_h]; field_simp [h1α_ne]; ring
      rw [hMeq, norm_div]
      have hpow_le : ‖α‖ ^ (2 ^ q) ≤ ‖α‖ := pow_le_of_le_one (norm_nonneg α) hα_one (by omega)
      have hnum : ‖α + dN * α ^ (2 ^ q)‖ ≤ 3 * ‖α‖ := by
        refine (norm_add_le α _).trans ?_; rw [norm_mul, norm_pow]
        have := mul_le_mul_of_nonneg_right hdN_norm (pow_nonneg (norm_nonneg α) (2 ^ q))
        linarith
      exact (div_le_div₀ (by positivity) hnum (by norm_num) h1α_ge).trans (by linarith)
    have hhq_near : ‖hq q (invHq q α) - 1‖ ≤ 1 / 8 := by
      have hmem := invHq_mem_ball hq2 (hα.trans (by norm_num))
      rw [Metric.mem_ball, dist_zero_right] at hmem
      exact ((norm_hq_sub_one_le_mul (by omega : 1 ≤ q) hmem.le).trans
        (mul_le_mul_of_nonneg_left hinv_le (by norm_num))).trans (by linarith)
    have hlog_lip : ‖Complex.log (hq q (invHq q α)) - Complex.log M_h‖ ≤
        2 * (C₃ + 6) * ‖α‖ ^ (2 ^ q + 1) := by
      have hdiff : ‖hq q (invHq q α) - M_h‖ ≤ (C₃ + 6) * ‖α‖ ^ (2 ^ q + 1) := by
        rw [show hq q (invHq q α) - M_h = (hq q (invHq q α) - P_h α) + (P_h α - M_h) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      exact (norm_log_sub_log_le hM_near hhq_near).trans (by linarith)
    have hdα_le : ‖dN * α ^ (2 ^ q)‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      have hpow : ‖α‖ ^ (2 ^ q) ≤ ‖α‖ := pow_le_of_le_one (norm_nonneg α) hα_one (by omega)
      exact (mul_le_mul hdN_norm hpow (by positivity) zero_le_two).trans (by linarith)
    have hlogM := norm_log_inv_one_sub_mul_one_add_sub_poly_le (2 ^ q) hα_half hdα_le
    have hsq : ‖dN * α ^ (2 ^ q)‖ ^ 2 ≤ 4 * ‖α‖ ^ (2 ^ q + 1) := by
      rw [norm_mul, norm_pow]
      have h1 : ‖dN‖ * ‖α‖ ^ (2 ^ q) ≤ 2 * ‖α‖ ^ (2 ^ q) :=
        mul_le_mul_of_nonneg_right hdN_norm (by positivity)
      calc
        (‖dN‖ * ‖α‖ ^ (2 ^ q)) ^ 2 ≤ (2 * ‖α‖ ^ (2 ^ q)) ^ 2 := by gcongr
        _ = 4 * ‖α‖ ^ (2 * 2 ^ q) := by rw [mul_pow, ← pow_mul]; ring_nf
        _ ≤ 4 * ‖α‖ ^ (2 ^ q + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg α) hα_one (by omega)) (by norm_num)
    have htri : ‖Complex.log (hq q (invHq q α)) -
        (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + dN * α ^ (2 ^ q))‖ ≤
        ‖Complex.log (hq q (invHq q α)) - Complex.log M_h‖ +
          ‖Complex.log M_h -
            (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) +
              dN * α ^ (2 ^ q))‖ := by
      rw [show Complex.log (hq q (invHq q α)) -
          (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + dN * α ^ (2 ^ q)) =
          (Complex.log (hq q (invHq q α)) - Complex.log M_h) +
            (Complex.log M_h -
              (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) +
                dN * α ^ (2 ^ q))) by ring]
      exact norm_add_le _ _
    have hsum_bd : 2 * (C₃ + 6) * ‖α‖ ^ (2 ^ q + 1) +
        (2 * ‖α‖ ^ (2 ^ q + 1) + 4 * ‖α‖ ^ (2 ^ q + 1)) = C₄ * ‖α‖ ^ (2 ^ q + 1) := by
      dsimp only [C₄]; ring
    exact htri.trans (by linarith)
  rcases eq_or_ne α 0 with rfl | hne
  · have hsum0 : ∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * (0 : ℂ) ^ k = 1 := by
      have hr : Finset.range (2 ^ q) = insert 0 (Finset.Icc (1 : ℕ) (2 ^ q - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), Finset.sum_eq_zero (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; simp [zero_pow (by omega : k ≠ 0)])]
      simp
    rw [dslope_same, (hasDerivAt_log_hq_invHq_zero hq2).deriv, hsum0,
      zero_pow (by omega : 2 ^ q - 1 ≠ 0), mul_zero, add_zero, sub_self, norm_zero]
    positivity
  · have hsum_pow : ∑ k ∈ Finset.range (2 ^ q), α⁻¹ * (((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1)) =
        ∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; field_simp [hne]
    have hN1 : α⁻¹ * (dN * α ^ (2 ^ q)) = dN * α ^ (2 ^ q - 1) := by
      conv_lhs => rw [show 2 ^ q = (2 ^ q - 1) + 1 by omega, pow_succ']
      field_simp [hne]
    have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hne
    rw [dslope_of_ne _ hne, slope_def_field, sub_zero, invHq_zero hq2, hq_zero, Complex.log_one,
      sub_zero, show Complex.log (hq q (invHq q α)) / α -
        (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k + dN * α ^ (2 ^ q - 1)) =
        α⁻¹ * (Complex.log (hq q (invHq q α)) -
          (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ (k + 1) + dN * α ^ (2 ^ q))) by
        rw [mul_sub, mul_add, Finset.mul_sum, hsum_pow, hN1, inv_mul_eq_div], norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left h_log_poly (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hpos.ne'])

private noncomputable def bPoly (q : ℕ) (α : ℂ) : ℂ :=
  1 - ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k * (k + 1) : ℕ) : ℂ)⁻¹ * α ^ k +
    ((2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹) *
      α ^ (2 ^ q - 1)

private lemma bPoly_analyticOnNhd (q : ℕ) :
    AnalyticOnNhd ℂ (bPoly q) (Metric.ball (0 : ℂ) ((1 / 64) ^ 3)) :=
  (analyticOnNhd_const.sub (Finset.analyticOnNhd_fun_sum _ fun k _ ↦
    analyticOnNhd_const.mul (analyticOnNhd_id.pow k))).add
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow (2 ^ q - 1)))

private lemma norm_bq_sub_bPoly_le {q : ℕ} (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Metric.ball (0 : ℂ) ((1 / 64) ^ 3),
      ‖bq q α - bPoly q α‖ ≤ C * ‖α‖ ^ (2 ^ q) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  obtain ⟨C₂, hC₂, hbd₂⟩ := norm_log_two_mul_dslope_sub_poly_le hq2
  obtain ⟨C₄, hC₄, hbd₄⟩ := norm_dslope_log_hq_invHq_sub_poly_le hq2
  refine ⟨C₄ + C₂, add_nonneg hC₄ hC₂, fun α hα ↦ ?_⟩
  have hid :
      (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k +
        ((2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) -
          (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q - 1)) -
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k -
        (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q - 1)) = bPoly q α := by
    have hsplit1 : ∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k =
        1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k +
          ((2 ^ q : ℕ) : ℂ)⁻¹ * α ^ (2 ^ q - 1) := by
      have hr : Finset.range (2 ^ q) =
          insert 0 (insert (2 ^ q - 1) (Finset.Icc (1 : ℕ) (2 ^ q - 2))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        show (2 ^ q - 1 + 1 : ℕ) = 2 ^ q by omega]
      simp [pow_zero]; ring
    have hsplit2 : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k =
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), (k : ℂ)⁻¹ * α ^ k +
          ((2 ^ q - 1 : ℕ) : ℂ)⁻¹ * α ^ (2 ^ q - 1) := by
      have hr : Finset.Icc (1 : ℕ) (2 ^ q - 1) =
          insert (2 ^ q - 1) (Finset.Icc (1 : ℕ) (2 ^ q - 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hr, Finset.sum_insert (by simp; omega)]; ring
    have hsub_sum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k -
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), (k : ℂ)⁻¹ * α ^ k =
        -∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k * (k + 1) : ℕ) : ℂ)⁻¹ * α ^ k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk10 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk0, hk10]; ring
    have hN0 : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN10 : ((2 ^ q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinvN : ((2 ^ q : ℕ) : ℂ)⁻¹ - ((2 ^ q - 1 : ℕ) : ℂ)⁻¹ =
        -((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹ := by
      have hN1' : ((2 ^ q : ℕ) : ℂ) - 1 = ((2 ^ q - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ q), Nat.cast_one]
      rw [Nat.cast_mul, ← hN1']
      have hsub0 : ((2 ^ q : ℕ) : ℂ) - 1 ≠ 0 := hN1'.symm ▸ hN10
      field_simp [hN0, hsub0]; ring
    have hzpow : (2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) = (2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) := by
      congr 1; omega
    dsimp only [bPoly]
    rw [hsplit1, hsplit2]
    linear_combination hsub_sum + α ^ (2 ^ q - 1) * (hinvN + hzpow)
  have hdiff : bq q α - bPoly q α =
      (dslope (fun w ↦ Complex.log (hq q (invHq q w))) 0 α -
        (∑ k ∈ Finset.range (2 ^ q), ((k + 1 : ℕ) : ℂ)⁻¹ * α ^ k +
          ((2 : ℂ) ^ (1 - ((2 ^ q : ℕ) : ℤ)) -
            (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ))) * α ^ (2 ^ q - 1))) -
      (Complex.log (2 * dslope (invHq q) 0 α) -
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 1), (k : ℂ)⁻¹ * α ^ k -
          (2 : ℂ) ^ ((q : ℤ) + 1 - ((2 ^ q : ℕ) : ℤ)) * α ^ (2 ^ q - 1))) := by
    rw [bq_def, ← hid]; ring
  rw [hdiff]
  exact (norm_sub_le _ _).trans (by linarith [hbd₄ α hα, hbd₂ α hα])

private lemma iteratedDeriv_finset_sum_zero {ι : Type*} {k : ℕ}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, ContDiffAt ℂ k (f i) 0) :
    iteratedDeriv k (fun z ↦ ∑ i ∈ s, f i z) 0 = ∑ i ∈ s, iteratedDeriv k (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun, iteratedDeriv_add (hf a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma iteratedDeriv_bPoly_zero {q k : ℕ} (hq2 : 2 ≤ q) (hk : k < 2 ^ q) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (bPoly q) 0 =
      if k = 0 then 1
      else if k ≤ 2 ^ q - 2 then -((k * (k + 1) : ℕ) : ℂ)⁻¹
      else (2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹ := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hb_eq : bPoly q = fun z : ℂ ↦
      (1 : ℂ) * z ^ 0 +
        (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), (-((j * (j + 1) : ℕ) : ℂ)⁻¹) * z ^ j) +
        ((2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹) *
          z ^ (2 ^ q - 1) := by
    ext z; dsimp only [bPoly]; simp_rw [pow_zero, mul_one, neg_mul]
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  have h1 : ContDiffAt ℂ k (fun z : ℂ ↦ (1 : ℂ) * z ^ 0) 0 := by fun_prop
  have h2 : ContDiffAt ℂ k (fun z : ℂ ↦ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2),
      (-((j * (j + 1) : ℕ) : ℂ)⁻¹) * z ^ j) 0 := ContDiffAt.sum fun _ _ ↦ by fun_prop
  have h3 : ContDiffAt ℂ k (fun z : ℂ ↦
      ((2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹) *
        z ^ (2 ^ q - 1)) 0 := by fun_prop
  rw [hb_eq, iteratedDeriv_fun_add (h1.add h2) h3, iteratedDeriv_fun_add h1 h2,
    iteratedDeriv_finset_sum_zero _ _ (fun _ _ ↦ by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
    apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
  have hk0_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rcases eq_or_ne k 0 with rfl | hk0
  · have hsum0 : ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2),
        -((x * (x + 1) : ℕ) : ℂ)⁻¹ * (if (0 : ℕ) = x then (x.factorial : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_Icc] at hx; rw [ite_eq_right (by omega : (0 : ℕ) ≠ x), mul_zero]
    rw [hsum0, ite_eq_left rfl, ite_eq_right (by omega : (0 : ℕ) ≠ 2 ^ q - 1)]
    simp
  · rw [ite_eq_right hk0, ite_eq_right hk0]
    by_cases hk2 : k ≤ 2 ^ q - 2
    · have hsum_k : ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2),
          -((x * (x + 1) : ℕ) : ℂ)⁻¹ * (if k = x then (x.factorial : ℂ) else 0) =
          -((k * (k + 1) : ℕ) : ℂ)⁻¹ * (k.factorial : ℂ) := by
        have hmem : k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2) := Finset.mem_Icc.mpr ⟨by omega, hk2⟩
        rw [Finset.sum_eq_single k (fun x _ hxk ↦ by rw [ite_eq_right hxk.symm, mul_zero])
          (fun h ↦ absurd hmem h), ite_eq_left rfl]
      rw [ite_eq_left hk2, hsum_k, ite_eq_right (by omega : k ≠ 2 ^ q - 1)]
      simp only [mul_zero, zero_add, add_zero]
      rw [mul_left_comm, inv_mul_cancel₀ hk0_fac, mul_one]
    · obtain rfl : k = 2 ^ q - 1 := by omega
      have hsum0 : ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2),
          -((x * (x + 1) : ℕ) : ℂ)⁻¹ * (if 2 ^ q - 1 = x then (x.factorial : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_Icc] at hx; rw [ite_eq_right (by omega : 2 ^ q - 1 ≠ x), mul_zero]
      rw [ite_eq_right (by omega : ¬(2 ^ q - 1 ≤ 2 ^ q - 2)), hsum0, ite_eq_left rfl]
      simp only [mul_zero, zero_add, add_zero]
      rw [mul_left_comm, inv_mul_cancel₀ hk0_fac, mul_one]

private lemma coe_bCoeff_lt_two_pow {q k : ℕ} (hq2 : 2 ≤ q) (hk : k < 2 ^ q) :
    (bCoeff q k : ℂ) =
      if k = 0 then 1
      else if k ≤ 2 ^ q - 2 then -((k * (k + 1) : ℕ) : ℂ)⁻¹
      else (2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹ := by
  obtain ⟨C, hC0, hbd⟩ := norm_bq_sub_bPoly_le hq2
  have hderiv := iteratedDeriv_eq_of_norm_sub_le_pow (by positivity : (0 : ℝ) < (1 / 64) ^ 3)
    (bq_analyticOnNhd hq2) (bPoly_analyticOnNhd q)
    ⟨C, hC0, (1 / 64 : ℝ) ^ 3 / 2, ⟨by positivity, by norm_num⟩, fun z hz ↦
      hbd z (Metric.ball_subset_ball (by norm_num) hz)⟩ k hk
  rw [coe_bCoeff_eq hq2 k, hderiv]
  exact iteratedDeriv_bPoly_zero hq2 hk

/-- Constant coefficient `bCoeff q 0 = 1` for `2 ≤ q`. -/
@[simp, grind =]
theorem bCoeff_zero {q : ℕ} (hq2 : 2 ≤ q) : bCoeff q 0 = 1 := by
  rw [bCoeff_def, iteratedDeriv_zero, bq_zero hq2, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, Complex.one_re]

/-- Exact Taylor coefficients `bCoeff q k = -(k * (k + 1))⁻¹` for `1 ≤ k ≤ 2 ^ q - 2`
(`thm:3.4`). -/
theorem bCoeff_eq_neg_inv_mul {q k : ℕ} (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ q - 2) :
    bCoeff q k = -((k * (k + 1) : ℕ) : ℝ)⁻¹ := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hc := coe_bCoeff_lt_two_pow hq2 (by omega : k < 2 ^ q)
  rw [ite_eq_right (by omega), ite_eq_left hk2] at hc
  exact Complex.ofReal_inj.mp (by simpa using hc)

/-- Exact `(2 ^ q - 1)`-th Taylor coefficient of `b_q` (`thm:3.4`):
`b_{2^q - 1, q} = 2^{-(2^q - 1)} - (2^q (2^q - 1))⁻¹`. -/
theorem bCoeff_two_pow_sub_one {q : ℕ} (hq2 : 2 ≤ q) :
    bCoeff q (2 ^ q - 1) =
      (2 : ℝ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℝ)⁻¹ := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hc := coe_bCoeff_lt_two_pow hq2 (by omega : 2 ^ q - 1 < 2 ^ q)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hc
  exact Complex.ofReal_inj.mp (by simpa using hc)

/-- Exact Taylor expansion of `bq q α` up to order `2 ^ q - 1` (`thm:3.4`). -/
theorem bq_eq_expansion {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < (1 / 64 : ℝ) ^ 3) :
    bq q α =
      1 - ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k * (k + 1) : ℕ) : ℂ)⁻¹ * α ^ k +
        ((2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹) *
          α ^ (2 ^ q - 1) +
        ∑' k : ℕ, (bCoeff q (k + 2 ^ q) : ℂ) * α ^ (k + 2 ^ q) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hs := hasSum_bCoeff_mul_pow_bq hq2 hα
  have hsplit := hs.summable.sum_add_tsum_nat_add (2 ^ q)
  rw [hs.tsum_eq] at hsplit
  rw [← hsplit]; congr 1
  have hr : Finset.range (2 ^ q) =
      insert 0 (insert (2 ^ q - 1) (Finset.Icc (1 : ℕ) (2 ^ q - 2))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    bCoeff_zero hq2, Complex.ofReal_one, pow_zero, mul_one]
  have h2pow : (bCoeff q (2 ^ q - 1) : ℂ) =
      (2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) - ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹ := by
    rw [bCoeff_two_pow_sub_one hq2]; push_cast; rfl
  have hIcc : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), (bCoeff q k : ℂ) * α ^ k =
      -∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k * (k + 1) : ℕ) : ℂ)⁻¹ * α ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [bCoeff_eq_neg_inv_mul hq2 hk.1 hk.2]; push_cast; ring
  rw [h2pow, hIcc]; ring

end ExactTaylorExpansion

/-! ### 4. Stabilization for Large $q$, Uniform Cauchy Bounds, and Truncation Estimates -/

section RemarksAndBounds

/-- Explicit form of `bCoeff q k` for `1 ≤ K < q` and `k ≤ 2 ^ K - 1` (Remark 2). -/
theorem bCoeff_eq_of_lt {q K k : ℕ} (hK : 1 ≤ K) (hKq : K < q) (hk : k ≤ 2 ^ K - 1) :
    bCoeff q k = if k = 0 then 1 else -((k * (k + 1) : ℕ) : ℝ)⁻¹ := by
  have hq2 : 2 ≤ q := by omega
  have h2K : 2 ^ (K + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hKq
  have h2K' : 2 ^ K ≤ 2 ^ q / 2 := by rw [pow_succ'] at h2K; omega
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hk_le : k ≤ 2 ^ q - 2 := by
    have h2K1 : 2 ≤ 2 ^ K :=
      (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hK)
    omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [bCoeff_zero hq2]
  · rw [ite_eq_right hk0]
    exact bCoeff_eq_neg_inv_mul hq2 (Nat.pos_of_ne_zero hk0) hk_le

/-- Stabilization of the first `2 ^ K - 1` coefficients of `b_q` for `q > K` (Remark 2):
for any `K > 0`, `q₁ q₂ ≥ 2` with `K < q₁` and `K < q₂`, and `k : ℕ` with `k < 2 ^ K - 1`,
`bCoeff q₁ k = bCoeff q₂ k`. -/
theorem bCoeff_indep_of_gt {K : ℝ} (_hK : 0 < K) {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (hKq₁ : K < (q₁ : ℝ)) (hKq₂ : K < (q₂ : ℝ)) {k : ℕ} (hk : (k : ℝ) < (2 : ℝ) ^ K - 1) :
    bCoeff q₁ k = bCoeff q₂ k := by
  have hk_lt_nat : ∀ {q : ℕ}, 2 ≤ q → K < (q : ℝ) → k ≤ 2 ^ q - 2 := fun {q} hq hKq ↦ by
    have hpow_lt : (2 : ℝ) ^ K < (2 : ℝ) ^ (q : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hKq
    have hpow_nat : (2 : ℝ) ^ (q : ℝ) = ((2 ^ q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_cast
    have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have hlt_real : (k : ℝ) < ((2 ^ q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2q, Nat.cast_one]; linarith [hpow_lt, hpow_nat]
    exact Nat.lt_succ_iff.mp (by have := Nat.cast_lt.mp hlt_real; omega)
  have hk1 := hk_lt_nat hq₁ hKq₁
  have hk2 := hk_lt_nat hq₂ hKq₂
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [bCoeff_zero hq₁, bCoeff_zero hq₂]
  · rw [bCoeff_eq_neg_inv_mul hq₁ (Nat.pos_of_ne_zero hk0) hk1,
      bCoeff_eq_neg_inv_mul hq₂ (Nat.pos_of_ne_zero hk0) hk2]

/-- Uniform Cauchy coefficient bound on `bCoeff q k`:
`|bCoeff q k| ≤ 4 * ((1 / 64) ^ 3 / 2)⁻¹ ^ k` for every `q ≥ 2` and `k : ℕ`. -/
theorem abs_bCoeff_le {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ) :
    |bCoeff q k| ≤ 4 * ((1 / 64 : ℝ) ^ 3 / 2)⁻¹ ^ k := by
  have hcauchy := Complex.norm_inv_factorial_mul_iteratedDeriv_le (h := bq q) (c := (0 : ℂ))
    (r := (1 / 64 : ℝ) ^ 3 / 2) (R := (1 / 64 : ℝ) ^ 3) (M := 4) k
    (by positivity) (by norm_num) (bq_analyticOnNhd hq2) fun z hz ↦ by
      have hzn : ‖z‖ = (1 / 64 : ℝ) ^ 3 / 2 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact norm_bq_le hq2 (by linarith)
  rw [← coe_bCoeff_eq hq2 k, Complex.norm_real, Real.norm_eq_abs] at hcauchy
  exact hcauchy

/-- Uniform existential Cauchy coefficient bound on `bCoeff q k` independent of `q ≥ 2`. -/
theorem exists_uniform_abs_bCoeff_le :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ {q : ℕ}, 2 ≤ q → ∀ k : ℕ,
      |bCoeff q k| ≤ M₀ * ((1 / 64 : ℝ) ^ 3 / 2)⁻¹ ^ k :=
  ⟨4, by norm_num, fun hq2 k ↦ abs_bCoeff_le hq2 k⟩

/-- Equivalence of the small-scale regimes `n * (n / d) ^ (K + 1) ≤ 1` and
`n ≤ d ^ ((K + 1) / (K + 2))` for `1 ≤ d`, `1 ≤ n`, and `0 < K` (Remark 3). -/
theorem nat_le_rpow_iff_mul_rpow_le_one {d n : ℕ} {K : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hK : 0 < K) :
    (n : ℝ) * ((n : ℝ) / d) ^ (K + 1) ≤ 1 ↔ (n : ℝ) ≤ (d : ℝ) ^ ((K + 1) / (K + 2)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hK2 : 0 < K + 2 := by linarith
  have hdiv_pow : ((n : ℝ) / d) ^ (K + 1) = (n : ℝ) ^ (K + 1) / (d : ℝ) ^ (K + 1) :=
    Real.div_rpow hn0.le hd0.le (K + 1)
  have hadd_pow : (n : ℝ) * (n : ℝ) ^ (K + 1) = (n : ℝ) ^ (K + 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; ring_nf
  have h1 : (n : ℝ) * ((n : ℝ) / d) ^ (K + 1) ≤ 1 ↔ (n : ℝ) ^ (K + 2) ≤ (d : ℝ) ^ (K + 1) := by
    rw [hdiv_pow, mul_div_assoc', hadd_pow, div_le_one (Real.rpow_pos_of_pos hd0 _)]
  have h2 : (n : ℝ) ^ (K + 2) ≤ (d : ℝ) ^ (K + 1) ↔ (n : ℝ) ≤ (d : ℝ) ^ ((K + 1) / (K + 2)) := by
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hn0.le (K + 2))
      (Real.rpow_nonneg hd0.le (K + 1)) (inv_pos.mpr hK2),
      ← Real.rpow_mul hn0.le, ← Real.rpow_mul hd0.le, mul_inv_cancel₀ hK2.ne', Real.rpow_one,
      ← div_eq_mul_inv]
  exact h1.trans h2

/-- Uniform truncation error bound for `b_q(n / d)` at order `K` in the regime
`n * (n / d) ^ (K + 1) ≤ 1` and `n / d ≤ (1 / 64) ^ 3 / 4` (Remark 3). -/
theorem bq_truncation_error_le (K : ℕ) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {q d n : ℕ}, 2 ≤ q → 1 ≤ d → 1 ≤ n →
        (n : ℝ) / d ≤ (1 / 64 : ℝ) ^ 3 / 4 →
        (n : ℝ) * ((n : ℝ) / d) ^ (K + 1) ≤ 1 →
        |(n : ℝ) * (bq q (((n : ℝ) / d : ℝ) : ℂ)).re -
          (n : ℝ) * ∑ k ∈ Finset.range (K + 1), bCoeff q k * ((n : ℝ) / d) ^ k| ≤ C_K := by
  let R : ℝ := (1 / 64 : ℝ) ^ 3 / 2
  refine ⟨8 * R⁻¹ ^ (K + 1), by positivity, fun {q d n} hq2 hd hn hα_le hscale ↦ ?_⟩
  set α : ℝ := (n : ℝ) / d
  have hα0 : 0 ≤ α := by positivity
  have hα_s : α ≤ 1 / 1048576 := hα_le.trans (by norm_num)
  have hαc : ‖(α : ℂ)‖ < (1 / 64 : ℝ) ^ 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hα0]; exact hα_le.trans_lt (by norm_num)
  have hs_real : HasSum (fun k : ℕ ↦ bCoeff q k * α ^ k) (bq q (α : ℂ)).re :=
    (Complex.reCLM.hasSum (hasSum_bCoeff_mul_pow_bq hq2 hαc)).congr_fun fun k ↦ by
      rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsplit := hs_real.summable.sum_add_tsum_nat_add (K + 1)
  rw [hs_real.tsum_eq] at hsplit
  have htail_eq : (n : ℝ) * (bq q (α : ℂ)).re -
      (n : ℝ) * ∑ k ∈ Finset.range (K + 1), bCoeff q k * α ^ k =
      (n : ℝ) * ∑' j : ℕ, bCoeff q (j + (K + 1)) * α ^ (j + (K + 1)) := by
    rw [← hsplit]; ring
  have hR_eq : R = 1 / 524288 := by dsimp only [R]; norm_num
  have hRα_lt : R⁻¹ * α ≤ 1 / 2 := by rw [hR_eq]; linarith
  have htsum_abs : |∑' j : ℕ, bCoeff q (j + (K + 1)) * α ^ (j + (K + 1))| ≤
      (4 * (R⁻¹ * α) ^ (K + 1)) / (1 - R⁻¹ * α) := by
    simpa only [Real.norm_eq_abs] using norm_tsum_geom_le
      (fun j : ℕ ↦ bCoeff q (j + (K + 1)) * α ^ (j + (K + 1)))
      (4 * (R⁻¹ * α) ^ (K + 1)) (R⁻¹ * α) (by positivity) (by positivity) (by linarith) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
        exact (mul_le_mul_of_nonneg_right (abs_bCoeff_le hq2 _) (pow_nonneg hα0 _)).trans_eq
          (by rw [mul_pow, mul_pow, pow_add]; ring)
  have htsum_le : |∑' j : ℕ, bCoeff q (j + (K + 1)) * α ^ (j + (K + 1))| ≤
      8 * R⁻¹ ^ (K + 1) * α ^ (K + 1) :=
    htsum_abs.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith : (1 / 2 : ℝ) ≤ 1 - R⁻¹ * α)).trans_eq (by rw [mul_pow]; ring))
  rw [htail_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) * |∑' j : ℕ, bCoeff q (j + (K + 1)) * α ^ (j + (K + 1))|
      ≤ (n : ℝ) * (8 * R⁻¹ ^ (K + 1) * α ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg n)
    _ = 8 * R⁻¹ ^ (K + 1) * ((n : ℝ) * α ^ (K + 1)) := by ring
    _ ≤ 8 * R⁻¹ ^ (K + 1) * 1 := by gcongr
    _ = 8 * R⁻¹ ^ (K + 1) := mul_one _

end RemarksAndBounds

end Papers.arxiv_2608_28249
