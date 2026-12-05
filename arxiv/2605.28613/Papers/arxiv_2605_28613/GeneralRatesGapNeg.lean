module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.GeneralRatesGap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Negativity of `gapH` at `x_mid` for `N ≥ 4` (`arXiv:2605.28613`)

Proves `gapH N xm + 1 / (29 * xc * xm) < 0` uniformly for all `N ≥ 4`, by splitting `N ≥ 14`
into four analytic asymptotic bounds (`gapH_ge14_termA`, `gapH_ge14_termBC`, `gapH_ge14_termC2`,
`gapH_ge14_termErr`) and checking `4 ≤ N ≤ 13` via rational interval enclosures (`gapH_fin`).
-/

public section

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 1. Exact Expansion at `x_mid` and Finite-`N` Interval Check -/

private theorem gapH_at_xmid_eq (N : ℕ) (hN : 4 ≤ N) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
    let c := cConst N
    gapH N xm + 1 / (29 * xc * xm) =
      (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc ^ 2 - xm ^ N) +
        (11 / 10 : ℝ) * c * Real.log (xm ^ N * (1 - c) / (c * (1 - xm ^ N))) -
        Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) + 1 / (29 * xc * xm) := by
  intro xc xm c
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hc₀ : 0 < c := cConst_pos (by omega)
  have hc₁ : c < 1 := cConst_lt_one (by omega)
  have hxcN : xc ^ N = c := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxm_pow : xm ^ (2 * N - 2) = c := xmid_pow_eq hN
  have hxc_sub : 1 / xc ^ (N - 2) = xc ^ 2 / c := by
    have hp : xc ^ (N - 2) * xc ^ 2 = c := by rw [← pow_add, show N - 2 + 2 = N by omega, hxcN]
    rw [div_eq_div_iff (pow_pos (Real.rpow_pos_of_pos hc₀ _) _).ne' hc₀.ne', one_mul, mul_comm, hp]
  have hxm_sub : 1 / xm ^ (N - 2) = xm ^ N / c := by
    have hp : xm ^ (N - 2) * xm ^ N = c := by
      rw [← pow_add, show N - 2 + N = 2 * N - 2 by omega, hxm_pow]
    rw [div_eq_div_iff (pow_pos (Real.rpow_pos_of_pos hc₀ _) _).ne' hc₀.ne', one_mul, mul_comm, hp]
  have hxm1 : xm < 1 := Real.rpow_lt_one hc₀.le hc₁ (div_pos one_pos (by linarith))
  have hxmN₀ : 0 < xm ^ N := pow_pos (Real.rpow_pos_of_pos hc₀ _) N
  have hxmN1 : xm ^ N < 1 := pow_lt_one₀ (Real.rpow_nonneg hc₀.le _) hxm1 (by omega)
  have hdiv_log : Real.log (xm ^ N / (1 - xm ^ N)) - Real.log (xc ^ N / (1 - xc ^ N)) =
      Real.log (xm ^ N * (1 - c) / (c * (1 - xm ^ N))) := by
    rw [hxcN, ← Real.log_div (div_pos hxmN₀ (sub_pos.mpr hxmN1)).ne'
      (div_pos hc₀ (sub_pos.mpr hc₁)).ne']
    congr 1; field_simp [hc₀.ne', (sub_pos.mpr hxmN1).ne', (sub_pos.mpr hc₁).ne']
  rw [gapH_def]; dsimp only
  change (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
      Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) + 1 / (29 * xc * xm) = _
  rw [fHyb_def, fHyb_def]
  have hf_diff : (-1 / (((N : ℝ) - 2) * xm ^ (N - 2)) +
      (1 / (N : ℝ)) * Real.log (xm ^ N / (1 - xm ^ N))) -
      (-1 / (((N : ℝ) - 2) * xc ^ (N - 2)) +
        (1 / (N : ℝ)) * Real.log (xc ^ N / (1 - xc ^ N))) =
      (1 / (((N : ℝ) - 2) * c)) * (xc ^ 2 - xm ^ N) +
        (1 / (N : ℝ)) * Real.log (xm ^ N * (1 - c) / (c * (1 - xm ^ N))) := by
    rw [neg_div, ← one_div_mul_one_div, neg_div, ← one_div_mul_one_div, hxm_sub, hxc_sub,
      show (1 / (((N : ℝ) - 2) * c)) = (1 / ((N : ℝ) - 2)) * (1 / c) from
        (one_div_mul_one_div _ _).symm]
    linear_combination (1 / (N : ℝ)) * hdiv_log
  rw [hf_diff]; field_simp [hN2, hN0, hc₀.ne']

private theorem gapH_fin {N : ℕ} (hN : 4 ≤ N) (xc_lo xc_hi xm_lo y_lo y_hi : ℝ)
    (hchk :
      let c := cConst N
      let A := y_hi * (1 - c) / (c * (1 - y_hi))
      let q1 := (A - 1) / (A + 1)
      let B := (N : ℝ) * (1 - xc_hi) / (1 - y_lo)
      let q2 := (B - 1) / (B + 1)
      0 < xc_lo ∧ xc_lo ≤ xc_hi ∧ xc_hi < 1 ∧ xc_lo ^ N ≤ c ∧ c ≤ xc_hi ^ N ∧
        0 < xm_lo ∧ xm_lo ^ (2 * N - 2) ≤ c ∧
        0 < y_lo ∧ y_lo ≤ y_hi ∧ y_hi < 1 ∧
        y_lo ^ (2 * N - 2) ≤ c ^ N ∧ c ^ N ≤ y_hi ^ (2 * N - 2) ∧
        1 ≤ A ∧ q1 ≤ 1 / 2 ∧ 1 ≤ B ∧
        (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc_hi ^ 2 - y_lo) +
          (11 / 10 : ℝ) * c * (2 * (q1 + q1 ^ 3 / 3 + q1 ^ 5 / 5 + q1 ^ 7 / (7 * (3 / 4)))) -
          2 * (q2 + q2 ^ 3 / 3 + q2 ^ 5 / 5) + 1 / (29 * xc_lo * xm_lo) < 0) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
    gapH N xm + 1 / (29 * xc * xm) < 0 := by
  intro xc xm
  obtain ⟨hxc_lo0, hxc_lh, hxc_hi1, hxc_lo, hxc_hi, hxm_lo0, hxm_lo, hy_lo0, hy_lh, hy_hi1,
    hy_lo, hy_hi, hq1_nn, hq1_half, hq2_nn, hfinal⟩ := hchk
  have hc₀ : 0 < cConst N := cConst_pos (by omega)
  have hc₁ : cConst N < 1 := cConst_lt_one (by omega)
  have h1c : 0 ≤ 1 - cConst N := sub_nonneg.mpr hc₁.le
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxm₀ : 0 < xm := Real.rpow_pos_of_pos hc₀ _
  have hxcN : xc ^ N = cConst N := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxm_pow : xm ^ (2 * N - 2) = cConst N := xmid_pow_eq hN
  have hxmN_pow : (xm ^ N) ^ (2 * N - 2) = (cConst N) ^ N := by
    rw [← pow_mul, mul_comm N (2 * N - 2), pow_mul, hxm_pow]
  have hxc_ge : xc_lo ≤ xc := le_of_pow_le (N := N) (by omega) hxc₀.le (by rwa [hxcN])
  have hxc_le : xc ≤ xc_hi := le_of_pow_le (N := N) (by omega) (by linarith) (by rwa [hxcN])
  have hxm_ge : xm_lo ≤ xm := le_of_pow_le (N := 2 * N - 2) (by omega) hxm₀.le (by rwa [hxm_pow])
  have hy_ge : y_lo ≤ xm ^ N :=
    le_of_pow_le (N := 2 * N - 2) (by omega) (pow_nonneg hxm₀.le _) (by rwa [hxmN_pow])
  have hy_le : xm ^ N ≤ y_hi :=
    le_of_pow_le (N := 2 * N - 2) (by omega) (by linarith) (by rwa [hxmN_pow])
  have hxmN1 : xm ^ N < 1 := lt_of_le_of_lt hy_le hy_hi1
  have hxmN0 : 0 < xm ^ N := lt_of_lt_of_le hy_lo0 hy_ge
  set c := cConst N
  set A := y_hi * (1 - c) / (c * (1 - y_hi)); set q1 := (A - 1) / (A + 1)
  set B := (N : ℝ) * (1 - xc_hi) / (1 - y_lo); set q2 := (B - 1) / (B + 1)
  have hA_eq : (1 + q1) / (1 - q1) = A := by
    dsimp only [q1]; field_simp [(by linarith : 0 < A + 1)]; ring
  have hB_eq : (1 + q2) / (1 - q2) = B := by
    dsimp only [q2]; field_simp [(by linarith : 0 < B + 1)]; ring
  have hlog1 : Real.log (xm ^ N * (1 - c) / (c * (1 - xm ^ N))) ≤
      2 * (q1 + q1 ^ 3 / 3 + q1 ^ 5 / 5 + q1 ^ 7 / (7 * (3 / 4))) := by
    have h1 : xm ^ N * (1 - c) / (c * (1 - xm ^ N)) ≤ A :=
      div_le_div₀ (mul_nonneg (by linarith : 0 ≤ y_hi) h1c) (mul_le_mul_of_nonneg_right hy_le h1c)
        (mul_pos hc₀ (sub_pos.mpr hy_hi1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hy_le 1) hc₀.le)
    have h3 := (log_one_add_div_one_sub_bounds (div_nonneg (sub_nonneg.mpr hq1_nn) (by linarith))
      hq1_half (by norm_num)).2
    rw [hA_eq, show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num] at h3
    exact le_trans (Real.log_le_log (div_pos (mul_pos hxmN0 (sub_pos.mpr hc₁))
      (mul_pos hc₀ (sub_pos.mpr hxmN1))) h1) h3
  have hlog2 : 2 * (q2 + q2 ^ 3 / 3 + q2 ^ 5 / 5) ≤
      Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) := by
    have h1 : B ≤ (N : ℝ) * (1 - xc) / (1 - xm ^ N) :=
      div_le_div₀ (mul_nonneg (by positivity) (by linarith))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hxc_le 1) (by positivity))
        (sub_pos.mpr hxmN1) (sub_le_sub_left hy_ge 1)
    have hq2_lt1 : q2 < 1 := by dsimp only [q2]; rw [div_lt_one (by linarith)]; linarith
    have h3 := (log_one_add_div_one_sub_bounds (div_nonneg (sub_nonneg.mpr hq2_nn) (by linarith))
      le_rfl hq2_lt1).1
    rw [hB_eq] at h3
    exact le_trans h3 (Real.log_le_log (by linarith) h1)
  have hN_nonneg : 0 ≤ (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) :=
    mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
  have herr_le : 1 / (29 * xc * xm) ≤ 1 / (29 * xc_lo * xm_lo) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul hxc_ge hxm_ge hxm_lo0.le hxc₀.le])
  have hpow2 : xc ^ 2 - xm ^ N ≤ xc_hi ^ 2 - y_lo := by
    have := pow_le_pow_left₀ hxc₀.le hxc_le 2; linarith
  have hmulA := mul_le_mul_of_nonneg_left hpow2 hN_nonneg
  have hmulB := mul_le_mul_of_nonneg_left hlog1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) hc₀.le)
  have hmulA' : (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc ^ 2 - xm ^ N) ≤
      (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc_hi ^ 2 - y_lo) := by
    linarith only [hmulA]
  have hmulB' : (11 / 10 : ℝ) * cConst N * Real.log (xm ^ N * (1 - cConst N) /
      (cConst N * (1 - xm ^ N))) ≤
      (11 / 10 : ℝ) * cConst N *
        (2 * (q1 + q1 ^ 3 / 3 + q1 ^ 5 / 5 + q1 ^ 7 / (7 * (3 / 4)))) := by
    dsimp only [c] at hmulB; exact hmulB
  have hlog2' : -(Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N))) ≤
      -(2 * (q2 + q2 ^ 3 / 3 + q2 ^ 5 / 5)) := by linarith only [hlog2]
  rw [gapH_at_xmid_eq N hN]
  dsimp only [c] at hfinal
  linarith only [hmulA', hmulB', hlog2', herr_le, hfinal]

/-! ### 2. Asymptotic Term Bounds for `N ≥ 14` -/

private lemma ge14_cConst_eq {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    cConst N = 1 / (2 * (1 + s)) ∧ 0 < s ∧ s ≤ 1 / 26 ∧
      1 / (N : ℝ) = 2 * s / (1 + 2 * s) ∧ 1 / (N : ℝ) ≤ 2 * s := by
  intro s
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2N1_ne : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
  have h2N2_pos : 0 < 2 * (N : ℝ) - 2 := by linarith
  have hs₀ : 0 < s := by dsimp only [s]; positivity
  have hs_ub : s ≤ 1 / 26 := by
    dsimp only [s]; rw [div_le_div_iff₀ h2N2_pos (by norm_num)]; linarith
  have hs_id : (2 * (N : ℝ) - 2) * s = 1 := by
    dsimp only [s]; rw [mul_one_div_cancel h2N2_pos.ne']
  have hc_eq : cConst N = 1 / (2 * (1 + s)) := by
    rw [cConst_def, div_eq_div_iff h2N1_ne (by positivity : 2 * (1 + s) ≠ 0)]
    linear_combination hs_id
  have hu_eq : 1 / (N : ℝ) = 2 * s / (1 + 2 * s) := by
    rw [div_eq_div_iff hN0 (by positivity : 1 + 2 * s ≠ 0)]
    linear_combination -hs_id
  exact ⟨hc_eq, hs₀, hs_ub, hu_eq, by rw [hu_eq]; exact div_le_self (by positivity) (by linarith)⟩

private lemma ge14_exp_bounds {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    let t := Real.log (1 / cConst N)
    let δ := s * Real.log 2 + (1 / 2 + s) * Real.log (1 + s)
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ s
    t = Real.log 2 + Real.log (1 + s) ∧
      (51 / 52 : ℝ) * s ≤ Real.log (1 + s) ∧ Real.log (1 + s) ≤ s ∧
      69314718 / 100000000 < t ∧ t ≤ 69314719 / 100000000 + 1 / 26 ∧
      xc = Real.exp (-t * (1 / (N : ℝ))) ∧ xm = Real.exp (-t * s) ∧
      xm ^ N = (1 / Real.sqrt 2) * Real.exp (-δ) ∧
      (69314718 / 100000000 + 51 / 104) * s ≤ δ ∧
      δ ≤ (69314719 / 100000000 + 7 / 13) * s ∧
      (1 / Real.sqrt 2) * (1 - δ) ≤ xm ^ N := by
  intro s t δ xc xm
  obtain ⟨hc_eq, hs₀, hs_ub, _, _⟩ := ge14_cConst_eq hN
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N2_pos : 0 < 2 * (N : ℝ) - 2 := by linarith
  have hc_pos : 0 < cConst N := cConst_pos (by omega)
  have ht_eq : t = Real.log 2 + Real.log (1 + s) := by
    dsimp only [t]; rw [hc_eq, one_div_one_div, Real.log_mul two_ne_zero (by positivity)]
  have hlog1s_ub : Real.log (1 + s) ≤ s := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s)]
  have hlog1s_lb : (51 / 52 : ℝ) * s ≤ Real.log (1 + s) := by
    have := log_one_add_ge_sub_half_sq hs₀.le; nlinarith [mul_le_mul_of_nonneg_left hs_ub hs₀.le]
  have hln2_lo : 69314718 / 100000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  have ht_lo : 69314718 / 100000000 < t := by rw [ht_eq]; linarith
  have ht_hi : t ≤ 69314719 / 100000000 + 1 / 26 := by rw [ht_eq]; linarith
  have hxc_exp : xc = Real.exp (-t * (1 / (N : ℝ))) := by
    dsimp only [xc, t]
    rw [Real.rpow_def_of_pos hc_pos, Real.log_div one_ne_zero hc_pos.ne', Real.log_one, zero_sub]
    congr 1; ring
  have hxm_exp : xm = Real.exp (-t * s) := by
    dsimp only [xm, s, t]
    rw [Real.rpow_def_of_pos hc_pos, Real.log_div one_ne_zero hc_pos.ne', Real.log_one, zero_sub]
    congr 1; ring
  have hs_id : (2 * (N : ℝ) - 2) * s = 1 := by
    dsimp only [s]; rw [mul_one_div_cancel h2N2_pos.ne']
  have hNs : (N : ℝ) * s = 1 / 2 + s := by
    linear_combination (1 / 2 : ℝ) * hs_id
  have hxmN_exp : xm ^ N = (1 / Real.sqrt 2) * Real.exp (-δ) := by
    rw [hxm_exp, ← Real.exp_nat_mul]
    have hlog2 : (1 / Real.sqrt 2) = Real.exp (-(1 / 2 : ℝ) * Real.log 2) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le,
        Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [hlog2, ← Real.exp_add]; congr 1
    rw [show (N : ℝ) * (-t * s) = -t * ((N : ℝ) * s) by ring, hNs, ht_eq]; dsimp only [δ]; ring
  have hδ_lo : (69314718 / 100000000 + 51 / 104) * s ≤ δ := by
    dsimp only [δ]; nlinarith [hlog1s_lb]
  have hδ_ub : δ ≤ (69314719 / 100000000 + 7 / 13) * s := by
    dsimp only [δ]; nlinarith [hlog1s_ub, hln2_hi, hs_ub]
  have hxmN_lb : (1 / Real.sqrt 2) * (1 - δ) ≤ xm ^ N := by
    rw [hxmN_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-δ)]) (by positivity)
  exact ⟨ht_eq, hlog1s_lb, hlog1s_ub, ht_lo, ht_hi, hxc_exp, hxm_exp, hxmN_exp,
    hδ_lo, hδ_ub, hxmN_lb⟩

private theorem gapH_ge14_termA {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    let u := 1 / (N : ℝ)
    let xc := (cConst N) ^ u
    let xm := (cConst N) ^ s
    (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc ^ 2 - xm ^ N) ≤
      (11 / 10 : ℝ) * (1 - 1000000 / 1414214) +
        (11 / 10 : ℝ) * (4 * (1 - 1000000 / 1414214 - 69314718 / 100000000) +
          (7 / 6) * ((69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) +
            8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26))) * s := by
  intro s u xc xm
  obtain ⟨_, hs₀, hs_ub, hu_eq, hu_le_2s⟩ := ge14_cConst_eq hN
  obtain ⟨_, _, _, ht_lo, ht_hi, hxc_exp, _, _, _, hδ_ub, hxmN_lb⟩ := ge14_exp_bounds hN
  set t := Real.log (1 / cConst N)
  set δ := s * Real.log 2 + (1 / 2 + s) * Real.log (1 + s)
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hsq2_lo : 1414213 / 1000000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hsq2_hi : Real.sqrt 2 < 1414214 / 1000000 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hxc2_ub : xc ^ 2 ≤ 1 - 2 * t * u + 2 * (t * u) ^ 2 := by
    dsimp only [xc, u]
    rw [hxc_exp, ← Real.exp_nat_mul, show (2 : ℕ) * (-t * u) = -(2 * t * u) by push_cast; ring]
    linarith [exp_neg_le_quad (by positivity : 0 ≤ 2 * t * u)]
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have hs_id : (2 * (N : ℝ) - 2) * s = 1 := by
    dsimp only [s]; rw [mul_one_div_cancel (by linarith : 2 * (N : ℝ) - 2 ≠ 0)]
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN_sub_eq : (N : ℝ) / ((N : ℝ) - 2) = (1 + 2 * s) / (1 - 2 * s) := by
    rw [div_eq_div_iff hN2_ne h12s_pos.ne']
    linear_combination -2 * hs_id
  have hN_sub_ub : (N : ℝ) / ((N : ℝ) - 2) ≤ 7 / 6 := by
    rw [hN_sub_eq, div_le_iff₀ h12s_pos]; linarith
  have hinv_sq2_hi : 1 / Real.sqrt 2 < 1000000 / 1414213 := by
    rw [div_lt_div_iff₀ hsq2_pos (by norm_num)]; linarith
  have hinv_sq2_lo : 1000000 / 1414214 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hsq2_pos]; linarith
  have htu2 : 2 * (t * u) ^ 2 ≤ 8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26) * s := by
    have htu : t * u ≤ (69314719 / 100000000 + 1 / 26) * (2 * s) :=
      mul_le_mul ht_hi hu_le_2s hu₀.le (by positivity)
    calc 2 * (t * u) ^ 2 ≤ 2 * ((69314719 / 100000000 + 1 / 26) * (2 * s)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htu 2) two_pos.le
      _ ≤ 8 * (69314719 / 100000000 + 1 / 26) ^ 2 * ((1 / 26) * s) := by
          have hs_sq : s ^ 2 ≤ (1 / 26) * s := by
            nlinarith only [hs₀, hs_ub]
          nlinarith only [hs_sq]
      _ = _ := by ring
  have hA_split : (N : ℝ) / ((N : ℝ) - 2) * (1 - 1 / Real.sqrt 2 - 2 * t * u) =
      (1 - 1 / Real.sqrt 2) + (4 * s / (1 - 2 * s)) * (1 - 1 / Real.sqrt 2 - t) := by
    have hN2_eq : (N : ℝ) / ((N : ℝ) - 2) = 1 + 4 * s / (1 - 2 * s) := by
      rw [hN_sub_eq, eq_comm, one_add_div h12s_pos.ne']; ring
    have hNu_eq : (N : ℝ) / ((N : ℝ) - 2) * (2 * u) = 4 * s / (1 - 2 * s) := by
      dsimp only [u]
      rw [mul_one_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN2_ne hN0) h12s_pos.ne']
      linear_combination -2 * (N : ℝ) * hs_id
    calc (N : ℝ) / ((N : ℝ) - 2) * (1 - 1 / Real.sqrt 2 - 2 * t * u)
        = (N : ℝ) / ((N : ℝ) - 2) * (1 - 1 / Real.sqrt 2) -
            t * ((N : ℝ) / ((N : ℝ) - 2) * (2 * u)) := by ring
      _ = (1 + 4 * s / (1 - 2 * s)) * (1 - 1 / Real.sqrt 2) -
            t * (4 * s / (1 - 2 * s)) := by rw [hNu_eq, hN2_eq]
      _ = _ := by ring
  have hsub : xc ^ 2 - xm ^ N ≤ (1 - 1 / Real.sqrt 2 - 2 * t * u) +
      (δ / Real.sqrt 2 + 2 * (t * u) ^ 2) := by
    have : (1 / Real.sqrt 2) * (1 - δ) = 1 / Real.sqrt 2 - δ / Real.sqrt 2 := by ring
    linarith only [hxc2_ub, hxmN_lb, this]
  have hN2_div_nn : 0 ≤ (N : ℝ) / ((N : ℝ) - 2) :=
    div_nonneg (by positivity) (by linarith)
  have hmul1 := mul_le_mul_of_nonneg_left hsub hN2_div_nn
  have hA_neg : 1 - 1 / Real.sqrt 2 - t < 0 := by linarith only [hinv_sq2_lo, ht_lo]
  have hA_4s : (4 * s / (1 - 2 * s)) * (1 - 1 / Real.sqrt 2 - t) ≤
      4 * s * (1 - 1000000 / 1414214 - 69314718 / 100000000) :=
    le_trans (mul_le_mul_of_nonpos_right (le_div_self (by positivity) h12s_pos (by linarith))
      hA_neg.le) (mul_le_mul_of_nonneg_left (by linarith only [hinv_sq2_lo, ht_lo]) (by positivity))
  have hδ₀ : 0 ≤ δ := by
    have h1 : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [δ]; positivity
  have hδsq : δ / Real.sqrt 2 ≤
      (69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) * s := by
    rw [div_eq_mul_one_div]
    calc δ * (1 / Real.sqrt 2) ≤ ((69314719 / 100000000 + 7 / 13) * s) *
          (1000000 / 1414213) :=
        mul_le_mul hδ_ub hinv_sq2_hi.le (by positivity) (by positivity)
      _ = _ := by ring
  have h2 : (N : ℝ) / ((N : ℝ) - 2) * (δ / Real.sqrt 2 + 2 * (t * u) ^ 2) ≤
      (7 / 6) * ((69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) +
        8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26)) * s := by
    have hsum_nn : 0 ≤ δ / Real.sqrt 2 + 2 * (t * u) ^ 2 :=
      add_nonneg (div_nonneg hδ₀ hsq2_pos.le) (by positivity)
    calc (N : ℝ) / ((N : ℝ) - 2) * (δ / Real.sqrt 2 + 2 * (t * u) ^ 2)
        ≤ (7 / 6) * (((69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) +
            8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26)) * s) :=
          mul_le_mul hN_sub_ub (by linarith only [hδsq, htu2]) hsum_nn (by norm_num)
      _ = _ := by ring
  rw [mul_add] at hmul1
  have hcomb : (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2) * (xc ^ 2 - xm ^ N)) ≤
      (11 / 10 : ℝ) * ((1 - 1000000 / 1414214) +
        (4 * (1 - 1000000 / 1414214 - 69314718 / 100000000) +
          (7 / 6) * ((69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) +
            8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26))) * s) :=
    mul_le_mul_of_nonneg_left
      (by linarith only [hmul1, hA_split, hA_4s, h2, hinv_sq2_lo]) (by norm_num)
  linarith only [hcomb]

private theorem gapH_ge14_termBC {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    let xm := (cConst N) ^ s
    (11 / 10 : ℝ) * cConst N * Real.log (xm ^ N * (1 - cConst N) / (cConst N * (1 - xm ^ N))) +
        Real.log (1 - xm ^ N) ≤
      -(1 / 2 : ℝ) * (69314718 / 100000000) - (9 / 20 : ℝ) * (8805 / 10000) +
        (-(143 / 270 : ℝ) * (8805 / 10000) + (11 / 20 : ℝ) * (2 - (69314718 / 100000000 +
          51 / 104)) + (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
            (69314719 / 100000000 + 7 / 13) / (1414213 / 1000000 - 1)) * s := by
  intro s xm
  obtain ⟨hc_eq, hs₀, hs_ub, _, _⟩ := ge14_cConst_eq hN
  obtain ⟨_, _, _, _, _, _, _, hxmN_exp, hδ_lo, hδ_ub, hxmN_lb⟩ := ge14_exp_bounds hN
  set δ := s * Real.log 2 + (1 / 2 + s) * Real.log (1 + s)
  have hδ₀ : 0 < δ := by
    have : 0 < (69314718 / 100000000 + 51 / 104 : ℝ) * s := by positivity
    linarith
  have h1c_eq : (1 - cConst N) / cConst N = 1 + 2 * s := by
    rw [hc_eq, one_div, sub_div, div_self (inv_ne_zero (by positivity)), div_inv_eq_mul, one_mul]
    dsimp only [s]; ring
  have hc_pos : 0 < cConst N := cConst_pos (by omega)
  have hc_lt1 : cConst N < 1 := cConst_lt_one (by omega)
  have hln2_lo : 69314718 / 100000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsq2_lo : 1414213 / 1000000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlog_sq2 : 8805 / 10000 ≤ Real.log (Real.sqrt 2 + 1) := by
    set q := (1414213 : ℝ) / 3414213
    have h1 := (log_one_add_div_one_sub_bounds (q := q) (q₀ := q)
      (by dsimp only [q]; norm_num) le_rfl (by dsimp only [q]; norm_num)).1
    rw [show (1 + q) / (1 - q) = 2414213 / 1000000 by dsimp only [q]; norm_num] at h1
    have h2 : Real.log (2414213 / 1000000) ≤ Real.log (Real.sqrt 2 + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith [show (8805 / 10000 : ℝ) ≤ 2 * (q + q ^ 3 / 3 + q ^ 5 / 5) by dsimp only [q]; norm_num]
  have h1c_pos : 0 < 1 - xm ^ N := by
    have : xm < 1 := Real.rpow_lt_one hc_pos.le hc_lt1 hs₀
    exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_nonneg hc_pos.le _) this (by omega))
  have hxmN_pos : 0 < xm ^ N := pow_pos (Real.rpow_pos_of_pos hc_pos _) N
  have hlog_xmN : Real.log (xm ^ N) = -(1 / 2 : ℝ) * Real.log 2 - δ := by
    rw [hxmN_exp, Real.log_mul (one_div_pos.mpr hsq2_pos).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_sqrt two_pos.le, Real.log_exp]; ring
  have hlog_1c : Real.log ((1 - cConst N) / cConst N) ≤ 2 * s := by
    rw [h1c_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * s)]
  have hlog_1xmN : Real.log (1 - xm ^ N) ≤
      -(1 / 2 : ℝ) * Real.log 2 - Real.log (Real.sqrt 2 + 1) + δ / (Real.sqrt 2 - 1) := by
    have hsq_m1 : 0 < Real.sqrt 2 - 1 := by linarith
    have h1d_pos : 0 < 1 + δ / (Real.sqrt 2 - 1) := add_pos zero_lt_one (div_pos hδ₀ hsq_m1)
    have h1_le : 1 - xm ^ N ≤ (1 - 1 / Real.sqrt 2) * (1 + δ / (Real.sqrt 2 - 1)) := by
      have hid : (1 - 1 / Real.sqrt 2) * (1 + δ / (Real.sqrt 2 - 1)) =
          1 - (1 / Real.sqrt 2) * (1 - δ) := by field_simp [hsq2_pos.ne', hsq_m1.ne']; ring
      rw [hid]; linarith only [hxmN_lb]
    have h1sq_pos : 0 < 1 - 1 / Real.sqrt 2 := by
      rw [sub_pos, div_lt_one hsq2_pos]; linarith
    have h2 := Real.log_le_log h1c_pos h1_le
    rw [Real.log_mul h1sq_pos.ne' h1d_pos.ne'] at h2
    have hlog_sub : Real.log (1 - 1 / Real.sqrt 2) =
        -(1 / 2 : ℝ) * Real.log 2 - Real.log (Real.sqrt 2 + 1) := by
      have heq : 1 - 1 / Real.sqrt 2 = 1 / (Real.sqrt 2 * (Real.sqrt 2 + 1)) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
        rw [eq_div_iff (mul_ne_zero hsq2_pos.ne' (by linarith)), sub_mul,
          ← mul_assoc (1 / Real.sqrt 2), one_div_mul_cancel hsq2_pos.ne', one_mul]
        linarith only [hsq2]
      rw [heq, one_div, Real.log_inv, Real.log_mul hsq2_pos.ne' (by linarith),
        Real.log_sqrt two_pos.le]; ring
    linarith only [h2, hlog_sub, Real.log_le_sub_one_of_pos h1d_pos]
  have h1_11c_eq : 1 - (11 / 10 : ℝ) * cConst N = 9 / 20 + 11 * s / (20 * (1 + s)) := by
    have h1s_ne : 1 + s ≠ 0 := by linarith
    rw [hc_eq]; change 1 - (11 / 10 : ℝ) * (1 / (2 * (1 + s))) = 9 / 20 + 11 * s / (20 * (1 + s))
    field_simp [h1s_ne]; ring
  have h1_11c_lb : 9 / 20 + (143 / 270 : ℝ) * s ≤ 1 - (11 / 10 : ℝ) * cConst N := by
    rw [h1_11c_eq]
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 11 * s) (by positivity)
      (by linarith : 20 * (1 + s) ≤ 20 * (27 / 26 : ℝ))
    linarith [show (11 * s) / (20 * (27 / 26 : ℝ)) = (143 / 270 : ℝ) * s by ring]
  have h1_11c_ub : 1 - (11 / 10 : ℝ) * cConst N ≤ 9 / 20 + (11 / 20 : ℝ) * (1 / 26) := by
    rw [h1_11c_eq]
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 11 * s) (by norm_num)
      (by linarith : (20 : ℝ) ≤ 20 * (1 + s))
    linarith
  have hlog_split : Real.log (xm ^ N * (1 - cConst N) / (cConst N * (1 - xm ^ N))) =
      Real.log (xm ^ N) + Real.log ((1 - cConst N) / cConst N) - Real.log (1 - xm ^ N) := by
    rw [show xm ^ N * (1 - cConst N) / (cConst N * (1 - xm ^ N)) =
      (xm ^ N * ((1 - cConst N) / cConst N)) / (1 - xm ^ N) by
        field_simp [hc_pos.ne', h1c_pos.ne'],
      Real.log_div (mul_pos hxmN_pos (div_pos (sub_pos.mpr hc_lt1) hc_pos)).ne' h1c_pos.ne',
      Real.log_mul hxmN_pos.ne' (div_pos (sub_pos.mpr hc_lt1) hc_pos).ne']
  have hcomb : (11 / 10 : ℝ) * cConst N * (Real.log (xm ^ N) +
      Real.log ((1 - cConst N) / cConst N) - Real.log (1 - xm ^ N)) + Real.log (1 - xm ^ N) =
      -(1 / 2 : ℝ) * Real.log 2 + (11 / 10 : ℝ) * cConst N *
        (-δ + Real.log ((1 - cConst N) / cConst N)) +
        (1 - (11 / 10 : ℝ) * cConst N) *
          (Real.log (1 - xm ^ N) + (1 / 2 : ℝ) * Real.log 2) := by
    rw [hlog_xmN]; ring
  have hlog1c_ge : (25 / 13 : ℝ) * s ≤ Real.log ((1 - cConst N) / cConst N) := by
    rw [h1c_eq]
    have h1 := log_one_add_ge_sub_half_sq (by positivity : 0 ≤ 2 * s)
    have hss : s ^ 2 ≤ (1 / 26) * s := by nlinarith only [hs₀, hs_ub]
    linarith only [h1, hss]
  have hpos1 : 0 ≤ -δ + Real.log ((1 - cConst N) / cConst N) := by
    have h1 : (69314719 / 100000000 + 7 / 13 : ℝ) * s ≤ (25 / 13 : ℝ) * s :=
      mul_le_mul_of_nonneg_right (by norm_num) hs₀.le
    linarith only [hlog1c_ge, hδ_ub, h1]
  have h_mid : (11 / 10 : ℝ) * cConst N * (-δ + Real.log ((1 - cConst N) / cConst N)) ≤
      (11 / 20 : ℝ) * (2 - (69314718 / 100000000 + 51 / 104)) * s := by
    have hlin : -δ + Real.log ((1 - cConst N) / cConst N) ≤
        (2 - (69314718 / 100000000 + 51 / 104)) * s := by
      linarith only [hlog_1c, hδ_lo]
    have hc_le : (11 / 10 : ℝ) * cConst N ≤ 11 / 20 := by
      linarith only [cConst_lt_half (N := N) (by omega)]
    have hmul := mul_le_mul hc_le hlin hpos1 (by norm_num : (0 : ℝ) ≤ 11 / 20)
    linarith only [hmul]
  have h1_nn : 0 ≤ 1 - (11 / 10 : ℝ) * cConst N := by
    linarith only [cConst_lt_half (N := N) (by omega)]
  have h_tail : (1 - (11 / 10 : ℝ) * cConst N) *
      (Real.log (1 - xm ^ N) + (1 / 2 : ℝ) * Real.log 2) ≤
      -(9 / 20 + (143 / 270 : ℝ) * s) * (8805 / 10000) +
        (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
          ((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1) := by
    have hbd : Real.log (1 - xm ^ N) + (1 / 2 : ℝ) * Real.log 2 ≤
        -Real.log (Real.sqrt 2 + 1) + δ / (Real.sqrt 2 - 1) := by
      linarith only [hlog_1xmN]
    have hbd_mul := mul_le_mul_of_nonneg_left hbd h1_nn
    have hA_neg : (9 / 20 + (143 / 270 : ℝ) * s) * (8805 / 10000) ≤
        (1 - (11 / 10 : ℝ) * cConst N) * Real.log (Real.sqrt 2 + 1) :=
      mul_le_mul h1_11c_lb hlog_sq2 (by norm_num) h1_nn
    have hB : (1 - (11 / 10 : ℝ) * cConst N) * (δ / (Real.sqrt 2 - 1)) ≤
        (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
          ((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1) := by
      have hsqm1_pos : 0 < Real.sqrt 2 - 1 := by linarith only [hsq2_lo]
      have hden_ge : 1414213 / 1000000 - 1 ≤ Real.sqrt 2 - 1 := by linarith only [hsq2_lo]
      have hdiv : δ / (Real.sqrt 2 - 1) ≤
          ((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1) :=
        div_le_div₀ (mul_nonneg (by norm_num) hs₀.le) hδ_ub (by norm_num) hden_ge
      have hmul := mul_le_mul h1_11c_ub hdiv (div_nonneg hδ₀.le hsqm1_pos.le)
        (by norm_num : (0 : ℝ) ≤ 9 / 20 + 11 / 20 * (1 / 26))
      linarith only [hmul, show (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
          (((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1)) =
          (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
            ((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1) by ring]
    linarith only [hbd_mul, hA_neg, hB]
  have hlog2_neg : -(1 / 2 : ℝ) * Real.log 2 ≤ -(1 / 2 : ℝ) * (69314718 / 100000000) := by
    linarith only [hln2_lo]
  have hrhs_eq : -(1 / 2 : ℝ) * (69314718 / 100000000) +
      (11 / 20 : ℝ) * (2 - (69314718 / 100000000 + 51 / 104)) * s +
      (-(9 / 20 + (143 / 270 : ℝ) * s) * (8805 / 10000) +
        (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
          ((69314719 / 100000000 + 7 / 13) * s) / (1414213 / 1000000 - 1)) =
      -(1 / 2 : ℝ) * (69314718 / 100000000) - (9 / 20 : ℝ) * (8805 / 10000) +
        (-(143 / 270 : ℝ) * (8805 / 10000) + (11 / 20 : ℝ) * (2 - (69314718 / 100000000 +
          51 / 104)) + (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
            (69314719 / 100000000 + 7 / 13) / (1414213 / 1000000 - 1)) * s := by ring
  have hrhs_le : -(1 / 2 : ℝ) * Real.log 2 +
      (11 / 10 : ℝ) * cConst N * (-δ + Real.log ((1 - cConst N) / cConst N)) +
      (1 - (11 / 10 : ℝ) * cConst N) * (Real.log (1 - xm ^ N) + (1 / 2 : ℝ) * Real.log 2) ≤
      -(1 / 2 : ℝ) * (69314718 / 100000000) - (9 / 20 : ℝ) * (8805 / 10000) +
        (-(143 / 270 : ℝ) * (8805 / 10000) + (11 / 20 : ℝ) * (2 - (69314718 / 100000000 +
          51 / 104)) + (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
            (69314719 / 100000000 + 7 / 13) / (1414213 / 1000000 - 1)) * s := by
    linarith only [hlog2_neg, h_mid, h_tail, hrhs_eq]
  rw [hlog_split, hcomb]; exact hrhs_le

private theorem gapH_ge14_termC2 {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    let xc := (cConst N) ^ (1 / (N : ℝ))
    (-Real.log ((N : ℝ) * (1 - xc))) ≤ 36652 / 100000 -
      ((51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2) /
        (69314719 / 100000000 + 1 / 26)) * s := by
  intro s xc
  obtain ⟨_, hs₀, _, _, hu_le_2s⟩ := ge14_cConst_eq hN
  obtain ⟨ht_eq, hlog1s_lb, _, ht_lo, ht_hi, hxc_exp, _, _, _, _, _⟩ := ge14_exp_bounds hN
  set t := Real.log (1 / cConst N)
  set u := 1 / (N : ℝ)
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have ht₀ : 0 ≤ t := by linarith only [ht_lo]
  have hln2_lo : 69314718 / 100000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hxc_ub : xc ≤ 1 - t * u + (t * u) ^ 2 / 2 := by
    dsimp only [xc, u] at *
    rw [hxc_exp, show -t * u = -(t * u) by ring]
    exact exp_neg_le_quad (mul_nonneg ht₀ hu₀.le)
  have hlog_ln2 : -Real.log (Real.log 2) ≤ 36652 / 100000 := by
    set y := (100000000 : ℝ) / 69314718
    set q := (y - 1) / (y + 1)
    have h1 := (log_one_add_div_one_sub_bounds (q := q) (q₀ := 1 / 4)
      (by dsimp only [q, y]; norm_num) (by dsimp only [q, y]; norm_num) (by norm_num)).2
    rw [show (1 + q) / (1 - q) = y by dsimp only [q, y]; norm_num] at h1
    have h1' : Real.log y ≤
        2 * (q + q ^ 3 / 3 + q ^ 5 / 5 + q ^ 7 / (7 * (1 - (1 / 4 : ℝ) ^ 2))) := by
      convert h1 using 2
    have h2 : -Real.log (Real.log 2) ≤ Real.log y := by
      rw [← Real.log_inv]
      refine Real.log_le_log (inv_pos.mpr (by linarith)) ?_
      dsimp only [y]; rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hnum : 2 * (q + q ^ 3 / 3 + q ^ 5 / 5 + q ^ 7 / (7 * (1 - (1 / 4 : ℝ) ^ 2))) ≤
        36652 / 100000 := by dsimp only [q, y]; norm_num
    exact le_trans h2 (le_trans h1' hnum)
  have hNu : (N : ℝ) * u = 1 := by dsimp only [u]; field_simp [hN0]
  have hNxc_lb : Real.log 2 + (51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2) * s ≤
      (N : ℝ) * (1 - xc) := by
    have h1 : t * u - (t * u) ^ 2 / 2 ≤ 1 - xc := by linarith only [hxc_ub]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N : ℝ))
    have hid : (N : ℝ) * (t * u - (t * u) ^ 2 / 2) = t - t ^ 2 * u / 2 := by
      calc (N : ℝ) * (t * u - (t * u) ^ 2 / 2) =
            t * ((N : ℝ) * u) - t ^ 2 * u * ((N : ℝ) * u) / 2 := by ring
        _ = t - t ^ 2 * u / 2 := by rw [hNu]; ring
    have htu2 : t ^ 2 * u / 2 ≤ (69314719 / 100000000 + 1 / 26) ^ 2 * s := by
      have h1' : t ^ 2 ≤ (69314719 / 100000000 + 1 / 26) ^ 2 :=
        pow_le_pow_left₀ ht₀ ht_hi 2
      have h3 := mul_le_mul h1' hu_le_2s hu₀.le (by positivity)
      linarith only [h3]
    linarith only [h2, hid, htu2, hlog1s_lb, ht_eq]
  have hNxc_ub : (N : ℝ) * (1 - xc) ≤ 69314719 / 100000000 + 1 / 26 := by
    have h1x : 1 - xc ≤ t * u := by
      dsimp only [xc, u]; rw [hxc_exp]; linarith [Real.add_one_le_exp (-t * u)]
    have h1 := mul_le_mul_of_nonneg_left h1x (by positivity : 0 ≤ (N : ℝ))
    rw [show (N : ℝ) * (t * u) = t * ((N : ℝ) * u) by ring, hNu, mul_one] at h1
    linarith only [h1, ht_hi]
  have hNxc_pos : 0 < (N : ℝ) * (1 - xc) := by
    have hpos : 0 < (51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2 : ℝ) * s :=
      mul_pos (by norm_num) hs₀
    linarith only [hNxc_lb, hln2_lo, hpos]
  have hlog_step := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Real.log 2) hNxc_pos)
  rw [Real.log_div (by linarith : Real.log 2 ≠ 0) hNxc_pos.ne'] at hlog_step
  have hdiff_le : ((51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2) * s) /
      (69314719 / 100000000 + 1 / 26) ≤
      ((N : ℝ) * (1 - xc) - Real.log 2) / ((N : ℝ) * (1 - xc)) := by
    have hnum_nn : 0 ≤ ((N : ℝ) * (1 - xc) - Real.log 2) := by
      have hs_nn : 0 ≤ (51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2 : ℝ) * s :=
        mul_nonneg (by norm_num) hs₀.le
      linarith only [hs_nn, hNxc_lb]
    exact div_le_div₀ hnum_nn (by linarith only [hNxc_lb]) hNxc_pos hNxc_ub
  have hrew : Real.log 2 / ((N : ℝ) * (1 - xc)) - 1 =
      -(((N : ℝ) * (1 - xc) - Real.log 2) / ((N : ℝ) * (1 - xc))) := by
    have hxc1 : 1 - xc ≠ 0 := right_ne_zero_of_mul hNxc_pos.ne'
    field_simp [hN0, hxc1]; ring
  have hdiff_le' : ((51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2) /
      (69314719 / 100000000 + 1 / 26)) * s ≤
      ((N : ℝ) * (1 - xc) - Real.log 2) / ((N : ℝ) * (1 - xc)) := by
    rwa [div_mul_eq_mul_div]
  dsimp only [xc] at *
  linarith only [hlog_step, hrew, hdiff_le', hlog_ln2]

private theorem gapH_ge14_termErr {N : ℕ} (hN : 14 ≤ N) :
    let s := 1 / (2 * (N : ℝ) - 2)
    let xc := (cConst N) ^ (1 / (N : ℝ))
    let xm := (cConst N) ^ s
    1 / (29 * xc * xm) ≤ 1 / 29 +
      (3 * (69314719 / 100000000 + 1 / 26) /
        (29 * (1 - 3 * (69314719 / 100000000 + 1 / 26) / 26))) * s := by
  intro s xc xm
  obtain ⟨_, hs₀, hs_ub, _, hu_le_2s⟩ := ge14_cConst_eq hN
  obtain ⟨ht_eq, _, _, ht_lo, ht_hi, hxc_exp, hxm_exp, _, _, _, _⟩ := ge14_exp_bounds hN
  set t := Real.log (1 / cConst N)
  set u := 1 / (N : ℝ)
  have ht₀ : 0 ≤ t := by linarith only [ht_lo]
  have hxc_lb : 1 - t * u ≤ xc := by
    dsimp only [xc]; rw [hxc_exp]; linarith [Real.add_one_le_exp (-t * u)]
  have hxm_lb : 1 - t * s ≤ xm := by
    dsimp only [xm]; rw [hxm_exp]; linarith [Real.add_one_le_exp (-t * s)]
  have hxcxm_lb : 1 - 3 * (69314719 / 100000000 + 1 / 26) * s ≤ xc * xm := by
    have hts : t * s ≤ (69314719 / 100000000 + 1 / 26) * (1 / 26) :=
      mul_le_mul ht_hi hs_ub hs₀.le (by norm_num)
    have htu : t * u ≤ (69314719 / 100000000 + 1 / 26) * (2 * (1 / 26)) := by
      have hu26 : u ≤ 2 * (1 / 26) := le_trans hu_le_2s (by linarith only [hs_ub])
      exact mul_le_mul ht_hi hu26 (by dsimp only [u]; positivity) (by norm_num)
    have h1 : 0 ≤ 1 - t * s := by linarith only [hts]
    have h2 : 0 ≤ 1 - t * u := by linarith only [htu]
    have hmul := mul_le_mul hxc_lb hxm_lb h1 (by linarith only [h2, hxc_lb])
    have hexp : (1 - t * u) * (1 - t * s) = 1 - t * (u + s) + t ^ 2 * u * s := by ring
    have hus : u + s ≤ 3 * s := by dsimp only [u]; linarith only [hu_le_2s]
    have htus : t * (u + s) ≤ (69314719 / 100000000 + 1 / 26) * (3 * s) :=
      mul_le_mul ht_hi hus (by dsimp only [u]; positivity) (by norm_num)
    have hnn : 0 ≤ t ^ 2 * u * s := by dsimp only [u]; positivity
    linarith only [hmul, hexp, htus, hnn]
  set w := 3 * (69314719 / 100000000 + 1 / 26) * s
  have hw_ub : w ≤ 3 * (69314719 / 100000000 + 1 / 26) / 26 := by dsimp only [w]; linarith
  have h1w_pos : 0 < 1 - w := by linarith
  have h29_pos : 0 < 29 * (1 - w) := by positivity
  calc 1 / (29 * xc * xm) ≤ 1 / (29 * (1 - w)) :=
        one_div_le_one_div_of_le h29_pos (by linarith only [hxcxm_lb])
    _ = 1 / 29 + w / (29 * (1 - w)) := by field_simp [h29_pos.ne']; ring
    _ ≤ 1 / 29 + w / (29 * (1 - 3 * (69314719 / 100000000 + 1 / 26) / 26)) := by
        have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
        gcongr
    _ = _ := by dsimp only [w]; ring

private theorem gapH_add_err_lt_zero_ge14 {N : ℕ} (hN : 14 ≤ N) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
    gapH N xm + 1 / (29 * xc * xm) < 0 := by
  intro xc xm
  have hN14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N2_pos : 0 < 2 * (N : ℝ) - 2 := by linarith
  set s := 1 / (2 * (N : ℝ) - 2)
  have hs₀ : 0 < s := by dsimp only [s]; positivity
  have hs_ub : s ≤ 1 / 26 := by
    dsimp only [s]; rw [div_le_div_iff₀ h2N2_pos (by norm_num)]; linarith
  have hc_pos : 0 < cConst N := cConst_pos (by omega)
  have hc_lt1 : cConst N < 1 := cConst_lt_one (by omega)
  have h1c_pos : 0 < 1 - xm ^ N := by
    have : xm < 1 := Real.rpow_lt_one hc_pos.le hc_lt1 hs₀
    exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_nonneg hc_pos.le _) this (by omega))
  have hTermA := gapH_ge14_termA hN
  have hTermBC := gapH_ge14_termBC hN
  have hTermC2 := gapH_ge14_termC2 hN
  have hTermErr := gapH_ge14_termErr hN
  have hgap_eq : gapH N xm + 1 / (29 * xc * xm) =
      (11 / 10 : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) * (xc ^ 2 - xm ^ N) +
        ((11 / 10 : ℝ) * cConst N * Real.log (xm ^ N * (1 - cConst N) /
            (cConst N * (1 - xm ^ N))) + Real.log (1 - xm ^ N)) -
        Real.log ((N : ℝ) * (1 - xc)) + 1 / (29 * xc * xm) := by
    rw [gapH_at_xmid_eq N (by omega), Real.log_div (mul_pos (by linarith) (sub_pos.mpr
      (cConst_one_div_rpow_lt_one (by omega)))).ne' h1c_pos.ne']; ring
  set C0 : ℝ := (11 / 10 : ℝ) * (1 - 1000000 / 1414214) -
    (1 / 2 : ℝ) * (69314718 / 100000000) - (9 / 20 : ℝ) * (8805 / 10000) +
    36652 / 100000 + 1 / 29
  set C1 : ℝ := (11 / 10 : ℝ) * (4 * (1 - 1000000 / 1414214 - 69314718 / 100000000) +
      (7 / 6) * ((69314719 / 100000000 + 7 / 13) * (1000000 / 1414213) +
        8 * (69314719 / 100000000 + 1 / 26) ^ 2 * (1 / 26))) +
    (-(143 / 270 : ℝ) * (8805 / 10000) + (11 / 20 : ℝ) * (2 - (69314718 / 100000000 +
      51 / 104)) + (9 / 20 + (11 / 20 : ℝ) * (1 / 26)) *
        (69314719 / 100000000 + 7 / 13) / (1414213 / 1000000 - 1)) -
    ((51 / 52 - (69314719 / 100000000 + 1 / 26) ^ 2) / (69314719 / 100000000 + 1 / 26)) +
    (3 * (69314719 / 100000000 + 1 / 26) /
      (29 * (1 - 3 * (69314719 / 100000000 + 1 / 26) / 26)))
  have hsum_le : gapH N xm + 1 / (29 * xc * xm) ≤ C0 + C1 * s := by
    dsimp only [s, xc, xm] at hTermA hTermBC hTermC2 hTermErr ⊢
    linarith only [hTermA, hTermBC, hTermC2, hTermErr, hgap_eq]
  have hC0 : C0 < 0 := by dsimp only [C0]; norm_num
  have hC1 : C0 + C1 / 26 < 0 := by dsimp only [C0, C1]; norm_num
  have hlin : C0 + C1 * s = (1 - 26 * s) * C0 + (26 * s) * (C0 + C1 / 26) := by ring
  have h1s : 0 ≤ 1 - 26 * s := by linarith only [hs_ub]
  have h26s : 0 < 26 * s := by linarith only [hs₀]
  have hA_np : (1 - 26 * s) * C0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1s hC0.le
  have hB_neg : (26 * s) * (C0 + C1 / 26) < 0 := mul_neg_of_pos_of_neg h26s hC1
  have hrhs_neg : C0 + C1 * s < 0 := by rw [hlin]; exact add_neg_of_nonpos_of_neg hA_np hB_neg
  exact lt_of_le_of_lt hsum_le hrhs_neg

/-! ### 3. Main Uniform Negativity Theorem for All `N ≥ 4` -/

theorem gapH_add_err_lt_zero {N : ℕ} (hN : 4 ≤ N) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
    gapH N xm + 1 / (29 * xc * xm) < 0 := by
  by_cases h14 : 14 ≤ N
  · exact gapH_add_err_lt_zero_ge14 h14
  · have hlt14 : N ≤ 13 := by omega
    interval_cases N
    · exact gapH_fin (by omega) (809/1000) (81/100) (217/250) (71/125) (569/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (17/20) (851/1000) (903/1000) (301/500) (603/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (219/250) (877/1000) (231/250) (623/1000) (78/125)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (179/200) (112/125) (937/1000) (159/250) (637/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (909/1000) (91/100) (947/1000) (323/500) (647/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (919/1000) (23/25) (953/1000) (327/500) (131/200)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (116/125) (929/1000) (959/1000) (33/50) (661/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (467/500) (187/200) (963/1000) (83/125) (133/200)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (47/50) (941/1000) (967/1000) (167/250) (669/1000)
        (by rw [cConst_def]; norm_num)
    · exact gapH_fin (by omega) (189/200) (473/500) (969/1000) (671/1000) (84/125)
        (by rw [cConst_def]; norm_num)

end Papers.arxiv_2605_28613
