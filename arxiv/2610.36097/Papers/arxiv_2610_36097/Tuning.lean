module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.AlgebraAndSwitchingCore
public import Papers.arxiv_2610_36097.QuadraticUpper

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Clock Tuning and Potential Telescoping

Formalization of the step-wise tuning inequalities and general selected-round potential
telescoping budget (`prop:tuning`), together with temperature/profile scaling bounds and the
uniform bound `epsP p ^ (-(1 / (p - 1))) ≤ exp (1 / 8)` in `arXiv:2610.36097v1`
(`olo_paper_tuning.tex`, `olo_paper_one_clock_proofs.tex:1-207`), under standard Lean axioms
only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Real-Valued Width Profile, Threshold Identities, and Numeric Bounds -/

section ProfileAndConstants

/-- Real-crossover width profile `W_p(n, d_*) = min{n^{1/r}, d_*^{1/2 - 1/p} * sqrt n}`. -/
def realWidthProfile (p n dstar : ℝ) : ℝ :=
  min (n ^ (1 / dualExp p)) (dstar ^ (1 / 2 - 1 / p) * Real.sqrt n)

/-- Pointwise unfolding of `realWidthProfile`. -/
theorem realWidthProfile_apply (p n dstar : ℝ) :
    realWidthProfile p n dstar =
      min (n ^ (1 / dualExp p)) (dstar ^ (1 / 2 - 1 / p) * Real.sqrt n) := by rfl

/-- `realWidthProfile p n (d : ℝ)` coincides with `widthProfile p n d`. -/
@[simp] theorem realWidthProfile_nat (p n : ℝ) (d : ℕ) :
    realWidthProfile p n (d : ℝ) = widthProfile p n d := by
  rw [realWidthProfile_apply, widthProfile_apply]

/-- Nonnegativity of `realWidthProfile`. -/
theorem realWidthProfile_nonneg (p : ℝ) {n dstar : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ dstar) :
    0 ≤ realWidthProfile p n dstar := by
  rw [realWidthProfile_apply]
  exact le_min (Real.rpow_nonneg hn _)
    (mul_nonneg (Real.rpow_nonneg hd _) (Real.sqrt_nonneg n))

/-- Value at `n = 0`: `realWidthProfile p 0 dstar = 0` for `1 < p`. -/
theorem realWidthProfile_zero_left {p : ℝ} (hp : 1 < p) (dstar : ℝ) :
    realWidthProfile p 0 dstar = 0 := by
  have hdr : dualExp p ≠ 0 := by
    rw [dualExp_apply]; exact div_ne_zero (by linarith) (by linarith)
  rw [realWidthProfile_apply, Real.zero_rpow (one_div_ne_zero hdr), Real.sqrt_zero, mul_zero,
    min_self]

/-- Monotonicity of `realWidthProfile p · dstar` on `[0, ∞)` for `2 ≤ p` and `0 ≤ dstar`. -/
theorem realWidthProfile_mono {p dstar : ℝ} (hp : 2 ≤ p) (hd : 0 ≤ dstar) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    realWidthProfile p u dstar ≤ realWidthProfile p v dstar := by
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  rw [realWidthProfile_apply, realWidthProfile_apply]
  exact min_le_min
    (Real.rpow_le_rpow hu huv (one_div_nonneg.2 (zero_lt_one.trans hr1).le))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (Real.rpow_nonneg hd _))

/-- Key identities for `mp p`, `dStar d p`, `capF2 d p`, and `epsP p`. -/
theorem dStar_identities {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    1 ≤ mp p ∧ mp p ≤ barKappa p ∧ (d : ℝ) ≤ dStar d p ∧ 1 ≤ dStar d p ∧
      dStar d p ^ (1 - 2 / p) = mp p * (d : ℝ) ^ (1 - 2 / p) ∧
      dStar d p ^ (1 / 2 - 1 / p) = Real.sqrt (mp p) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hbk1, _⟩ := one_le_barKappa_lt hp
  have hm_ge1 : 1 ≤ mp p := by
    rw [mp_apply]
    exact Real.one_le_rpow hbk1 (le_min zero_le_one (by linarith))
  have hm_le : mp p ≤ barKappa p := by
    rw [mp_apply]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbk1 (min_le_left 1 (p - 2))
  have hd_le_dstar : (d : ℝ) ≤ dStar d p := by
    rw [dStar_apply]; split_ifs with hp3
    · exact le_mul_of_one_le_right hd_pos.le (Real.one_le_rpow hbk1 (by linarith))
    · exact le_mul_of_one_le_right hd_pos.le
        (Real.one_le_rpow hbk1 (div_nonneg (by linarith) (by linarith)))
  have h1m2p_eq : 1 - 2 / p = (p - 2) / p := by field_simp [(by linarith : p ≠ 0)]
  have hpow_eq : dStar d p ^ (1 - 2 / p) = mp p * (d : ℝ) ^ (1 - 2 / p) := by
    rw [dStar_apply, mp_apply]
    split_ifs with hp3
    · rw [Real.mul_rpow hd_pos.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), min_eq_right (by linarith), h1m2p_eq]
      have hexp : p * ((p - 2) / p) = p - 2 := by field_simp [(by linarith : p ≠ 0)]
      rw [hexp, mul_comm]
    · have hp2_gt : 0 < p - 2 := by linarith
      rw [Real.mul_rpow hd_pos.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), min_eq_left (by linarith), Real.rpow_one, h1m2p_eq]
      have hexp : (p / (p - 2)) * ((p - 2) / p) = 1 := by
        field_simp [(by linarith : p ≠ 0), hp2_gt.ne']
      rw [hexp, Real.rpow_one, mul_comm]
  have hsqrt_eq : dStar d p ^ (1 / 2 - 1 / p) = Real.sqrt (mp p) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
    have hhalf : (1 / 2 - 1 / p : ℝ) = (1 - 2 / p) * (1 / 2) := by ring
    have hdstar_nn : 0 ≤ dStar d p := zero_le_one.trans (hd1.trans hd_le_dstar)
    rw [hhalf, Real.rpow_mul hdstar_nn, Real.rpow_mul hd_pos.le, hpow_eq,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (zero_le_one.trans hm_ge1)]
  exact ⟨hm_ge1, hm_le, hd_le_dstar, hd1.trans hd_le_dstar, hpow_eq, hsqrt_eq⟩

/-- Lower and upper bounds on `capF2 d p` for `1 ≤ d` and `2 ≤ p`. -/
theorem capF2_bounds {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    (d : ℝ) ^ (1 - 2 / p) / 2 < capF2 d p ∧
      1 ≤ (d : ℝ) ^ (1 - 2 / p) * capF2 d p ∧
      capF2 d p ≤ (3 / 2 : ℝ) * (d : ℝ) ^ (1 - 2 / p) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1m2p_nn : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have hd_pow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) := Real.one_le_rpow hd1 h1m2p_nn
  rw [capF2_apply]
  refine ⟨by linarith, ?_, by linarith⟩
  calc (1 : ℝ) ≤ 1 * (1 + 1 / 2) := by norm_num
    _ ≤ (d : ℝ) ^ (1 - 2 / p) * (1 + (d : ℝ) ^ (1 - 2 / p) / 2) := by gcongr

/-- Positivity and upper bound `0 < epsP p ≤ 1` for `2 ≤ p`. -/
theorem epsP_bounds {p : ℝ} (hp : 2 ≤ p) : 0 < epsP p ∧ epsP p ≤ 1 := by
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  rw [epsP_apply]
  exact ⟨lt_min zero_lt_one (one_div_pos.2 hlog), min_le_left _ _⟩

/-- Branch characterization of `realWidthProfile p n dstar` relative to `dstar`. -/
theorem realWidthProfile_branch {p n dstar : ℝ} (hp : 2 ≤ p) (hn : 0 ≤ n) (hd : 0 < dstar) :
    (n ≤ dstar → realWidthProfile p n dstar = n ^ (1 / dualExp p)) ∧
      (dstar ≤ n → realWidthProfile p n dstar = dstar ^ (1 / 2 - 1 / p) * Real.sqrt n) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hexp : 1 / dualExp p = (1 / 2 - 1 / p) + 1 / 2 := by
    rw [dualExp_apply]; field_simp; ring
  have h12p_nn : 0 ≤ 1 / 2 - 1 / p := by
    rw [sub_nonneg, one_div_le_one_div hp0 zero_lt_two]; exact hp
  have h1r_pos : 1 / dualExp p ≠ 0 := by
    have := (one_lt_dualExp_le_two hp).1; exact one_div_ne_zero (by linarith)
  rw [realWidthProfile_apply, hexp, Real.sqrt_eq_rpow]
  refine ⟨fun hle ↦ min_eq_left ?_, fun hge ↦ min_eq_right ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hn_pos
    · rw [← hexp, Real.zero_rpow h1r_pos, Real.zero_rpow (by norm_num), mul_zero]
    · rw [Real.rpow_add hn_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn hle h12p_nn)
        (Real.rpow_nonneg hn_pos.le _)
  · have hn_pos : 0 < n := hd.trans_le hge
    rw [Real.rpow_add hn_pos]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hge h12p_nn)
      (Real.rpow_nonneg hn_pos.le _)

/-- Scaling inequality `realWidthProfile p (q * v) (dStar d p) ≤
max (q^(1/r)) (√(mp p * q)) * widthProfile p v d` (`eq:profile-scaling`). -/
theorem realWidthProfile_scale {d : ℕ} {p q v : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hq : 0 ≤ q)
    (hv : 0 ≤ v) :
    realWidthProfile p (q * v) (dStar d p) ≤
      max (q ^ (1 / dualExp p)) (Real.sqrt (mp p * q)) * widthProfile p v d := by
  obtain ⟨hm1, _, _, _, _, hsqrt_d⟩ := dStar_identities hd hp
  set M := max (q ^ (1 / dualExp p)) (Real.sqrt (mp p * q))
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg hq _) (le_max_left _ _)
  rw [realWidthProfile_apply, ← realWidthProfile_nat, realWidthProfile_apply,
    mul_min_of_nonneg _ _ hM_nn]
  refine min_le_min ?_ ?_
  · rw [Real.mul_rpow hq hv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hv _)
  · rw [Real.sqrt_mul hq, hsqrt_d]
    have hM_right : Real.sqrt (mp p) * Real.sqrt q ≤ M := by
      rw [← Real.sqrt_mul (zero_le_one.trans hm1)]
      exact le_max_right _ _
    calc Real.sqrt (mp p) * (d : ℝ) ^ (1 / 2 - 1 / p) * (Real.sqrt q * Real.sqrt v)
        = (Real.sqrt (mp p) * Real.sqrt q) * ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt v) := by
          ring
      _ ≤ M * ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt v) :=
          mul_le_mul_of_nonneg_right hM_right
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (Real.sqrt_nonneg v))

/-- Subadditivity of `x ↦ x ^ e` on `[0, ∞)` for `0 < e ≤ 1`. -/
theorem rpow_add_le_add_rpow {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he0 : 0 < e) (he1 : e ≤ 1) : (a + b) ^ e ≤ a ^ e + b ^ e := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow he0.ne']
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow he0.ne']
    · have hab : 0 < a + b := add_pos ha_pos hb_pos
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ e := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg ha_pos.le hab.le) ((div_le_one hab).2 (by linarith)) he0.le he1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ e := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg hb_pos.le hab.le) ((div_le_one hab).2 (by linarith)) he0.le he1
      rw [Real.div_rpow ha_pos.le hab.le] at h1
      rw [Real.div_rpow hb_pos.le hab.le] at h2
      have hsum : (1 : ℝ) ≤ (a ^ e + b ^ e) / (a + b) ^ e := by
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab.ne']
          _ ≤ a ^ e / (a + b) ^ e + b ^ e / (a + b) ^ e := add_le_add h1 h2
          _ = (a ^ e + b ^ e) / (a + b) ^ e := (add_div _ _ _).symm
      exact (one_le_div (Real.rpow_pos_of_pos hab e)).1 hsum

/-- Subadditivity shift `widthProfile p (1 + n) d ≤ 1 + widthProfile p n d`. -/
theorem widthProfile_one_add_le {d : ℕ} {p n : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hn : 0 ≤ n) :
    widthProfile p (1 + n) d ≤ 1 + widthProfile p n d := by
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1r_pos : 0 < 1 / dualExp p := one_div_pos.2 (zero_lt_one.trans hr1)
  have h1r_le1 : 1 / dualExp p ≤ 1 :=
    (one_div_le (zero_lt_one.trans hr1) zero_lt_one).2 (by linarith)
  rw [← realWidthProfile_nat, ← realWidthProfile_nat]
  rcases le_or_gt n (d : ℝ) with hnd | hdn
  · rw [(realWidthProfile_branch hp hn hd_pos).1 hnd, realWidthProfile_apply]
    refine (min_le_left _ _).trans ?_
    simpa [Real.one_rpow] using rpow_add_le_add_rpow zero_le_one hn h1r_pos h1r_le1
  · rw [(realWidthProfile_branch hp hn hd_pos).2 hdn.le, realWidthProfile_apply]
    refine (min_le_right _ _).trans ?_
    have hdiff : Real.sqrt (1 + n) - Real.sqrt n ≤ 1 / (2 * Real.sqrt d) := by
      have hpos : 0 < Real.sqrt (1 + n) + Real.sqrt n := by
        have : 0 < Real.sqrt (1 + n) := Real.sqrt_pos.2 (by linarith)
        linarith [Real.sqrt_nonneg n]
      have hmul_eq : (Real.sqrt (1 + n) - Real.sqrt n) * (Real.sqrt (1 + n) + Real.sqrt n) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hn]; ring
      have h2d : 2 * Real.sqrt d ≤ Real.sqrt (1 + n) + Real.sqrt n := by
        have hs1 : Real.sqrt d ≤ Real.sqrt n := Real.sqrt_le_sqrt hdn.le
        have hs2 : Real.sqrt d ≤ Real.sqrt (1 + n) := Real.sqrt_le_sqrt (by linarith)
        linarith
      calc Real.sqrt (1 + n) - Real.sqrt n
          = 1 / (Real.sqrt (1 + n) + Real.sqrt n) := eq_div_of_mul_eq hpos.ne' hmul_eq
        _ ≤ 1 / (2 * Real.sqrt d) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h2d
    have hcoeff : (d : ℝ) ^ (1 / 2 - 1 / p) / (2 * Real.sqrt d) ≤ 1 := by
      rw [Real.sqrt_eq_rpow]
      have hdiv : (d : ℝ) ^ (1 / 2 - 1 / p) / (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (-1 / p) := by
        rw [← Real.rpow_sub hd_pos]; congr 1; ring
      have hdp : (d : ℝ) ^ (-1 / p) ≤ 1 := by
        simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hd1
          (by rw [neg_div, neg_nonpos]; positivity : (-1 / p : ℝ) ≤ 0)
      calc (d : ℝ) ^ (1 / 2 - 1 / p) / (2 * (d : ℝ) ^ (1 / 2 : ℝ))
          = ((d : ℝ) ^ (1 / 2 - 1 / p) / (d : ℝ) ^ (1 / 2 : ℝ)) / 2 := by ring
        _ = (d : ℝ) ^ (-1 / p) / 2 := by rw [hdiv]
        _ ≤ 1 / 2 := div_le_div_of_nonneg_right hdp zero_le_two
        _ ≤ 1 := by norm_num
    have hnn : 0 ≤ (d : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_nonneg hd_pos.le _
    calc (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (1 + n)
        = (d : ℝ) ^ (1 / 2 - 1 / p) * (Real.sqrt (1 + n) - Real.sqrt n) +
            (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n := by ring
      _ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * (1 / (2 * Real.sqrt d)) +
            (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n := by gcongr
      _ = (d : ℝ) ^ (1 / 2 - 1 / p) / (2 * Real.sqrt d) +
            (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n := by ring
      _ ≤ 1 + (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n := by gcongr

/-- Uniform radial-factor bound `epsP p ^ (-(1 / (p - 1))) ≤ Real.exp (1 / 8)` for `2 ≤ p`. -/
theorem epsP_rpow_neg_le_exp {p : ℝ} (hp : 2 ≤ p) :
    epsP p ^ (-(1 / (p - 1))) ≤ Real.exp (1 / 8 : ℝ) := by
  rcases le_or_gt p (Real.exp 1) with hpe | hpe
  · have hlog_le : Real.log p ≤ 1 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hpe
    have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
    have h1_div : 1 ≤ 1 / Real.log p := (one_le_div hlog_pos).2 hlog_le
    have heps : epsP p = 1 := by rw [epsP_apply, min_eq_left h1_div]
    rw [heps, Real.one_rpow, Real.one_le_exp_iff]
    norm_num
  · have hlog_gt : 1 < Real.log p := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hpe
    have hlog_pos : 0 < Real.log p := zero_lt_one.trans hlog_gt
    have heps : epsP p = (Real.log p)⁻¹ := by
      rw [epsP_apply, one_div, min_eq_right (inv_le_one_of_one_le₀ hlog_gt.le)]
    rw [heps, Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv,
      Real.rpow_def_of_pos hlog_pos, Real.exp_le_exp]
    have hmul_eq : Real.log (Real.log p) * (1 / (p - 1)) = Real.log (Real.log p) / (p - 1) := by
      ring
    rw [hmul_eq, div_le_iff₀ (by linarith : 0 < p - 1)]
    have hstep1 : Real.log (Real.log p) ≤ Real.log (8 / 5 : ℝ) + (5 / 8 : ℝ) * Real.log p - 1 := by
      have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 8) hlog_pos)
      rw [Real.log_mul (by norm_num) hlog_pos.ne',
        show (5 / 8 : ℝ) = (8 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hstep2 : Real.log p ≤ Real.log 5 + p / 5 - 1 := by
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : 0 < p) (by norm_num : (0 : ℝ) < 5))
      rw [Real.log_div (by linarith : p ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)] at h
      linarith
    have hexp_85 : (8 / 5 : ℝ) < Real.exp (48 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 48 / 100) 4
      have hnum : (8 / 5 : ℝ) < ∑ k ∈ Finset.range 4, (48 / 100 : ℝ) ^ k / (Nat.factorial k) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      exact hnum.trans_le hsum
    have hlog_85 : Real.log (8 / 5 : ℝ) < 48 / 100 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp_85
    have hexp_5 : (5 : ℝ) < Real.exp (162 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 162 / 100) 7
      have hnum : (5 : ℝ) < ∑ k ∈ Finset.range 7, (162 / 100 : ℝ) ^ k / (Nat.factorial k) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      exact hnum.trans_le hsum
    have hlog_5 : Real.log 5 < 162 / 100 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp_5
    linarith

/-- Uniform constant upper bound `tuningUpsilon p ≤ 5 * √3 * exp (1 / 8) + 3` (`< 13`)
and endpoint value `tuningUpsilon 2 = 5`. -/
theorem tuningUpsilon_bounds {p : ℝ} (hp : 2 ≤ p) :
    tuningUpsilon p ≤ 5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) + 3 ∧
      tuningUpsilon p < 13 ∧ tuningUpsilon 2 = 5 := by
  have hbk := one_le_barKappa_lt hp
  have h3_le : (3 : ℝ) ^ (1 / 2 - 1 / p) ≤ Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) < 1 / p := by positivity
      linarith)
  have hrad : 5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))) ≤
      5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h3_le (by norm_num))
      (epsP_rpow_neg_le_exp hp) (Real.rpow_nonneg (epsP_bounds hp).1.le _) (by positivity)
  have hquad : Real.sqrt 6 * (barKappa p / mp p) ≤ 3 * Real.sqrt 6 := by
    have hratio : barKappa p / mp p ≤ 3 := by
      rcases le_or_gt p 3 with hp3 | hp3
      · rw [mp_apply, min_eq_right (by linarith)]
        have h1 : barKappa p / barKappa p ^ (p - 2) = barKappa p ^ (3 - p) := by
          nth_rw 1 [← Real.rpow_one (barKappa p)]
          rw [← Real.rpow_sub (by linarith [hbk.1])]
          congr 1; ring
        rw [h1]
        have h2 : barKappa p ^ (3 - p) ≤ barKappa p ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbk.1 (by linarith)
        rw [Real.rpow_one] at h2
        exact h2.trans (hbk.2.le.trans hp3)
      · rw [mp_apply, min_eq_left (by linarith), Real.rpow_one,
          div_self (by linarith [hbk.1])]
        norm_num
    exact mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg 6) |>.trans_eq (mul_comm _ _)
  have hcmp : 3 * Real.sqrt 6 ≤ 5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := Real.one_le_exp (by norm_num)
    have h36 : 3 * Real.sqrt 6 ≤ 5 * Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg 3,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.sqrt_nonneg 3]
  have heps1 : (if 2 < p then 3 * epsP p else 0) ≤ 3 := by
    split_ifs
    · linarith [(epsP_bounds hp).2]
    · norm_num
  have hups_le : tuningUpsilon p ≤ 5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) + 3 := by
    rw [tuningUpsilon_apply, tuningUpsilon0_def]
    exact add_le_add (max_le hrad (hquad.trans hcmp)) heps1
  have hexp_18 : Real.exp (1 / 8 : ℝ) < 1143 / 1000 := by
    have hexp_m : Real.exp (-(1 / 8 : ℝ)) ≥ 1 - 1 / 8 := Real.one_sub_le_exp_neg (1 / 8)
    rw [Real.exp_neg] at hexp_m
    have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
      have h78 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right h78 (Real.exp_pos (1 / 8 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    linarith
  have hsqrt3 : Real.sqrt 3 < 1733 / 1000 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hlt13 : tuningUpsilon p < 13 := by
    have hprod : 5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) < 5 * (1733 / 1000) * (1143 / 1000) :=
      mul_lt_mul (by linarith) hexp_18.le (Real.exp_pos _) (by positivity)
    norm_num at hprod
    linarith
  have htwo : tuningUpsilon 2 = 5 := by
    have hlog2_lt1 : Real.log 2 < 1 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      simpa [Real.log_exp] using Real.log_lt_log zero_lt_two he2
    have heps2 : epsP 2 = 1 := by
      rw [epsP_apply, min_eq_left ((one_le_div (Real.log_pos one_lt_two)).2 hlog2_lt1.le)]
    have hmp2 : mp 2 = 1 := by simp [mp_apply]
    have hsqrt6_bk : Real.sqrt 6 * barKappa 2 < 5 := by
      have hbk2_le : barKappa 2 ≤ (2 + Real.sqrt 3) / 2 := by
        rw [barKappa_def]
        exact (min_le_left _ _).trans_eq (by rw [tildeKappa_apply]; norm_num)
      have hlt5 : Real.sqrt 6 * ((2 + Real.sqrt 3) / 2) < 5 := by
        have hsq63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by norm_num), show (6 * 3 : ℝ) = 3 ^ 2 * 2 by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have hsq2 : Real.sqrt 2 < 142 / 100 := by
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
        have hsq6 : Real.sqrt 6 < 245 / 100 := by
          nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        calc Real.sqrt 6 * ((2 + Real.sqrt 3) / 2)
            = Real.sqrt 6 + (Real.sqrt 6 * Real.sqrt 3) / 2 := by ring
          _ = Real.sqrt 6 + (3 * Real.sqrt 2) / 2 := by rw [hsq63]
          _ < 5 := by linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbk2_le (Real.sqrt_nonneg 6)) hlt5
    rw [tuningUpsilon_apply, tuningUpsilon0_def]
    simp only [lt_irrefl, ↓reduceIte, add_zero, sub_self, Real.rpow_zero, mul_one, heps2, hmp2,
      div_one, Real.one_rpow]
    exact max_eq_left hsqrt6_bk.le
  exact ⟨hups_le, hlt13, htwo⟩

end ProfileAndConstants

/-! ### 2. Step-Wise Stability, Potential Deficit, and Phase Transitions -/

section TuningSteps

/-- Feasibility and positivity of the tuned temperatures `(beta1, beta2)` for `1 ≤ d`, `2 ≤ p`,
`0 ≤ u`. -/
theorem beta_pos_and_actionOf_mem {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hu : 0 ≤ u)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 < beta1 d p u ∧ 0 ≤ beta2 d p u ∧ actionOf p u y ∈ lpBall d p := by
  have hp1 : 1 < p := by linarith
  have heps := (epsP_bounds hp).1
  have hm1 := (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := by
    have := (capF2_bounds hd hp).1; exact lt_of_le_of_lt (by positivity) this
  have hβ2_nn : 0 ≤ beta2 d p u := by
    rw [beta2_apply]; split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hβ1_pos : 0 < beta1 d p u := by
    rw [beta1_apply]; split_ifs with hlt
    · exact mul_pos heps (Real.rpow_pos_of_pos (by linarith) _)
    · rw [beta2_apply, ite_eq_left (not_lt.1 hlt)]
      exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (by linarith)) hF2_pos)
  rw [actionOf_apply]
  exact ⟨hβ1_pos, hβ2_nn, interior_subset (potBQ_effective_dual_point hp1 hβ1_pos hβ2_nn y).2.1⟩

/-- Concave MVT increment bound on `realWidthProfile` (`eq:concave-budget`). -/
theorem realWidthProfile_mvt_increment {p dstar u z : ℝ} (hp : 2 ≤ p) (hd : 0 < dstar)
    (hu : 0 ≤ u) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    (u + z ≤ dstar →
      (1 / dualExp p) * (u + 2) ^ (-1 / p) * z ≤
        realWidthProfile p (u + z) dstar - realWidthProfile p u dstar) ∧
    (dstar ≤ u →
      dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * z ≤
        realWidthProfile p (u + z) dstar - realWidthProfile p u dstar) ∧
    (u < dstar → dstar ≤ u + 2 →
      dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * z ≤
        realWidthProfile p (u + z) dstar - realWidthProfile p u dstar) := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp
  have hp0 : 0 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  have hr_pos : 0 < dualExp p := zero_lt_one.trans hr1
  have h1r_pos : 0 < 1 / dualExp p := one_div_pos.2 hr_pos
  have hexp_m1p : 1 / dualExp p - 1 = -1 / p := by
    rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
  have hm1p_le0 : -1 / p ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
  have h12_le : (1 / 2 : ℝ) ≤ 1 / dualExp p := one_div_le_one_div_of_le hr_pos hr2
  have hpow_d : dstar ^ (-1 / p) = dstar ^ (1 / 2 - 1 / p) / Real.sqrt dstar := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hd]; congr 1; ring
  have hpow_seg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ dstar →
      (1 / dualExp p) * b ^ (-1 / p) * (b - a) ≤
        realWidthProfile p b dstar - realWidthProfile p a dstar := by
    intro a b ha hab hbd
    rw [(realWidthProfile_branch hp ha hd).1 (hab.trans hbd),
      (realWidthProfile_branch hp (ha.trans hab) hd).1 hbd]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (1 / dualExp p)) (Set.Icc a b) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr h1r_pos.le).continuousOn
      have hderiv : ∀ v ∈ Set.Ioo a b,
          HasDerivAt (fun w : ℝ ↦ w ^ (1 / dualExp p))
            ((1 / dualExp p) * v ^ (-1 / p)) v := fun v hv ↦ by
        have hv_pos : 0 < v := ha.trans_lt hv.1
        exact ((hasDerivAt_id' v).rpow_const (p := 1 / dualExp p)
          (Or.inl hv_pos.ne')).congr_deriv (by rw [one_mul, hexp_m1p])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ ↦ v ^ (1 / dualExp p))
        (fun v ↦ (1 / dualExp p) * v ^ (-1 / p)) hlt hcont hderiv
      have hc_le : b ^ (-1 / p) ≤ c ^ (-1 / p) :=
        Real.rpow_le_rpow_of_nonpos (ha.trans_lt hc.1) hc.2.le hm1p_le0
      have hdiff_eq : b ^ (1 / dualExp p) - a ^ (1 / dualExp p) =
          ((1 / dualExp p) * c ^ (-1 / p)) * (b - a) :=
        (div_eq_iff (sub_pos.2 hlt).ne').1 hslope.symm
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le h1r_pos.le)
        (sub_nonneg.2 hab)
  have hsqrt_seg : ∀ a b : ℝ, dstar ≤ a → a ≤ b → b ≤ u + 2 →
      dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * (b - a) ≤
        realWidthProfile p b dstar - realWidthProfile p a dstar := by
    intro a b hda hab hbu
    rw [(realWidthProfile_branch hp (hd.le.trans hda) hd).2 hda,
      (realWidthProfile_branch hp (hd.le.trans (hda.trans hab)) hd).2 (hda.trans hab)]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun v : ℝ ↦ dstar ^ (1 / 2 - 1 / p) * Real.sqrt v)
          (Set.Icc a b) :=
        (continuous_const.mul Real.continuous_sqrt).continuousOn
      have hderiv : ∀ v ∈ Set.Ioo a b,
          HasDerivAt (fun w : ℝ ↦ dstar ^ (1 / 2 - 1 / p) * Real.sqrt w)
            (dstar ^ (1 / 2 - 1 / p) * (2 * Real.sqrt v)⁻¹) v := fun v hv ↦ by
        have hv_pos : 0 < v := hd.trans_le (hda.trans hv.1.le)
        have hdr : HasDerivAt (fun w : ℝ ↦ w ^ (1 / 2 : ℝ)) ((2 * Real.sqrt v)⁻¹) v :=
          ((hasDerivAt_id' v).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hv_pos.ne')).congr_deriv (by
            rw [one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
              Real.rpow_neg hv_pos.le, ← Real.sqrt_eq_rpow, one_div, ← mul_inv])
        simpa only [← Real.sqrt_eq_rpow] using hdr.const_mul (dstar ^ (1 / 2 - 1 / p))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun v : ℝ ↦ dstar ^ (1 / 2 - 1 / p) * Real.sqrt v)
        (fun v ↦ dstar ^ (1 / 2 - 1 / p) * (2 * Real.sqrt v)⁻¹) hlt hcont hderiv
      have hc_pos : 0 < c := hd.trans_le (hda.trans hc.1.le)
      have hinv_le : (2 * Real.sqrt (u + 2))⁻¹ ≤ (2 * Real.sqrt c)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hc.2.le.trans hbu)) zero_le_two)
      have hdiff_eq : dstar ^ (1 / 2 - 1 / p) * Real.sqrt b -
          dstar ^ (1 / 2 - 1 / p) * Real.sqrt a =
          (dstar ^ (1 / 2 - 1 / p) * (2 * Real.sqrt c)⁻¹) * (b - a) :=
        (div_eq_iff (sub_pos.2 hlt).ne').1 hslope.symm
      rw [hdiff_eq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hd.le _)) (sub_nonneg.2 hab)
  have huz_pos : 0 < u + z := by linarith
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, fun hlt hd_le ↦ ?_⟩
  · have h1 := hpow_seg u (u + z) hu (by linarith) hle
    have h2 : (u + 2) ^ (-1 / p) ≤ (u + z) ^ (-1 / p) :=
      Real.rpow_le_rpow_of_nonpos huz_pos (by linarith) hm1p_le0
    have h3 : (1 / dualExp p) * (u + 2) ^ (-1 / p) * z ≤
        (1 / dualExp p) * (u + z) ^ (-1 / p) * (u + z - u) := by
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h1r_pos.le) hz_pos.le
    exact h3.trans h1
  · have h1 := hsqrt_seg u (u + z) hge (by linarith) (by linarith)
    simpa [add_sub_cancel_left] using h1
  · rcases le_or_gt (u + z) dstar with huz_le | huz_gt
    · have h1 := hpow_seg u (u + z) hu (by linarith) huz_le
      have h2 : dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) ≤
          (1 / dualExp p) * (u + z) ^ (-1 / p) := by
        have hb_le : dstar ^ (-1 / p) ≤ (u + z) ^ (-1 / p) :=
          Real.rpow_le_rpow_of_nonpos huz_pos huz_le hm1p_le0
        calc dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))
            ≤ dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt dstar) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hd.le _) (by positivity)
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_le) zero_le_two)
          _ = (1 / 2 : ℝ) * dstar ^ (-1 / p) := by rw [hpow_d]; ring
          _ ≤ (1 / dualExp p) * (u + z) ^ (-1 / p) :=
              mul_le_mul h12_le hb_le (Real.rpow_nonneg hd.le _) h1r_pos.le
      rw [add_sub_cancel_left] at h1
      exact (mul_le_mul_of_nonneg_right h2 hz_pos.le).trans h1
    · have h1 := hpow_seg u dstar hu hlt.le le_rfl
      have h2 := hsqrt_seg dstar (u + z) le_rfl huz_gt.le (by linarith)
      have hc_le : dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) ≤
          (1 / dualExp p) * dstar ^ (-1 / p) := by
        calc dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))
            ≤ dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt dstar) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hd.le _) (by positivity)
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_le) zero_le_two)
          _ = (1 / 2 : ℝ) * dstar ^ (-1 / p) := by rw [hpow_d]; ring
          _ ≤ (1 / dualExp p) * dstar ^ (-1 / p) :=
              mul_le_mul_of_nonneg_right h12_le (Real.rpow_nonneg hd.le _)
      have h1' : dstar ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * (dstar - u) ≤
          realWidthProfile p dstar dstar - realWidthProfile p u dstar :=
        (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.2 hlt.le)).trans h1
      linarith

/-- First part of `eq:complexity-increment` in Proposition `prop:tuning`:
`D_{Φ_t}(y - θ, y) ≤ Υ₀ * (W_p(u + ℓ^+(x, θ), d_*) - W_p(u, d_*))`. -/
theorem tuning_stability_step {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hu : 0 ≤ u)
    (y θ : EuclideanSpace ℝ (Fin d)) (hθ : supportFun p θ ≤ 1) :
    let Φ := potBQ p (beta1 d p u) (beta2 d p u)
    let x := actionOf p u y
    let z := shiftedLoss p x θ
    bregmanDiv Φ (y - θ) y ≤
      tuningUpsilon0 p *
        (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
  have hdstar_pos : 0 < dStar d p := zero_lt_one.trans_le hdstar1
  obtain ⟨hβ1, hβ2, hx_mem⟩ := beta_pos_and_actionOf_mem hd hp hu y
  set Φ := potBQ p (beta1 d p u) (beta2 d p u)
  set x := actionOf p u y
  set z := shiftedLoss p x θ
  have hz0 : 0 ≤ z := shiftedLoss_nonneg hp1 hx_mem θ
  have hz2 : z ≤ 2 := by
    have := shiftedLoss_le_two_mul_supportFun hp1 hx_mem θ
    linarith
  have hmvt := realWidthProfile_mvt_increment hp hdstar_pos hu hz0 hz2
  have hdiv_nonneg :
      0 ≤ realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p) :=
    sub_nonneg.2 (realWidthProfile_mono hp hdstar_pos.le hu (by linarith))
  have hx_grad : gradient Φ y = x := by dsimp [x, Φ]; rw [actionOf_apply]
  rcases lt_or_ge u (dStar d p) with hrad | hquad
  · have hβ2_eq : beta2 d p u = 0 := by rw [beta2_apply, ite_eq_right (not_le.2 hrad)]
    have hβ1_eq : beta1 d p u = epsP p * (u + 2) ^ (1 / dualExp p) := by
      rw [beta1_apply, ite_eq_left hrad]
    have hΦ_eq : Φ = potential (regF1 p) (beta1 d p u) := by
      dsimp [Φ]; rw [hβ2_eq, potBQ_zero_right hp1 hβ1, potential_regF1 hp1 hβ1]
    have hstab := (isShiftedLossStable_def p (dualExp p) (5 / 2) (regF1 p)).1
      (isShiftedLossStable_regF1 hp) (beta1 d p u) hβ1 y θ
    rw [← hΦ_eq, hx_grad] at hstab
    have hratio : (supportFun p θ / beta1 d p u) ^ (dualExp p - 1) ≤
        epsP p ^ (-(1 / (p - 1))) * (u + 2) ^ (-1 / p) := by
      have h1 : supportFun p θ / beta1 d p u ≤ (beta1 d p u)⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hβ1.le) hθ
      have hpow1 : (supportFun p θ / beta1 d p u) ^ (dualExp p - 1) ≤
          (beta1 d p u)⁻¹ ^ (dualExp p - 1) :=
        Real.rpow_le_rpow (div_nonneg (supportFun_nonneg p θ) hβ1.le) h1 (sub_nonneg.2 hr1.le)
      have hnu : dualExp p - 1 = 1 / (p - 1) := by
        rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
      have hexp_p : (1 / dualExp p) * (1 / (p - 1)) = 1 / p := by
        rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0), hp0.ne']
      have heps_pos : 0 < epsP p := (epsP_bounds hp).1
      have hu2_pos : 0 < u + 2 := by linarith
      refine hpow1.trans_eq ?_
      rw [hβ1_eq, hnu,
        Real.inv_rpow (mul_nonneg heps_pos.le (Real.rpow_nonneg hu2_pos.le _)),
        Real.mul_rpow heps_pos.le (Real.rpow_nonneg hu2_pos.le _), mul_inv,
        ← Real.rpow_neg heps_pos.le, ← Real.rpow_neg (Real.rpow_nonneg hu2_pos.le _),
        ← Real.rpow_mul hu2_pos.le, mul_neg, hexp_p, neg_div]
    have hstep : bregmanDiv Φ (y - θ) y ≤
        (5 / 2 : ℝ) * epsP p ^ (-(1 / (p - 1))) * (u + 2) ^ (-1 / p) * z := by
      refine hstab.trans ?_
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 5 / 2)) hz0
      linarith
    rcases lt_or_ge (u + 2) (dStar d p) with hcase1 | hcase2
    · have hmvt1 := hmvt.1 (by linarith)
      have h12_le : (1 / 2 : ℝ) ≤ 1 / dualExp p :=
        one_div_le_one_div_of_le (zero_lt_one.trans hr1) hr2
      have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 - 1 / p) := Real.one_le_rpow (by norm_num)
        (by rw [sub_nonneg, one_div_le_one_div hp0 zero_lt_two]; exact hp)
      have hups_ge : 5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))) ≤
          tuningUpsilon0 p := by rw [tuningUpsilon0_def]; exact le_max_left _ _
      have he_nn : 0 ≤ epsP p ^ (-(1 / (p - 1))) := Real.rpow_nonneg (epsP_bounds hp).1.le _
      have h5e_nn : 0 ≤ 5 * epsP p ^ (-(1 / (p - 1))) := mul_nonneg (by norm_num) he_nn
      calc bregmanDiv Φ (y - θ) y
          ≤ (5 / 2 : ℝ) * epsP p ^ (-(1 / (p - 1))) * (u + 2) ^ (-1 / p) * z := hstep
        _ = 5 * epsP p ^ (-(1 / (p - 1))) * ((1 / 2 : ℝ) * (u + 2) ^ (-1 / p) * z) := by ring
        _ ≤ 5 * epsP p ^ (-(1 / (p - 1))) * ((1 / dualExp p) * (u + 2) ^ (-1 / p) * z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h12_le (Real.rpow_nonneg (by linarith) _)) hz0) h5e_nn
        _ ≤ 5 * epsP p ^ (-(1 / (p - 1))) *
              (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) :=
            mul_le_mul_of_nonneg_left hmvt1 h5e_nn
        _ ≤ (5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1)))) *
              (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) := by
            have h1 : 5 * epsP p ^ (-(1 / (p - 1))) ≤
                5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))) := by
              rw [show 5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))) =
                (3 : ℝ) ^ (1 / 2 - 1 / p) * (5 * epsP p ^ (-(1 / (p - 1)))) by ring]
              exact le_mul_of_one_le_left h5e_nn h3_ge
            exact mul_le_mul_of_nonneg_right h1 hdiv_nonneg
        _ ≤ tuningUpsilon0 p *
              (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) :=
            mul_le_mul_of_nonneg_right hups_ge hdiv_nonneg
    · have hmvt3 := hmvt.2.2 hrad hcase2
      have hu3 : (u + 2) / dStar d p ≤ 3 := by
        rw [div_le_iff₀ hdstar_pos]; linarith
      have h12p_nn : 0 ≤ 1 / 2 - 1 / p := by
        rw [sub_nonneg, one_div_le_one_div hp0 zero_lt_two]; exact hp
      have hpow_3 : ((u + 2) / dStar d p) ^ (1 / 2 - 1 / p) ≤ (3 : ℝ) ^ (1 / 2 - 1 / p) :=
        Real.rpow_le_rpow (by positivity) hu3 h12p_nn
      have hfac_eq : (u + 2) ^ (-1 / p) =
          2 * ((u + 2) / dStar d p) ^ (1 / 2 - 1 / p) *
            (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))) := by
        rw [Real.div_rpow (by linarith) hdstar_pos.le, Real.sqrt_eq_rpow]
        have hu_pos : 0 < u + 2 := by linarith
        have hcomb : (u + 2) ^ (1 / 2 - 1 / p) / (u + 2) ^ (1 / 2 : ℝ) = (u + 2) ^ (-1 / p) := by
          rw [← Real.rpow_sub hu_pos]; congr 1; ring
        have hd_ne : dStar d p ^ (1 / 2 - 1 / p) ≠ 0 :=
          (Real.rpow_pos_of_pos hdstar_pos _).ne'
        have hu_ne : (u + 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
        calc (u + 2) ^ (-1 / p) = (u + 2) ^ (1 / 2 - 1 / p) / (u + 2) ^ (1 / 2 : ℝ) := hcomb.symm
          _ = 2 * ((u + 2) ^ (1 / 2 - 1 / p) / dStar d p ^ (1 / 2 - 1 / p)) *
                (dStar d p ^ (1 / 2 - 1 / p) / (2 * (u + 2) ^ (1 / 2 : ℝ))) := by
              field_simp [hd_ne, hu_ne]
      have hups_ge : 5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))) ≤
          tuningUpsilon0 p := by rw [tuningUpsilon0_def]; exact le_max_left _ _
      calc bregmanDiv Φ (y - θ) y
          ≤ (5 / 2 : ℝ) * epsP p ^ (-(1 / (p - 1))) * (u + 2) ^ (-1 / p) * z := hstep
        _ = (5 * ((u + 2) / dStar d p) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1)))) *
              (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * z) := by
            rw [hfac_eq]; ring
        _ ≤ (5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1)))) *
              (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) := by
            have he_nn : 0 ≤ epsP p ^ (-(1 / (p - 1))) := Real.rpow_nonneg (epsP_bounds hp).1.le _
            exact mul_le_mul (by gcongr) hmvt3 (by positivity) (by positivity)
        _ ≤ tuningUpsilon0 p *
              (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) :=
            mul_le_mul_of_nonneg_right hups_ge hdiv_nonneg
  · have hβ1_eq : beta1 d p u = beta2 d p u := by rw [beta1_apply, ite_eq_right (not_lt.2 hquad)]
    have hβ2_pos : 0 < beta2 d p u := by rwa [← hβ1_eq]
    have hβ2_form : beta2 d p u = Real.sqrt (mp p * (u + 2) / capF2 d p) := by
      rw [beta2_apply, ite_eq_left hquad]
    have hΦ_eq : Φ = potential (regF2 p) (beta2 d p u) := by
      dsimp [Φ]; rw [hβ1_eq, potential_regF2 p hβ2_pos]
    have hstab := (isShiftedLossStable_def p 2 (barKappa p) (regF2 p)).1
      (isShiftedLossStable_regF2 hp) (beta2 d p u) hβ2_pos y θ
    rw [← hΦ_eq, hx_grad] at hstab
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hstab
    have hstep : bregmanDiv Φ (y - θ) y ≤ (barKappa p / beta2 d p u) * z := by
      have h1 : barKappa p * (supportFun p θ / beta2 d p u) * z ≤
          (barKappa p / beta2 d p u) * z := by
        have hk := (one_le_barKappa_lt hp).1
        have hratio : supportFun p θ / beta2 d p u ≤ (beta2 d p u)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hβ2_pos.le) hθ
        calc barKappa p * (supportFun p θ / beta2 d p u) * z
            ≤ barKappa p * (beta2 d p u)⁻¹ * z := by gcongr
          _ = (barKappa p / beta2 d p u) * z := by rw [div_eq_mul_inv]
      exact hstab.trans h1
    have hmvt2 := hmvt.2.1 hquad
    obtain ⟨hm1, _, _, _, _, hsqrt_d⟩ := dStar_identities hd hp
    have hF2_le := (capF2_bounds hd hp).2.2
    have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
    have hd_pos : (0 : ℝ) < d := by positivity
    have hdp_pos : 0 < (d : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hd_pos _
    have hratio_le : barKappa p / beta2 d p u ≤
        Real.sqrt 6 * (barKappa p / mp p) *
          (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))) := by
      have hsqrt_F2 : Real.sqrt (capF2 d p) ≤
          Real.sqrt (3 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
        calc Real.sqrt (capF2 d p)
            ≤ Real.sqrt ((3 / 2 : ℝ) * (d : ℝ) ^ (1 - 2 / p)) := Real.sqrt_le_sqrt hF2_le
          _ = Real.sqrt (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) ^ (1 - 2 / p)) :=
              Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt (3 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
              congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
      have h2s : 2 * Real.sqrt (3 / 2 : ℝ) = Real.sqrt 6 := by
        have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        nth_rw 1 [h2_eq]
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hβ_eq : beta2 d p u =
          Real.sqrt (mp p) * Real.sqrt (u + 2) / Real.sqrt (capF2 d p) := by
        rw [hβ2_form, Real.sqrt_div (by positivity), Real.sqrt_mul (zero_le_one.trans hm1)]
      have hsqrt_m : Real.sqrt (mp p) * Real.sqrt (mp p) = mp p :=
        Real.mul_self_sqrt (zero_le_one.trans hm1)
      have hsm_pos : 0 < Real.sqrt (mp p) := Real.sqrt_pos.2 (zero_lt_one.trans_le hm1)
      have hsu_pos : 0 < Real.sqrt (u + 2) := Real.sqrt_pos.2 (by linarith)
      have hm_ne : mp p ≠ 0 := (zero_lt_one.trans_le hm1).ne'
      have hbk_nn : 0 ≤ barKappa p := zero_le_one.trans (one_le_barKappa_lt hp).1
      calc barKappa p / beta2 d p u
          = (2 * (barKappa p / mp p) * (Real.sqrt (capF2 d p) / (d : ℝ) ^ (1 / 2 - 1 / p))) *
              (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))) := by
            rw [hβ_eq, hsqrt_d]
            field_simp [hF2_pos.ne', hsm_pos.ne', hsu_pos.ne', hdp_pos.ne', hm_ne]
            rw [Real.sq_sqrt (zero_le_one.trans hm1)]
        _ ≤ (2 * (barKappa p / mp p) * Real.sqrt (3 / 2 : ℝ)) *
              (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))) := by
            have hdiv_le :
                Real.sqrt (capF2 d p) / (d : ℝ) ^ (1 / 2 - 1 / p) ≤ Real.sqrt (3 / 2 : ℝ) :=
              (div_le_iff₀ hdp_pos).2 hsqrt_F2
            gcongr
        _ = Real.sqrt 6 * (barKappa p / mp p) *
              (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2))) := by
            rw [show 2 * (barKappa p / mp p) * Real.sqrt (3 / 2 : ℝ) =
              (2 * Real.sqrt (3 / 2 : ℝ)) * (barKappa p / mp p) by ring, h2s]
    have hups_ge : Real.sqrt 6 * (barKappa p / mp p) ≤ tuningUpsilon0 p := by
      rw [tuningUpsilon0_def]; exact le_max_right _ _
    have hcoeff_nn : 0 ≤ Real.sqrt 6 * (barKappa p / mp p) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (zero_le_one.trans (one_le_barKappa_lt hp).1) (zero_le_one.trans hm1))
    calc bregmanDiv Φ (y - θ) y
        ≤ (barKappa p / beta2 d p u) * z := hstep
      _ ≤ (Real.sqrt 6 * (barKappa p / mp p)) *
            (dStar d p ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (u + 2)) * z) := by
          have := mul_le_mul_of_nonneg_right hratio_le hz0
          linarith
      _ ≤ (Real.sqrt 6 * (barKappa p / mp p)) *
            (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) :=
          mul_le_mul_of_nonneg_left hmvt2 hcoeff_nn
      _ ≤ tuningUpsilon0 p *
            (realWidthProfile p (u + z) (dStar d p) - realWidthProfile p u (dStar d p)) :=
          mul_le_mul_of_nonneg_right hups_ge hdiv_nonneg

/-- Second part of `eq:complexity-increment` in Proposition `prop:tuning`:
`0 ≤ h(y) - Φ^{β₁(u), β₂(u)}(y) ≤ tuningCap d p u`. -/
theorem tuning_support_deficit {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hu : 0 ≤ u)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportFun p y - potBQ p (beta1 d p u) (beta2 d p u) y ∧
      supportFun p y - potBQ p (beta1 d p u) (beta2 d p u) y ≤ tuningCap d p u := by
  obtain ⟨hβ1, hβ2, _⟩ := beta_pos_and_actionOf_mem hd hp hu y
  have hdef := supportFun_sub_potBQ_bounds hp hβ1 hβ2 y
  refine ⟨hdef.1, hdef.2.trans ?_⟩
  set W := realWidthProfile p u (dStar d p)
  have hW_nn : 0 ≤ W :=
    realWidthProfile_nonneg p hu (by linarith [(dStar_identities hd hp).2.2.2.1])
  have h1c : (1 : ℝ) < hybridC p := (one_lt_hybridC_lt_two hp).1
  have hβ1_le : beta1 d p u ≤ hybridC p + W := by
    rcases lt_or_ge u (dStar d p) with hlt | hge
    · rw [beta1_apply, ite_eq_left hlt]
      have heps1 : epsP p ≤ 1 := (epsP_bounds hp).2
      obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
      have h1r_pos : 0 < 1 / dualExp p := one_div_pos.2 (zero_lt_one.trans hr1)
      have h1r_le1 : 1 / dualExp p ≤ 1 :=
        (one_div_le (zero_lt_one.trans hr1) zero_lt_one).2 (by linarith)
      have hrpow := rpow_add_le_add_rpow hu zero_le_two h1r_pos h1r_le1
      have hc_eq : (2 : ℝ) ^ (1 / dualExp p) = hybridC p := (hybridC_apply p).symm
      have hW_eq : W = u ^ (1 / dualExp p) :=
        (realWidthProfile_branch hp hu (by linarith [(dStar_identities hd hp).2.2.2.1])).1 hlt.le
      calc epsP p * (u + 2) ^ (1 / dualExp p)
          ≤ 1 * (u + 2) ^ (1 / dualExp p) :=
            mul_le_mul_of_nonneg_right heps1 (Real.rpow_nonneg (by linarith) _)
        _ = (u + 2) ^ (1 / dualExp p) := one_mul _
        _ ≤ u ^ (1 / dualExp p) + 2 ^ (1 / dualExp p) := hrpow
        _ = hybridC p + W := by rw [hc_eq, ← hW_eq, add_comm]
    · obtain ⟨hm1, _, _, hdstar1, _, hsqrt_d⟩ := dStar_identities hd hp
      have hp0 : 0 < p := by linarith
      have hd_pos : (0 : ℝ) < d := by positivity
      have hd_12p : 0 < (d : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hd_pos _
      have hF2_ge1 : 1 ≤ (d : ℝ) ^ (1 - 2 / p) * capF2 d p := (capF2_bounds hd hp).2.1
      have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
      have hsq_u : Real.sqrt (u + 2) ≤ Real.sqrt u + 1 / Real.sqrt (dStar d p) := by
        have hsd_pos : 0 < Real.sqrt (dStar d p) := Real.sqrt_pos.2 (by linarith)
        have hsd_le : Real.sqrt (dStar d p) ≤ Real.sqrt u := Real.sqrt_le_sqrt hge
        have h1 : 1 ≤ Real.sqrt u / Real.sqrt (dStar d p) := (one_le_div hsd_pos).2 hsd_le
        have hsq : u + 2 ≤ (Real.sqrt u + 1 / Real.sqrt (dStar d p)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hu, div_pow, one_pow, Real.sq_sqrt (by linarith)]
          have hcross : 2 ≤ 2 * Real.sqrt u * (1 / Real.sqrt (dStar d p)) := by
            calc (2 : ℝ) = 2 * 1 := by ring
              _ ≤ 2 * (Real.sqrt u / Real.sqrt (dStar d p)) := by linarith
              _ = 2 * Real.sqrt u * (1 / Real.sqrt (dStar d p)) := by ring
          have hinv_nn : 0 ≤ 1 / dStar d p := by positivity
          nlinarith
        exact (Real.sqrt_le_left (by positivity)).2 hsq
      have hW_eq : W = dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u :=
        (realWidthProfile_branch hp hu (by linarith)).2 hge
      have hβ2_eq : beta2 d p u = Real.sqrt (mp p) * Real.sqrt (u + 2) / Real.sqrt (capF2 d p) := by
        rw [beta2_apply, ite_eq_left hge, Real.sqrt_div (by positivity),
          Real.sqrt_mul (zero_le_one.trans hm1)]
      have hm_dstar : Real.sqrt (mp p) / Real.sqrt (dStar d p) ≤ 1 / (d : ℝ) ^ (1 / 2 - 1 / p) := by
        have hd_pow : dStar d p ^ (1 / 2 - 1 / p) ≤ Real.sqrt (dStar d p) := by
          rw [Real.sqrt_eq_rpow]
          have h1p : (0 : ℝ) < 1 / p := by positivity
          exact Real.rpow_le_rpow_of_exponent_le hdstar1 (by linarith)
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) hd_12p, one_mul, ← hsqrt_d]
        exact hd_pow
      have hden_ge1 : 1 ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (capF2 d p) := by
        have hsq : 1 ≤ ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (capF2 d p)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hF2_pos.le, ← Real.rpow_natCast, Nat.cast_ofNat,
            ← Real.rpow_mul hd_pos.le, show (1 / 2 - 1 / p) * (2 : ℝ) = 1 - 2 / p by ring]
          exact hF2_ge1
        nlinarith [mul_nonneg hd_12p.le (Real.sqrt_nonneg (capF2 d p))]
      have hβ2_le :
          beta2 d p u ≤ (W + 1) / ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (capF2 d p)) := by
        rw [hβ2_eq, div_le_div_iff₀ (Real.sqrt_pos.2 hF2_pos) (by positivity)]
        have hprod : Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p) ≤ W + 1 := by
          calc Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p)
              ≤ Real.sqrt (mp p) * (Real.sqrt u + 1 / Real.sqrt (dStar d p)) *
                  (d : ℝ) ^ (1 / 2 - 1 / p) := by gcongr
            _ = (Real.sqrt (mp p) * (d : ℝ) ^ (1 / 2 - 1 / p)) * Real.sqrt u +
                  (Real.sqrt (mp p) / Real.sqrt (dStar d p)) * (d : ℝ) ^ (1 / 2 - 1 / p) := by ring
            _ ≤ dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u +
                  (1 / (d : ℝ) ^ (1 / 2 - 1 / p)) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
                rw [← hsqrt_d]; gcongr
            _ = W + 1 := by rw [← hW_eq, one_div_mul_cancel hd_12p.ne']
        calc Real.sqrt (mp p) * Real.sqrt (u + 2) *
                ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (capF2 d p))
            = (Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p)) *
                Real.sqrt (capF2 d p) := by ring
          _ ≤ (W + 1) * Real.sqrt (capF2 d p) :=
              mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)
      have hβ2_le_W1 : beta2 d p u ≤ 1 + W :=
        hβ2_le.trans ((div_le_self (by linarith) hden_ge1).trans_eq (add_comm W 1))
      rw [beta1_apply, ite_eq_right (not_lt.2 hge)]
      linarith
  have hβ2_le : (beta2 d p u / 2) * (d : ℝ) ^ (1 - 2 / p) ≤ (1 + W) / Real.sqrt 2 := by
    rcases lt_or_ge u (dStar d p) with hlt | hge
    · rw [beta2_apply, ite_eq_right (not_le.2 hlt)]
      simp only [zero_div, zero_mul]
      exact div_nonneg (by linarith) (Real.sqrt_nonneg 2)
    · obtain ⟨hm1, _, _, hdstar1, _, hsqrt_d⟩ := dStar_identities hd hp
      have hp0 : 0 < p := by linarith
      have hd_pos : (0 : ℝ) < d := by positivity
      have hd_12p : 0 < (d : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hd_pos _
      have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
      have hW_eq : W = dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u :=
        (realWidthProfile_branch hp hu (by linarith)).2 hge
      have hsq_u : Real.sqrt (u + 2) ≤ Real.sqrt u + 1 / Real.sqrt (dStar d p) := by
        have hsd_pos : 0 < Real.sqrt (dStar d p) := Real.sqrt_pos.2 (by linarith)
        have h1 : 1 ≤ Real.sqrt u / Real.sqrt (dStar d p) :=
          (one_le_div hsd_pos).2 (Real.sqrt_le_sqrt hge)
        have hsq : u + 2 ≤ (Real.sqrt u + 1 / Real.sqrt (dStar d p)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hu, div_pow, one_pow, Real.sq_sqrt (by linarith)]
          have hcross : 2 ≤ 2 * Real.sqrt u * (1 / Real.sqrt (dStar d p)) := by
            calc (2 : ℝ) = 2 * 1 := by ring
              _ ≤ 2 * (Real.sqrt u / Real.sqrt (dStar d p)) := by linarith
              _ = 2 * Real.sqrt u * (1 / Real.sqrt (dStar d p)) := by ring
          have hinv_nn : 0 ≤ 1 / dStar d p := by positivity
          nlinarith
        exact (Real.sqrt_le_left (by positivity)).2 hsq
      have hm_dstar : Real.sqrt (mp p) / Real.sqrt (dStar d p) ≤ 1 / (d : ℝ) ^ (1 / 2 - 1 / p) := by
        have hd_pow : dStar d p ^ (1 / 2 - 1 / p) ≤ Real.sqrt (dStar d p) := by
          rw [Real.sqrt_eq_rpow]
          have h1p : (0 : ℝ) < 1 / p := by positivity
          exact Real.rpow_le_rpow_of_exponent_le hdstar1 (by linarith)
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) hd_12p, one_mul, ← hsqrt_d]
        exact hd_pow
      have hprod : Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p) ≤ 1 + W := by
        calc Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p)
            ≤ Real.sqrt (mp p) * (Real.sqrt u + 1 / Real.sqrt (dStar d p)) *
                (d : ℝ) ^ (1 / 2 - 1 / p) := by gcongr
          _ = (Real.sqrt (mp p) * (d : ℝ) ^ (1 / 2 - 1 / p)) * Real.sqrt u +
                (Real.sqrt (mp p) / Real.sqrt (dStar d p)) * (d : ℝ) ^ (1 / 2 - 1 / p) := by ring
          _ ≤ dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u +
                (1 / (d : ℝ) ^ (1 / 2 - 1 / p)) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
              rw [← hsqrt_d]; gcongr
          _ = 1 + W := by rw [← hW_eq, one_div_mul_cancel hd_12p.ne', add_comm]
      have hd_lt_F2 : (d : ℝ) ^ (1 / 2 - 1 / p) ≤ Real.sqrt 2 * Real.sqrt (capF2 d p) := by
        have hsq :
            ((d : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (capF2 d p)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hF2_pos.le,
            ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hd_pos.le,
            show (1 / 2 - 1 / p) * (2 : ℝ) = 1 - 2 / p by ring]
          linarith [(capF2_bounds hd hp).1]
        nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (capF2 d p))]
      have hd_12_sq :
          (d : ℝ) ^ (1 - 2 / p) = (d : ℝ) ^ (1 / 2 - 1 / p) * (d : ℝ) ^ (1 / 2 - 1 / p) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      have hβ2_eq : beta2 d p u = Real.sqrt (mp p) * Real.sqrt (u + 2) / Real.sqrt (capF2 d p) := by
        rw [beta2_apply, ite_eq_left hge, Real.sqrt_div (by positivity),
          Real.sqrt_mul (zero_le_one.trans hm1)]
      calc (beta2 d p u / 2) * (d : ℝ) ^ (1 - 2 / p)
          = (Real.sqrt (mp p) * Real.sqrt (u + 2) * (d : ℝ) ^ (1 / 2 - 1 / p)) *
              ((d : ℝ) ^ (1 / 2 - 1 / p) / (2 * Real.sqrt (capF2 d p))) := by
            rw [hβ2_eq, hd_12_sq]; ring
        _ ≤ (1 + W) * (Real.sqrt 2 * Real.sqrt (capF2 d p) / (2 * Real.sqrt (capF2 d p))) := by
            gcongr
        _ = (1 + W) / Real.sqrt 2 := by
            field_simp [(Real.sqrt_pos.2 hF2_pos).ne', (Real.sqrt_pos.2 zero_lt_two).ne']
            rw [Real.sq_sqrt zero_le_two]
  rw [tuningCap_apply, ← realWidthProfile_apply]
  calc beta1 d p u + beta2 d p u / 2 * (d : ℝ) ^ (1 - 2 / p)
      ≤ (hybridC p + W) + (1 + W) / Real.sqrt 2 := add_le_add hβ1_le hβ2_le
    _ = hybridC p + 1 / Real.sqrt 2 + (1 + 1 / Real.sqrt 2) * W := by ring

/-- Pointwise change of potential across increasing `u₁ ≤ u₂` (`prop:tuning` transition bound):
nonincreasing within each phase and at all `u₁ ≤ u₂` when `p = 2`; at `p > 2`, increases by at most
`tuningJump d p` at the crossover `u₁ < d_* ≤ u₂`. -/
theorem tuning_pot_step_le {d : ℕ} {p u₁ u₂ : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (y : EuclideanSpace ℝ (Fin d)) :
    potBQ p (beta1 d p u₂) (beta2 d p u₂) y - potBQ p (beta1 d p u₁) (beta2 d p u₁) y ≤
      if u₁ < dStar d p ∧ dStar d p ≤ u₂ then tuningJump d p else 0 := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hβ1₁, hβ2₁, _⟩ := beta_pos_and_actionOf_mem hd hp hu₁ y
  obtain ⟨hβ1₂, hβ2₂, _⟩ := beta_pos_and_actionOf_mem hd hp (hu₁.trans hu) y
  have hb_mono_rad : u₁ < dStar d p → u₂ < dStar d p → beta1 d p u₁ ≤ beta1 d p u₂ := by
    intro h1 h2
    rw [beta1_apply, ite_eq_left h1, beta1_apply, ite_eq_left h2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by
        have := (one_lt_dualExp_le_two hp).1; exact one_div_nonneg.2 (by linarith)))
      (epsP_bounds hp).1.le
  have hq_mono_quad : dStar d p ≤ u₁ → dStar d p ≤ u₂ → beta2 d p u₁ ≤ beta2 d p u₂ := by
    intro h1 h2
    rw [beta2_apply, ite_eq_left h1, beta2_apply, ite_eq_left h2]
    have hm1 := (dStar_identities hd hp).1
    have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hm1)) hF2_pos.le)
  by_cases hcross : u₁ < dStar d p ∧ dStar d p ≤ u₂
  · rw [ite_eq_left hcross]
    rcases eq_or_lt_of_le hp with rfl | hp2_gt
    · rw [tuningJump_apply, ite_eq_right (lt_irrefl _)]
      have hlog2_lt1 : Real.log 2 < 1 := by
        have he2 : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        simpa [Real.log_exp] using Real.log_lt_log zero_lt_two he2
      have heps2 : epsP 2 = 1 := by
        rw [epsP_apply, min_eq_left ((one_le_div (Real.log_pos one_lt_two)).2 hlog2_lt1.le)]
      have hcapF2_2 : capF2 d 2 = 3 / 2 := by
        rw [capF2_apply]; norm_num
      have hmp2 : mp 2 = 1 := by simp [mp_apply]
      have hq_eq : beta2 d 2 u₂ = Real.sqrt (2 * (u₂ + 2) / 3) := by
        rw [beta2_apply, ite_eq_left hcross.2, hmp2, hcapF2_2]
        congr 1; ring
      have hb_eq : beta1 d 2 u₁ = Real.sqrt (u₁ + 2) := by
        rw [beta1_apply, ite_eq_left hcross.1, heps2, one_mul, dualExp_two, Real.sqrt_eq_rpow]
      have h32q : beta1 d 2 u₁ ≤ (3 / 2 : ℝ) * beta2 d 2 u₂ := by
        rw [hb_eq, hq_eq]
        have hsq : u₁ + 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (2 * (u₂ + 2) / 3)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          linarith
        exact (Real.sqrt_le_left (by positivity)).2 hsq
      have hF12 : ∀ x : EuclideanSpace ℝ (Fin d),
          (beta1 d 2 u₁ : EReal) * regF1 2 x ≤
            regBQ 2 (beta2 d 2 u₂) (beta2 d 2 u₂) x := fun x ↦ by
        rw [regBQ_apply, VariationalAnalysis.quadAugment_apply]
        by_cases hxn : primalNorm 2 x ≤ 1
        · have hF1_eq : regF1 2 x = (radialProfile (primalNorm 2 x) : EReal) := by
            rw [regF1_apply, ite_eq_left hxn]
          have hg_le : radialProfile (primalNorm 2 x) ≤ ‖x‖ ^ 2 := by
            have hn2 : primalNorm 2 x = ‖x‖ := by
              rw [← supportFun_two, supportFun_apply, dualExp_two, primalNorm_apply]
            rw [hn2]
            have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
            have hx_le1 : ‖x‖ ≤ 1 := hn2 ▸ hxn
            rw [radialProfile_eq_of_le_one hx_le1]
            rcases eq_or_lt_of_le hx_le1 with hx1 | hx1
            · rw [hx1]; norm_num
            · have hlog : Real.log (1 - ‖x‖) ≤ -‖x‖ := by
                linarith [Real.log_le_sub_one_of_pos (sub_pos.2 hx1)]
              nlinarith [sub_nonneg.2 hx_le1]
          have hF1_nn : 0 ≤ radialProfile (primalNorm 2 x) :=
            radialProfile_nonneg (primalNorm_nonneg 2 x)
          rw [hF1_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hq_nn : 0 ≤ beta2 d 2 u₂ := hβ2₂
          nlinarith [mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ beta2 d 2 u₂ / 2)]
        · have htop : regF1 2 x = ⊤ := by rw [regF1_apply, ite_eq_right hxn]
          rw [htop, EReal.coe_mul_top_of_pos hβ1₁, EReal.coe_mul_top_of_pos (by linarith),
            EReal.top_add_coe]
      have hanti := TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin d))) hF12 y
      have hreg_eq : regBQ (d := d) 2 (beta2 d 2 u₂) (beta2 d 2 u₂) =
          VariationalAnalysis.quadAugment (fun z ↦ (beta2 d 2 u₂ : EReal) * regF1 2 z)
            (beta2 d 2 u₂) := funext fun z ↦ regBQ_apply _ _ _ z
      have hreg2_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (regBQ 2 (beta2 d 2 u₂) (beta2 d 2 u₂)) y ≠ ⊥ := by
        rw [hreg_eq]
        have hΩ1 := isGammaZero_regF1 (d := d) (by norm_num : (1 : ℝ) ≤ 2)
        have hb2_pos : 0 < beta2 d 2 u₂ := by
          rw [beta2_apply, ite_eq_left hcross.2, hmp2, hcapF2_2]
          exact Real.sqrt_pos.2 (by linarith)
        have hF2_gam := isGammaZero_regBQ (d := d) (by norm_num : (1 : ℝ) ≤ 2) hb2_pos hb2_pos.le
        rw [hreg_eq] at hF2_gam
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := 0) (by
          simp [VariationalAnalysis.quadAugment_apply, regF1_apply, primalNorm_zero two_ne_zero]) y
      have hreg1_top : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (beta1 d 2 u₁ : EReal) * regF1 2 x) y ≠ ⊤ := by
        rw [fenchelConjugate_regF1 (by norm_num) hβ1₁ y]; exact EReal.coe_ne_top _
      have hpot1 : potBQ 2 (beta1 d 2 u₁) (beta2 d 2 u₁) y =
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun x ↦ (beta1 d 2 u₁ : EReal) * regF1 2 x) y).toReal := by
        rw [show beta2 d 2 u₁ = 0 by rw [beta2_apply, ite_eq_right (not_le.2 hcross.1)],
          potBQ_zero_right (by norm_num) hβ1₁, ← potential_regF1 (by norm_num) hβ1₁,
          potential_apply]
      have hpot2 : potBQ 2 (beta1 d 2 u₂) (beta2 d 2 u₂) y =
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (regBQ 2 (beta2 d 2 u₂) (beta2 d 2 u₂)) y).toReal := by
        rw [show beta1 d 2 u₂ = beta2 d 2 u₂ by rw [beta1_apply, ite_eq_right (not_lt.2 hcross.2)],
          potBQ_apply]
      rw [hpot2, hpot1, sub_nonpos]
      exact EReal.toReal_le_toReal hanti hreg2_bot hreg1_top
    · rw [tuningJump_apply, ite_eq_left hp2_gt]
      have hup : potBQ p (beta1 d p u₂) (beta2 d p u₂) y ≤ supportFun p y := by
        linarith [(supportFun_sub_potBQ_bounds hp hβ1₂ hβ2₂ y).1]
      have hlow : supportFun p y - potBQ p (beta1 d p u₁) (beta2 d p u₁) y ≤ beta1 d p u₁ := by
        have hq0 : beta2 d p u₁ = 0 := by rw [beta2_apply, ite_eq_right (not_le.2 hcross.1)]
        simpa [hq0] using (supportFun_sub_potBQ_bounds hp hβ1₁ hβ2₁ y).2
      have hb_le : beta1 d p u₁ ≤ epsP p * (dStar d p + 2) ^ (1 / dualExp p) := by
        rw [beta1_apply, ite_eq_left hcross.1]
        have := (one_lt_dualExp_le_two hp).1
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by linarith) (one_div_nonneg.2 (by linarith)))
          (epsP_bounds hp).1.le
      linarith
  · rw [ite_eq_right hcross]
    rcases lt_or_ge u₁ (dStar d p) with h1 | h1
    · have h2 : u₂ < dStar d p := by contrapose! hcross; exact ⟨h1, hcross⟩
      have hq1 : beta2 d p u₁ = 0 := by rw [beta2_apply, ite_eq_right (not_le.2 h1)]
      have hq2 : beta2 d p u₂ = 0 := by rw [beta2_apply, ite_eq_right (not_le.2 h2)]
      rw [hq1, hq2, sub_nonpos]
      exact potBQ_anti_b hp1 hβ1₁ (hb_mono_rad h1 h2) le_rfl y
    · have h2 : dStar d p ≤ u₂ := h1.trans hu
      have hb1 : beta1 d p u₁ = beta2 d p u₁ := by rw [beta1_apply, ite_eq_right (not_lt.2 h1)]
      have hb2 : beta1 d p u₂ = beta2 d p u₂ := by rw [beta1_apply, ite_eq_right (not_lt.2 h2)]
      have hqm := hq_mono_quad h1 h2
      have hβ2_pos₁ : 0 < beta2 d p u₁ := by rwa [← hb1]
      have hβ2_pos₂ : 0 < beta2 d p u₂ := hβ2_pos₁.trans_le hqm
      rw [hb1, hb2, sub_nonpos]
      exact (potBQ_anti_q hp1 hβ2_pos₂ hβ2₁ hqm y).trans (potBQ_anti_b hp1 hβ2_pos₁ hqm hβ2₁ y)

/-- Crossover charge bound `tuningJump d p ≤ (if 2 < p then 3 * epsP p else 0) * W_p(u, d_*)`
for `d_* ≤ u`. -/
theorem tuningJump_le_mul_width {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hu : dStar d p ≤ u) :
    tuningJump d p ≤ (if 2 < p then 3 * epsP p else 0) * realWidthProfile p u (dStar d p) := by
  by_cases hp2 : 2 < p
  · rw [tuningJump_apply, ite_eq_left hp2, ite_eq_left hp2]
    have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
    have hdstar_pos : 0 < dStar d p := zero_lt_one.trans_le hdstar1
    obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
    have h1r_pos : 0 < 1 / dualExp p := one_div_pos.2 (zero_lt_one.trans hr1)
    have h1r_le1 : 1 / dualExp p ≤ 1 :=
      (one_div_le (zero_lt_one.trans hr1) zero_lt_one).2 (by linarith)
    have hd_3 : dStar d p + 2 ≤ 3 * dStar d p := by linarith
    have h3_le : (3 : ℝ) ^ (1 / dualExp p) ≤ 3 := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) h1r_le1
    have hWd : dStar d p ^ (1 / dualExp p) = realWidthProfile p (dStar d p) (dStar d p) :=
      ((realWidthProfile_branch hp hdstar_pos.le hdstar_pos).1 le_rfl).symm
    have hWu : realWidthProfile p (dStar d p) (dStar d p) ≤ realWidthProfile p u (dStar d p) :=
      realWidthProfile_mono hp hdstar_pos.le hdstar_pos.le hu
    have hW_nn : 0 ≤ realWidthProfile p (dStar d p) (dStar d p) :=
      realWidthProfile_nonneg p hdstar_pos.le hdstar_pos.le
    calc epsP p * (dStar d p + 2) ^ (1 / dualExp p)
        ≤ epsP p * (3 * dStar d p) ^ (1 / dualExp p) := by
          gcongr; exact (epsP_bounds hp).1.le
      _ = epsP p * ((3 : ℝ) ^ (1 / dualExp p) * dStar d p ^ (1 / dualExp p)) := by
          rw [Real.mul_rpow (by norm_num) hdstar_pos.le]
      _ ≤ epsP p * (3 * realWidthProfile p u (dStar d p)) := by
          rw [hWd]; gcongr; exact (epsP_bounds hp).1.le
      _ = 3 * epsP p * realWidthProfile p u (dStar d p) := by ring
  · rw [tuningJump_apply, ite_eq_right hp2, ite_eq_right hp2, zero_mul]

/-- Cumulative tuning charge `E(u) = Υ₀ W_p(u, d_*) + J_* 1{u ≥ d_*}`. -/
def tuningCharge (d : ℕ) (p u : ℝ) : ℝ :=
  tuningUpsilon0 p * realWidthProfile p u (dStar d p) +
    if dStar d p ≤ u then tuningJump d p else 0

/-- Unfolding of `tuningCharge`. -/
theorem tuningCharge_apply (d : ℕ) (p u : ℝ) :
    tuningCharge d p u =
      tuningUpsilon0 p * realWidthProfile p u (dStar d p) +
        if dStar d p ≤ u then tuningJump d p else 0 := by rfl

/-- At `u = 0`, `tuningCharge d p 0 = 0` for `1 ≤ d` and `2 ≤ p`. -/
theorem tuningCharge_zero {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    tuningCharge d p 0 = 0 := by
  have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
  rw [tuningCharge_apply, realWidthProfile_zero_left (by linarith), mul_zero,
    ite_eq_right (by linarith), add_zero]

/-- Monotonicity of `tuningCharge d p` on `[0, ∞)` for `1 ≤ d` and `2 ≤ p`. -/
theorem tuningCharge_mono {d : ℕ} {p u₁ u₂ : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) : tuningCharge d p u₁ ≤ tuningCharge d p u₂ := by
  have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
  have hups0 : 0 ≤ tuningUpsilon0 p := by
    rw [tuningUpsilon0_def]
    exact le_max_of_le_left
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (epsP_bounds hp).1.le _))
  have hjump_nn : 0 ≤ tuningJump d p := by
    rw [tuningJump_apply]; split_ifs
    · exact mul_nonneg (epsP_bounds hp).1.le (Real.rpow_nonneg (by linarith) _)
    · exact le_rfl
  rw [tuningCharge_apply, tuningCharge_apply]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (realWidthProfile_mono hp (by linarith) hu₁ hu) hups0) ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; exact h2 (h1.trans hu)
  · exact hjump_nn
  · exact le_rfl

/-- Total charge bound `tuningCharge d p u ≤ tuningUpsilon p * realWidthProfile p u (dStar d p)`. -/
theorem tuningCharge_le {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hu : 0 ≤ u) :
    tuningCharge d p u ≤ tuningUpsilon p * realWidthProfile p u (dStar d p) := by
  rw [tuningCharge_apply, tuningUpsilon_apply, add_mul]
  refine add_le_add le_rfl ?_
  by_cases hle : dStar d p ≤ u
  · rw [ite_eq_left hle]
    exact tuningJump_le_mul_width hd hp hle
  · rw [ite_eq_right hle]
    have hd1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
    refine mul_nonneg ?_ (realWidthProfile_nonneg p hu (by linarith))
    split_ifs
    · exact mul_nonneg (by norm_num) (epsP_bounds hp).1.le
    · exact le_rfl

private theorem sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

/-- Block telescoping bound (`eq:potential-block-budget`) for Proposition `prop:tuning`:
on any consecutive interval `[a, b)` of selected rounds with `x t = actionOf p (U t) (Y t)`
and `U (t + 1) = U t + shiftedLoss p (x t) (θ t)`,
`∑ t ∈ Ico a b, (h(Y (t + 1)) - h(Y t) + ⟪x t, θ t⟫) ≤ E(U b) - E(U a) + tuningCap d p (U b)`. -/
theorem tuning_block_budget {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ x : ℕ → EuclideanSpace ℝ (Fin d)) (U : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hU_nn : ∀ t, 0 ≤ U t) (hU_mono : Monotone U)
    (hθ : ∀ t ∈ Finset.Ico a b, supportFun p (θ t) ≤ 1)
    (hx : ∀ t ∈ Finset.Ico a b, x t = actionOf p (U t) (negCumLoss θ t))
    (hU_step : ∀ t ∈ Finset.Ico a b, U (t + 1) = U t + shiftedLoss p (x t) (θ t)) :
    ∑ t ∈ Finset.Ico a b,
        (supportFun p (negCumLoss θ (t + 1)) - supportFun p (negCumLoss θ t) + ⟪x t, θ t⟫_ℝ) ≤
      (tuningCharge d p (U b) - tuningCharge d p (U a)) + tuningCap d p (U b) := by
  have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
  have hcap_nn : 0 ≤ tuningCap d p (U b) := by
    have := tuning_support_deficit hd hp (hU_nn b) (negCumLoss θ b) (p := p) (d := d)
    linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hcap_nn]
  let Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ potBQ p (beta1 d p (U t)) (beta2 d p (U t))
  have hid : ∀ n, a < n → n ≤ b →
      ∑ t ∈ Finset.Ico a n,
          (supportFun p (negCumLoss θ (t + 1)) - supportFun p (negCumLoss θ t) + ⟪x t, θ t⟫_ℝ) =
        (∑ t ∈ Finset.Ico a n, bregmanDiv (Φ t) (negCumLoss θ (t + 1)) (negCumLoss θ t)) +
          (∑ t ∈ Finset.Ico a (n - 1),
            (Φ (t + 1) (negCumLoss θ (t + 1)) - Φ t (negCumLoss θ (t + 1)))) -
          (supportFun p (negCumLoss θ a) - Φ a (negCumLoss θ a)) +
          (supportFun p (negCumLoss θ n) - Φ (n - 1) (negCumLoss θ n)) := by
    intro n han hnb
    induction n, han using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, add_tsub_cancel_right, Finset.Ico_self, Finset.sum_empty,
        add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hxt : gradient (Φ a) (negCumLoss θ a) = x a := by
        rw [hx a (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩), actionOf_apply]
      rw [bregmanDiv_apply, hxt, negCumLoss_succ,
        show negCumLoss θ a - θ a - negCumLoss θ a = -θ a by abel, inner_neg_right]
      ring
    | succ k hak ih =>
      have hak_lt : a < k := hak
      have hk_lt : k < b := hnb
      have hk_ico : k ∈ Finset.Ico a b := Finset.mem_Ico.2 ⟨hak_lt.le, hk_lt⟩
      have hxt : gradient (Φ k) (negCumLoss θ k) = x k := by
        rw [hx k hk_ico, actionOf_apply]
      have hbreg_k : bregmanDiv (Φ k) (negCumLoss θ (k + 1)) (negCumLoss θ k) =
          Φ k (negCumLoss θ (k + 1)) - Φ k (negCumLoss θ k) + ⟪x k, θ k⟫_ℝ := by
        rw [bregmanDiv_apply, hxt, negCumLoss_succ,
          show negCumLoss θ k - θ k - negCumLoss θ k = -θ k by abel, inner_neg_right]; ring
      have hk1 : a ≤ k - 1 := Nat.le_pred_of_lt hak_lt
      have hsplit :
          ∑ t ∈ Finset.Ico a k,
              (Φ (t + 1) (negCumLoss θ (t + 1)) - Φ t (negCumLoss θ (t + 1))) =
            (∑ t ∈ Finset.Ico a (k - 1),
              (Φ (t + 1) (negCumLoss θ (t + 1)) - Φ t (negCumLoss θ (t + 1)))) +
            (Φ k (negCumLoss θ k) - Φ (k - 1) (negCumLoss θ k)) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_Ico_succ_top hk1, show k - 1 + 1 = k by omega]
      rw [show k + 1 - 1 = k by omega, Finset.sum_Ico_succ_top hak_lt.le, ih hk_lt.le,
        Finset.sum_Ico_succ_top hak_lt.le, hsplit, hbreg_k]
      ring
  have h1 := hid b hlt le_rfl
  have hstab_sum : ∑ t ∈ Finset.Ico a b, bregmanDiv (Φ t) (negCumLoss θ (t + 1)) (negCumLoss θ t) ≤
      tuningUpsilon0 p *
        (realWidthProfile p (U b) (dStar d p) - realWidthProfile p (U a) (dStar d p)) := by
    have hterm : ∀ t ∈ Finset.Ico a b,
        bregmanDiv (Φ t) (negCumLoss θ (t + 1)) (negCumLoss θ t) ≤
          tuningUpsilon0 p * (realWidthProfile p (U (t + 1)) (dStar d p) -
            realWidthProfile p (U t) (dStar d p)) := fun t ht ↦ by
      have hst := tuning_stability_step hd hp (hU_nn t) (negCumLoss θ t) (θ t) (hθ t ht)
      dsimp only at hst
      rw [← hx t ht, ← negCumLoss_succ, ← hU_step t ht] at hst
      exact hst
    have htele : ∑ t ∈ Finset.Ico a b,
        tuningUpsilon0 p * (realWidthProfile p (U (t + 1)) (dStar d p) -
          realWidthProfile p (U t) (dStar d p)) =
        tuningUpsilon0 p *
          (realWidthProfile p (U b) (dStar d p) - realWidthProfile p (U a) (dStar d p)) := by
      rw [← Finset.mul_sum, sum_Ico_sub (fun t ↦ realWidthProfile p (U t) (dStar d p)) hab]
    exact (Finset.sum_le_sum hterm).trans_eq htele
  have hpot_sum : ∑ t ∈ Finset.Ico a (b - 1),
        (Φ (t + 1) (negCumLoss θ (t + 1)) - Φ t (negCumLoss θ (t + 1))) ≤
      (if dStar d p ≤ U b then tuningJump d p else 0) -
        if dStar d p ≤ U a then tuningJump d p else 0 := by
    have hterm : ∀ t ∈ Finset.Ico a (b - 1),
        Φ (t + 1) (negCumLoss θ (t + 1)) - Φ t (negCumLoss θ (t + 1)) ≤
          (if dStar d p ≤ U (t + 1) then tuningJump d p else 0) -
            (if dStar d p ≤ U t then tuningJump d p else 0) := fun t ht ↦ by
      have hstep := tuning_pot_step_le hd hp (hU_nn t) (hU_mono (Nat.le_succ t))
        (negCumLoss θ (t + 1))
      refine hstep.trans_eq ?_
      have hmon := hU_mono (Nat.le_succ t)
      by_cases h1 : U t < dStar d p <;> by_cases h2 : dStar d p ≤ U (t + 1)
      · simp [h1, h2, not_le.2 h1]
      · simp [h1, h2, not_le.2 h1]
      · simp [h1, h2, not_lt.1 h1]
      · exfalso; exact h2 ((not_lt.1 h1).trans hmon)
    have htele : ∑ t ∈ Finset.Ico a (b - 1),
        ((if dStar d p ≤ U (t + 1) then tuningJump d p else 0) -
          (if dStar d p ≤ U t then tuningJump d p else 0)) =
        (if dStar d p ≤ U (b - 1) then tuningJump d p else 0) -
          (if dStar d p ≤ U a then tuningJump d p else 0) :=
      sum_Ico_sub (fun t ↦ if dStar d p ≤ U t then tuningJump d p else 0)
        (Nat.le_pred_of_lt hlt)
    have hjump_mono : (if dStar d p ≤ U (b - 1) then tuningJump d p else 0) ≤
        if dStar d p ≤ U b then tuningJump d p else 0 := by
      have hjump_nn : 0 ≤ tuningJump d p := by
        rw [tuningJump_apply]; split_ifs
        · exact mul_nonneg (epsP_bounds hp).1.le (Real.rpow_nonneg (by linarith) _)
        · exact le_rfl
      have hmono_b := hU_mono (Nat.sub_le b 1)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (h1.trans hmono_b)
      · exact hjump_nn
      · exact le_rfl
    exact (Finset.sum_le_sum hterm).trans (by linarith [htele, hjump_mono])
  have hdef_a : 0 ≤ supportFun p (negCumLoss θ a) - Φ a (negCumLoss θ a) :=
    (tuning_support_deficit hd hp (hU_nn a) (negCumLoss θ a)).1
  have hdef_b : supportFun p (negCumLoss θ b) - Φ (b - 1) (negCumLoss θ b) ≤
      tuningCap d p (U b) := by
    have hdef := (tuning_support_deficit hd hp (hU_nn (b - 1)) (negCumLoss θ b)).2
    have hcap_mono : tuningCap d p (U (b - 1)) ≤ tuningCap d p (U b) := by
      rw [tuningCap_apply, tuningCap_apply, ← realWidthProfile_apply, ← realWidthProfile_apply]
      gcongr
      exact realWidthProfile_mono hp (zero_le_one.trans hdstar1) (hU_nn (b - 1))
        (hU_mono (Nat.sub_le b 1))
    exact hdef.trans hcap_mono
  rw [h1, tuningCharge_apply, tuningCharge_apply]
  linarith

end TuningSteps

end Papers.arxiv_2610_36097
