module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.PartialFractions

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Reciprocal Expansion `\eqref{PqReciprocal}` and Sector Bound for $\mathcal{P}_q$

Formalizes the reciprocal cosine expansion `\eqref{PqReciprocal}` of $1 / \mathcal{P}_q(q^t)$
from Appendix A of `arXiv:2611.12688v1` and the sector upper bound `(703)-(708)` on
$1 / \lvert \mathcal{P}_q(t e^{-i\zeta}) \rvert$ used in the proof of Theorem 6.1.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter Set
open scoped Real Topology

private lemma qHat_pos' {q : ℝ} (_hq0 : 0 < q) : 0 < qHat q := by
  rw [qHat_def]; exact Real.exp_pos _

private lemma qHat_lt_one' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qHat q < 1 := by
  rw [qHat_def, Real.exp_lt_one_iff]
  exact div_neg_of_pos_of_neg (by positivity) (Real.log_neg hq0 hq1)

private lemma cpow_ofReal_pos' {q : ℝ} (hq0 : 0 < q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp (w * (Real.log q : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.ofReal_log hq0.le,
    mul_comm]

private lemma cos_norm_le_cosh_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) two_pos.le
  rw [Complex.norm_exp, Complex.norm_exp]
  have h1 : (w * Complex.I).re = -w.im := by simp [Complex.mul_re]
  have h2 : (-w * Complex.I).re = w.im := by simp [Complex.mul_re]
  rw [h1, h2, add_comm]

private lemma inv_qPeriodicPLog_pos_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (hx_norm : ‖-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)‖ =
      qHat q * Real.exp (-2 * Real.pi * t.im))
    (hx_lt1 : ‖-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)‖ < 1)
    (hx_nopole : ∀ k : ℤ, -(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠
      -((qHat q ^ 2 : ℝ) : ℂ) ^ k)
    (m : ℕ) :
    (-1 : ℂ) ^ (m : ℤ) * ((qHat q ^ 2 : ℝ) : ℂ) ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) /
        (-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
          ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ))) =
      ∑' n : ℕ, (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 2 * n + 1) + n) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  have hqh_ne : (qHat q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqh0.ne'
  have hq_exp :
      ‖(qHat q : ℂ) ^ (2 * m + 1) * Complex.exp (2 * Real.pi * Complex.I * t)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hqh0.le, Complex.norm_exp]
    have him : (2 * Real.pi * Complex.I * t).re = -2 * Real.pi * t.im := by
      simp [Complex.mul_re]
    rw [him]
    have hpow_le : qHat q ^ (2 * m + 1) ≤ qHat q :=
      pow_le_of_le_one hqh0.le hqh1.le (Nat.succ_ne_zero _)
    calc qHat q ^ (2 * m + 1) * Real.exp (-2 * Real.pi * t.im)
        ≤ qHat q * Real.exp (-2 * Real.pi * t.im) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ < 1 := by rwa [← hx_norm]
  have hg := (hasSum_geometric_of_norm_lt_one hq_exp).mul_left
    ((-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 1)))
  have hlhs_eq : (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 1)) *
        (1 - (qHat q : ℂ) ^ (2 * m + 1) * Complex.exp (2 * Real.pi * Complex.I * t))⁻¹ =
      (-1 : ℂ) ^ (m : ℤ) * ((qHat q ^ 2 : ℝ) : ℂ) ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) /
        (-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
          ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ))) := by
    have hq'm :
        (((qHat q ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ))) = (qHat q : ℂ) ^ (-(2 * (m : ℤ))) := by
      rw [Complex.ofReal_pow, ← zpow_natCast (qHat q : ℂ) 2, ← zpow_mul]; congr 1; ring
    have hq'p : ((qHat q ^ 2 : ℝ) : ℂ) ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) =
        (qHat q : ℂ) ^ (m * (m - 1)) := by
      rw [Complex.ofReal_pow, ← zpow_natCast (qHat q : ℂ) 2, ← zpow_mul,
        ← zpow_natCast (qHat q : ℂ) (m * (m - 1))]
      congr 1
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self m
      have h1 : ((m * (m - 1) : ℕ) : ℤ) = 2 * (r : ℤ) :=
        calc ((m * (m - 1) : ℕ) : ℤ) = ((r + r : ℕ) : ℤ) := congrArg Nat.cast hr
          _ = 2 * (r : ℤ) := by push_cast; ring
      have h2 : (m : ℤ) * ((m : ℤ) - 1) = ((m * (m - 1) : ℕ) : ℤ) := by
        cases m with | zero => simp | succ k => simp
      omega
    have hden1 : -(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
        ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) ≠ 0 :=
      fun h ↦ hx_nopole (-m) (eq_neg_of_add_eq_zero_left h)
    have hden2 :
        1 - (qHat q : ℂ) ^ (2 * m + 1) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by
        have hn := congrArg norm h.symm; rw [norm_one] at hn; linarith
    rw [hq'm, hq'p, zpow_natCast]
    rw [hq'm] at hden1
    have hm_eq : (qHat q : ℂ) ^ (-(2 * (m : ℤ))) = ((qHat q : ℂ) ^ (2 * m))⁻¹ := by
      rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hpow_m : (qHat q : ℂ) ^ (m * (m + 1)) =
        (qHat q : ℂ) ^ (m * (m - 1)) * (qHat q : ℂ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; cases m with | zero => simp | succ k => simp; ring
    have hpow_2m : (qHat q : ℂ) ^ (2 * m + 1) = (qHat q : ℂ) ^ (2 * m) * (qHat q : ℂ) :=
      pow_succ _ _
    rw [eq_div_iff hden1, mul_assoc, mul_left_comm, inv_mul_eq_iff_eq_mul₀ hden2]
    rw [hm_eq, hpow_m, hpow_2m]
    have hinv : (qHat q : ℂ) ^ (2 * m) * ((qHat q : ℂ) ^ (2 * m))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hqh_ne)
    linear_combination ((-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m - 1))) * hinv
  rw [← hlhs_eq, ← hg.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
  have hexp1 : m * (m + 1) + (2 * m + 1) * n = m * (m + 2 * n + 1) + n := by ring
  have hexp2 : (n : ℂ) * (2 * Real.pi * Complex.I * t) =
      2 * Real.pi * Complex.I * (n : ℂ) * t := by ring
  rw [hexp2, show (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 1)) *
      ((qHat q : ℂ) ^ ((2 * m + 1) * n) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)) =
    (-1 : ℂ) ^ m * ((qHat q : ℂ) ^ (m * (m + 1)) * (qHat q : ℂ) ^ ((2 * m + 1) * n)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) by ring, ← pow_add, hexp1]

private lemma inv_qPeriodicPLog_neg_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (htim : 2 * Real.pi * t.im < -Real.log (qHat q))
    (hx_nopole : ∀ k : ℤ, -(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠
      -((qHat q ^ 2 : ℝ) : ℂ) ^ k)
    (k : ℕ) :
    (-1 : ℂ) ^ (-(k + 1 : ℤ)) *
          ((qHat q ^ 2 : ℝ) : ℂ) ^ ((-(k + 1 : ℤ)) * (-(k + 1 : ℤ) - 1) / 2) /
        (-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
          ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(-(k + 1 : ℤ)))) =
      ∑' j : ℕ, (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  have hq_exp :
      ‖(qHat q : ℂ) ^ (2 * k + 1) * Complex.exp (-2 * Real.pi * Complex.I * t)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hqh0.le, Complex.norm_exp]
    have him : (-2 * Real.pi * Complex.I * t).re = 2 * Real.pi * t.im := by
      simp [Complex.mul_re]
    rw [him]
    have hpow_le : qHat q ^ (2 * k + 1) ≤ qHat q :=
      pow_le_of_le_one hqh0.le hqh1.le (Nat.succ_ne_zero _)
    have hexp1 : Real.exp (2 * Real.pi * t.im) < (qHat q)⁻¹ := by
      rw [← Real.exp_log hqh0, ← Real.exp_neg, Real.exp_lt_exp]; linarith
    calc qHat q ^ (2 * k + 1) * Real.exp (2 * Real.pi * t.im)
        ≤ qHat q * Real.exp (2 * Real.pi * t.im) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ < qHat q * (qHat q)⁻¹ := mul_lt_mul_of_pos_left hexp1 hqh0
      _ = 1 := mul_inv_cancel₀ hqh0.ne'
  have hg := (hasSum_geometric_of_norm_lt_one hq_exp).mul_left
    ((-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 3) + 1) *
      Complex.exp (-2 * Real.pi * Complex.I * t))
  have hlhs_eq : (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 3) + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * t) *
        (1 - (qHat q : ℂ) ^ (2 * k + 1) * Complex.exp (-2 * Real.pi * Complex.I * t))⁻¹ =
      (-1 : ℂ) ^ (-(k + 1 : ℤ)) *
          ((qHat q ^ 2 : ℝ) : ℂ) ^ ((-(k + 1 : ℤ)) * (-(k + 1 : ℤ) - 1) / 2) /
        (-(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
          ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(-(k + 1 : ℤ)))) := by
    have hq'm :
        ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(-(k + 1 : ℤ))) = (qHat q : ℂ) ^ (2 * k + 2) := by
      rw [neg_neg, Complex.ofReal_pow, ← zpow_natCast (qHat q : ℂ) 2, ← zpow_mul,
        ← zpow_natCast (qHat q : ℂ) (2 * k + 2)]
      congr 1
    have hq'p : ((qHat q ^ 2 : ℝ) : ℂ) ^ ((-(k + 1 : ℤ)) * (-(k + 1 : ℤ) - 1) / 2) =
        (qHat q : ℂ) ^ ((k + 1) * (k + 2)) := by
      rw [Complex.ofReal_pow, ← zpow_natCast (qHat q : ℂ) 2, ← zpow_mul,
        ← zpow_natCast (qHat q : ℂ) ((k + 1) * (k + 2))]
      congr 1
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (k + 1)
      have h1 : (((k + 1) * (k + 2) : ℕ) : ℤ) = 2 * (r : ℤ) :=
        calc (((k + 1) * (k + 2) : ℕ) : ℤ) = (((k + 1) * (k + 1 + 1) : ℕ) : ℤ) := rfl
          _ = ((r + r : ℕ) : ℤ) := congrArg Nat.cast hr
          _ = 2 * (r : ℤ) := by push_cast; ring
      have h2 : (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) - 1) = (((k + 1) * (k + 2) : ℕ) : ℤ) := by
        push_cast; ring
      omega
    have hneg1 : (-1 : ℂ) ^ (-(k + 1 : ℤ)) = -((-1 : ℂ) ^ k) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, ← Nat.cast_add_one, zpow_natCast, pow_succ]
      ring
    have hden1 : -(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) +
        ((qHat q ^ 2 : ℝ) : ℂ) ^ (-(-(k + 1 : ℤ))) ≠ 0 := fun h ↦ by
      rw [neg_neg] at h
      exact hx_nopole (k + 1) (eq_neg_of_add_eq_zero_left h)
    have hden2 :
        1 - (qHat q : ℂ) ^ (2 * k + 1) * Complex.exp (-2 * Real.pi * Complex.I * t) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by
        have hn := congrArg norm h.symm; rw [norm_one] at hn; linarith
    have hexp_inv : Complex.exp (-2 * Real.pi * Complex.I * t) *
        Complex.exp (2 * Real.pi * Complex.I * t) = 1 := by
      rw [← Complex.exp_add]; simp
    have hpow_k : (qHat q : ℂ) ^ (k * (k + 3) + 1) * (qHat q : ℂ) =
        (qHat q : ℂ) ^ ((k + 1) * (k + 2)) := by
      rw [← pow_succ]; congr 1; ring
    have hpow_tot : (qHat q : ℂ) ^ (k * (k + 3) + 1) * (qHat q : ℂ) ^ (2 * k + 2) =
        (qHat q : ℂ) ^ ((k + 1) * (k + 2)) * (qHat q : ℂ) ^ (2 * k + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [hq'm, hq'p, hneg1]
    rw [hq'm] at hden1
    rw [eq_div_iff hden1, mul_assoc, mul_left_comm, inv_mul_eq_iff_eq_mul₀ hden2]
    linear_combination
      (-((-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 3) + 1)) * (qHat q : ℂ)) * hexp_inv +
      ((-1 : ℂ) ^ k * Complex.exp (-2 * Real.pi * Complex.I * t)) * hpow_tot -
      (-1 : ℂ) ^ k * hpow_k
  rw [← hlhs_eq, ← hg.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
  have hexp1 : k * (k + 3) + 1 + (2 * k + 1) * j = k * (k + 2 * (j + 1) + 1) + (j + 1) := by ring
  have hexp2 : (j : ℂ) * (-2 * Real.pi * Complex.I * t) + (-2 * Real.pi * Complex.I * t) =
      -2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t := by push_cast; ring
  calc (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 3) + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * t) *
          ((qHat q : ℂ) ^ ((2 * k + 1) * j) *
            Complex.exp ((j : ℂ) * (-2 * Real.pi * Complex.I * t)))
      = (-1 : ℂ) ^ k *
          ((qHat q : ℂ) ^ (k * (k + 3) + 1) * (qHat q : ℂ) ^ ((2 * k + 1) * j)) *
          (Complex.exp ((j : ℂ) * (-2 * Real.pi * Complex.I * t)) *
            Complex.exp (-2 * Real.pi * Complex.I * t)) := by ring
    _ = (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t) := by
        rw [← pow_add, ← Complex.exp_add, hexp1, hexp2]

private lemma aTilde_coe_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (aTilde q n : ℂ) = ∑' m : ℕ, (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 2 * n + 1)) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  have hsum : Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1)) := by
    refine (summable_geometric_of_lt_one hqh0.le hqh1).of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg
      (pow_nonneg hqh0.le _)]
    exact pow_le_pow_of_le_one hqh0.le hqh1.le (Nat.le_mul_of_pos_right m (by omega))
  have hmap := hsum.hasSum.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
  rw [aTilde_def]
  exact hmap.tsum_eq.symm.trans (tsum_congr fun m ↦ by simp)

private lemma summable_pq_S_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (htim : -Real.log (qHat q) > -2 * Real.pi * t.im ∧ 2 * Real.pi * t.im < -Real.log (qHat q)) :
    Summable (Function.uncurry fun m n : ℕ ↦
      (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 2 * n + 1) + n) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  let r_pos : ℝ := qHat q * Real.exp (-2 * Real.pi * t.im)
  have hrp1 : r_pos < 1 := by
    dsimp [r_pos]
    have h1 : Real.exp (-2 * Real.pi * t.im) < (qHat q)⁻¹ := by
      rw [← Real.exp_log hqh0, ← Real.exp_neg, Real.exp_lt_exp]; linarith [htim.1]
    calc qHat q * Real.exp (-2 * Real.pi * t.im) < qHat q * (qHat q)⁻¹ :=
          mul_lt_mul_of_pos_left h1 hqh0
      _ = 1 := mul_inv_cancel₀ hqh0.ne'
  have hmaj : Summable fun mn : ℕ × ℕ ↦ qHat q ^ mn.1 * r_pos ^ mn.2 :=
    (summable_geometric_of_lt_one hqh0.le hqh1).mul_of_nonneg
      (summable_geometric_of_lt_one (by dsimp [r_pos]; positivity) hrp1)
      (fun _ ↦ pow_nonneg hqh0.le _) (fun _ ↦ pow_nonneg (by dsimp [r_pos]; positivity) _)
  refine hmaj.of_norm_bounded fun ⟨m, n⟩ ↦ ?_
  dsimp [Function.uncurry]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hqh0.le, Complex.norm_exp]
  have him : (2 * Real.pi * Complex.I * (n : ℂ) * t).re = (-2 * Real.pi * t.im) * (n : ℝ) := by
    simp [Complex.mul_re]; ring
  rw [him, Real.exp_mul, Real.rpow_natCast]
  have hpow1 : qHat q ^ (m * (m + 2 * n + 1) + n) = qHat q ^ (m * (m + 2 * n + 1)) * qHat q ^ n :=
    pow_add _ _ _
  have hpow2 : qHat q ^ (m * (m + 2 * n + 1)) ≤ qHat q ^ m :=
    pow_le_pow_of_le_one hqh0.le hqh1.le (Nat.le_mul_of_pos_right m (by omega))
  calc qHat q ^ (m * (m + 2 * n + 1) + n) * (Real.exp (-2 * Real.pi * t.im)) ^ n
      = qHat q ^ (m * (m + 2 * n + 1)) * (qHat q * Real.exp (-2 * Real.pi * t.im)) ^ n := by
        rw [hpow1, mul_pow]; ring
    _ ≤ qHat q ^ m * r_pos ^ n := by gcongr

private lemma summable_pq_S_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (htim : 2 * Real.pi * t.im < -Real.log (qHat q)) :
    Summable (Function.uncurry fun k j : ℕ ↦
      (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t)) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  let r_neg : ℝ := qHat q * Real.exp (2 * Real.pi * t.im)
  have hrn1 : r_neg < 1 := by
    dsimp [r_neg]
    have hexp1 : Real.exp (2 * Real.pi * t.im) < (qHat q)⁻¹ := by
      rw [← Real.exp_log hqh0, ← Real.exp_neg, Real.exp_lt_exp]; linarith
    calc qHat q * Real.exp (2 * Real.pi * t.im) < qHat q * (qHat q)⁻¹ :=
          mul_lt_mul_of_pos_left hexp1 hqh0
      _ = 1 := mul_inv_cancel₀ hqh0.ne'
  have hmaj : Summable fun kj : ℕ × ℕ ↦ qHat q ^ kj.1 * r_neg ^ (kj.2 + 1) :=
    (summable_geometric_of_lt_one hqh0.le hqh1).mul_of_nonneg
      ((summable_geometric_of_lt_one (by dsimp [r_neg]; positivity) hrn1).comp_injective
        Nat.succ_injective)
      (fun _ ↦ pow_nonneg hqh0.le _) (fun _ ↦ pow_nonneg (by dsimp [r_neg]; positivity) _)
  refine hmaj.of_norm_bounded fun ⟨k, j⟩ ↦ ?_
  dsimp [Function.uncurry]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hqh0.le, Complex.norm_exp]
  have him : (-2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t).re =
      (2 * Real.pi * t.im) * ((j + 1 : ℕ) : ℝ) := by
    simp [Complex.mul_re]; ring
  rw [him, Real.exp_mul, Real.rpow_natCast]
  have hpow1 : qHat q ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) =
      qHat q ^ (k * (k + 2 * (j + 1) + 1)) * qHat q ^ (j + 1) := pow_add _ _ _
  have hpow2 : qHat q ^ (k * (k + 2 * (j + 1) + 1)) ≤ qHat q ^ k :=
    pow_le_pow_of_le_one hqh0.le hqh1.le (Nat.le_mul_of_pos_right k (by omega))
  calc qHat q ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) *
          (Real.exp (2 * Real.pi * t.im)) ^ (j + 1)
      = qHat q ^ (k * (k + 2 * (j + 1) + 1)) *
          (qHat q * Real.exp (2 * Real.pi * t.im)) ^ (j + 1) := by
        rw [hpow1, mul_pow]; ring
    _ ≤ qHat q ^ k * r_neg ^ (j + 1) := by gcongr

/-- Reciprocal expansion `\eqref{PqReciprocal}` on the logarithmic cover for
$2\pi \lvert \mathrm{Im}(t) \rvert < -\ln \hat{q}$:
$$\frac{1}{\mathcal{P}_q(e^{t \ln q})} =
\frac{1}{(\hat{q}^2; \hat{q}^2)_\infty^3}
\left(\widetilde{a}_0 + 2 \sum_{n=0}^\infty \widetilde{a}_{n+1} \hat{q}^{n+1}
\cos(2 (n+1) \pi t)\right).$$ -/
theorem inv_qPeriodicPLog_qpow_eq_tsum_cos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (ht : 2 * Real.pi * |t.im| < -Real.log (qHat q)) :
    (qPeriodicPLog q (t * (Real.log q : ℂ)))⁻¹ =
      (TauCeti.qPochhammerInf (qHat q ^ 2 : ℂ) (qHat q ^ 2 : ℂ) ^ 3)⁻¹ *
        ((aTilde q 0 : ℂ) +
          2 * ∑' n : ℕ, (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t)) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  have hqh_ne : (qHat q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqh0.ne'
  set q' : ℝ := qHat q ^ 2
  have hq'0 : 0 < q' := pow_pos hqh0 2
  have hq'1 : q' < 1 := pow_lt_one₀ hqh0.le hqh1 two_ne_zero
  have hq'norm : ‖(q' : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq'0.le] using hq'1
  set x : ℂ := -(qHat q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  have hx_norm : ‖x‖ = qHat q * Real.exp (-2 * Real.pi * t.im) := by
    dsimp [x]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hqh0.le, Complex.norm_exp]
    have him : (2 * Real.pi * Complex.I * t).re = -2 * Real.pi * t.im := by
      simp [Complex.mul_re]
    rw [him]
  have htim_bd :
      Real.log (qHat q) < 2 * Real.pi * t.im ∧ 2 * Real.pi * t.im < -Real.log (qHat q) := by
    have habs : |2 * Real.pi * t.im| < -Real.log (qHat q) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact ht
    simpa [neg_neg] using abs_lt.mp habs
  have hx_lo : q' < ‖x‖ := by
    rw [hx_norm]; dsimp [q']
    have hexp : qHat q < Real.exp (-2 * Real.pi * t.im) := by
      rw [← Real.exp_log hqh0, Real.exp_lt_exp]; linarith [htim_bd.2]
    nlinarith [hqh0]
  have hx_hi : ‖x‖ < 1 := by
    rw [hx_norm]
    have h1 : Real.exp (-2 * Real.pi * t.im) < (qHat q)⁻¹ := by
      rw [← Real.exp_log hqh0, ← Real.exp_neg, Real.exp_lt_exp]; linarith [htim_bd.1]
    calc qHat q * Real.exp (-2 * Real.pi * t.im) < qHat q * (qHat q)⁻¹ :=
          mul_lt_mul_of_pos_left h1 hqh0
      _ = 1 := mul_inv_cancel₀ hqh0.ne'
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hq'0.trans hx_lo).ne'
  have hx_nopole : ∀ k : ℤ, x ≠ -((q' : ℂ) ^ k) := fun k hk ↦ by
    have hn : ‖x‖ = q' ^ k := by
      rw [hk, norm_neg, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq'0.le]
    rcases le_or_gt k 0 with hk0 | hk0
    · have hge : 1 ≤ q' ^ k := by
        calc (1 : ℝ) = q' ^ (0 : ℤ) := (zpow_zero q').symm
          _ ≤ q' ^ k := zpow_le_zpow_right_of_le_one₀ hq'0 hq'1.le hk0
      linarith
    · have hle : q' ^ k ≤ q' := by
        calc q' ^ k ≤ q' ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hq'0 hq'1.le hk0
          _ = q' := zpow_one q'
      linarith
  have hθ_eq : qThetaFn (q' : ℂ) x = qPeriodicPLog q (t * (Real.log q : ℂ)) := by
    rw [qThetaFn_eq_tsum hq'norm hx0, qPeriodicPLog_qpow_eq_fourier hq0 hq1 t]
    refine tsum_congr fun k ↦ ?_
    dsimp [x, q']
    rw [neg_mul, Complex.ofReal_pow, neg_eq_neg_one_mul ((qHat q : ℂ) * _), mul_zpow, mul_zpow,
      ← Complex.exp_int_mul]
    have hpow1 : ((qHat q : ℂ) ^ 2) ^ (k * (k - 1) / 2) = (qHat q : ℂ) ^ (k * (k - 1)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      obtain ⟨r, hr⟩ := Int.even_mul_pred_self k
      omega
    have hpow3 : (qHat q : ℂ) ^ (k * (k - 1)) * (qHat q : ℂ) ^ k =
        (qHat q : ℂ) ^ (k.natAbs ^ 2) := by
      rw [← zpow_add₀ hqh_ne, show k * (k - 1) + k = (k.natAbs ^ 2 : ℕ) by
        rw [Nat.cast_pow, Int.natAbs_sq]; ring, zpow_natCast]
    have hexp : (k : ℂ) * (2 * Real.pi * Complex.I * t) =
        2 * Real.pi * Complex.I * (k : ℂ) * t := by ring
    rw [hpow1, hexp]
    calc (qHat q : ℂ) ^ (k * (k - 1)) *
            ((-1 : ℂ) ^ k * ((qHat q : ℂ) ^ k *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)))
        = (-1 : ℂ) ^ k * ((qHat q : ℂ) ^ (k * (k - 1)) * (qHat q : ℂ) ^ k) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t) := by ring
      _ = _ := by rw [hpow3]
  have hpf := inv_qThetaFn_eq_tsum hq'0 hq'1 hx0 hx_nopole
  rw [hθ_eq, one_div, one_div] at hpf
  rw [hpf]
  congr 1
  · congr 2; dsimp [q']; push_cast; rfl
  let f_int : ℤ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * (q' : ℂ) ^ (m * (m - 1) / 2) / (x + (q' : ℂ) ^ (-m))
  have hsum_int : Summable f_int := summable_inv_qThetaFn_term hq'0 hq'1 hx0 hx_nopole
  let S_pos : ℕ → ℕ → ℂ := fun m n ↦
    (-1 : ℂ) ^ m * (qHat q : ℂ) ^ (m * (m + 2 * n + 1) + n) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)
  let S_neg : ℕ → ℕ → ℂ := fun k j ↦
    (-1 : ℂ) ^ k * (qHat q : ℂ) ^ (k * (k + 2 * (j + 1) + 1) + (j + 1)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * t)
  have h_pos_eq : ∀ m : ℕ, f_int (m : ℤ) = ∑' n : ℕ, S_pos m n := fun m ↦
    inv_qPeriodicPLog_pos_term hq0 hq1 hx_norm hx_hi hx_nopole m
  have h_neg_eq : ∀ k : ℕ, f_int (-((k : ℤ) + 1)) = ∑' j : ℕ, S_neg k j := fun k ↦ by
    dsimp [f_int]
    rw [show (-((k : ℤ) + 1)) = -(k + 1 : ℤ) from rfl]
    exact inv_qPeriodicPLog_neg_term hq0 hq1 htim_bd.2 hx_nopole k
  have hS_pos_sum : Summable (Function.uncurry S_pos) :=
    summable_pq_S_pos hq0 hq1 ⟨by linarith [htim_bd.1], htim_bd.2⟩
  have hS_neg_sum : Summable (Function.uncurry S_neg) :=
    summable_pq_S_neg hq0 hq1 htim_bd.2
  have hs_pos : Summable fun m : ℕ ↦ f_int (m : ℤ) :=
    hsum_int.comp_injective Nat.cast_injective
  have hs_neg : Summable fun k : ℕ ↦ f_int (-((k : ℤ) + 1)) :=
    hsum_int.comp_injective fun _ _ h ↦ by omega
  have hsp_int := tsum_of_nat_of_neg_add_one hs_pos hs_neg
  have hpos_col_eq : ∀ n : ℕ, (∑' m : ℕ, S_pos m n) =
      (aTilde q n : ℂ) * (qHat q : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) := by
    intro n
    rw [aTilde_coe_eq_tsum hq0 hq1 n, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp [S_pos]; rw [pow_add]; ring
  have hneg_col_eq : ∀ n : ℕ, (∑' k : ℕ, S_neg k n) =
      (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) := by
    intro n
    rw [aTilde_coe_eq_tsum hq0 hq1 (n + 1), ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp [S_neg]; rw [pow_add]; ring
  have hsum_pos_col : (∑' m : ℕ, ∑' n : ℕ, S_pos m n) =
      (aTilde q 0 : ℂ) + ∑' n : ℕ,
        (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) := by
    rw [← hS_pos_sum.tsum_comm' (fun m ↦ hS_pos_sum.prod_factor m)
      (fun n ↦ hS_pos_sum.prod_symm.prod_factor n)]
    have hs_col : Summable fun n : ℕ ↦ ∑' m : ℕ, S_pos m n := (hS_pos_sum.prod_symm).prod
    rw [hs_col.tsum_eq_zero_add, hpos_col_eq 0]
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    congr 1; exact tsum_congr fun n ↦ hpos_col_eq (n + 1)
  have hsum_neg_col : (∑' k : ℕ, ∑' j : ℕ, S_neg k j) =
      ∑' n : ℕ,
        (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) := by
    rw [← hS_neg_sum.tsum_comm' (fun k ↦ hS_neg_sum.prod_factor k)
      (fun j ↦ hS_neg_sum.prod_symm.prod_factor j)]
    exact tsum_congr fun n ↦ hneg_col_eq n
  have hs_n1 : Summable fun n : ℕ ↦
      (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) :=
    ((hS_pos_sum.prod_symm).prod.comp_injective Nat.succ_injective).congr
      fun n ↦ hpos_col_eq (n + 1)
  have hs_n2 : Summable fun n : ℕ ↦
      (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) :=
    (hS_neg_sum.prod_symm).prod.congr fun n ↦ hneg_col_eq n
  have h_rearrange : (∑' m : ℤ, f_int m) = (aTilde q 0 : ℂ) +
      ∑' n : ℕ, ((aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) +
        (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t)) := by
    rw [hsp_int, tsum_congr h_pos_eq, tsum_congr h_neg_eq, hsum_pos_col, hsum_neg_col, add_assoc,
      ← hs_n1.tsum_add hs_n2]
  change (∑' m : ℤ, f_int m) = _
  rw [h_rearrange, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hcos : 2 * Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) =
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) +
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) := by
    rw [Complex.cos]
    have ha : (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) * Complex.I =
        2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t := by ring
    have hb : -(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) * Complex.I =
        -2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t := by ring
    rw [ha, hb]; ring
  calc (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) +
        (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t)
      = (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          (Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t) +
            Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * t)) := by ring
    _ = 2 * ((aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t)) := by rw [← hcos]; ring

/-- Reciprocal expansion `\eqref{PqReciprocal}` for `qPeriodicP q (q ^ t)` when
`|(t * (Real.log q : ℂ)).im| < π` (in particular for all $t \in \mathbb{R}$). -/
theorem inv_qPeriodicP_qpow_eq_tsum_cos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (ht : |(t * (Real.log q : ℂ)).im| < Real.pi) :
    (qPeriodicP q ((q : ℂ) ^ t))⁻¹ =
      (TauCeti.qPochhammerInf (qHat q ^ 2 : ℂ) (qHat q ^ 2 : ℂ) ^ 3)⁻¹ *
        ((aTilde q 0 : ℂ) +
          2 * ∑' n : ℕ, (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t)) := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have him : (t * (Real.log q : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ht; exact ⟨h1, h2.le⟩
  have ht_strip : 2 * Real.pi * |t.im| < -Real.log (qHat q) := by
    have him_eq : |(t * (Real.log q : ℂ)).im| = |t.im| * (-Real.log q) := by
      simp [Complex.mul_im, abs_mul, abs_of_neg hlogq]
    have hlogqh : -Real.log (qHat q) = 2 * Real.pi ^ 2 / (-Real.log q) := by
      rw [qHat_def, Real.log_exp]; ring
    rw [hlogqh, lt_div_iff₀ (neg_pos.mpr hlogq)]
    have hpi : |t.im| * (-Real.log q) < Real.pi := him_eq ▸ ht
    nlinarith [Real.pi_pos]
  have hP_eq : qPeriodicP q (Complex.exp (t * (Real.log q : ℂ))) =
      qPeriodicPLog q (t * (Real.log q : ℂ)) := by
    rw [qPeriodicP_def, qPeriodicPLog_def, qExpKernel_def, qExpKernelLog_def]
    have hdiv : Complex.exp (t * (Real.log q : ℂ)) / (Real.sqrt q : ℂ) =
        Complex.exp (t * (Real.log q : ℂ) - (Real.log (Real.sqrt q) : ℂ)) := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr hq0)]
    have him2 : (t * (Real.log q : ℂ) - (Real.log (Real.sqrt q) : ℂ)).im ∈
        Set.Ioc (-Real.pi) Real.pi := by
      simpa using him
    rw [hdiv, Complex.log_exp him2.1 him2.2,
      Complex.ofReal_log (Real.sqrt_pos.mpr hq0).le]
  rw [cpow_ofReal_pos' hq0, hP_eq]
  exact inv_qPeriodicPLog_qpow_eq_tsum_cos hq0 hq1 ht_strip

/-- Sector reciprocal bound `(703)-(708)` on `1 / P_q(t e^{-i\zeta})`:
for $0 < q < 1$, $t > 0$, and $\lvert \zeta \rvert < \pi / 2$,
$$\left\lVert \left(\mathcal{P}_q(t e^{-i\zeta})\right)^{-1} \right\rVert \le
\frac{1}{(\hat{q}^2; \hat{q}^2)_\infty^3} \frac{1 + \sqrt{\hat{q}}}{1 - \sqrt{\hat{q}}}.$$ -/
theorem norm_inv_qPeriodicP_mul_exp_le {q t ζ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hζ : |ζ| < Real.pi / 2) :
    ‖(qPeriodicP q ((t : ℂ) * Complex.exp (-Complex.I * (ζ : ℂ))))⁻¹‖ ≤
      (TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3)⁻¹ *
        ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q))) := by
  have hqh0 : 0 < qHat q := qHat_pos' hq0
  have hqh1 : qHat q < 1 := qHat_lt_one' hq0 hq1
  have hsq0 : 0 < Real.sqrt (qHat q) := Real.sqrt_pos.mpr hqh0
  have hsq1 : Real.sqrt (qHat q) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hqh1)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogq_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogq.ne
  let w : ℂ := ((Real.log t : ℂ) - Complex.I * (ζ : ℂ)) / (Real.log q : ℂ)
  have hw_im : (w * (Real.log q : ℂ)).im = -ζ := by
    dsimp [w]; rw [div_mul_cancel₀ _ hlogq_ne]; simp [Complex.mul_im]
  have hw_lt : |(w * (Real.log q : ℂ)).im| < Real.pi := by
    rw [hw_im, abs_neg]; linarith [Real.pi_pos]
  have hqpow_eq : (q : ℂ) ^ w = (t : ℂ) * Complex.exp (-Complex.I * (ζ : ℂ)) := by
    rw [cpow_ofReal_pos' hq0]
    dsimp [w]; rw [div_mul_cancel₀ _ hlogq_ne, sub_eq_add_neg, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log ht]
    congr 2; ring
  have hrec := inv_qPeriodicP_qpow_eq_tsum_cos hq0 hq1 hw_lt
  rw [hqpow_eq] at hrec
  have hw_im_abs : |w.im| = |ζ| / (-Real.log q) := by
    have : w.im = -ζ / Real.log q := by
      dsimp [w]; simp [Complex.div_ofReal_im, Complex.mul_im]
    rw [this, show -ζ / Real.log q = ζ / (-Real.log q) by ring, abs_div,
      abs_of_pos (neg_pos.mpr hlogq)]
  have hcos_le : ∀ n : ℕ,
      ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖ ≤
        (qHat q) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) := fun n ↦ by
    have hcos_bd := cos_norm_le_cosh_im (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)
    have hcosh_le : Real.cosh ((2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im) ≤
        Real.exp |(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im| := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im ≤
          Real.exp |(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im| :=
        Real.exp_le_exp.mpr (le_abs_self _)
      have h2 : Real.exp (-(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im) ≤
          Real.exp |(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im| :=
        Real.exp_le_exp.mpr (neg_le_abs _)
      linarith
    have him_bd : |(2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im| ≤
        Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) / (-Real.log q) := by
      have him_eq : (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w).im =
          2 * ((n + 1 : ℕ) : ℝ) * Real.pi * w.im := by
        simp [Complex.mul_im]
      rw [him_eq, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos, hw_im_abs]
      have hmlogq_pos : 0 < -Real.log q := neg_pos.mpr hlogq
      calc 2 * ((n + 1 : ℕ) : ℝ) * Real.pi * (|ζ| / (-Real.log q))
          ≤ 2 * ((n + 1 : ℕ) : ℝ) * Real.pi * ((Real.pi / 2) / (-Real.log q)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hζ.le hmlogq_pos.le)
              (by positivity)
        _ = Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) / (-Real.log q) := by ring
    have hqh_rpow : Real.exp (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) / (-Real.log q)) =
        (qHat q) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) := by
      rw [qHat_def, ← Real.exp_mul]; congr 1; ring
    exact hcos_bd.trans (hcosh_le.trans ((Real.exp_le_exp.mpr him_bd).trans hqh_rpow.le))
  have hterm_le : ∀ n : ℕ,
      ‖(aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖ ≤
        (Real.sqrt (qHat q)) ^ (n + 1) := fun n ↦ by
    have ha_nn : 0 ≤ aTilde q (n + 1) := aTilde_nonneg hq0 hq1 (n + 1)
    have ha_le : aTilde q (n + 1) ≤ 1 := aTilde_le_one hq0 hq1 (n + 1)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hqh0.le]
    have hqh_rpow : qHat q ^ (n + 1) * qHat q ^ (-(((n + 1 : ℕ) : ℝ) / 2)) =
        (Real.sqrt (qHat q)) ^ (n + 1) := by
      rw [← Real.rpow_natCast (qHat q) (n + 1), ← Real.rpow_add hqh0, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hqh0.le]
      congr 1; ring
    calc aTilde q (n + 1) * qHat q ^ (n + 1) *
            ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖
        ≤ 1 * qHat q ^ (n + 1) * qHat q ^ (-(((n + 1 : ℕ) : ℝ) / 2)) := by
          gcongr; exact hcos_le n
      _ = (Real.sqrt (qHat q)) ^ (n + 1) := by rw [one_mul, hqh_rpow]
  have hsum_sqrt : Summable fun n : ℕ ↦ (Real.sqrt (qHat q)) ^ (n + 1) :=
    (summable_geometric_of_lt_one hsq0.le hsq1).comp_injective Nat.succ_injective
  have hsum_terms : Summable fun n : ℕ ↦
      (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w) :=
    hsum_sqrt.of_norm_bounded hterm_le
  have hgeom_val : 1 + 2 * (∑' n : ℕ, (Real.sqrt (qHat q)) ^ (n + 1)) =
      (1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)) := by
    have hg := summable_geometric_of_lt_one hsq0.le hsq1
    have hshift : (∑' n : ℕ, (Real.sqrt (qHat q)) ^ (n + 1)) =
        (1 - Real.sqrt (qHat q))⁻¹ - 1 := by
      have h0 := hg.tsum_eq_zero_add
      rw [tsum_geometric_of_lt_one hsq0.le hsq1, pow_zero] at h0
      linarith
    rw [hshift]; field_simp [(sub_pos.mpr hsq1).ne']; ring
  have hpoch_nn : 0 ≤ TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) := by
    have hx0 : 0 < qHat q ^ 2 := pow_pos hqh0 2
    have hx1 : qHat q ^ 2 < 1 := pow_lt_one₀ hqh0.le hqh1 two_ne_zero
    have hx_norm : ‖qHat q ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
    have hm := TauCeti.multipliable_one_sub_pow_mul hx_norm (qHat q ^ 2)
    rw [TauCeti.qPochhammerInf_def]
    refine mul_nonneg (sub_nonneg.mpr hx1.le) (le_of_tendsto_of_tendsto tendsto_const_nhds
      hm.tendsto_prod_tprod_nat (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦
        sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (pow_le_one₀ hx0.le hx1.le)
          hx0.le).trans (by linarith))))
  have hpoch_coe : TauCeti.qPochhammerInf (qHat q ^ 2 : ℂ) (qHat q ^ 2 : ℂ) =
      ((TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) : ℝ) : ℂ) := by
    have hx_norm : ‖qHat q ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg hqh0.le 2)]
      exact pow_lt_one₀ hqh0.le hqh1 two_ne_zero
    have hm := TauCeti.multipliable_one_sub_pow_mul hx_norm (qHat q ^ 2)
    have hmap := hm.hasProd.map (Complex.ofRealHom : ℝ →* ℂ) Complex.continuous_ofReal
    have h_eq : (fun k : ℕ ↦ 1 - ((qHat q : ℂ) ^ 2) ^ (k + 1) * (qHat q : ℂ) ^ 2) =
        (Complex.ofRealHom : ℝ →* ℂ) ∘
          fun k ↦ 1 - (qHat q ^ 2) ^ (k + 1) * qHat q ^ 2 := by
      ext k; simp
    have htprod : (∏' k : ℕ, (1 - ((qHat q : ℂ) ^ 2) ^ (k + 1) * (qHat q : ℂ) ^ 2)) =
        ((∏' k : ℕ, (1 - (qHat q ^ 2) ^ (k + 1) * qHat q ^ 2) : ℝ) : ℂ) := by
      rw [h_eq, hmap.tprod_eq]; rfl
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def, htprod]
    push_cast; rfl
  rw [hrec, norm_mul, norm_inv, norm_pow, hpoch_coe, Complex.norm_real,
    Real.norm_of_nonneg hpoch_nn]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hpoch_nn 3))
  have ha0_nn : 0 ≤ aTilde q 0 := aTilde_nonneg hq0 hq1 0
  have ha0_le : aTilde q 0 ≤ 1 := aTilde_le_one hq0 hq1 0
  have htsum_bd :
      ∑' n : ℕ, ‖(aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖ ≤
        ∑' n : ℕ, (Real.sqrt (qHat q)) ^ (n + 1) :=
    hsum_terms.norm.tsum_le_tsum hterm_le hsum_sqrt
  calc ‖(aTilde q 0 : ℂ) +
          2 * ∑' n : ℕ, (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖
      ≤ ‖(aTilde q 0 : ℂ)‖ +
          ‖2 * ∑' n : ℕ, (aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖ := norm_add_le _ _
    _ = aTilde q 0 + 2 * ‖∑' n : ℕ, _‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ha0_nn, norm_mul, Complex.norm_ofNat]
    _ ≤ 1 + 2 * ∑' n : ℕ, ‖(aTilde q (n + 1) : ℂ) * (qHat q : ℂ) ^ (n + 1) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * w)‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hsum_terms.norm
    _ ≤ 1 + 2 * ∑' n : ℕ, (Real.sqrt (qHat q)) ^ (n + 1) := by gcongr
    _ = (1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)) := hgeom_val

end Papers.arxiv_2611_12688
