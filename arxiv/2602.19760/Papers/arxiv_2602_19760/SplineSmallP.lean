module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19760.SplineInterpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Curse-of-Dimensionality Base and Small-$p$ Spline Norm Bounds

Defines the explicit Remark 4 base
$C_p^{\mathrm{exp}} = \frac{p}{p+2}\frac{2^p}{2^p-1}\left(\frac{(p+1)(p+2)}{4}\right)^{1/p}$,
proves $1 < C_p^{\mathrm{exp}}$ for all $p > 1$, evaluates the spline norm ratio at $y = 1/2$,
and establishes the sharp norm ratio bound for $1 < p \le 8$ (Proposition 7 / Appendix B).

## Main declarations

- `Papers.arxiv_2602_19760.explicitCurseBase`: Explicit Remark 4 curse base $C_p^{\mathrm{exp}}$.
- `Papers.arxiv_2602_19760.one_lt_explicitCurseBase`: Positivity above $1$ for all $p > 1$.
- `Papers.arxiv_2602_19760.splineRatio_half_eq_inv_explicitCurseBase`: Value of the norm ratio at
  $y = 1 / 2$.
- `Papers.arxiv_2602_19760.splineRatio_le_inv_explicitCurseBase_of_le_eight`: Pointwise ratio
  bound for $1 < p \le 8$ and $y \in (0, 1)$.
- `Papers.arxiv_2602_19760.boxNorm_splineHat_le_of_le_eight`: Box-norm ratio bound for
  $1 < p \le 8$.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Section 4 (Remark 4), Section 5
  (Proposition 7, `pr:big1`), and Appendix B (case $p \le 8$).
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Calculus and real-inequality helpers -/

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun x hx ↦ by
    rw [interior_Icc] at hx; exact (hd x hx).deriv ▸ hp x hx

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Ioo a b, f' x < 0) : StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) hc fun x hx ↦ by
    rw [interior_Icc] at hx; exact (hd x hx).deriv ▸ hn x hx

private lemma bernoulli_rpow {x y : ℝ} (hx : -1 < x) (hy : 1 ≤ y) :
    1 + y * x ≤ (1 + x) ^ y := by
  rcases eq_or_lt_of_le hy with rfl | hy1; · simp
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ y - (1 + y * t)
  have hd : ∀ t : ℝ, -1 < t → HasDerivAt g (y * ((1 + t) ^ (y - 1) - 1)) t := fun t _ ↦
    (((Real.hasDerivAt_rpow_const (x := 1 + t) (p := y) (Or.inl (by linarith))).comp t
      ((hasDerivAt_id' t).const_add 1)).fun_sub (((hasDerivAt_id' t).const_mul y).const_add 1)
      ).congr_deriv (by ring)
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h := (strictAntiOn_Icc_of_hasDerivAt_neg (fun t ht ↦ (hd t (hx.trans_le ht.1)).continuousAt
      |>.continuousWithinAt) (fun t ht ↦ hd t (hx.trans ht.1)) (fun t ht ↦ mul_neg_of_pos_of_neg
      (by linarith) (sub_neg.2 (Real.rpow_lt_one (by linarith [hx, ht.1]) (by linarith [ht.2])
      (by linarith)))) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le; simp [g] at h; linarith
  · simp
  · have h := (strictMonoOn_Icc_of_hasDerivAt_pos (fun t ht ↦ (hd t (by linarith [ht.1])
      ).continuousAt.continuousWithinAt) (fun t ht ↦ hd t (by linarith [ht.1])) (fun t ht ↦
      mul_pos (by linarith) (sub_pos.2 (Real.one_lt_rpow (by linarith [ht.1]) (by linarith))))
      ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).le; simp [g] at h; linarith

private lemma one_sub_two_neg_rpow_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_neg zero_le_two]; linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hx)]

private lemma half_rpow_succ (p : ℝ) : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-p) := by
  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one,
    Real.rpow_neg zero_le_two, mul_inv]; ring

private lemma two_rpow_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (2 : ℝ) ^ t ≤ 1 + t := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2))
    (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log zero_lt_two, mul_one] at h
  rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]; linarith

private lemma exp_two_lt : Real.exp 2 < 739 / 100 := by
  have := Real.exp_one_lt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

/-! ### Explicit curse-of-dimensionality base $C_p^{\mathrm{exp}}$ -/

/-- The explicit curse-of-dimensionality base
$C_p^{\mathrm{exp}} = \frac{p}{p + 2} \frac{2^p}{2^p - 1}
\left(\frac{(p + 1)(p + 2)}{4}\right)^{1/p}$
from Remark 4 (`tractvscurse_v7.tex`, Section 4). -/
noncomputable def explicitCurseBase (p : ℝ) : ℝ :=
  (p / (p + 2)) * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * (((p + 1) * (p + 2)) / 4) ^ ((1 : ℝ) / p)

/-- Unapplied definition lemma for `explicitCurseBase`. -/
lemma explicitCurseBase_def (p : ℝ) :
    explicitCurseBase p = (p / (p + 2)) * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
      (((p + 1) * (p + 2)) / 4) ^ ((1 : ℝ) / p) := by
  unfold explicitCurseBase; rfl

/-- Positivity $C_p^{\mathrm{exp}} > 0$ for $p > 1$. -/
lemma explicitCurseBase_pos {p : ℝ} (hp : 1 < p) : 0 < explicitCurseBase p := by
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two (by linarith)
  rw [explicitCurseBase_def]
  exact mul_pos (mul_pos (by positivity) (div_pos (by positivity) (by linarith))) (by positivity)

/-- Reciprocal identity for `explicitCurseBase p`. -/
lemma inv_explicitCurseBase_eq {p : ℝ} (_hp : 1 < p) :
    (explicitCurseBase p)⁻¹ = ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      ((4 : ℝ) ^ ((1 : ℝ) / p) * (1 - (2 : ℝ) ^ (-p))) := by
  rw [explicitCurseBase_def, mul_inv, mul_inv, inv_div, inv_div, ← Real.inv_rpow (by positivity),
    inv_div, Real.div_rpow zero_le_four (by positivity), div_eq_mul_inv ((4 : ℝ) ^ _),
    ← Real.rpow_neg (by positivity), show -(1 / p) = -(1 : ℝ) / p by ring,
    Real.rpow_neg zero_le_two]
  field_simp [(by positivity : (2 : ℝ) ^ p ≠ 0)]

private lemma log_lt_of_pow_lt {r q : ℝ} {m n : ℕ} (hr : 0 < r) (hm : q * n = m)
    (hpow : r ^ n < (2.7182818283 : ℝ) ^ m) : Real.log r < q := by
  rw [Real.log_lt_iff_lt_exp hr]; by_contra hle; push Not at hle
  have hn := pow_le_pow_left₀ (Real.exp_pos _).le hle n
  rw [← Real.exp_nat_mul, mul_comm, hm] at hn
  have hexp : (2.7182818283 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m
  linarith

private lemma explicitCurseBase_deriv_pos_branch {x : ℝ} (hlog2_gt : 9 / 13 < Real.log 2)
    (a b d r q c : ℝ) (m₁ n₁ m₂ n₂ : ℕ) (hax : a < x) (hxb : x ≤ b) (ha0 : 0 < a := by norm_num)
    (hd0 : 0 < d := by norm_num) (hn1 : n₁ ≠ 0 := by norm_num) (hbn1 : b * n₁ = m₁ := by norm_num)
    (hpow1 : (2 : ℝ) ^ m₁ ≤ d ^ n₁ := by norm_num) (hr0 : 0 < r := by norm_num)
    (hprod_le : ((a + 2) / a) * (1 - d⁻¹) ≤ r := by norm_num) (hqn2 : q * n₂ = m₂ := by norm_num)
    (hpow2 : r ^ n₂ < (2.7182818283 : ℝ) ^ m₂ := by norm_num) (hc0 : 0 < c := by norm_num)
    (hc_le : c ≤ 1 + (a * (9 / 13)) / 2 + (a * (9 / 13)) ^ 2 / 6 + (a * (9 / 13)) ^ 3 / 24 := by
      norm_num) (hsum_lt : q + 1 / c < 1 / (b + 1) + 3 / (b + 2) := by norm_num) :
    0 < 1 / (x + 1) + 3 / (x + 2) - Real.log (((x + 2) / x) * (1 - (2 : ℝ) ^ (-x))) -
      x * Real.log 2 / ((2 : ℝ) ^ x - 1) := by
  have hx0 : 0 < x := ha0.trans hax
  have h1mx := one_sub_two_neg_rpow_pos hx0
  have h2b : (2 : ℝ) ^ b ≤ d := by
    by_contra hgt; push Not at hgt; have hp := pow_lt_pow_left₀ hgt hd0.le hn1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ b) n₁, ← Real.rpow_mul zero_le_two, hbn1,
      Real.rpow_natCast] at hp
    linarith
  have h2u : 1 - (2 : ℝ) ^ (-x) ≤ 1 - d⁻¹ := by
    rw [Real.rpow_neg zero_le_two]; linarith [inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two x)
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hxb).trans h2b)]
  have hl : Real.log (((x + 2) / x) * (1 - (2 : ℝ) ^ (-x))) < q := (Real.log_le_log
    (mul_pos (by positivity) h1mx) ((mul_le_mul ((div_le_div_iff₀ hx0 ha0).2 (by nlinarith))
      h2u h1mx.le (by positivity)).trans hprod_le)).trans_lt (log_lt_of_pow_lt hr0 hqn2 hpow2)
  set u := x * Real.log 2
  have hu_ge : a * (9 / 13) ≤ u := by dsimp [u]; nlinarith
  have hu2 := pow_le_pow_left₀ (by positivity) hu_ge (2 : ℕ)
  have hu3 := pow_le_pow_left₀ (by positivity) hu_ge (3 : ℕ)
  have hsum := Real.sum_le_exp_of_nonneg (mul_pos hx0 (Real.log_pos one_lt_two)).le 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum; norm_num at hsum
  have hpoly : u * c ≤ u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 :=
    (mul_le_mul_of_nonneg_left (by nlinarith : c ≤ 1 + u / 2 + u ^ 2 / 6 + u ^ 3 / 24)
      (mul_nonneg hx0.le (Real.log_pos one_lt_two).le)).trans_eq (by ring)
  have hden : x * Real.log 2 * c ≤ (2 : ℝ) ^ x - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) x]
    dsimp only [u] at hpoly; linarith
  have ht2 : x * Real.log 2 / ((2 : ℝ) ^ x - 1) ≤ 1 / c := by
    rw [div_le_div_iff₀ (sub_pos.2 (Real.one_lt_rpow one_lt_two hx0)) hc0]; linarith
  linarith [one_div_le_one_div_of_le (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ b + 1),
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 0 < x + 2)
      (by linarith : x + 2 ≤ b + 2)]

private lemma deriv_pos_one_four {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 4) :
    0 < 1 / (x + 1) + 3 / (x + 2) - Real.log (((x + 2) / x) * (1 - (2 : ℝ) ^ (-x))) -
      x * Real.log 2 / ((2 : ℝ) ^ x - 1) := by
  have hlog2_gt : 9 / 13 < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]; by_contra hle; push Not at hle
    have h13 := pow_le_pow_left₀ (by norm_num) hle 13
    rw [← Real.exp_nat_mul, show ((13 : ℕ) : ℝ) * (9 / 13) = (9 : ℕ) by norm_num] at h13
    have he : Real.exp (9 : ℝ) ≤ (2.7182818286 : ℝ) ^ (9 : ℕ) := by
      simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
    norm_num at h13 he; linarith
  let br := @explicitCurseBase_deriv_pos_branch x hlog2_gt
  exact (if h1 : x ≤ 5/4 then br 1 (5/4) (12/5) (7/4) (4/7) (7/5) 5 4 4 7 hx.1 h1 else
    if h2 : x ≤ 3/2 then br (5/4) (3/2) (17/6) (7/4) (4/7) (3/2) 3 2 4 7 (not_le.1 h1) h2 else
    if h3 : x ≤ 7/4 then br (3/2) (7/4) (17/5) (5/3) (13/25) (5/3) 7 4 13 25 (not_le.1 h2) h3 else
    if h4 : x ≤ 2 then br (7/4) 2 4 (5/3) (13/25) (46/25) 2 1 13 25 (not_le.1 h3) h4 else
    if h5 : x ≤ 9/4 then br 2 (9/4) (24/5) (19/12) (7/15) 2 9 4 7 15 (not_le.1 h4) h5 else
    if h6 : x ≤ 5/2 then br (9/4) (5/2) (23/4) (19/12) (7/15) (13/6) 5 2 7 15 (not_le.1 h5) h6 else
    if h7 : x ≤ 11/4 then
      br (5/2) (11/4) (27/4) (63/40) (5/11) (26/11) 11 4 5 11 (not_le.1 h6) h7 else
    if h8 : x ≤ 3 then br (11/4) 3 8 (133/88) (3/7) (5/2) 3 1 3 7 (not_le.1 h7) h8 else
    if h9 : x ≤ 13/4 then br 3 (13/4) (48/5) (215/144) (3/7) (11/4) 13 4 3 7 (not_le.1 h8) h9 else
    if h10 : x ≤ 7/2 then
      br (13/4) (7/2) (23/2) (441/299) (2/5) (11/4) 7 2 2 5 (not_le.1 h9) h10 else
    br (7/2) 4 16 (165/112) (2/5) (37/10) 4 1 2 5 (not_le.1 h10) hx.2.le)

/-- For every $p > 1$, the explicit base satisfies $1 < C_p^{\mathrm{exp}}$. -/
theorem one_lt_explicitCurseBase {p : ℝ} (hp1 : 1 < p) : 1 < explicitCurseBase p := by
  refine (inv_lt_one₀ (explicitCurseBase_pos hp1)).1 ?_; rw [inv_explicitCurseBase_eq hp1]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1m_pos := one_sub_two_neg_rpow_pos hp0
  rw [← Real.rpow_lt_rpow_iff (by positivity) zero_le_one hp0, Real.one_rpow,
    Real.mul_rpow (by positivity) (mul_nonneg (by positivity) h1m_pos.le),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) h1m_pos.le,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', Real.rpow_neg_one,
    ← Real.rpow_mul zero_le_four, one_div_mul_cancel hp0.ne', Real.rpow_one,
    show ((p + 2) / p) ^ p * ((p + 1) * (p + 2))⁻¹ * (4 * (1 - (2 : ℝ) ^ (-p)) ^ p) =
      (((p + 2) / p) * (1 - (2 : ℝ) ^ (-p))) ^ p / (((p + 1) * (p + 2)) / 4) by
      rw [Real.mul_rpow (by positivity) h1m_pos.le]
      field_simp [(by positivity : (p + 1) * (p + 2) ≠ 0)], div_lt_one (by positivity)]
  by_cases hp4 : 4 ≤ p
  · have hexp := Real.add_one_le_exp (2 / p)
    rw [show 2 / p + 1 = (p + 2) / p by field_simp [hp0.ne']; ring] at hexp
    have hprod : ((p + 2) / p) * (1 - (2 : ℝ) ^ (-p)) ≤ Real.exp (2 / p) := by
      nlinarith [show 0 ≤ (p + 2) / p by positivity, show 0 ≤ (2 : ℝ) ^ (-p) by positivity]
    nlinarith [exp_two_lt, (Real.rpow_le_rpow (mul_nonneg (by positivity) h1m_pos.le) hprod
      hp0.le).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ 2 hp0.ne'])]
  push Not at hp4
  let h : ℝ → ℝ := fun x ↦
    Real.log (((x + 1) * (x + 2)) / 4) - x * Real.log (((x + 2) / x) * (1 - (2 : ℝ) ^ (-x)))
  have hderiv : ∀ x ∈ Icc (1 : ℝ) 4, HasDerivAt h (1 / (x + 1) + 3 / (x + 2) -
      Real.log (((x + 2) / x) * (1 - (2 : ℝ) ^ (-x))) - x * Real.log 2 / ((2 : ℝ) ^ x - 1)) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have h1mx := one_sub_two_neg_rpow_pos hx0
      have hd_2 :
          HasDerivAt (fun t : ℝ ↦ 1 - (2 : ℝ) ^ (-t)) (Real.log 2 * (2 : ℝ) ^ (-x)) x := by
        convert ((Real.hasDerivAt_exp (-x * Real.log 2)).comp x
          ((hasDerivAt_id' x).neg.mul_const (Real.log 2))).const_sub (1 : ℝ) using 1
        · ext t; simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        · rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (-x) (Real.log 2)]; ring
      refine ((((((hasDerivAt_id' x).add_const 1).fun_mul ((hasDerivAt_id' x).add_const 2)
        ).div_const 4).log (by positivity)).fun_sub ((hasDerivAt_id' x).fun_mul
        (((((hasDerivAt_id' x).add_const 2).fun_div (hasDerivAt_id' x) hx0.ne').fun_mul
          hd_2).log (mul_pos (by positivity) h1mx).ne'))).congr_deriv ?_
      rw [Real.rpow_neg zero_le_two]; field_simp [hx0.ne', (by linarith : x + 1 ≠ 0),
        (by linarith : x + 2 ≠ 0), (by positivity : (2 : ℝ) ^ x ≠ 0),
        (by linarith [Real.one_lt_rpow one_lt_two hx0] : (2 : ℝ) ^ x - 1 ≠ 0)]; ring
  have hhp := (strictMonoOn_Icc_of_hasDerivAt_pos (fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt) (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
    fun x hx ↦ deriv_pos_one_four hx) ⟨le_rfl, by norm_num⟩ ⟨hp1.le, hp4.le⟩ hp1
  rw [(by dsimp [h]; rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]; norm_num : h 1 = 0)]
    at hhp
  dsimp only [h] at hhp; rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_rpow (mul_pos (by positivity) h1m_pos)]; linarith

/-! ### Case $1 < p \le 8$: Sharp bound for the hat-spline norm ratio -/

private noncomputable def auxPhi (p s : ℝ) : ℝ :=
  p * (p + 1) * (1 - s ^ 2) * ((1 + s) ^ p - (1 - s) ^ p) -
    2 * s * ((2 : ℝ) ^ (p + 1) - (1 + s) ^ (p + 1) - (1 - s) ^ (p + 1))

private noncomputable def auxPhiDeriv (p s : ℝ) : ℝ :=
  p ^ 2 * (p + 1) * ((1 + s) ^ p + (1 - s) ^ p) - (p + 1) * (p ^ 2 + 2 * p - 2) * s *
    ((1 + s) ^ p - (1 - s) ^ p) - (2 : ℝ) ^ (p + 2) + 2 * ((1 + s) ^ (p + 1) + (1 - s) ^ (p + 1))

private noncomputable def auxPhiDeriv2 (p s : ℝ) : ℝ :=
  (p + 1) * ((p ^ 3 - p ^ 2 - 2 * p + 4) * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) -
    (p ^ 3 + 3 * p ^ 2 - 4) * s * ((1 + s) ^ (p - 1) + (1 - s) ^ (p - 1)))

private noncomputable def auxPsi (p r : ℝ) : ℝ :=
  -2 * (2 * p ^ 2 + p - 4) * (1 - r ^ p) + 2 * p * (p ^ 2 + p - 1) * (r - r ^ (p - 1))

private noncomputable def auxPsiDeriv (p r : ℝ) : ℝ :=
  2 * p * (2 * p ^ 2 + p - 4) * r ^ (p - 1) + 2 * p * (p ^ 2 + p - 1) * (1 - (p - 1) * r ^ (p - 2))

private noncomputable def auxPsiDeriv2 (p r : ℝ) : ℝ :=
  2 * p * (p - 1) * r ^ (p - 3) * ((2 * p ^ 2 + p - 4) * r - (p ^ 2 + p - 1) * (p - 2))

private lemma two_rpow_succ_lt_poly_step {p : ℝ} (a b d : ℝ) (n m : ℕ) (hap : a ≤ p) (hpb : p ≤ b)
    (ha0 : 0 ≤ a := by norm_num) (hd : 0 ≤ d := by norm_num) (hcm : (b + 1) * n = m := by norm_num)
    (hlt : (2 : ℝ) ^ m < d ^ n := by norm_num) (hd_poly : d ≤ a ^ 3 + a ^ 2 + 2 := by norm_num) :
    (2 : ℝ) ^ (p + 1) < p ^ 3 + p ^ 2 + 2 := by
  have hp0 : 0 ≤ p := ha0.trans hap
  have h2b : (2 : ℝ) ^ (b + 1) < d := by
    by_contra hle; push Not at hle; have hp := pow_le_pow_left₀ hd hle n
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (b + 1)) n, ← Real.rpow_mul zero_le_two, hcm,
      Real.rpow_natCast] at hp
    linarith
  linarith [(Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : p + 1 ≤ b + 1)).trans_lt
      (h2b.trans_le hd_poly),
    mul_nonneg (sub_nonneg.2 hap) (by positivity : 0 ≤ p ^ 2 + (a + 1) * p + a * (a + 1)),
    show p ^ 3 + p ^ 2 + 2 - (a ^ 3 + a ^ 2 + 2) =
      (p - a) * (p ^ 2 + (a + 1) * p + a * (a + 1)) by ring]

private lemma two_rpow_succ_lt_poly {p : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8) :
    (2 : ℝ) ^ (p + 1) < p ^ 3 + p ^ 2 + 2 := by
  by_cases hp2 : p ≤ 2
  · set t := p - 1
    have ht0 : 0 < t := by dsimp [t]; linarith
    have h2 : (2 : ℝ) ^ (p + 1) ≤ 4 * (1 + t) := by
      rw [show p + 1 = 2 + t by dsimp [t]; ring, Real.rpow_add zero_lt_two,
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      nlinarith [two_rpow_le_one_add ht0.le (by dsimp [t]; linarith : t ≤ 1)]
    rw [show p ^ 3 + p ^ 2 + 2 = 4 + 5 * t + 4 * t ^ 2 + t ^ 3 by dsimp [t]; ring]
    nlinarith [sq_nonneg t, mul_nonneg ht0.le (sq_nonneg t)]
  push Not at hp2; let st := @two_rpow_succ_lt_poly_step p
  exact (if h1 : p ≤ 27 / 10 then st 2 (27 / 10) 13 10 37 hp2.le h1 else
    if h2 : p ≤ 3 then st (27 / 10) 3 17 1 4 (not_le.1 h1).le h2 else
    if h3 : p ≤ 4 then st 3 4 33 1 5 (not_le.1 h2).le h3 else
    if h4 : p ≤ 5 then st 4 5 65 1 6 (not_le.1 h3).le h4 else
    if h5 : p ≤ 6 then st 5 6 129 1 7 (not_le.1 h4).le h5 else
    if h6 : p ≤ 69 / 10 then st 6 (69 / 10) 239 10 79 (not_le.1 h5).le h6 else
    if h7 : p ≤ 15 / 2 then st (69 / 10) (15 / 2) 363 2 17 (not_le.1 h6).le h7 else
    if h8 : p ≤ 77 / 10 then st (15 / 2) (77 / 10) 416 10 87 (not_le.1 h7).le h8 else
    st (77 / 10) 8 513 1 9 (not_le.1 h8).le hp8)

private lemma rpow_eq_mul_rpow_sub_one {x p : ℝ} (hx : 0 < x) : x ^ p = x * x ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_one_pm_rpow {s r : ℝ} (hs1 : 0 < 1 + s) (hs2 : 0 < 1 - s) :
    HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + s) ^ (r - 1)) s ∧
      HasDerivAt (fun u : ℝ ↦ (1 - u) ^ r) (-(r * (1 - s) ^ (r - 1))) s :=
  ⟨by simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (x := 1 + s) (p := r)
      (Or.inl hs1.ne')).comp s ((hasDerivAt_id' s).const_add 1),
   by simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (x := 1 - s) (p := r)
      (Or.inl hs2.ne')).comp s ((hasDerivAt_id' s).const_sub 1)⟩

private lemma hasDerivAt_auxPhi {p s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (auxPhi p) (auxPhiDeriv p s) s := by
  obtain ⟨hd_p1, hd_p2⟩ := hasDerivAt_one_pm_rpow (r := p) (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨hd_pp1, hd_pp2⟩ :=
    hasDerivAt_one_pm_rpow (r := p + 1) (by linarith [hs.1]) (by linarith [hs.2])
  rw [show p + 1 - 1 = p by ring] at hd_pp1 hd_pp2
  refine (((((hasDerivAt_pow 2 s).const_sub 1).const_mul (p * (p + 1))).fun_mul
    (hd_p1.fun_sub hd_p2)).fun_sub (((hasDerivAt_id' s).const_mul 2).fun_mul
      ((hd_pp1.const_sub ((2 : ℝ) ^ (p + 1))).fun_sub hd_pp2))).congr_deriv ?_
  unfold auxPhiDeriv; rw [rpow_eq_mul_rpow_sub_one (by linarith [hs.1] : 0 < 1 + s),
    rpow_eq_mul_rpow_sub_one (by linarith [hs.2] : 0 < 1 - s),
    show (2 : ℝ) ^ (p + 2) = 2 * (2 : ℝ) ^ (p + 1) by
      rw [show p + 2 = 1 + (p + 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]]; ring

private lemma hasDerivAt_auxPhiDeriv {p s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (auxPhiDeriv p) (auxPhiDeriv2 p s) s := by
  obtain ⟨hd_p1, hd_p2⟩ := hasDerivAt_one_pm_rpow (r := p) (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨hd_pp1, hd_pp2⟩ :=
    hasDerivAt_one_pm_rpow (r := p + 1) (by linarith [hs.1]) (by linarith [hs.2])
  rw [show p + 1 - 1 = p by ring] at hd_pp1 hd_pp2
  refine (((((hd_p1.fun_add hd_p2).const_mul (p ^ 2 * (p + 1))).fun_sub
    (((hasDerivAt_id' s).const_mul ((p + 1) * (p ^ 2 + 2 * p - 2))).fun_mul
      (hd_p1.fun_sub hd_p2))).sub_const ((2 : ℝ) ^ (p + 2))).fun_add
    ((hd_pp1.fun_add hd_pp2).const_mul 2)).congr_deriv ?_
  unfold auxPhiDeriv2; rw [rpow_eq_mul_rpow_sub_one (x := 1 + s) (p := p) (by linarith [hs.1]),
    rpow_eq_mul_rpow_sub_one (x := 1 - s) (p := p) (by linarith [hs.2])]; ring

private lemma auxPhiDeriv2_eq_auxPsi {p s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let r := (1 - s) / (1 + s)
    auxPhiDeriv2 p s = (p + 1) * (1 + s) ^ (p - 1) / (1 + r) * auxPsi p r := by
  dsimp only; have hs1 : 0 < 1 + s := by linarith [hs.1]
  have hs2 : 0 < 1 - s := by linarith [hs.2]
  set r := (1 - s) / (1 + s); have hr_pos : 0 < r := div_pos hs2 hs1
  unfold auxPhiDeriv2 auxPsi
  rw [show (1 - s) ^ (p - 1) = r ^ (p - 1) * (1 + s) ^ (p - 1) by
      rw [← Real.mul_rpow hr_pos.le hs1.le]; congr 1; dsimp [r]; field_simp [hs1.ne'],
    show s = (1 - r) / (1 + r) by
      dsimp [r]; field_simp [hs1.ne', (by positivity : 1 + s + (1 - s) ≠ 0)]; ring]
  conv_rhs => rw [rpow_eq_mul_rpow_sub_one hr_pos]
  field_simp [(by positivity : 1 + r ≠ 0)]; ring

private lemma auxPhi_pos_near_one {p t : ℝ} (hp1 : 1 < p) (ht1 : t < 1) :
    ∃ b ∈ Ioo t 1, 0 < auxPhi p b := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set eps := min ((1 - t) / 2) ((p - 1) / (p ^ 2 + p + 2))
  have heps0 : 0 < eps := lt_min (by linarith) (by positivity)
  have heps_bound : eps * (p ^ 2 + p + 2) ≤ p - 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have heps_half : eps < 1 / 2 := by nlinarith
  have h1meps : 0 < 1 - eps / 2 := by linarith
  have hpow1 : (2 : ℝ) ^ p * (1 - p * (eps / 2)) ≤ (2 - eps) ^ p := by
    rw [show 2 - eps = 2 * (1 - eps / 2) by ring, Real.mul_rpow zero_le_two h1meps.le]
    have hb := bernoulli_rpow (x := -(eps / 2)) (y := p) (by linarith) hp1.le
    rw [← sub_eq_add_neg] at hb; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow2 : (2 : ℝ) ^ (p + 1) - (p + 1) * (2 : ℝ) ^ p * eps ≤ (2 - eps) ^ (p + 1) := by
    rw [show 2 - eps = 2 * (1 - eps / 2) by ring, Real.mul_rpow zero_le_two h1meps.le,
      Real.rpow_add zero_lt_two, Real.rpow_one]
    have hb := bernoulli_rpow (x := -(eps / 2)) (y := p + 1) (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at hb
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2 : ℝ) ^ p * 2)]
  have hepsp_le : eps ^ p ≤ eps := Real.rpow_le_self_of_le_one heps0.le (by linarith) hp1.le
  have hphi_ge : eps * (p + 1) * ((2 : ℝ) ^ p * (2 * (p - 1) - (p ^ 2 + p - 2) * eps) -
      p * (2 - eps) * eps) ≤ auxPhi p (1 - eps) := by
    unfold auxPhi; rw [show 1 - (1 - eps) ^ 2 = eps * (2 - eps) by ring,
      show 1 - (1 - eps) = eps by ring, show 1 + (1 - eps) = 2 - eps by ring]
    have ht1' := mul_le_mul_of_nonneg_left (by linarith :
      (2 : ℝ) ^ p * (1 - p * (eps / 2)) - eps ≤ (2 - eps) ^ p - eps ^ p)
      (mul_nonneg (by positivity : 0 ≤ p * (p + 1)) (by nlinarith : 0 ≤ eps * (2 - eps)))
    have ht2' := mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg heps0.le (p + 1)] :
      (2 : ℝ) ^ (p + 1) - (2 - eps) ^ (p + 1) - eps ^ (p + 1) ≤ (p + 1) * (2 : ℝ) ^ p * eps)
      (by linarith : 0 ≤ 2 * (1 - eps))
    linarith [show 0 ≤ eps ^ 3 * p ^ 2 * (p + 1) * (2 : ℝ) ^ p by positivity,
      show p * (p + 1) * (eps * (2 - eps)) * ((2 : ℝ) ^ p * (1 - p * (eps / 2)) - eps) -
      2 * (1 - eps) * ((p + 1) * (2 : ℝ) ^ p * eps) - eps * (p + 1) * ((2 : ℝ) ^ p *
      (2 * (p - 1) - (p ^ 2 + p - 2) * eps) - p * (2 - eps) * eps) =
      eps ^ 3 * p ^ 2 * (p + 1) * (2 : ℝ) ^ p / 2 by ring]
  have hpos : 0 < 2 * (p - 1) - (p ^ 2 + p - 2) * eps := by nlinarith
  have hbrack1 : p * (2 - eps) * eps < 2 * (p - 1) - (p ^ 2 + p - 2) * eps := by
    nlinarith [sq_nonneg eps, show 0 < p ^ 2 - p + 2 by nlinarith]
  have hbrack :
      0 < (2 : ℝ) ^ p * (2 * (p - 1) - (p ^ 2 + p - 2) * eps) - p * (2 - eps) * eps := by
    linarith [lt_mul_of_one_lt_left hpos (Real.one_lt_rpow one_lt_two hp0)]
  exact ⟨1 - eps, ⟨by linarith [min_le_left ((1 - t) / 2) ((p - 1) / (p ^ 2 + p + 2))],
    by linarith⟩, lt_of_lt_of_le (mul_pos (by positivity) hbrack) hphi_ge⟩

private lemma exists_pos_of_hasDerivAt_pos_zero {F : ℝ → ℝ} {d₀ T : ℝ} (h0 : F 0 = 0)
    (hd : HasDerivAt F d₀ 0) (hd0 : 0 < d₀) (hT : 0 < T) : ∃ x ∈ Ioo 0 T, 0 < F x := by
  obtain ⟨δ, _, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hd)
    (d₀ / 2) (by linarith)
  set x := min (T / 2) (δ / 2); have hx0 : 0 < x := lt_min (by linarith) (by linarith)
  have hdist := hδ hx0.ne' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  rw [slope_def_field, h0, sub_zero, sub_zero, Real.dist_eq, abs_lt] at hdist
  exact ⟨x, ⟨hx0, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩,
    (div_pos_iff_of_pos_right hx0).1 (by linarith [hdist.1])⟩

private lemma exists_crit_of_interior_max {F F' : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hgt : F a < F x₀ ∧ F b < F x₀)
    (hd : ∀ c ∈ Ioo a b, HasDerivAt F (F' c) c) : ∃ c ∈ Ioo a b, F x₀ ≤ F c ∧ F' c = 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont
  have hle : F x₀ ≤ F c := hmax hx₀
  have hcoo : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 (fun h ↦ by rw [← h] at hle; linarith [hgt.1]),
    lt_of_le_of_ne hc.2 (fun h ↦ by rw [h] at hle; linarith [hgt.2])⟩
  exact ⟨c, hcoo, hle,
    (hmax.isLocalMax (Icc_mem_nhds hcoo.1 hcoo.2)).hasDerivAt_eq_zero (hd c hcoo)⟩

private lemma exists_crit_of_interior_min {F F' : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hlt : F x₀ < F a ∧ F x₀ < F b)
    (hd : ∀ c ∈ Ioo a b, HasDerivAt F (F' c) c) : ∃ c ∈ Ioo a b, F c ≤ F x₀ ∧ F' c = 0 := by
  obtain ⟨c, hcoo, hle, hdc⟩ := exists_crit_of_interior_max hab hcont.neg hx₀
    ⟨show -F a < -F x₀ by linarith [hlt.1], show -F b < -F x₀ by linarith [hlt.2]⟩
    fun c hc ↦ (hd c hc).neg
  exact ⟨c, hcoo, by change -F x₀ ≤ -F c at hle; linarith, neg_eq_zero.1 hdc⟩

private lemma phi_pos_of_le_eight {p t : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8)
    (ht0 : 0 < t) (ht1 : t < 1) : 0 < auxPhi p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hΦ'_0 : 0 < auxPhiDeriv p 0 := by
    unfold auxPhiDeriv; simp only [add_zero, sub_zero, Real.one_rpow, mul_zero, zero_mul]
    rw [show (2 : ℝ) ^ (p + 2) = 2 * (2 : ℝ) ^ (p + 1) by
      rw [show p + 2 = 1 + (p + 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]]
    linarith [two_rpow_succ_lt_poly hp1 hp8]
  have hcont_Φ : ContinuousOn (auxPhi p) (Icc 0 1) :=
    Continuous.continuousOn (by unfold auxPhi; fun_prop (disch := positivity))
  have hcont_Φ' : ContinuousOn (auxPhiDeriv p) (Icc 0 1) :=
    Continuous.continuousOn (by unfold auxPhiDeriv; fun_prop (disch := positivity))
  have hd_Ψ : ∀ r : ℝ, 0 < r → HasDerivAt (auxPsi p) (auxPsiDeriv p r) r := fun r hr ↦
    ((((Real.hasDerivAt_rpow_const (x := r) (p := p) (Or.inl hr.ne')).const_sub 1).const_mul
      (-2 * (2 * p ^ 2 + p - 4))).fun_add (((hasDerivAt_id' r).fun_sub (Real.hasDerivAt_rpow_const
        (x := r) (p := p - 1) (Or.inl hr.ne'))).const_mul (2 * p * (p ^ 2 + p - 1)))).congr_deriv
      (by unfold auxPsiDeriv; rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hd_Ψ' : ∀ r : ℝ, 0 < r → HasDerivAt (auxPsiDeriv p) (auxPsiDeriv2 p r) r := fun r hr ↦ by
    have hd1 := Real.hasDerivAt_rpow_const (x := r) (p := p - 1) (Or.inl hr.ne')
    have hd2 := Real.hasDerivAt_rpow_const (x := r) (p := p - 2) (Or.inl hr.ne')
    rw [show p - 1 - 1 = p - 2 by ring, rpow_eq_mul_rpow_sub_one (x := r) (p := p - 2) hr,
      show p - 2 - 1 = p - 3 by ring] at hd1; rw [show p - 2 - 1 = p - 3 by ring] at hd2
    exact ((hd1.const_mul (2 * p * (2 * p ^ 2 + p - 4))).fun_add (((hd2.const_mul
      (p - 1)).const_sub 1).const_mul (2 * p * (p ^ 2 + p - 1)))).congr_deriv
      (by unfold auxPsiDeriv2; ring)
  have hcont_Ψ : ContinuousOn (auxPsi p) (Ioi 0) :=
    fun r hr ↦ (hd_Ψ r hr).continuousAt.continuousWithinAt
  have hcont_Ψ' : ContinuousOn (auxPsiDeriv p) (Ioi 0) :=
    fun r hr ↦ (hd_Ψ' r hr).continuousAt.continuousWithinAt
  have hΨ_one_root : ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1,
      auxPsi p r₁ = 0 → auxPsi p r₂ = 0 → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ h1 h2; by_contra hne; wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ hr₂ r₁ hr₁ h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hrolle_contra : (∀ r ∈ Ioo (0 : ℝ) 1, auxPsiDeriv2 p r ≠ 0) → False := fun hne0 ↦ by
      obtain ⟨u₁, hu₁, hdu₁⟩ := exists_hasDerivAt_eq_zero hlt (hcont_Ψ.mono fun r hr ↦
        hr₁.1.trans_le hr.1) (h1.trans h2.symm) fun r hr ↦ hd_Ψ r (hr₁.1.trans hr.1)
      obtain ⟨u₂, hu₂, hdu₂⟩ := exists_hasDerivAt_eq_zero hr₂.2 (hcont_Ψ.mono fun r hr ↦
        hr₂.1.trans_le hr.1) (h2.trans (by unfold auxPsi; simp : auxPsi p 1 = 0).symm)
        fun r hr ↦ hd_Ψ r (hr₂.1.trans hr.1)
      obtain ⟨w, hw, hdw⟩ := exists_hasDerivAt_eq_zero (hu₁.2.trans hu₂.1) (hcont_Ψ'.mono fun r
        hr ↦ (hr₁.1.trans hu₁.1).trans_le hr.1) (hdu₁.trans hdu₂.symm)
        fun r hr ↦ hd_Ψ' r ((hr₁.1.trans hu₁.1).trans hr.1)
      exact hne0 w ⟨(hr₁.1.trans hu₁.1).trans hw.1, hw.2.trans hu₂.2⟩ hdw
    by_cases hp2 : p ≤ 2
    · refine hrolle_contra fun r hr ↦ ne_of_gt (mul_pos (mul_pos (by positivity)
        (Real.rpow_pos_of_pos hr.1 _)) ?_)
      have h0 : 0 ≤ -(p ^ 2 + p - 1) * (p - 2) := by rw [neg_mul, ← mul_neg]; nlinarith
      have h1' : 0 < -(p - 1) * (p ^ 2 - 2 * p - 6) := by
        rw [neg_mul, ← mul_neg]; exact mul_pos (by linarith) (by nlinarith [sq_nonneg (p - 1)])
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2.le) h0, mul_pos hr.1 h1', show (2 * p ^ 2 + p - 4) *
        r - (p ^ 2 + p - 1) * (p - 2) = (1 - r) * (-(p ^ 2 + p - 1) * (p - 2)) +
        r * (-(p - 1) * (p ^ 2 - 2 * p - 6)) by ring]
    push Not at hp2; have hA_pos : 0 < 2 * p ^ 2 + p - 4 := by nlinarith
    by_cases hrstar_le : 2 * p ^ 2 + p - 4 ≤ (p ^ 2 + p - 1) * (p - 2)
    · refine hrolle_contra fun r hr ↦ ne_of_lt (by
        unfold auxPsiDeriv2
        exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (Real.rpow_pos_of_pos hr.1 _))
          (by nlinarith [hr.2]))
    push Not at hrstar_le; set rstar := ((p ^ 2 + p - 1) * (p - 2)) / (2 * p ^ 2 + p - 4)
    have hrstar_pos : 0 < rstar := div_pos (by nlinarith) hA_pos
    have hrstar_lt1 : rstar < 1 := (div_lt_one hA_pos).2 hrstar_le
    have hmul_eq : (2 * p ^ 2 + p - 4) * rstar = (p ^ 2 + p - 1) * (p - 2) :=
      mul_div_cancel₀ _ hA_pos.ne'
    have hΨ'_rstar : 0 < auxPsiDeriv p rstar := by
      rw [show auxPsiDeriv p rstar = 2 * p * (p ^ 2 + p - 1) * (1 - rstar ^ (p - 2)) by
        unfold auxPsiDeriv; conv_lhs => rw [rpow_eq_mul_rpow_sub_one hrstar_pos]
        rw [show p - 1 - 1 = p - 2 by ring, show 2 * p * (2 * p ^ 2 + p - 4) * (rstar *
          rstar ^ (p - 2)) = 2 * p * ((2 * p ^ 2 + p - 4) * rstar) * rstar ^ (p - 2) by ring,
          hmul_eq]; ring]
      exact mul_pos (by nlinarith) (sub_pos.2 (Real.rpow_lt_one hrstar_pos.le hrstar_lt1
        (by linarith)))
    have hΨ'_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < auxPsiDeriv p r := fun r hr ↦ by
      have hp1' : 0 < p - 1 := by linarith
      rcases lt_trichotomy r rstar with hlt_r | rfl | hgt_r
      · exact hΨ'_rstar.trans ((strictAntiOn_Icc_of_hasDerivAt_neg (hcont_Ψ'.mono fun x hx ↦
          hr.1.trans_le hx.1) (fun x hx ↦ hd_Ψ' x (hr.1.trans hx.1)) fun x hx ↦ by
            have := hr.1.trans hx.1
            exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [hx.2, hmul_eq]))
          ⟨le_rfl, hlt_r.le⟩ ⟨hlt_r.le, le_rfl⟩ hlt_r)
      · exact hΨ'_rstar
      · exact hΨ'_rstar.trans ((strictMonoOn_Icc_of_hasDerivAt_pos (hcont_Ψ'.mono fun x hx ↦
          hrstar_pos.trans_le hx.1) (fun x hx ↦ hd_Ψ' x (hrstar_pos.trans hx.1)) fun x hx ↦ by
            have := hrstar_pos.trans hx.1
            exact mul_pos (by positivity) (by nlinarith [hx.1, hmul_eq]))
          ⟨le_rfl, hgt_r.le⟩ ⟨hgt_r.le, le_rfl⟩ hgt_r)
    have hmono_Ψ := strictMonoOn_Icc_of_hasDerivAt_pos (hcont_Ψ.mono fun r hr ↦ hr₁.1.trans_le
      hr.1) (fun r hr ↦ hd_Ψ r (hr₁.1.trans hr.1)) fun r hr ↦ hΨ'_pos r ⟨hr₁.1.trans hr.1,
      hr.2.trans hr₂.2⟩
    linarith [hmono_Ψ ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt]
  have hΦ''_one_root : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
      auxPhiDeriv2 p s₁ = 0 → auxPhiDeriv2 p s₂ = 0 → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ h1 h2 ↦ by
    rw [auxPhiDeriv2_eq_auxPsi hs₁] at h1; rw [auxPhiDeriv2_eq_auxPsi hs₂] at h2
    have hrmem : ∀ {s : ℝ}, s ∈ Ioo 0 1 → (1 - s) / (1 + s) ∈ Ioo (0 : ℝ) 1 := fun hs ↦
      ⟨div_pos (by linarith [hs.2]) (by linarith [hs.1]),
        (div_lt_one (by linarith [hs.1])).2 (by linarith [hs.1])⟩
    have hreq := hΨ_one_root _ (hrmem hs₁) _ (hrmem hs₂)
      ((mul_eq_zero.1 h1).resolve_left (div_pos (mul_pos (by linarith)
        (Real.rpow_pos_of_pos (by linarith [hs₁.1]) _)) (by linarith [(hrmem hs₁).1])).ne')
      ((mul_eq_zero.1 h2).resolve_left (div_pos (mul_pos (by linarith)
        (Real.rpow_pos_of_pos (by linarith [hs₂.1]) _)) (by linarith [(hrmem hs₂).1])).ne')
    rw [div_eq_div_iff (by linarith [hs₁.1]) (by linarith [hs₂.1])] at hreq; linarith
  have hPhi1 : auxPhi p 1 = 0 := by
    unfold auxPhi; norm_num [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  by_contra hle; push Not at hle
  obtain ⟨a, ha, ha_pos⟩ := exists_pos_of_hasDerivAt_pos_zero (by unfold auxPhi; simp)
    (hasDerivAt_auxPhi ⟨by norm_num, zero_lt_one⟩) hΦ'_0 ht0
  obtain ⟨b, hb, hb_pos⟩ := auxPhi_pos_near_one hp1 ht1
  obtain ⟨c₁, hc₁, _, hdc₁⟩ := exists_crit_of_interior_max ht0
    (hcont_Φ.mono (Icc_subset_Icc_right ht1.le)) ⟨ha.1.le, ha.2.le⟩
    ⟨by unfold auxPhi at *; simp; linarith, by linarith⟩
    fun s hs ↦ hasDerivAt_auxPhi ⟨by linarith [hs.1], hs.2.trans ht1⟩
  obtain ⟨c₂, hc₂, _, hdc₂⟩ := exists_crit_of_interior_min (hc₁.2.trans hb.1)
    (hcont_Φ.mono (Icc_subset_Icc hc₁.1.le hb.2.le)) ⟨hc₁.2.le, hb.1.le⟩
    ⟨by linarith, by linarith⟩ fun s hs ↦
      hasDerivAt_auxPhi ⟨by linarith [hc₁.1, hs.1], hs.2.trans hb.2⟩
  obtain ⟨c₃, hc₃, _, hdc₃⟩ := exists_crit_of_interior_max (hc₂.2.trans hb.2)
    (hcont_Φ.mono (Icc_subset_Icc_left (hc₁.1.trans hc₂.1).le)) ⟨hc₂.2.le, hb.2.le⟩
    ⟨by linarith, by linarith [hPhi1]⟩ fun s hs ↦
      hasDerivAt_auxPhi ⟨by linarith [hc₁.1, hc₂.1, hs.1], hs.2⟩
  obtain ⟨w₁, hw₁, hdw₁⟩ := exists_hasDerivAt_eq_zero hc₂.1 (hcont_Φ'.mono (Icc_subset_Icc
    hc₁.1.le (hc₂.2.trans hb.2).le)) (hdc₁.trans hdc₂.symm) fun s hs ↦
      hasDerivAt_auxPhiDeriv ⟨hc₁.1.trans hs.1, (hs.2.trans hc₂.2).trans hb.2⟩
  obtain ⟨w₂, hw₂, hdw₂⟩ := exists_hasDerivAt_eq_zero hc₃.1 (hcont_Φ'.mono (Icc_subset_Icc
    (hc₁.1.trans hc₂.1).le hc₃.2.le)) (hdc₂.trans hdc₃.symm) fun s hs ↦
      hasDerivAt_auxPhiDeriv ⟨(hc₁.1.trans hc₂.1).trans hs.1, hs.2.trans hc₃.2⟩
  linarith [hw₁.2, hw₂.1, hΦ''_one_root w₁ ⟨hc₁.1.trans hw₁.1, (hw₁.2.trans hc₂.2).trans hb.2⟩
    w₂ ⟨(hc₁.1.trans hc₂.1).trans hw₂.1, hw₂.2.trans hc₃.2⟩ hdw₁ hdw₂]

/-- Midpoint evaluation $\frac{h_1(1/2)}{((1/2)(1 - 1/2))^{1/p}} = (C_p^{\mathrm{exp}})^{-1}$
for all $p > 1$. -/
theorem splineRatio_half_eq_inv_explicitCurseBase {p : ℝ} (hp : 1 < p) :
    univariateWorstCase p (1 / 2) / ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (1 / p) =
      (explicitCurseBase p)⁻¹ := by
  rw [univariateWorstCase_of_mem (by norm_num), inv_explicitCurseBase_eq hp,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_sub, half_rpow_succ, ← two_mul, ← mul_assoc,
    mul_one_div_cancel two_ne_zero, one_mul, div_eq_mul_inv, show (((1 / 2 : ℝ) * (1 / 2)) ^
      (1 / p))⁻¹ = (4 : ℝ) ^ ((1 : ℝ) / p) by
        rw [show (1 / 2 : ℝ) * (1 / 2) = 4⁻¹ by norm_num, Real.inv_rpow zero_le_four, inv_inv]]
  ring

/-- Sharp pointwise ratio bound for $1 < p \le 8$ and $y \in (0, 1)$. -/
theorem splineRatio_le_inv_explicitCurseBase_of_le_eight {p y : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) ≤ (explicitCurseBase p)⁻¹ := by
  wlog hy_half : y ≤ 1 / 2 generalizing y
  · push Not at hy_half; have h1 := this ⟨sub_pos.2 hy.2, sub_lt_self 1 hy.1⟩ (by linarith)
    rwa [univariateWorstCase_symm, sub_sub_cancel, mul_comm (1 - y) y] at h1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hM_pos : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  have hhalf_eq := splineRatio_half_eq_inv_explicitCurseBase hp1
  rcases eq_or_lt_of_le hy_half with rfl | hy_lt; · exact hhalf_eq.le
  rw [← hhalf_eq, univariateWorstCase_of_mem (Ioo_subset_Icc_self hy),
    univariateWorstCase_of_mem (by norm_num), mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let N : ℝ → ℝ := fun u ↦ 1 - u ^ (p + 1) - (1 - u) ^ (p + 1)
  let L : ℝ → ℝ := fun u ↦ Real.log (N u) - (1 / p) * Real.log (u * (1 - u))
  have hN_pos : ∀ u ∈ Icc y (1 / 2), 0 < N u := fun u hu ↦ by
    have hu0 : 0 < u := hy.1.trans_le hu.1; have hu1 : u < 1 := hu.2.trans_lt (by norm_num)
    dsimp only [N]; linarith [Real.rpow_lt_self_of_lt_one hu0 hu1 (by linarith : 1 < p + 1),
      Real.rpow_lt_self_of_lt_one (sub_pos.2 hu1) (sub_lt_self 1 hu0) (by linarith : 1 < p + 1)]
  have hd_L : ∀ u ∈ Icc y (1 / 2),
      HasDerivAt L (auxPhi p (1 - 2 * u) / (2 * p * u * (1 - u) * N u * (2 : ℝ) ^ (p + 1))) u :=
    fun u hu ↦ by
      have hu0 : 0 < u := hy.1.trans_le hu.1
      have hu1 : u < 1 := hu.2.trans_lt (by norm_num)
      have h1u : 0 < 1 - u := sub_pos.2 hu1
      have hNu : 0 < N u := hN_pos u hu
      have hd_N : HasDerivAt N ((p + 1) * (1 - u) ^ p - (p + 1) * u ^ p) u := by
        refine (((Real.hasDerivAt_rpow_const (x := u) (p := p + 1) (Or.inl hu0.ne')).const_sub
          1).fun_sub ((Real.hasDerivAt_rpow_const (x := 1 - u) (p := p + 1)
          (Or.inl h1u.ne')).comp u ((hasDerivAt_id' u).const_sub 1))).congr_deriv ?_
        simp only [show p + 1 - 1 = p by ring]; ring
      have hd_M : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * u) u :=
        ((hasDerivAt_id' u).fun_mul ((hasDerivAt_id' u).const_sub 1)).congr_deriv (by ring)
      refine ((hd_N.log hNu.ne').fun_sub
        ((hd_M.log (mul_pos hu0 h1u).ne').const_mul (1 / p))).congr_deriv ?_
      unfold auxPhi; simp_rw [show 1 + (1 - 2 * u) = 2 * (1 - u) by ring,
        show 1 - (1 - 2 * u) = 2 * u by ring, Real.mul_rpow zero_le_two h1u.le,
        Real.mul_rpow zero_le_two hu0.le, show (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring]
      field_simp [hp0.ne', hu0.ne', h1u.ne', hNu.ne', (by positivity : (2 : ℝ) ^ p ≠ 0)]
      dsimp only [N]; rw [rpow_eq_mul_rpow_sub_one h1u, rpow_eq_mul_rpow_sub_one hu0]; ring
  have hexp_lt := Real.exp_lt_exp.2 ((strictMonoOn_Icc_of_hasDerivAt_pos (fun u hu ↦
    (hd_L u hu).continuousAt.continuousWithinAt) (fun u hu ↦ hd_L u (Ioo_subset_Icc_self hu))
    fun u hu ↦ by
      have h1u : 0 < 1 - u := (by linarith [hu.2]); have := hy.1.trans hu.1
      have := hN_pos u (Ioo_subset_Icc_self hu)
      exact div_pos (phi_pos_of_le_eight hp1 hp8 (by linarith [hu.2]) (by linarith [hy.1, hu.1]))
        (by positivity)) ⟨le_rfl, hy_lt.le⟩ ⟨hy_lt.le, le_rfl⟩ hy_lt)
  dsimp only [L] at hexp_lt
  simp_rw [Real.exp_sub, mul_comm (1 / p) _, Real.exp_mul,
    Real.exp_log (hN_pos y ⟨le_rfl, hy_lt.le⟩), Real.exp_log hM_pos,
    Real.exp_log (hN_pos (1 / 2) ⟨hy_lt.le, le_rfl⟩),
    Real.exp_log (by norm_num : (0 : ℝ) < (1 / 2) * (1 - 1 / 2))] at hexp_lt
  exact hexp_lt.le

/-- Box-norm ratio bound for $1 < p \le 8$:
$\|s_y\|_{F_{1,q},\mathrm{box}} \le (C_p^{\mathrm{exp}})^{-1} \|h_1\|_{F_{1,q},\mathrm{box}}$. -/
theorem boxNorm_splineHat_le_of_le_eight {p : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) ≤
      (explicitCurseBase p)⁻¹ * boxNorm 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0)) := by
  rw [boxNorm_univariateWorstCase hp1 hpq, mul_one]
  have hC : 0 ≤ (explicitCurseBase p)⁻¹ := inv_nonneg.2 (explicitCurseBase_pos hp1).le
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [boxNorm_splineHat_zero]; exact hC
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [boxNorm_splineHat_one]; exact hC
  rw [boxNorm_splineHat hp1 hpq ⟨hy0, hy1⟩]
  exact splineRatio_le_inv_explicitCurseBase_of_le_eight hp1 hp8 ⟨hy0, hy1⟩

end Papers.arxiv_2602_19760
