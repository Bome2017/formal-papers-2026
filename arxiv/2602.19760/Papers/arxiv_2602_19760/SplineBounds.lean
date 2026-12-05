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
public import Papers.arxiv_2602_19760.SplineSmallP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Maximal Integral/Norm Ratios $A_p$, $B_p$ and Curse-of-Dimensionality Base $C_p$

Completes Proposition 7 (`pr:big1`), Appendix B (for $p > 8$), and
Remark 4 (Figure 1) of Novak and Pillichshammer (`arXiv:2602.19760`), defining:

- $A_p = \frac{p+2}{2p}(1 - 2^{-p}) < 1$,
- $B_p = \max_{y \in [0, 1]}
  \frac{\|s_y\|_{F_{1,q},\mathrm{box}}}{\|h_1\|_{F_{1,q},\mathrm{box}}} < 1$,
- $C_p = \min(A_p^{-1}, B_p^{-1}) > 1$,

with attainment of the maximum defining $B_p$ on $[0, 1]$, equality $C_p = C_p^{\mathrm{exp}}$ for
$p \in (1, 8]$, global bound $C_p \le C_p^{\mathrm{exp}}$, and limits
$\lim_{p \to 1^+} C_p = \lim_{p \to \infty} C_p = 1$.

## Main declarations

- `Papers.«arxiv-2602.19760».integralRatioMax`,
  `Papers.«arxiv-2602.19760».integralRatioMax_pos`,
  `Papers.«arxiv-2602.19760».integralRatioMax_lt_one`,
  `Papers.«arxiv-2602.19760».integral_splineHat_le`,
  `Papers.«arxiv-2602.19760».integralRatioMax_eq_sSup`: Exact maximum integral ratio $A_p < 1$.
- `Papers.«arxiv-2602.19760».splineNormRatio`, `Papers.«arxiv-2602.19760».normRatioMax`,
  `Papers.«arxiv-2602.19760».exists_eq_normRatioMax`,
  `Papers.«arxiv-2602.19760».normRatioMax_lt_one`,
  `Papers.«arxiv-2602.19760».boxNorm_splineHat_le`: Maximum box-norm ratio $B_p < 1$ attained
  on $[0, 1]$.
- `Papers.«arxiv-2602.19760».curseBase`, `Papers.«arxiv-2602.19760».one_lt_curseBase`,
  `Papers.«arxiv-2602.19760».curseBase_eq_explicitCurseBase_of_le_eight`,
  `Papers.«arxiv-2602.19760».curseBase_le_explicitCurseBase`,
  `Papers.«arxiv-2602.19760».tendsto_curseBase_nhdsWithin_one`,
  `Papers.«arxiv-2602.19760».tendsto_curseBase_atTop`: Curse base $C_p > 1$ and Remark 4
  properties.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Section 4 (Remark 4), Section 5
  (Proposition 7, `pr:big1`, and definition of $C_p$), and Appendix B.
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Real and calculus helpers -/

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

private lemma nine_div_thirteen_lt_log_two : 9 / 13 < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]; by_contra hle; push Not at hle
  have h13 := pow_le_pow_left₀ (by norm_num) hle 13
  rw [← Real.exp_nat_mul, show ((13 : ℕ) : ℝ) * (9 / 13) = (9 : ℕ) by norm_num] at h13
  have he : Real.exp (9 : ℝ) ≤ (2.7182818286 : ℝ) ^ (9 : ℕ) := by
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
  norm_num at h13 he; linarith

/-! ### Proposition 7: Maximal integral ratio $A_p$ -/

/-- The maximal univariate integral ratio $A_p = \frac{p + 2}{2p} (1 - 2^{-p})$. -/
noncomputable def integralRatioMax (p : ℝ) : ℝ :=
  ((p + 2) / (2 * p)) * (1 - (2 : ℝ) ^ (-p))

/-- Unapplied definition lemma for `integralRatioMax`. -/
lemma integralRatioMax_def (p : ℝ) :
    integralRatioMax p = ((p + 2) / (2 * p)) * (1 - (2 : ℝ) ^ (-p)) := by
  unfold integralRatioMax; rfl

/-- Positivity $A_p > 0$ for $p > 1$. -/
theorem integralRatioMax_pos {p : ℝ} (hp : 1 < p) : 0 < integralRatioMax p := by
  rw [integralRatioMax_def]
  exact mul_pos (by positivity) (one_sub_two_neg_rpow_pos (by linarith))

/-- Strict upper bound $A_p < 1$ for $p > 1$. -/
theorem integralRatioMax_lt_one {p : ℝ} (hp : 1 < p) : integralRatioMax p < 1 := by
  rw [integralRatioMax_def]
  by_cases hp2 : 2 ≤ p
  · have : (p + 2) / (2 * p) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [show 0 < (2 : ℝ) ^ (-p) by positivity, show 0 < (p + 2) / (2 * p) by positivity]
  push Not at hp2; set t := p - 1
  have hbern := two_rpow_le_one_add (by linarith : 0 ≤ t) (by linarith : t ≤ 1)
  have hmul : (2 - p) * (2 : ℝ) ^ p < p + 2 := by
    rw [show p = 1 + t by dsimp [t]; ring, Real.rpow_add zero_lt_two, Real.rpow_one,
      show 2 - (1 + t) = 1 - t by ring, show 1 + t + 2 = 3 + t by ring]
    nlinarith [show 0 < t by dsimp [t]; linarith]
  have hinv : (2 - p) < (p + 2) * (2 : ℝ) ^ (-p) := by
    rw [Real.rpow_neg zero_le_two, lt_mul_inv_iff₀ (by positivity)]; exact hmul
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith

/-- Sharp upper bound $\int_0^1 s_y(x) \, dx \le A_p \int_0^1 h_1(x) \, dx$ for $y \in [0, 1]$. -/
theorem integral_splineHat_le {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, splineHat p y x ≤
      integralRatioMax p * ∫ x in (0 : ℝ)..1, univariateWorstCase p x := by
  rw [integral_splineHat hp hy, integral_univariateWorstCase hp, univariateWorstCase_of_mem hy,
    integralRatioMax_def]
  have hmid := (convexOn_rpow (by linarith : 1 ≤ p + 1)).2
    (show y ∈ Ici (0 : ℝ) from hy.1) (show 1 - y ∈ Ici (0 : ℝ) from sub_nonneg.2 hy.2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * (1 - y) = 1 / 2 by ring, half_rpow_succ] at hmid
  rw [show ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      (1 - y ^ (p + 1) - (1 - y) ^ (p + 1)) / 2 = ((p + 2) / (2 * p)) *
      (1 - y ^ (p + 1) - (1 - y) ^ (p + 1)) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (by positivity)

/-- Attainment $A_p = \sup_{y \in [0, 1]} \frac{\int_0^1 s_y(x) \, dx}{\int_0^1 h_1(x) \, dx}$. -/
theorem integralRatioMax_eq_sSup {p : ℝ} (hp : 1 < p) :
    sSup {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1,
      r = (∫ x in (0 : ℝ)..1, splineHat p y x) /
        (∫ x in (0 : ℝ)..1, univariateWorstCase p x)} = integralRatioMax p := by
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, univariateWorstCase p x := by
    rw [integral_univariateWorstCase hp]; positivity
  set S : Set ℝ := {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1, r = (∫ x in (0 : ℝ)..1, splineHat p y x) /
    (∫ x in (0 : ℝ)..1, univariateWorstCase p x)}
  have hbdd : ∀ r ∈ S, r ≤ integralRatioMax p := by
    rintro r ⟨y, hy, rfl⟩; rw [div_le_iff₀ hint_pos]; exact integral_splineHat_le hp hy
  have hmem : integralRatioMax p ∈ S := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [integral_splineHat hp (by norm_num), integral_univariateWorstCase hp,
      univariateWorstCase_of_mem (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      sub_sub, half_rpow_succ, ← two_mul, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul,
      integralRatioMax_def]
    field_simp [(by positivity : ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) ≠ 0)]
  exact le_antisymm (csSup_le ⟨integralRatioMax p, hmem⟩ hbdd)
    (le_csSup ⟨integralRatioMax p, hbdd⟩ hmem)

/-! ### Case $p > 8$: Upper bound $G_p(a)$ and strict norm-ratio bound $B_p < 1$ -/

private noncomputable def auxG (p a : ℝ) : ℝ :=
  ((p + 2) / p) * (1 - Real.exp (-2 * a)) * (2 / ((p + 2) * a)) ^ ((1 : ℝ) / p)

private lemma auxG_eq_mul {p a : ℝ} (_hp : 0 < p) (ha : 0 < a) :
    auxG p a = (((p + 2) / p) * (2 / (p + 2)) ^ ((1 : ℝ) / p)) *
      ((1 - Real.exp (-2 * a)) * a ^ (-(1 : ℝ) / p)) := by
  unfold auxG; rw [div_eq_mul_inv 2 ((p + 2) * a), mul_inv, ← mul_assoc 2 _ a⁻¹,
    Real.mul_rpow (by positivity) (inv_nonneg.2 ha.le), ← div_eq_mul_inv 2 (p + 2),
    Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, show -(1 / p) = -(1 : ℝ) / p by ring]; ring

private lemma bernoulli_rpow_le_of_div {x c e r : ℝ} (_hx0 : 0 ≤ x) (hc0 : 0 ≤ c) (hx : x ≤ c)
    (hr : 0 < r) (hre : r ≤ e) : (1 + x) ^ r ≤ (1 + c) ^ e := by
  have h1 : 1 ≤ e / r := (one_le_div hr).2 hre
  have hb := bernoulli_rpow (x := c) (y := e / r) (by linarith) h1
  exact (Real.rpow_le_rpow (by linarith) (by linarith [le_mul_of_one_le_left hc0 h1])
    hr.le).trans_eq (by rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hr.ne'])

private lemma splineRatio_le_auxG {p y : ℝ} (hp : 1 < p) (hy0 : 0 < y) (hy_half : y ≤ 1 / 2) :
    univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) ≤ auxG p ((p + 1) * y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hy1 : y < 1 := by linarith
  have hexp : Real.exp (-2 * ((p + 1) * y)) ≤ (1 - y) ^ (p + 1) := by
    have h1 := Real.log_inv (1 - y) ▸ Real.log_le_sub_one_of_pos (inv_pos.2 (sub_pos.2 hy1))
    have h2 : (1 - y)⁻¹ - 1 ≤ 2 * y := by
      rw [show (1 - y)⁻¹ - 1 = y / (1 - y) by field_simp [(sub_pos.2 hy1).ne']; ring,
        div_le_iff₀ (sub_pos.2 hy1)]; nlinarith
    rw [Real.rpow_def_of_pos (sub_pos.2 hy1), Real.exp_le_exp]; nlinarith
  unfold auxG; rw [univariateWorstCase_of_mem ⟨hy0.le, hy1.le⟩, div_eq_mul_inv,
    mul_assoc ((p + 2) / p) _ _, mul_comm (_ ^ _) _, ← mul_assoc ((p + 2) / p) _ _, mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hy0.le (p + 1)])
    (by positivity)) ?_ (by positivity) (mul_nonneg (by positivity)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))))
  rw [show -(1 : ℝ) / p = -(1 / p) by ring, Real.rpow_neg (by positivity), ← mul_inv,
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.inv_rpow (by positivity),
    ← inv_div ((p + 2) * ((p + 1) * y)) 2]
  exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity)
    (by nlinarith [show 0 ≤ (p + 1) * (p + 2) * y by positivity])) (by positivity)

private lemma coeff_lt_one_ge_eleven {p : ℝ} (hp11 : 11 ≤ p) :
    ((p + 2) / p) * (2 / (p + 2)) ^ ((1 : ℝ) / p) < 1 := by
  have hp0 : 0 < p := by linarith
  rw [← Real.rpow_lt_rpow_iff (by positivity) zero_le_one hp0, Real.one_rpow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, div_eq_mul_inv 2 (p + 2), ← mul_assoc,
    mul_comm (((p + 2) / p) ^ p) 2, ← div_eq_mul_inv, div_lt_one (by positivity)]
  by_cases hp13 : p ≤ 13
  · have hlog_pade : ∀ {u : ℝ}, 0 < u → Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
      intro u hu0; let g : ℝ → ℝ := fun t ↦ (1 + t) / 2 - (2 * (1 + t))⁻¹ - Real.log (1 + t)
      have hg_d : ∀ t ∈ Icc 0 u, HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := fun t ht ↦ by
        have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
        refine (((((hasDerivAt_id' t).const_add 1).div_const 2).fun_sub ((((hasDerivAt_id' t
          ).const_add 1).const_mul 2).inv (by positivity))).fun_sub (((hasDerivAt_id' t
            ).const_add 1).log ht1)).congr_deriv (by field_simp [ht1]; ring)
      have hgu : 0 ≤ g u := (by simp [g] : g 0 = 0) ▸ (strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt) (fun t ht ↦ hg_d t
        (Ioo_subset_Icc_self ht)) (fun t ht ↦ div_pos (sq_pos_of_pos ht.1) (mul_pos zero_lt_two
        (sq_pos_of_pos (by linarith [ht.1])))) ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0).le
      dsimp only [g] at hgu; field_simp [(by linarith : 1 + u ≠ 0)] at hgu ⊢; linarith
    have hlog_bound : p * Real.log ((p + 2) / p) ≤ 2 - 2 / (p + 2) := by
      rw [show (p + 2) / p = 1 + 2 / p by field_simp [hp0.ne']]
      exact (mul_le_mul_of_nonneg_left (hlog_pade (by positivity)) hp0.le).trans_eq
        (by field_simp [hp0.ne', (by positivity : p + 2 ≠ 0)]; ring)
    have hexp_div : ∀ (c : ℝ) (m n : ℕ), (2.7182818286 : ℝ) ^ m < c ^ n → 0 ≤ c → n ≠ 0 →
        Real.exp ((m : ℝ) / n) < c := fun c m n hpow hc hn ↦ by
      refine lt_of_pow_lt_pow_left₀ n hc ?_
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
      have hm : Real.exp (m : ℝ) ≤ (2.7182818286 : ℝ) ^ m := by
        simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le m
      exact hm.trans_lt hpow
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _) p]
    by_cases hp12 : p ≤ 12
    · have := div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith : p + 2 ≤ 14)
      linarith [(Real.exp_le_exp.2 (by norm_num; linarith : p * Real.log ((p + 2) / p) ≤
        ((13 : ℕ) : ℝ) / (7 : ℕ))).trans_lt (hexp_div (13 / 2) 13 7 (by norm_num)
        (by norm_num) (by norm_num))]
    · have := div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith : p + 2 ≤ 15)
      linarith [(Real.exp_le_exp.2 (by norm_num; linarith : p * Real.log ((p + 2) / p) ≤
        ((15 : ℕ) : ℝ) / (8 : ℕ))).trans_lt (hexp_div 7 15 8 (by norm_num) (by norm_num)
        (by norm_num))]
  push Not at hp13
  have hub : (p + 2) / p ≤ Real.exp (2 / p) := by
    simpa [show 2 / p + 1 = (p + 2) / p by field_simp [hp0.ne']; ring] using
      Real.add_one_le_exp (2 / p)
  have h1 := Real.rpow_le_rpow (by positivity) hub hp0.le
  rw [← Real.exp_mul, div_mul_cancel₀ 2 hp0.ne'] at h1; linarith [exp_two_lt]

private lemma auxG_le_coeff_ge_eleven {p a : ℝ} (hp11 : 11 ≤ p) (ha : 0 < a) :
    auxG p a ≤ ((p + 2) / p) * (2 / (p + 2)) ^ ((1 : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [auxG_eq_mul hp0 ha]; refine mul_le_of_le_one_right (by positivity) ?_
  by_cases ha1 : 1 ≤ a
  · nlinarith [Real.rpow_le_one_of_one_le_of_nonpos ha1 (div_nonpos_of_nonpos_of_nonneg
      (by norm_num : -(1 : ℝ) ≤ 0) hp0.le), Real.exp_pos (-2 * a),
      Real.rpow_nonneg ha.le (-(1 : ℝ) / p)]
  push Not at ha1; set thresh := (2 : ℝ) ^ (-p / (p - 1))
  by_cases ha2 : thresh ≤ a
  · have hth : thresh ^ (-(1 : ℝ) / p) = (2 : ℝ) ^ ((1 : ℝ) / (p - 1)) := by
      dsimp only [thresh]; rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hp0.ne', hp1.ne']
    have h2 := (hth ▸ Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _) ha2
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le)).trans (Real.rpow_le_rpow_of_exponent_le
      one_le_two (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) (by linarith)))
    have he2 : 1 - Real.exp (-2) < 7 / 8 := by
      rw [Real.exp_neg]; linarith [(inv_lt_inv₀ (by norm_num : (0 : ℝ) < 8) (Real.exp_pos 2)).2
        (by linarith [exp_two_lt] : Real.exp 2 < 8)]
    have hprod_lt1 : (1 - Real.exp (-2)) * (2 : ℝ) ^ ((1 : ℝ) / 7) < 1 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le_one ?_; rw [one_pow, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 7)) 7, ← Real.rpow_mul zero_le_two]
      have h7 := pow_lt_pow_left₀ he2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num)))
        (by norm_num : 7 ≠ 0); norm_num at h7 ⊢; nlinarith
    nlinarith [sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith : -2 ≤ -2 * a)) 1,
      Real.exp_le_one_iff.2 (by linarith : -2 * a ≤ 0), Real.rpow_nonneg ha.le (-(1 : ℝ) / p),
      Real.rpow_nonneg zero_le_two ((1 : ℝ) / 7)]
  push Not at ha2
  have hpow_lt : a ^ ((p - 1) / p) < 1 / 2 := by
    have h1 := Real.rpow_lt_rpow ha.le ha2 (by positivity : 0 < (p - 1) / p)
    dsimp only [thresh] at h1; rw [← Real.rpow_mul zero_le_two, show -p / (p - 1) *
      ((p - 1) / p) = -1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_neg_one] at h1; linarith
  have h2a_lt : 2 * a < a ^ ((1 : ℝ) / p) := by
    have hm := mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos ha ((1 : ℝ) / p))
    rw [← Real.rpow_add ha, show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring,
      Real.rpow_one] at hm; linarith
  rw [show -(1 : ℝ) / p = -(1 / p) by ring, Real.rpow_neg ha.le,
    mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha _)]
  linarith [Real.add_one_le_exp (-a ^ ((1 : ℝ) / p)),
    Real.exp_lt_exp.2 (by linarith : -a ^ ((1 : ℝ) / p) < -2 * a)]

private lemma between_const_step {p : ℝ} (hp8 : 8 < p) (k e b : ℝ) (n m : ℕ) (hpe : p - 1 ≤ e)
    (hq : p - 2 ≤ k * p ^ 2) (hmul : b * 4 < p) (hk0 : 0 ≤ k := by norm_num)
    (hb0 : 0 ≤ b := by norm_num) (hm : e * n = m := by norm_num)
    (hpow : (1 + k) ^ m < b ^ n := by norm_num) :
    (1 + (p - 2) / p ^ 2) ^ (p - 1) * (4 / p) < 1 := by
  have hp0 : 0 < p := by linarith
  have hb := (bernoulli_rpow_le_of_div (div_nonneg (by linarith) (sq_nonneg p)) hk0
    ((div_le_iff₀ (sq_pos_of_pos hp0)).2 hq) (by linarith) hpe).trans_lt (lt_of_pow_lt_pow_left₀ n
    hb0 (by rwa [← Real.rpow_natCast ((1 + k) ^ e) n, ← Real.rpow_mul (by positivity), hm,
      Real.rpow_natCast]))
  exact (mul_lt_mul_of_pos_right hb (div_pos (by norm_num) hp0)).trans
    (by rw [mul_div_assoc', div_lt_one hp0]; exact hmul)

private lemma between_const_lt_one {p : ℝ} (hp8 : 8 < p) (_hp11 : p < 11) :
    (((p - 1) * (p + 2)) / p) ^ (1 - (1 : ℝ) / p) * ((4 : ℝ) ^ ((1 : ℝ) / p) / p) < 1 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [← Real.rpow_lt_rpow_iff (by positivity) zero_le_one hp0, Real.one_rpow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    Real.div_rpow (Real.rpow_nonneg zero_le_four _) hp0.le, ← Real.rpow_mul zero_le_four,
    show (1 - (1 : ℝ) / p) * p = p - 1 by field_simp [hp0.ne'],
    show (1 : ℝ) / p * p = 1 by field_simp [hp0.ne'], Real.rpow_one,
    show (((p - 1) * (p + 2)) / p) ^ (p - 1) * (4 / p ^ p) =
      (1 + (p - 2) / p ^ 2) ^ (p - 1) * (4 / p) by
      rw [show ((p - 1) * (p + 2)) / p = p * (1 + (p - 2) / p ^ 2) by field_simp [hp0.ne']; ring,
        Real.mul_rpow hp0.le (add_nonneg zero_le_one (div_nonneg (by linarith) (sq_nonneg p))),
        show p ^ p = p * p ^ (p - 1) by
          calc p ^ p = p ^ (1 + (p - 1)) := by nth_rw 2 [show p = 1 + (p - 1) by ring]
            _ = p * p ^ (p - 1) := by rw [Real.rpow_add hp0, Real.rpow_one]]
      field_simp [hp0.ne', (Real.rpow_pos_of_pos hp0 (p - 1)).ne']]
  exact (if h1 : p ≤ 17 / 2 then
      between_const_step hp8 (3 / 32) (15 / 2) 2 2 15 (by linarith) (by nlinarith) (by linarith)
    else if h2 : p ≤ 19 / 2 then
      between_const_step hp8 (1 / 11) (17 / 2) (17 / 8) 2 17 (by linarith) (by nlinarith)
        (by linarith)
    else between_const_step hp8 (1 / 12) 10 (19 / 8) 1 10 (by linarith) (by nlinarith)
      (by linarith))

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

private lemma auxG_bound_between {p a : ℝ} (hp8 : 8 < p) (_hp11 : p < 11) (ha : 0 < a) :
    auxG p a ≤ (((p - 1) * (p + 2)) / p) ^ (1 - (1 : ℝ) / p) * ((4 : ℝ) ^ ((1 : ℝ) / p) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let f : ℝ → ℝ := fun x ↦ 1 + 2 * x * p - Real.exp (2 * x)
  let f' : ℝ → ℝ := fun x ↦ 2 * p - 2 * Real.exp (2 * x)
  have hdf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦
    ((by simpa using (((hasDerivAt_id' x).const_mul 2).mul_const p).const_add 1 :
      HasDerivAt (fun t : ℝ ↦ 1 + 2 * t * p) (2 * p) x).fun_sub (by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)))
  have hfp_neg : f p < 0 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * p) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum; norm_num at hsum; dsimp only [f]; nlinarith
  have hf0 : f 0 = 0 := by simp [f]
  have hcont_f : Continuous f := by unfold f; fun_prop
  obtain ⟨a₀, ha₀_mem, hfa₀_pos⟩ := exists_pos_of_hasDerivAt_pos_zero hf0 (hdf 0)
    (by simp only [f', mul_zero, Real.exp_zero, mul_one]; linarith) hp0
  obtain ⟨astar, hastar_mem, hfastar⟩ := intermediate_value_Icc' ha₀_mem.2.le hcont_f.continuousOn
    ⟨hfp_neg.le, hfa₀_pos.le⟩
  have hastar_pos : 0 < astar := ha₀_mem.1.trans_le hastar_mem.1
  have hanti_f' : StrictAnti f' := fun x₁ x₂ h ↦ by
    dsimp [f']; linarith [Real.exp_lt_exp.2 (by linarith : 2 * x₁ < 2 * x₂)]
  have hmv : ∀ {u v : ℝ}, u < v → ∃ c ∈ Ioo u v, f' c = (f v - f u) / (v - u) :=
    fun huv ↦ exists_hasDerivAt_eq_slope f f' huv hcont_f.continuousOn fun t _ ↦ hdf t
  have hsign_f : ∀ x : ℝ, 0 < x → (x < astar → 0 < f x) ∧ (astar < x → f x < 0) := fun x hx ↦
    ⟨fun hxa ↦ by
      by_contra! hle; obtain ⟨c₁, hc₁, hdc₁⟩ := hmv hx; obtain ⟨c₂, hc₂, hdc₂⟩ := hmv hxa
      linarith [hanti_f' (hc₁.2.trans hc₂.1), show f' c₁ ≤ 0 from hdc₁ ▸
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hx.le),
        show 0 ≤ f' c₂ from hdc₂ ▸ div_nonneg (by linarith) (sub_nonneg.2 hxa.le)],
     fun hax ↦ by
      by_contra! hle; obtain ⟨c₂, hc₂, hdc₂⟩ := hmv hax
      obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero hastar_pos hcont_f.continuousOn
        (hf0.trans hfastar.symm) fun t _ ↦ hdf t
      linarith [hanti_f' (hc₁.2.trans hc₂.1),
        show 0 ≤ f' c₂ from hdc₂ ▸ div_nonneg (by linarith) (sub_nonneg.2 hax.le)]⟩
  let C₁ := ((p + 2) / p) * (2 / (p + 2)) ^ ((1 : ℝ) / p)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hd_G : ∀ x : ℝ, 0 < x →
      HasDerivAt (auxG p) (C₁ * (1 / p) * x ^ (-1 / p - 1) * Real.exp (-2 * x) * f x) x :=
    fun x hx ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) (2 * Real.exp (-2 * x)) x := by
        simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_exp (-2 * x)).comp x
          ((hasDerivAt_id' x).const_mul (-2 : ℝ))).const_sub 1
      refine ((hd1.fun_mul (Real.hasDerivAt_rpow_const (x := x) (p := -(1 : ℝ) / p)
        (Or.inl hx.ne'))).const_mul C₁ |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (Ioi_mem_nhds hx) fun t ht ↦ by dsimp [C₁]; rw [auxG_eq_mul hp0 ht])).congr_deriv ?_
      dsimp only [f]
      rw [show x ^ (-(1 : ℝ) / p) = x * x ^ (-(1 : ℝ) / p - 1) by
          conv_lhs => rw [show -(1 : ℝ) / p = 1 + (-(1 : ℝ) / p - 1) by ring, Real.rpow_add hx,
            Real.rpow_one],
        show -(1 : ℝ) / p - 1 = -1 / p - 1 by ring, show -2 * x = -(2 * x) by ring, Real.exp_neg]
      field_simp [hp0.ne', hx.ne', (Real.exp_pos (2 * x)).ne']; ring
  have hcont_G : ContinuousOn (auxG p) (Ioi 0) :=
    fun x hx ↦ (hd_G x hx).continuousAt.continuousWithinAt
  have ha_le_astar : auxG p a ≤ auxG p astar := by
    rcases lt_trichotomy a astar with hlt | rfl | hgt
    · exact ((strictMonoOn_Icc_of_hasDerivAt_pos (hcont_G.mono fun x hx ↦ ha.trans_le hx.1)
        (fun x hx ↦ hd_G x (ha.trans hx.1)) fun x hx ↦ by
          have hx0 : 0 < x := ha.trans hx.1
          exact mul_pos (by positivity) ((hsign_f x hx0).1 hx.2))
        ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact ((strictAntiOn_Icc_of_hasDerivAt_neg (hcont_G.mono fun x hx ↦ hastar_pos.trans_le
        hx.1) (fun x hx ↦ hd_G x (hastar_pos.trans hx.1)) fun x hx ↦ by
          have hx0 : 0 < x := hastar_pos.trans hx.1
          exact mul_neg_of_pos_of_neg (by positivity) ((hsign_f x hx0).2 hx.1))
        ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).le
  have h1m_star : 1 - Real.exp (-2 * astar) = (2 * p * astar) / (1 + 2 * p * astar) := by
    have hexp_star : Real.exp (2 * astar) = 1 + 2 * astar * p := by dsimp [f] at hfastar; linarith
    rw [show -2 * astar = -(2 * astar) by ring, Real.exp_neg, hexp_star]
    field_simp [(by positivity : 1 + 2 * astar * p ≠ 0)]; ring
  have hamgm : p ^ ((1 : ℝ) / p) * (2 * p ^ 2 * astar / (p - 1)) ^ (1 - (1 : ℝ) / p) ≤
      1 + 2 * p * astar := (Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := 1 - 1 / p)
    (p₁ := p) (p₂ := 2 * p ^ 2 * astar / (p - 1)) (by positivity) (sub_nonneg.2
      ((div_le_one hp0).2 (by linarith))) hp0.le (by positivity) (by ring)).trans_eq
    (by field_simp [hp0.ne', hp1.ne'])
  have hGstar_eq : auxG p astar = (2 * (2 : ℝ) ^ ((1 : ℝ) / p) *
      ((p + 2) * astar) ^ (1 - (1 : ℝ) / p)) / (1 + 2 * p * astar) := by
    unfold auxG; rw [h1m_star, div_eq_mul_inv (2 : ℝ) ((p + 2) * astar), Real.mul_rpow
      zero_le_two (inv_nonneg.2 (by positivity)), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), show -(1 / p) = -(1 : ℝ) / p by ring,
      show (1 : ℝ) - (1 : ℝ) / p = 1 + -(1 : ℝ) / p by ring, Real.rpow_add (by positivity),
      Real.rpow_one]; field_simp [hp0.ne', (by positivity : 1 + 2 * p * astar ≠ 0)]
  refine ha_le_astar.trans (hGstar_eq.trans_le ((div_le_div_of_nonneg_left (by positivity)
    (by positivity) hamgm).trans_eq ?_)); rw [div_eq_iff (by positivity)]
  rw [show (((p - 1) * (p + 2)) / p) ^ (1 - (1 : ℝ) / p) * ((4 : ℝ) ^ ((1 : ℝ) / p) / p) *
      (p ^ ((1 : ℝ) / p) * (2 * p ^ 2 * astar / (p - 1)) ^ (1 - (1 : ℝ) / p)) =
      ((((p - 1) * (p + 2)) / p) * (2 * p ^ 2 * astar / (p - 1))) ^ (1 - (1 : ℝ) / p) *
        ((4 : ℝ) ^ ((1 : ℝ) / p) * (p ^ ((1 : ℝ) / p) / p)) by
      rw [Real.mul_rpow (by positivity) (by positivity)]; ring,
    show (((p - 1) * (p + 2)) / p) * (2 * p ^ 2 * astar / (p - 1)) =
      (2 * p) * ((p + 2) * astar) by field_simp [hp0.ne', hp1.ne'],
    Real.mul_rpow (by positivity : 0 ≤ 2 * p) (by positivity : 0 ≤ (p + 2) * astar),
    Real.mul_rpow zero_le_two hp0.le]
  have h2pow : (2 : ℝ) ^ (1 - (1 : ℝ) / p) * (4 : ℝ) ^ ((1 : ℝ) / p) =
      2 * (2 : ℝ) ^ ((1 : ℝ) / p) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, show 1 - 1 / p + 2 * ((1 : ℝ) / p) = 1 + 1 / p by ring,
      Real.rpow_add zero_lt_two, Real.rpow_one]
  have hppow : p ^ (1 - (1 : ℝ) / p) * (p ^ ((1 : ℝ) / p) / p) = 1 := by
    rw [mul_div_assoc', one_div, ← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one,
      div_self hp0.ne']
  calc 2 * (2 : ℝ) ^ ((1 : ℝ) / p) * ((p + 2) * astar) ^ (1 - (1 : ℝ) / p)
      = ((2 : ℝ) ^ (1 - (1 : ℝ) / p) * (4 : ℝ) ^ ((1 : ℝ) / p)) * (p ^ (1 - (1 : ℝ) / p) *
          (p ^ ((1 : ℝ) / p) / p)) * ((p + 2) * astar) ^ (1 - (1 : ℝ) / p) := by
        rw [h2pow, hppow]; ring
    _ = _ := by ring

private lemma splineRatio_half_bound_of_pred {p B : ℝ}
    (hhalf : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) ≤ B)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) ≤ B := by
  wlog hy_half : y ≤ 1 / 2 generalizing y
  · push Not at hy_half; have h1 := this ⟨sub_pos.2 hy.2, sub_lt_self 1 hy.1⟩ (by linarith)
    rwa [univariateWorstCase_symm, sub_sub_cancel, mul_comm (1 - y) y] at h1
  exact hhalf y hy.1 hy_half

private lemma exists_splineRatio_bound {p : ℝ} (hp : 1 < p) :
    ∃ B_p : ℝ, 0 ≤ B_p ∧ B_p < 1 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) ≤ B_p := by
  by_cases hp8 : p ≤ 8
  · exact ⟨(explicitCurseBase p)⁻¹, inv_nonneg.2 (explicitCurseBase_pos hp).le,
      inv_lt_one_of_one_lt₀ (one_lt_explicitCurseBase hp),
      fun _ hy ↦ splineRatio_le_inv_explicitCurseBase_of_le_eight hp hp8 hy⟩
  push Not at hp8; by_cases hp11 : 11 ≤ p
  · exact ⟨((p + 2) / p) * (2 / (p + 2)) ^ ((1 : ℝ) / p), by positivity,
      coeff_lt_one_ge_eleven hp11, fun _ hy ↦ splineRatio_half_bound_of_pred
        (fun y hy0 hy_half ↦ (splineRatio_le_auxG hp hy0 hy_half).trans
          (auxG_le_coeff_ge_eleven hp11 (by positivity))) hy⟩
  push Not at hp11
  refine ⟨(((p - 1) * (p + 2)) / p) ^ (1 - (1 : ℝ) / p) * ((4 : ℝ) ^ ((1 : ℝ) / p) / p),
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity), between_const_lt_one hp8 hp11,
    fun _ hy ↦ splineRatio_half_bound_of_pred (fun y hy0 hy_half ↦
      (splineRatio_le_auxG hp hy0 hy_half).trans (auxG_bound_between hp8 hp11 (by positivity))) hy⟩

/-! ### Exact maximum box-norm ratio $B_p$ and continuity on $[0, 1]$ -/

/-- The univariate norm-ratio function
$F_p(y) = \frac{h_1(y)}{(y(1-y))^{1/p}}$ on $(0, 1)$, extended by $0$ outside $(0, 1)$. -/
noncomputable def splineNormRatio (p y : ℝ) : ℝ :=
  if y ∈ Ioo (0 : ℝ) 1 then univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) else 0

/-- Unapplied definition lemma for `splineNormRatio`. -/
lemma splineNormRatio_def (p y : ℝ) : splineNormRatio p y =
    if y ∈ Ioo (0 : ℝ) 1 then univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) else 0 := by
  unfold splineNormRatio; rfl

/-- Evaluation of `splineNormRatio p y` on `(0, 1)`. -/
lemma splineNormRatio_of_mem {p y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    splineNormRatio p y = univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) := by
  rw [splineNormRatio_def, ite_eq_left_iff.2 fun h ↦ absurd hy h]

/-- Endpoint vanishing `splineNormRatio p 0 = 0`. -/
lemma splineNormRatio_zero (p : ℝ) : splineNormRatio p 0 = 0 := by
  rw [splineNormRatio_def, ite_eq_right_iff.2 fun h ↦ absurd h.1 (lt_irrefl 0)]

/-- Endpoint vanishing `splineNormRatio p 1 = 0`. -/
lemma splineNormRatio_one (p : ℝ) : splineNormRatio p 1 = 0 := by
  rw [splineNormRatio_def, ite_eq_right_iff.2 fun h ↦ absurd h.2 (lt_irrefl 1)]

/-- Symmetry `splineNormRatio p (1 - y) = splineNormRatio p y`. -/
lemma splineNormRatio_symm (p y : ℝ) : splineNormRatio p (1 - y) = splineNormRatio p y := by
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hy.2, sub_lt_self 1 hy.1⟩
    rw [splineNormRatio_of_mem hy', splineNormRatio_of_mem hy, univariateWorstCase_symm,
      sub_sub_cancel, mul_comm (1 - y) y]
  · have hy' : 1 - y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [splineNormRatio_def, ite_eq_right_iff.2 fun h ↦ absurd h hy',
      splineNormRatio_def, ite_eq_right_iff.2 fun h ↦ absurd h hy]

/-- Non-negativity `0 ≤ splineNormRatio p y` for `1 < p`. -/
lemma splineNormRatio_nonneg {p : ℝ} (hp : 1 < p) (y : ℝ) : 0 ≤ splineNormRatio p y := by
  rw [splineNormRatio_def]; split_ifs with hy
  · exact div_nonneg (univariateWorstCase_nonneg hp y)
      (Real.rpow_nonneg (mul_nonneg hy.1.le (sub_nonneg.2 hy.2.le)) _)
  · exact le_rfl

/-- Connection between `splineNormRatio` and the box-norm ratio on $[0, 1]$. -/
lemma splineNormRatio_eq_boxNorm_div {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) /
        boxNorm 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0)) =
      splineNormRatio p y := by
  rw [boxNorm_univariateWorstCase hp hpq, div_one]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [boxNorm_splineHat_zero, splineNormRatio_zero]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [boxNorm_splineHat_one, splineNormRatio_one]
  rw [boxNorm_splineHat hp hpq ⟨hy0, hy1⟩]
  exact (splineNormRatio_of_mem ⟨hy0, hy1⟩).symm

/-- Continuity of `splineNormRatio p` on $[0, 1]$ for $p > 1$. -/
theorem continuousOn_splineNormRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (splineNormRatio p) (Icc (0 : ℝ) 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h0_cont : ContinuousWithinAt (splineNormRatio p) (Icc (0 : ℝ) 1) 0 := by
    rw [ContinuousWithinAt, splineNormRatio_zero]
    set C : ℝ := ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      (p + 1) * (2 : ℝ) ^ (1 / p)
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hle_ev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Icc (0 : ℝ) 1),
        0 ≤ splineNormRatio p u ∧ splineNormRatio p u ≤ C * u ^ (1 - 1 / p) := by
      filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u ⟨hu_icc, hu_lt⟩
      have hu_half : u < 1 / 2 := hu_lt
      refine ⟨splineNormRatio_nonneg hp u, ?_⟩
      rcases eq_or_lt_of_le hu_icc.1 with rfl | hu0
      · rw [splineNormRatio_zero, Real.zero_rpow (by rw [sub_ne_zero, one_div]; exact (inv_ne_one.2
          hp.ne').symm), mul_zero]
      · have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_trans hu_half (by norm_num)⟩
        rw [splineNormRatio_of_mem hu_oo, univariateWorstCase_of_mem (Ioo_subset_Icc_self hu_oo)]
        have hbern := bernoulli_rpow (x := -u) (y := p + 1) (by linarith) (by linarith)
        rw [← sub_eq_add_neg] at hbern
        have hnum : 1 - u ^ (p + 1) - (1 - u) ^ (p + 1) ≤ (p + 1) * u := by
          linarith [Real.rpow_nonneg hu0.le (p + 1)]
        have hden : (u / 2) ^ (1 / p) ≤ (u * (1 - u)) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        have hdiv : u / (u / 2) ^ (1 / p) = (2 : ℝ) ^ (1 / p) * u ^ (1 - 1 / p) := by
          rw [Real.div_rpow hu0.le zero_le_two, div_div_eq_mul_div, mul_comm,
            ← mul_div_assoc', show u / u ^ (1 / p) = u ^ (1 - 1 / p) by
              rw [Real.rpow_sub hu0, Real.rpow_one]]
        calc (((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
              (1 - u ^ (p + 1) - (1 - u) ^ (p + 1))) / (u * (1 - u)) ^ (1 / p)
            ≤ (((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) * ((p + 1) * u)) /
                (u / 2) ^ (1 / p) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
                (by positivity) hden
          _ = C * u ^ (1 - 1 / p) := by
              rw [mul_div_assoc, mul_div_assoc, hdiv]; dsimp only [C]; ring
    have htend_rhs : Filter.Tendsto (fun u : ℝ ↦ C * u ^ (1 - 1 / p))
        (nhdsWithin (0 : ℝ) (Icc (0 : ℝ) 1)) (nhds 0) := by
      have hpow0 : (0 : ℝ) ^ (1 - 1 / p) = 0 :=
        Real.zero_rpow (by rw [sub_ne_zero, one_div]; exact (inv_ne_one.2 hp.ne').symm)
      have hcont : Continuous (fun u : ℝ ↦ u ^ (1 - 1 / p)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 ((div_le_one hp0).2 hp.le))
      have hid : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 - 1 / p))
          (nhdsWithin (0 : ℝ) (Icc (0 : ℝ) 1)) (nhds 0) := by
        have ht := (hcont.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := (0 : ℝ))).tendsto
        rwa [hpow0] at ht
      have hmul := (tendsto_const_nhds (x := C)).mul hid
      rwa [mul_zero] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0; · exact h0_cont
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · have hmap : MapsTo (fun u : ℝ ↦ 1 - u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun _ hx ↦ ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩
    have hsub_t : Filter.Tendsto (fun u : ℝ ↦ 1 - u) (nhdsWithin (1 : ℝ) (Icc 0 1)) (nhds 0) := by
      have ht : Filter.Tendsto (fun u : ℝ ↦ 1 - u) (nhdsWithin (1 : ℝ) (Icc 0 1))
          (nhds ((1 : ℝ) - 1)) := (continuous_const.sub continuous_id).continuousWithinAt.tendsto
      rwa [sub_self] at ht
    have hsub : Filter.Tendsto (fun u : ℝ ↦ 1 - u) (nhdsWithin (1 : ℝ) (Icc 0 1))
        (nhdsWithin (0 : ℝ) (Icc 0 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨hsub_t, eventually_nhdsWithin_of_forall fun _ hu ↦ hmap hu⟩
    have hcomp : Filter.Tendsto (fun u : ℝ ↦ splineNormRatio p (1 - u))
        (nhdsWithin (1 : ℝ) (Icc 0 1)) (nhds (splineNormRatio p 0)) := h0_cont.tendsto.comp hsub
    rw [splineNormRatio_zero] at hcomp
    rw [ContinuousWithinAt, splineNormRatio_one]
    exact hcomp.congr fun u ↦ splineNormRatio_symm p u
  · have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
    let F_expr : ℝ → ℝ := fun u ↦ (((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      (1 - u ^ (p + 1) - (1 - u) ^ (p + 1))) / (u * (1 - u)) ^ (1 / p)
    have hcont_expr : ContinuousAt F_expr y := by
      dsimp only [F_expr]
      refine ContinuousAt.div (ContinuousAt.mul continuousAt_const ((continuousAt_const.sub
        (continuousAt_id.rpow continuousAt_const (Or.inl hy0.ne'))).sub
        ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
          (Or.inl (sub_pos.2 hy1).ne')))) ?_
        (Real.rpow_pos_of_pos (mul_pos hy0 (sub_pos.2 hy1)) _).ne'
      exact (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow
        continuousAt_const (Or.inl (mul_pos hy0 (sub_pos.2 hy1)).ne')
    refine (hcont_expr.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy0 hy1) fun u hu ↦ by
      dsimp only [F_expr]
      rw [splineNormRatio_of_mem hu,
        univariateWorstCase_of_mem (Ioo_subset_Icc_self hu)])).continuousWithinAt

/-- The maximal univariate box-norm ratio
$B_p = \max_{y \in [0, 1]}
\frac{\|s_y\|_{F_{1,q},\mathrm{box}}}{\|h_1\|_{F_{1,q},\mathrm{box}}}$. -/
noncomputable def normRatioMax (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1, r = splineNormRatio p y}

/-- Unapplied definition lemma for `normRatioMax`. -/
lemma normRatioMax_def (p : ℝ) :
    normRatioMax p = sSup {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1, r = splineNormRatio p y} := by
  unfold normRatioMax; rfl

/-- Attainment of the maximum `normRatioMax p` on $[0, 1]$ (Proposition 7). -/
theorem exists_eq_normRatioMax {p : ℝ} (hp : 1 < p) :
    ∃ y ∈ Icc (0 : ℝ) 1, splineNormRatio p y = normRatioMax p := by
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num⟩
    (continuousOn_splineNormRatio hp)
  refine ⟨y₀, hy₀, le_antisymm ?_ ?_⟩
  · rw [normRatioMax_def]
    exact le_csSup ⟨splineNormRatio p y₀, by rintro r ⟨y, hy, rfl⟩; exact hmax hy⟩ ⟨y₀, hy₀, rfl⟩
  · rw [normRatioMax_def]
    exact csSup_le ⟨splineNormRatio p y₀, y₀, hy₀, rfl⟩ (by rintro r ⟨y, hy, rfl⟩; exact hmax hy)

/-- Box-norm supremum characterization of `normRatioMax p`. -/
theorem normRatioMax_eq_sSup_boxNorm {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) :
    normRatioMax p = sSup {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1,
      r = boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) /
        boxNorm 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0))} := by
  rw [normRatioMax_def]; congr 1; ext r
  exact exists_congr fun y ↦ and_congr_right fun hy ↦ by
    rw [splineNormRatio_eq_boxNorm_div hp hpq hy]

/-- Upper bound $\|s_y\|_{F_{1,q},\mathrm{box}} \le B_p \|h_1\|_{F_{1,q},\mathrm{box}}$
for all $y \in [0, 1]$ and $p > 1$. -/
theorem boxNorm_splineHat_le {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) ≤
      normRatioMax p * boxNorm 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0)) := by
  rw [boxNorm_univariateWorstCase hp hpq, mul_one, ← div_one (boxNorm 1 q _),
    ← boxNorm_univariateWorstCase hp hpq, splineNormRatio_eq_boxNorm_div hp hpq hy,
    normRatioMax_def]
  obtain ⟨y₀, hy₀, heq⟩ := exists_eq_normRatioMax hp
  have hbdd : BddAbove {r : ℝ | ∃ z ∈ Icc (0 : ℝ) 1, r = splineNormRatio p z} := by
    obtain ⟨B, hB0, _, hB⟩ := exists_splineRatio_bound hp
    refine ⟨B, ?_⟩; rintro r ⟨z, hz, rfl⟩
    rw [splineNormRatio_def]; split_ifs with hzoo
    · exact hB z hzoo
    · exact hB0
  exact le_csSup hbdd ⟨y, hy, rfl⟩

/-- Lower bound $(C_p^{\mathrm{exp}})^{-1} \le B_p$ for all $p > 1$. -/
lemma inv_explicitCurseBase_le_normRatioMax {p : ℝ} (hp : 1 < p) :
    (explicitCurseBase p)⁻¹ ≤ normRatioMax p := by
  obtain ⟨y₀, hy₀, heq⟩ := exists_eq_normRatioMax hp
  have hmem : (explicitCurseBase p)⁻¹ ∈ {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1, r = splineNormRatio p y} :=
    ⟨1 / 2, by norm_num, by
      rw [splineNormRatio_of_mem (by norm_num), splineRatio_half_eq_inv_explicitCurseBase hp]⟩
  have hbdd : BddAbove {r : ℝ | ∃ y ∈ Icc (0 : ℝ) 1, r = splineNormRatio p y} := by
    obtain ⟨B, hB0, _, hB⟩ := exists_splineRatio_bound hp
    refine ⟨B, ?_⟩; rintro r ⟨z, hz, rfl⟩
    rw [splineNormRatio_def]; split_ifs with hzoo
    · exact hB z hzoo
    · exact hB0
  rw [normRatioMax_def]; exact le_csSup hbdd hmem

/-- Strict positivity $0 < B_p$ for $p > 1$. -/
theorem normRatioMax_pos {p : ℝ} (hp : 1 < p) : 0 < normRatioMax p :=
  lt_of_lt_of_le (inv_pos.2 (explicitCurseBase_pos hp)) (inv_explicitCurseBase_le_normRatioMax hp)

/-- Strict upper bound $B_p < 1$ for all $p > 1$ (Proposition 7 / Appendix B). -/
theorem normRatioMax_lt_one {p : ℝ} (hp : 1 < p) : normRatioMax p < 1 := by
  obtain ⟨B, hB0, hB1, hB⟩ := exists_splineRatio_bound hp
  obtain ⟨y₀, hy₀, heq⟩ := exists_eq_normRatioMax hp
  rw [← heq]; refine lt_of_le_of_lt ?_ hB1
  rw [splineNormRatio_def]; split_ifs with hyoo
  · exact hB y₀ hyoo
  · exact hB0

/-- Exact formula $B_p = (C_p^{\mathrm{exp}})^{-1}$ for $1 < p \le 8$. -/
theorem normRatioMax_eq_inv_explicitCurseBase_of_le_eight {p : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8) :
    normRatioMax p = (explicitCurseBase p)⁻¹ := by
  refine le_antisymm ?_ (inv_explicitCurseBase_le_normRatioMax hp1)
  obtain ⟨y₀, hy₀, heq⟩ := exists_eq_normRatioMax hp1
  rw [← heq, splineNormRatio_def]; split_ifs with hyoo
  · exact splineRatio_le_inv_explicitCurseBase_of_le_eight hp1 hp8 hyoo
  · exact inv_nonneg.2 (explicitCurseBase_pos hp1).le

/-! ### Curse-of-dimensionality base $C_p = \min(A_p^{-1}, B_p^{-1})$ and Remark 4 -/

/-- The curse-of-dimensionality base $C_p = \min(A_p^{-1}, B_p^{-1})$
(`tractvscurse_v7.tex`, Section 5). -/
noncomputable def curseBase (p : ℝ) : ℝ :=
  min (integralRatioMax p)⁻¹ (normRatioMax p)⁻¹

/-- Unapplied definition lemma for `curseBase`. -/
lemma curseBase_def (p : ℝ) :
    curseBase p = min (integralRatioMax p)⁻¹ (normRatioMax p)⁻¹ := by
  unfold curseBase; rfl

/-- Strict bound $1 < C_p$ for all $p > 1$ (Theorems 4–5). -/
theorem one_lt_curseBase {p : ℝ} (hp : 1 < p) : 1 < curseBase p := by
  rw [curseBase_def]
  exact lt_min (one_lt_inv_iff₀.2 ⟨integralRatioMax_pos hp, integralRatioMax_lt_one hp⟩)
    (one_lt_inv_iff₀.2 ⟨normRatioMax_pos hp, normRatioMax_lt_one hp⟩)

/-- Bound $A_p \le C_p^{-1}$ for all $p > 1$. -/
lemma integralRatioMax_le_inv_curseBase {p : ℝ} (hp : 1 < p) :
    integralRatioMax p ≤ (curseBase p)⁻¹ := by
  have hc : 0 < curseBase p := zero_lt_one.trans (one_lt_curseBase hp)
  have hmin : curseBase p ≤ (integralRatioMax p)⁻¹ := by rw [curseBase_def]; exact min_le_left _ _
  simpa [inv_inv] using (inv_le_inv₀ (inv_pos.2 (integralRatioMax_pos hp)) hc).2 hmin

/-- Bound $B_p \le C_p^{-1}$ for all $p > 1$. -/
lemma normRatioMax_le_inv_curseBase {p : ℝ} (hp : 1 < p) :
    normRatioMax p ≤ (curseBase p)⁻¹ := by
  have hc : 0 < curseBase p := zero_lt_one.trans (one_lt_curseBase hp)
  have hmin : curseBase p ≤ (normRatioMax p)⁻¹ := by rw [curseBase_def]; exact min_le_right _ _
  simpa [inv_inv] using (inv_le_inv₀ (inv_pos.2 (normRatioMax_pos hp)) hc).2 hmin

private lemma integralRatioMax_lt_inv_explicitCurseBase {p : ℝ} (hp : 1 < p) :
    integralRatioMax p < (explicitCurseBase p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [integralRatioMax_def, inv_explicitCurseBase_eq hp]
  rw [show ((p + 2) / (2 * p)) * (1 - (2 : ℝ) ^ (-p)) =
      (((p + 2) / p) * (1 - (2 : ℝ) ^ (-p))) * (1 / 2) by ring,
    show ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      ((4 : ℝ) ^ ((1 : ℝ) / p) * (1 - (2 : ℝ) ^ (-p))) =
      (((p + 2) / p) * (1 - (2 : ℝ) ^ (-p))) *
        (4 / ((p + 1) * (p + 2))) ^ ((1 : ℝ) / p) by
      rw [Real.div_rpow zero_le_four (by positivity),
        div_eq_mul_inv ((4 : ℝ) ^ ((1 : ℝ) / p)) (((p + 1) * (p + 2)) ^ ((1 : ℝ) / p)),
        ← Real.rpow_neg (by positivity), show -(1 : ℝ) / p = -((1 : ℝ) / p) by ring]
      ring]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (by positivity) (one_sub_two_neg_rpow_pos hp0))
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) hp0, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, one_div, Real.inv_rpow zero_le_two,
    inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  set t := p - 1
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hsum := Real.sum_le_exp_of_nonneg (mul_pos ht0 (Real.log_pos one_lt_two)).le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum; norm_num at hsum
  have hlog2 := nine_div_thirteen_lt_log_two
  have hmul_log : (9 / 13) * t < t * Real.log 2 := by nlinarith
  have hsq_log : ((9 / 13) * t) ^ 2 < (t * Real.log 2) ^ 2 :=
    sq_lt_sq' (by nlinarith) hmul_log
  have hexp_ge : 8 * (1 + (9 / 13) * t + ((9 / 13) * t) ^ 2 / 2) < 4 * (2 : ℝ) ^ p := by
    rw [show p = 1 + t by dsimp [t]; ring, Real.rpow_add zero_lt_two, Real.rpow_one,
      Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) t]
    nlinarith
  rw [one_mul, show (p + 1) * (p + 2) = 6 + 5 * t + t ^ 2 by dsimp [t]; ring]
  nlinarith [sq_nonneg t]

/-- Global upper bound $C_p \le C_p^{\mathrm{exp}}$ for all $p > 1$. -/
theorem curseBase_le_explicitCurseBase {p : ℝ} (hp : 1 < p) :
    curseBase p ≤ explicitCurseBase p := by
  rw [curseBase_def]
  have h1 := (inv_le_inv₀ (normRatioMax_pos hp) (inv_pos.2 (explicitCurseBase_pos hp))).2
    (inv_explicitCurseBase_le_normRatioMax hp)
  rw [inv_inv] at h1
  exact (min_le_right _ _).trans h1

/-- Exact Remark 4 formula $C_p = C_p^{\mathrm{exp}}$ for $p \in (1, 8]$. -/
theorem curseBase_eq_explicitCurseBase_of_le_eight {p : ℝ} (hp1 : 1 < p) (hp8 : p ≤ 8) :
    curseBase p = explicitCurseBase p := by
  rw [curseBase_def, normRatioMax_eq_inv_explicitCurseBase_of_le_eight hp1 hp8, inv_inv]
  have hlt := (inv_lt_inv₀ (inv_pos.2 (explicitCurseBase_pos hp1))
    (integralRatioMax_pos hp1)).2 (integralRatioMax_lt_inv_explicitCurseBase hp1)
  rw [inv_inv] at hlt
  exact min_eq_right hlt.le

/-- Remark 4 limit $\lim_{p \to 1^+} C_p = 1$. -/
theorem tendsto_curseBase_nhdsWithin_one :
    Filter.Tendsto curseBase (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
  have hexp_cont : Filter.Tendsto explicitCurseBase (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
    have hcont1 : ContinuousAt (fun p : ℝ ↦ p / (p + 2)) 1 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)
    have hcont2 : ContinuousAt (fun p : ℝ ↦ (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) 1 :=
      (continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero)).div
        ((continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero)).sub continuousAt_const)
        (by norm_num)
    have hcont3 : ContinuousAt (fun p : ℝ ↦ (((p + 1) * (p + 2)) / 4) ^ ((1 : ℝ) / p)) 1 :=
      ((((continuousAt_id.add continuousAt_const).mul
        (continuousAt_id.add continuousAt_const)).div_const 4).rpow
        (continuousAt_const.div continuousAt_id one_ne_zero) (Or.inl (by norm_num)))
    have hmul_tend : Filter.Tendsto
        (fun p : ℝ ↦ (p / (p + 2)) * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
          (((p + 1) * (p + 2)) / 4) ^ ((1 : ℝ) / p)) (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
      convert ((hcont1.mul hcont2).mul hcont3).continuousWithinAt.tendsto using 2
      norm_num
    exact hmul_tend.congr fun p ↦ (explicitCurseBase_def p).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_cont
    (eventually_nhdsWithin_of_forall fun _ hp ↦ (one_lt_curseBase hp).le)
    (eventually_nhdsWithin_of_forall fun _ hp ↦ curseBase_le_explicitCurseBase hp)

/-- Remark 4 limit $\lim_{p \to \infty} C_p = 1$. -/
theorem tendsto_curseBase_atTop : Filter.Tendsto curseBase Filter.atTop (nhds 1) := by
  have hexp_top : Filter.Tendsto explicitCurseBase Filter.atTop (nhds 1) := by
    have ht1 : Filter.Tendsto (fun p : ℝ ↦ p / (p + 2)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun p : ℝ ↦ (2 : ℝ) / (p + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_id.atTop_add tendsto_const_nhds)
      have ht1_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv; rw [sub_zero] at ht1_sub
      refine ht1_sub.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with p hp
      field_simp [(by linarith : p + 2 ≠ 0)]; ring
    have ht2 :
        Filter.Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) Filter.atTop (nhds 1) := by
      have h2p_top : Filter.Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ p - 1) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.2 fun M ↦ ?_
        refine Filter.eventually_atTop.2 ⟨max 1 (M / Real.log 2), fun p hp ↦ ?_⟩
        have hlin : p * Real.log 2 ≤ (2 : ℝ) ^ p - 1 := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) p]
          linarith [Real.add_one_le_exp (p * Real.log 2)]
        have hM : M ≤ p * Real.log 2 := by
          nlinarith [le_max_right 1 (M / Real.log 2), Real.log_pos one_lt_two,
            div_mul_cancel₀ M (Real.log_pos one_lt_two).ne']
        exact hM.trans hlin
      have hinv0 : Filter.Tendsto (fun p : ℝ ↦ 1 / ((2 : ℝ) ^ p - 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop h2p_top
      have ht2_add := (tendsto_const_nhds (x := (1 : ℝ))).add hinv0; rw [add_zero] at ht2_add
      refine ht2_add.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with p hp
      have hgt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
      field_simp [(by linarith : (2 : ℝ) ^ p - 1 ≠ 0)]; ring
    have ht3 : Filter.Tendsto (fun p : ℝ ↦ (((p + 1) * (p + 2)) / 4) ^ ((1 : ℝ) / p))
        Filter.atTop (nhds 1) := by
      have hlog0 : Filter.Tendsto (fun p : ℝ ↦ (1 / p) * Real.log (((p + 1) * (p + 2)) / 4))
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        refine ⟨max 4 (16 / ε ^ 2 + 1), fun p hp ↦ ?_⟩
        have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
        have hp_eps : 16 / ε ^ 2 + 1 ≤ p := (le_max_right _ _).trans hp
        have hp0 : 0 < p := by linarith
        have hge1 : 1 ≤ ((p + 1) * (p + 2)) / 4 := by nlinarith
        have hlep2 : ((p + 1) * (p + 2)) / 4 ≤ p ^ 2 := by nlinarith
        have hlog_sqrt : Real.log p ≤ 2 * Real.sqrt p := by
          have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
          have h1 := Real.log_le_sub_one_of_pos hs0
          have h2 : Real.log p = 2 * Real.log (Real.sqrt p) := by
            conv_lhs => rw [← Real.mul_self_sqrt hp0.le, Real.log_mul hs0.ne' hs0.ne']
            ring
          linarith
        have hlog_nonneg : 0 ≤ Real.log (((p + 1) * (p + 2)) / 4) := Real.log_nonneg hge1
        have hlog_le : Real.log (((p + 1) * (p + 2)) / 4) ≤ 4 * Real.sqrt p := by
          calc Real.log (((p + 1) * (p + 2)) / 4) ≤ Real.log (p ^ 2) :=
              Real.log_le_log (by positivity) hlep2
            _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
            _ ≤ 4 * Real.sqrt p := by linarith
        have hsqrt_gt : 4 / ε < Real.sqrt p :=
          Real.lt_sqrt_of_sq_lt (by rw [div_pow]; norm_num; linarith)
        have hval_nonneg : 0 ≤ (1 / p) * Real.log (((p + 1) * (p + 2)) / 4) :=
          mul_nonneg (by positivity) hlog_nonneg
        have hval_lt : (1 / p) * Real.log (((p + 1) * (p + 2)) / 4) < ε := by
          have hdiv_sqrt : (1 / p) * (4 * Real.sqrt p) = 4 / Real.sqrt p := by
            rw [one_div_mul_eq_div, div_eq_div_iff hp0.ne' (Real.sqrt_pos.2 hp0).ne']
            rw [mul_assoc, Real.mul_self_sqrt hp0.le, mul_comm]
          calc (1 / p) * Real.log (((p + 1) * (p + 2)) / 4) ≤ 4 / Real.sqrt p :=
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq hdiv_sqrt
            _ < ε := (div_lt_iff₀ (Real.sqrt_pos.2 hp0)).2
                (by rw [mul_comm, ← div_lt_iff₀ hε]; exact hsqrt_gt)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]; exact hval_lt
      have hexp_t := (Real.continuous_exp.tendsto 0).comp hlog0; rw [Real.exp_zero] at hexp_t
      refine hexp_t.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with p hp
      rw [Function.comp_apply, Real.rpow_def_of_pos (by positivity), mul_comm]
    have hprod := (ht1.mul ht2).mul ht3; rw [mul_one, mul_one] at hprod
    exact hprod.congr fun p ↦ (explicitCurseBase_def p).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_top
    (Filter.eventually_gt_atTop 1 |>.mono fun _ hp ↦ (one_lt_curseBase hp).le)
    (Filter.eventually_gt_atTop 1 |>.mono fun _ hp ↦ curseBase_le_explicitCurseBase hp)

end Papers.arxiv_2602_19760
