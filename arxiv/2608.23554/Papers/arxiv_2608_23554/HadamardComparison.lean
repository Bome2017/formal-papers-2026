module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.ErrorDecomp

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard Integral Representations and Time-Step Bregman–KL Comparison

This module formalizes the Hadamard second-order integral representations and two-time Bregman–KL
comparison bounds in the proof of Proposition 4 (`\label{lem:approx-to-se}`,
`appendix/proofs_main.tex`, lines 489–579) of `arXiv:2608.23554v1`:

1. **1D Hadamard integral identities** (`appendix/proofs_main.tex`, lines 492–509):
   `klTerm_eq_sq_mul_integral` and `bregmanIS_eq_sq_mul_integral`, expressing both the scalar KL
   term and the scalar Itakura–Saito Bregman divergence as quadratic Taylor–Hadamard integrals over
   $[0, 1]$.
2. **Uniform process Hadamard comparison** (`appendix/proofs_main.tex`, lines 510–542):
   `uniform_hadamard_comparison`, bounding the time-$t$ KL plus inflow-weighted Itakura–Saito
   divergence by $25$ times its value at time $\ell$ across an adaptive discretization step
   $\ell - u \le \kappa \min(1, u)$ ($0 < u \le t \le \ell$, $0 \le \kappa \le 1$).
3. **Remasking and masking process Hadamard comparison** (`appendix/proofs_main.tex`,
   lines 545–579):
   `remask_hadamard_comparison` (for $0 < p_M < 1$, with explicit constant $625$) and
   `mask_hadamard_comparison` (the $p_M = 1$ boundary specialization).

## Main declarations

- `Papers.arxiv_2608_23554.klTerm_eq_sq_mul_integral`
- `Papers.arxiv_2608_23554.bregmanIS_eq_sq_mul_integral`
- `Papers.arxiv_2608_23554.uniform_hadamard_comparison`
- `Papers.arxiv_2608_23554.remask_hadamard_comparison`
- `Papers.arxiv_2608_23554.mask_hadamard_comparison`

## Source correspondence

- `appendix/proofs_main.tex` (lines 489–579):
  Hadamard integral representations and time-comparison inequalities in the proof of
  Proposition 4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2608_23554

/-! ### 1. 1D Hadamard Integral Representations -/

section HadamardIntegrals

private lemma convex_combo_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 < r * a + (1 - r) * b := by
  rcases hr with ⟨hr0, hr1⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos ha) (mul_nonneg (sub_nonneg.mpr hr1) hb.le)

private lemma continuousOn_hadamard_kl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun r : ℝ ↦ (1 - r) / (r * a + (1 - r) * b)) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
  exact (convex_combo_pos ha hb hr).ne'

private lemma continuousOn_hadamard_is {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun r : ℝ ↦ (1 - r) / (r * a + (1 - r) * b) ^ 2) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
  exact pow_ne_zero 2 (convex_combo_pos ha hb hr).ne'

/-- **1D Hadamard integral representation of `klTerm` (`appendix/proofs_main.tex`,
lines 496–502)**: for $a, b > 0$,
$$\mathrm{klTerm}(a, b) = (a - b)^2 \int_0^1 \frac{1 - r}{r a + (1 - r) b} \, \mathrm{d}r.$$ -/
theorem klTerm_eq_sq_mul_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    klTerm a b = (a - b) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * a + (1 - r) * b) := by
  let G : ℝ → ℝ := fun r ↦ a * Real.log (r * a + (1 - r) * b) - a * Real.log b - r * (a - b)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((a - b) ^ 2 * ((1 - r) / (r * a + (1 - r) * b))) r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hz_pos : 0 < r * a + (1 - r) * b := convex_combo_pos ha hb hr
    have hz : HasDerivAt (fun s : ℝ ↦ s * a + (1 - s) * b) (a - b) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * a) (1 * a) r := (hasDerivAt_id r).mul_const a
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * b) ((0 - 1) * b) r :=
        ((hasDerivAt_const r 1).sub (hasDerivAt_id r)).mul_const b
      exact (h1.add h2).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ ↦ a * Real.log (s * a + (1 - s) * b))
        (a * ((a - b) / (r * a + (1 - r) * b))) r :=
      (hz.log hz_pos.ne').const_mul a
    have hlin : HasDerivAt (fun s : ℝ ↦ s * (a - b)) (a - b) r := by
      simpa using (hasDerivAt_id r).mul_const (a - b)
    have htot := (hlog.sub_const (a * Real.log b)).sub hlin
    refine htot.congr_deriv (mul_right_cancel₀ hz_pos.ne' ?_)
    rw [sub_mul, mul_assoc a, div_mul_cancel₀ _ hz_pos.ne',
      mul_assoc ((a - b) ^ 2), div_mul_cancel₀ _ hz_pos.ne']
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ (a - b) ^ 2 * ((1 - r) / (r * a + (1 - r) * b))) volume 0 1 :=
    ((continuousOn_hadamard_kl ha hb).const_mul ((a - b) ^ 2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  dsimp only [G]
  rw [klTerm_eq_of_ne_zero a hb.ne', Real.log_div ha.ne' hb.ne']
  have h1 : (1 : ℝ) * a + (1 - 1) * b = a := by ring
  have h0 : (0 : ℝ) * a + (1 - 0) * b = b := by ring
  rw [h1, h0]
  ring

/-- **1D Hadamard integral representation of `bregmanIS` (`appendix/proofs_main.tex`,
lines 503–509)**: for $a, b > 0$,
$$D(a, b) = (a - b)^2 \int_0^1 \frac{1 - r}{(r a + (1 - r) b)^2} \, \mathrm{d}r.$$ -/
theorem bregmanIS_eq_sq_mul_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bregmanIS a b =
      (a - b) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * a + (1 - r) * b) ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ -a / (r * a + (1 - r) * b) - Real.log (r * a + (1 - r) * b)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((a - b) ^ 2 * ((1 - r) / (r * a + (1 - r) * b) ^ 2)) r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hz_pos : 0 < r * a + (1 - r) * b := convex_combo_pos ha hb hr
    have hz : HasDerivAt (fun s : ℝ ↦ s * a + (1 - s) * b) (a - b) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * a) (1 * a) r := (hasDerivAt_id r).mul_const a
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * b) ((0 - 1) * b) r :=
        ((hasDerivAt_const r 1).sub (hasDerivAt_id r)).mul_const b
      exact (h1.add h2).congr_deriv (by ring)
    have hq : HasDerivAt (fun s : ℝ ↦ -a / (s * a + (1 - s) * b))
        ((0 * (r * a + (1 - r) * b) - (-a) * (a - b)) / (r * a + (1 - r) * b) ^ 2) r :=
      (hasDerivAt_const r (-a)).div hz hz_pos.ne'
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s * a + (1 - s) * b))
        ((a - b) / (r * a + (1 - r) * b)) r :=
      hz.log hz_pos.ne'
    refine (hq.sub hlog).congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ (a - b) ^ 2 * ((1 - r) / (r * a + (1 - r) * b) ^ 2)) volume 0 1 :=
    ((continuousOn_hadamard_is ha hb).const_mul ((a - b) ^ 2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  dsimp only [G]
  rw [bregmanIS_def, Real.log_div ha.ne' hb.ne']
  have h1 : (1 : ℝ) * a + (1 - 1) * b = a := by ring
  have h0 : (0 : ℝ) * a + (1 - 0) * b = b := by ring
  rw [h1, h0]
  field_simp [ha.ne', hb.ne']
  ring

/-- Abstract two-time Hadamard comparison: if $(a_t - b_t)^2 = K (a_\ell - b_\ell)^2$ and
$r a_\ell + (1 - r) b_\ell \le M (r a_t + (1 - r) b_t)$ on $[0, 1]$, then
$\mathrm{klTerm}(a_t, b_t) \le K M \, \mathrm{klTerm}(a_\ell, b_\ell)$ and
$D(a_t, b_t) \le K M^2 \, D(a_\ell, b_\ell)$. -/
private lemma klTerm_and_bregmanIS_le_of_step {at1 bt1 al bl K M : ℝ}
    (hat : 0 < at1) (hbt : 0 < bt1) (hal : 0 < al) (hbl : 0 < bl)
    (hK : 0 ≤ K)
    (hdiff : (at1 - bt1) ^ 2 = K * (al - bl) ^ 2)
    (hstep : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      r * al + (1 - r) * bl ≤ M * (r * at1 + (1 - r) * bt1)) :
    klTerm at1 bt1 ≤ (K * M) * klTerm al bl ∧
      bregmanIS at1 bt1 ≤ (K * M ^ 2) * bregmanIS al bl := by
  have hint_kl : (∫ r in (0 : ℝ)..1, (1 - r) / (r * at1 + (1 - r) * bt1)) ≤
      M * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_hadamard_kl hat hbt).intervalIntegrable
      ((continuousOn_hadamard_kl hal hbl).const_mul M).intervalIntegrable fun r hr ↦ ?_
    have hzt : 0 < r * at1 + (1 - r) * bt1 := convex_combo_pos hat hbt hr
    have hzl : 0 < r * al + (1 - r) * bl := convex_combo_pos hal hbl hr
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    rw [mul_div_assoc', div_le_div_iff₀ hzt hzl]
    calc (1 - r) * (r * al + (1 - r) * bl)
        ≤ (1 - r) * (M * (r * at1 + (1 - r) * bt1)) :=
          mul_le_mul_of_nonneg_left (hstep r hr) h1r
      _ = M * (1 - r) * (r * at1 + (1 - r) * bt1) := by ring
  have hint_is : (∫ r in (0 : ℝ)..1, (1 - r) / (r * at1 + (1 - r) * bt1) ^ 2) ≤
      M ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_hadamard_is hat hbt).intervalIntegrable
      ((continuousOn_hadamard_is hal hbl).const_mul (M ^ 2)).intervalIntegrable fun r hr ↦ ?_
    have hzt : 0 < r * at1 + (1 - r) * bt1 := convex_combo_pos hat hbt hr
    have hzl : 0 < r * al + (1 - r) * bl := convex_combo_pos hal hbl hr
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have hsq : (r * al + (1 - r) * bl) ^ 2 ≤ M ^ 2 * (r * at1 + (1 - r) * bt1) ^ 2 := by
      calc (r * al + (1 - r) * bl) ^ 2
          ≤ (M * (r * at1 + (1 - r) * bt1)) ^ 2 :=
            pow_le_pow_left₀ hzl.le (hstep r hr) 2
        _ = M ^ 2 * (r * at1 + (1 - r) * bt1) ^ 2 := by ring
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hzt) (sq_pos_of_pos hzl)]
    calc (1 - r) * (r * al + (1 - r) * bl) ^ 2
        ≤ (1 - r) * (M ^ 2 * (r * at1 + (1 - r) * bt1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq h1r
      _ = M ^ 2 * (1 - r) * (r * at1 + (1 - r) * bt1) ^ 2 := by ring
  have hsq_nn : 0 ≤ K * (al - bl) ^ 2 := mul_nonneg hK (sq_nonneg _)
  constructor
  · rw [klTerm_eq_sq_mul_integral hat hbt, klTerm_eq_sq_mul_integral hal hbl, hdiff]
    calc K * (al - bl) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * at1 + (1 - r) * bt1)
        ≤ K * (al - bl) ^ 2 * (M * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl)) :=
          mul_le_mul_of_nonneg_left hint_kl hsq_nn
      _ = K * M * ((al - bl) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl)) := by
          ring
  · rw [bregmanIS_eq_sq_mul_integral hat hbt, bregmanIS_eq_sq_mul_integral hal hbl, hdiff]
    calc K * (al - bl) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * at1 + (1 - r) * bt1) ^ 2
        ≤ K * (al - bl) ^ 2 *
            (M ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_is hsq_nn
      _ = K * M ^ 2 *
            ((al - bl) ^ 2 * ∫ r in (0 : ℝ)..1, (1 - r) / (r * al + (1 - r) * bl) ^ 2) := by
          ring

end HadamardIntegrals

/-! ### 2. Step-Size Exponential Ratio Bounds and Uniform Hadamard Comparison -/

section UniformComparison

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (6 * (-1 / 6)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 : ℝ)]

/-- Under the adaptive step condition $\ell - u \le \kappa \min(1, u)$ with $0 < u \le t \le \ell$
and $0 \le \kappa \le 1$, we have $e^{\ell - t} \le 3$ and
$\frac{e^\ell - 1}{e^t - 1} \le 5$. -/
private lemma exp_step_and_ratio_bounds {u t ℓ κ : ℝ}
    (hu : 0 < u) (hut : u ≤ t)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u) :
    Real.exp (ℓ - t) ≤ 3 ∧ (Real.exp ℓ - 1) / (Real.exp t - 1) ≤ 5 := by
  have hΔ_le_κ : ℓ - t ≤ κ := by
    calc ℓ - t ≤ ℓ - u := by linarith
      _ ≤ κ * min 1 u := hstep
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (min_le_left 1 u) hκ0
      _ = κ := mul_one κ
  have hΔ_le_one : ℓ - t ≤ 1 := hΔ_le_κ.trans hκ1
  have hmin_nn : 0 ≤ min (1 : ℝ) u := le_min zero_le_one hu.le
  have hΔ_le_t : ℓ - t ≤ t := by
    calc ℓ - t ≤ ℓ - u := by linarith
      _ ≤ κ * min 1 u := hstep
      _ ≤ 1 * min 1 u := mul_le_mul_of_nonneg_right hκ1 hmin_nn
      _ ≤ u := by rw [one_mul]; exact min_le_right 1 u
      _ ≤ t := hut
  have hexp_le : Real.exp (ℓ - t) ≤ 3 :=
    (Real.exp_le_exp.mpr hΔ_le_one).trans exp_one_lt_three.le
  have ht_pos : 0 < t := lt_of_lt_of_le hu hut
  have hexpt_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
  have hsplit : (Real.exp ℓ - 1) / (Real.exp t - 1) =
      Real.exp (ℓ - t) + (Real.exp (ℓ - t) - 1) / (Real.exp t - 1) := by
    have hℓ : Real.exp ℓ = Real.exp (ℓ - t) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hℓ]
    field_simp [hexpt_sub_pos.ne']
    ring
  have hfrac_le_one : (Real.exp (ℓ - t) - 1) / (Real.exp t - 1) ≤ 1 := by
    rw [div_le_one hexpt_sub_pos]
    linarith [Real.exp_le_exp.mpr hΔ_le_t]
  refine ⟨hexp_le, ?_⟩
  rw [hsplit]
  linarith

private lemma one_sub_exp_neg_div_eq {t ℓ : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-ℓ)) / (1 - Real.exp (-t)) =
      Real.exp (-(ℓ - t)) * ((Real.exp ℓ - 1) / (Real.exp t - 1)) := by
  have ht1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have ht2 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1 : Real.exp (-ℓ) * Real.exp ℓ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp (-(ℓ - t)) = Real.exp (-ℓ) * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3, div_eq_iff ht2.ne']
  symm
  calc Real.exp (-ℓ) * Real.exp t * ((Real.exp ℓ - 1) / (Real.exp t - 1)) * (1 - Real.exp (-t))
      = (Real.exp (-ℓ) * Real.exp ℓ - Real.exp (-ℓ)) *
          ((Real.exp t - Real.exp t * Real.exp (-t)) / (Real.exp t - 1)) := by ring
    _ = (1 - Real.exp (-ℓ)) * ((Real.exp t - 1) / (Real.exp t - 1)) := by
        rw [h1, mul_comm (Real.exp t) (Real.exp (-t)), h2]
    _ = 1 - Real.exp (-ℓ) := by rw [div_self ht1.ne', mul_one]

/-- **Uniform process Hadamard comparison (`appendix/proofs_main.tex`, lines 510–542)**:
for $0 < u \le t \le \ell$ and $\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$), the sum of
the KL divergence and the inflow-weighted Itakura–Saito divergence at time $t$ is at most $25$
times its value at time $\ell$. -/
theorem uniform_hadamard_comparison (S : ℕ) [NeZero S] {u t ℓ κ : ℝ}
    (hu : 0 < u) (hut : u ≤ t) (htℓ : t ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u)
    {p0 p0Hat : Fin S → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1)
    (hp0Hat_nn : ∀ c, 0 ≤ p0Hat c) (hp0Hat_sum : ∑ c, p0Hat c = 1) :
    let p_s := fun s : ℝ ↦ estTimeCondProb p0 (uniformNu S s) s
    let pHat_s := fun s : ℝ ↦ estTimeCondProb p0Hat (uniformNu S s) s
    InformationTheory.discreteKLDiv (p_s t) (pHat_s t) +
        ∑ b : Fin S, uniformInflow S t b * bregmanIS (p_s t b) (pHat_s t b) ≤
      25 * (InformationTheory.discreteKLDiv (p_s ℓ) (pHat_s ℓ) +
        ∑ b : Fin S, uniformInflow S ℓ b * bregmanIS (p_s ℓ b) (pHat_s ℓ b)) := by
  intro p_s pHat_s
  have ht_pos : 0 < t := lt_of_lt_of_le hu hut
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos htℓ
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hS_inv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  have hp_pos : ∀ {q : Fin S → ℝ}, (∀ c, 0 ≤ q c) → ∀ {s : ℝ}, 0 < s →
      ∀ b : Fin S, 0 < estTimeCondProb q (uniformNu S s) s b := by
    intro q hq s hs b
    rw [estTimeCondProb_apply, uniformNu_apply]
    have h1 : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hq b) (Real.exp_pos _).le) (mul_pos hS_inv_pos h1)
  have hKL_t : InformationTheory.discreteKLDiv (p_s t) (pHat_s t) =
      ∑ b : Fin S, klTerm (p_s t b) (pHat_s t b) :=
    discreteKLDiv_eq_sum_klTerm
      (sum_estTimeCondProb hp0_sum (sum_uniformNu S t) t)
      (sum_estTimeCondProb hp0Hat_sum (sum_uniformNu S t) t)
      (hp_pos hp0Hat_nn ht_pos)
  have hKL_ℓ : InformationTheory.discreteKLDiv (p_s ℓ) (pHat_s ℓ) =
      ∑ b : Fin S, klTerm (p_s ℓ b) (pHat_s ℓ b) :=
    discreteKLDiv_eq_sum_klTerm
      (sum_estTimeCondProb hp0_sum (sum_uniformNu S ℓ) ℓ)
      (sum_estTimeCondProb hp0Hat_sum (sum_uniformNu S ℓ) ℓ)
      (hp_pos hp0Hat_nn hℓ_pos)
  rw [hKL_t, hKL_ℓ, ← sum_add_distrib, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  obtain ⟨hexp_le, hrat_le⟩ := exp_step_and_ratio_bounds hu hut hκ0 hκ1 hstep
  set R := (Real.exp ℓ - 1) / (Real.exp t - 1)
  have hR_pos : 0 < R := div_pos
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ_pos))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos))
  set M := (1 - Real.exp (-ℓ)) / (1 - Real.exp (-t))
  have hM_eq : M = Real.exp (-(ℓ - t)) * R := one_sub_exp_neg_div_eq ht_pos
  set K := Real.exp (2 * (ℓ - t))
  have hK_nn : 0 ≤ K := (Real.exp_pos _).le
  have hKM : K * M ≤ 25 := by
    have hid : K * M = Real.exp (ℓ - t) * R := by
      rw [hM_eq]
      calc Real.exp (2 * (ℓ - t)) * (Real.exp (-(ℓ - t)) * R)
          = Real.exp (2 * (ℓ - t) + -(ℓ - t)) * R := by rw [Real.exp_add]; ring
        _ = Real.exp (ℓ - t) * R := by congr 1; ring
    rw [hid]
    nlinarith [Real.exp_pos (ℓ - t)]
  have hKM2 : K * M ^ 2 ≤ 25 := by
    have hid : K * M ^ 2 = R ^ 2 := by
      rw [hM_eq]
      calc Real.exp (2 * (ℓ - t)) * (Real.exp (-(ℓ - t)) * R) ^ 2
          = Real.exp (2 * (ℓ - t)) * (Real.exp (2 * -(ℓ - t)) * R ^ 2) := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ = Real.exp (2 * (ℓ - t) + 2 * -(ℓ - t)) * R ^ 2 := by rw [Real.exp_add]; ring
        _ = R ^ 2 := by
            have hz : 2 * (ℓ - t) + 2 * -(ℓ - t) = 0 := by ring
            rw [hz, Real.exp_zero, one_mul]
    rw [hid]
    nlinarith
  refine sum_le_sum fun b _ ↦ ?_
  have hat : 0 < p_s t b := hp_pos hp0_nn ht_pos b
  have hbt : 0 < pHat_s t b := hp_pos hp0Hat_nn ht_pos b
  have hal : 0 < p_s ℓ b := hp_pos hp0_nn hℓ_pos b
  have hbl : 0 < pHat_s ℓ b := hp_pos hp0Hat_nn hℓ_pos b
  have hdiff : (p_s t b - pHat_s t b) ^ 2 = K * (p_s ℓ b - pHat_s ℓ b) ^ 2 := by
    dsimp only [p_s, pHat_s, K]
    simp only [estTimeCondProb_apply, uniformNu_apply]
    have hexp : Real.exp (-t) = Real.exp (ℓ - t) * Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : Real.exp (2 * (ℓ - t)) = Real.exp (ℓ - t) ^ 2 := by
      simpa using Real.exp_nat_mul (ℓ - t) 2
    rw [hexp, hsq]
    ring
  have hlin : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      r * p_s ℓ b + (1 - r) * pHat_s ℓ b ≤ M * (r * p_s t b + (1 - r) * pHat_s t b) := by
    intro r hr
    have hexp_mul : Real.exp (-(ℓ - t)) * Real.exp (-t) = Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hevol : ∀ q : Fin S → ℝ,
        estTimeCondProb q (uniformNu S ℓ) ℓ b =
          Real.exp (-(ℓ - t)) * estTimeCondProb q (uniformNu S t) t b +
            (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t))) := fun q ↦ by
      simp only [estTimeCondProb_apply, uniformNu_apply]
      calc q b * Real.exp (-ℓ) + (S : ℝ)⁻¹ * (1 - Real.exp (-ℓ))
          = q b * (Real.exp (-(ℓ - t)) * Real.exp (-t)) +
              (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t)) * Real.exp (-t)) := by rw [hexp_mul]
        _ = Real.exp (-(ℓ - t)) * (q b * Real.exp (-t) + (S : ℝ)⁻¹ * (1 - Real.exp (-t))) +
              (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t))) := by ring
    have hzt_ge : (S : ℝ)⁻¹ * (1 - Real.exp (-t)) ≤ r * p_s t b + (1 - r) * pHat_s t b := by
      have ha_ge : (S : ℝ)⁻¹ * (1 - Real.exp (-t)) ≤ p_s t b := by
        dsimp only [p_s]; rw [estTimeCondProb_apply, uniformNu_apply]
        linarith [mul_nonneg (hp0_nn b) (Real.exp_pos (-t)).le]
      have hb_ge : (S : ℝ)⁻¹ * (1 - Real.exp (-t)) ≤ pHat_s t b := by
        dsimp only [pHat_s]; rw [estTimeCondProb_apply, uniformNu_apply]
        linarith [mul_nonneg (hp0Hat_nn b) (Real.exp_pos (-t)).le]
      nlinarith [hr.1, hr.2]
    have h1t_pos : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h1Δ_nn : 0 ≤ 1 - Real.exp (-(ℓ - t)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hS_bound : (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t))) ≤
        ((1 - Real.exp (-(ℓ - t))) / (1 - Real.exp (-t))) *
          (r * p_s t b + (1 - r) * pHat_s t b) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1t_pos]
      calc (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t))) * (1 - Real.exp (-t))
          = (1 - Real.exp (-(ℓ - t))) * ((S : ℝ)⁻¹ * (1 - Real.exp (-t))) := by ring
        _ ≤ (1 - Real.exp (-(ℓ - t))) * (r * p_s t b + (1 - r) * pHat_s t b) :=
            mul_le_mul_of_nonneg_left hzt_ge h1Δ_nn
    have hcomb : r * p_s ℓ b + (1 - r) * pHat_s ℓ b =
        Real.exp (-(ℓ - t)) * (r * p_s t b + (1 - r) * pHat_s t b) +
          (S : ℝ)⁻¹ * (1 - Real.exp (-(ℓ - t))) := by
      dsimp only [p_s, pHat_s]
      rw [hevol p0, hevol p0Hat]
      ring
    have hM_sum : Real.exp (-(ℓ - t)) + (1 - Real.exp (-(ℓ - t))) / (1 - Real.exp (-t)) = M := by
      dsimp only [M]
      field_simp [h1t_pos.ne']
      rw [mul_sub, mul_one, hexp_mul]
      ring
    rw [hcomb, ← hM_sum, add_mul]
    linarith
  obtain ⟨hkl_le, his_le⟩ :=
    klTerm_and_bregmanIS_le_of_step hat hbt hal hbl hK_nn hdiff hlin
  rw [uniformInflow_apply, uniformInflow_apply]
  have hkl_25 : klTerm (p_s t b) (pHat_s t b) ≤ 25 * klTerm (p_s ℓ b) (pHat_s ℓ b) :=
    hkl_le.trans (mul_le_mul_of_nonneg_right hKM (klTerm_nonneg hal.le hbl))
  have his_25 : (S : ℝ)⁻¹ * bregmanIS (p_s t b) (pHat_s t b) ≤
      25 * ((S : ℝ)⁻¹ * bregmanIS (p_s ℓ b) (pHat_s ℓ b)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (his_le.trans (mul_le_mul_of_nonneg_right hKM2 (bregmanIS_nonneg hal hbl))) hS_inv_pos.le
    linarith
  linarith

end UniformComparison

/-! ### 3. Remasking and Masking Hadamard Comparisons -/

section RemaskComparison

private lemma self_le_sinh {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  let f : ℝ → ℝ := fun z ↦ Real.sinh z - z
  have hcont : ContinuousOn f (Set.Ici 0) := by dsimp [f]; fun_prop
  have hderiv : ∀ z ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f (Real.cosh z - 1) z :=
    fun z _ ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by rw [(hderiv z hz).deriv]; linarith [Real.one_le_cosh z])
  have h0 : f 0 ≤ f y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp [f] at h0
  rw [Real.sinh_zero] at h0
  linarith

/-- For $0 < u \le v$, $\frac{\sinh v}{v \cosh v} \le \frac{\sinh u}{u \cosh u}$, hence
$u \sinh v \cosh u \le v \cosh v \sinh u$. -/
private lemma mul_sinh_cosh_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    u * Real.sinh v * Real.cosh u ≤ v * Real.cosh v * Real.sinh u := by
  let ψ : ℝ → ℝ := fun x ↦ Real.sinh x / (x * Real.cosh x)
  have hcont : ContinuousOn ψ (Set.Icc u v) := by
    dsimp [ψ]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hu hx.1
    exact (mul_pos hx_pos (Real.cosh_pos x)).ne'
  have hderiv : ∀ x ∈ interior (Set.Icc u v),
      HasDerivAt ψ ((x - Real.sinh (2 * x) / 2) / (x * Real.cosh x) ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx).1
    have hden : x * Real.cosh x ≠ 0 := (mul_pos hx_pos (Real.cosh_pos x)).ne'
    have hnum_d : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    have hden_d : HasDerivAt (fun z : ℝ ↦ z * Real.cosh z)
        (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    refine (hnum_d.div hden_d hden).congr_deriv ?_
    congr 1
    have hsq := Real.cosh_sq_sub_sinh_sq x
    have h2 := Real.sinh_two_mul x
    nlinarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x hx).deriv]
      have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx).1
      have hle := self_le_sinh (by linarith : (0 : ℝ) ≤ 2 * x)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hle : ψ v ≤ ψ u := hanti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  dsimp [ψ] at hle
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hden_v : 0 < v * Real.cosh v := mul_pos hv (Real.cosh_pos v)
  have hden_u : 0 < u * Real.cosh u := mul_pos hu (Real.cosh_pos u)
  rw [div_le_div_iff₀ hden_v hden_u] at hle
  linarith

/-- For $0 < t \le \ell$ and $0 < \rho \le 1$,
$\frac{\cosh(\ell \rho) - 1}{\cosh(t \rho) - 1} \le \frac{\cosh \ell - 1}{\cosh t - 1}$. -/
private lemma cosh_sub_one_div_le_of_le_one {t ℓ ρ : ℝ}
    (ht : 0 < t) (htℓ : t ≤ ℓ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (Real.cosh (ℓ * ρ) - 1) / (Real.cosh (t * ρ) - 1) ≤
      (Real.cosh ℓ - 1) / (Real.cosh t - 1) := by
  have hhalf : ∀ x : ℝ, Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := fun x ↦ by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hpos : Real.exp x = Real.exp (x / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hneg : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hpos, hneg]
    calc (Real.exp (x / 2) ^ 2 + Real.exp (-(x / 2)) ^ 2) / 2 - 1
        = 2 * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2) ^ 2 +
            (Real.exp (x / 2) * Real.exp (-(x / 2)) - 1) := by ring
      _ = 2 * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2) ^ 2 := by rw [hmul]; ring
  let r₁ := ρ / 2
  let r₂ := (1 : ℝ) / 2
  have hr₁_pos : 0 < r₁ := half_pos hρ0
  have hr₁₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith
  let h : ℝ → ℝ := fun r ↦ Real.sinh (ℓ * r) / Real.sinh (t * r)
  have h_cont : ContinuousOn h (Set.Icc r₁ r₂) := by
    dsimp [h]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos hr.1
    exact (Real.sinh_pos_iff.mpr (mul_pos ht hr_pos)).ne'
  have h_deriv : ∀ r ∈ interior (Set.Icc r₁ r₂),
      HasDerivAt h
        ((ℓ * Real.cosh (ℓ * r) * Real.sinh (t * r) -
            t * Real.sinh (ℓ * r) * Real.cosh (t * r)) /
          Real.sinh (t * r) ^ 2) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos (interior_subset hr).1
    have hden : Real.sinh (t * r) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos ht hr_pos)).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sinh (ℓ * s)) (Real.cosh (ℓ * r) * ℓ) r := by
      simpa using ((hasDerivAt_id r).const_mul ℓ).sinh
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sinh (t * s)) (Real.cosh (t * r) * t) r := by
      simpa using ((hasDerivAt_id r).const_mul t).sinh
    refine (hd1.div hd2 hden).congr_deriv ?_
    congr 1; ring
  have h_mono := monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂) h_cont
    (fun r hr ↦ (h_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(h_deriv r hr).deriv]
      have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos (interior_subset hr).1
      have htr_pos : 0 < t * r := mul_pos ht hr_pos
      have htr_le : t * r ≤ ℓ * r := mul_le_mul_of_nonneg_right htℓ hr_pos.le
      have hnum := mul_sinh_cosh_le htr_pos htr_le
      refine div_nonneg ?_ (sq_nonneg _)
      nlinarith)
  have hh_le : h r₁ ≤ h r₂ := h_mono (left_mem_Icc.mpr hr₁₂) (right_mem_Icc.mpr hr₁₂) hr₁₂
  have hh_nn : 0 ≤ h r₁ := div_nonneg
    (Real.sinh_pos_iff.mpr (mul_pos (lt_of_lt_of_le ht htℓ) hr₁_pos)).le
    (Real.sinh_pos_iff.mpr (mul_pos ht hr₁_pos)).le
  have hsq_le : h r₁ ^ 2 ≤ h r₂ ^ 2 := pow_le_pow_left₀ hh_nn hh_le 2
  have hrew₁ : (Real.cosh (ℓ * ρ) - 1) / (Real.cosh (t * ρ) - 1) = h r₁ ^ 2 := by
    rw [hhalf (ℓ * ρ), hhalf (t * ρ)]
    dsimp [h, r₁]
    rw [show ℓ * ρ / 2 = ℓ * (ρ / 2) by ring, show t * ρ / 2 = t * (ρ / 2) by ring]
    field_simp
  have hrew₂ : (Real.cosh ℓ - 1) / (Real.cosh t - 1) = h r₂ ^ 2 := by
    rw [hhalf ℓ, hhalf t]
    dsimp [h, r₂]
    rw [show ℓ * (1 / 2) = ℓ / 2 by ring, show t * (1 / 2) = t / 2 by ring]
    field_simp
  rwa [hrew₁, hrew₂]

private lemma exp_neg_mul_cosh_sub_one (s : ℝ) :
    Real.exp (-s) * (Real.cosh s - 1) = (1 - Real.exp (-s)) ^ 2 / 2 := by
  rw [Real.cosh_eq]
  have hmul : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-s) * ((Real.exp s + Real.exp (-s)) / 2 - 1)
      = (Real.exp (-s) * Real.exp s + Real.exp (-s) ^ 2 - 2 * Real.exp (-s)) / 2 := by ring
    _ = (1 - Real.exp (-s)) ^ 2 / 2 := by rw [hmul]; ring

private lemma remaskNu_pos_of_lt_one (S : ℕ) [NeZero S] {pM s : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hs : 0 < s) (b : RemaskState S) :
    0 < remaskNu S pM s b := by
  set ρ := Real.sqrt (1 - pM)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1s_pos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsρ_pos : 0 < s * ρ := mul_pos hs hρ_pos
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  cases b with
  | token c =>
    rw [remaskNu_token]
    have hc : 0 < Real.cosh (s * ρ) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hsρ_pos.ne')
    positivity
  | remask =>
    rw [remaskNu_remask]
    have hsh : 0 < Real.sinh (s * ρ) := Real.sinh_pos_iff.mpr hsρ_pos
    positivity
  | mask =>
    rw [remaskNu_mask]
    refine mul_pos (inv_pos.mpr h1s_pos) ?_
    have hsh_pos : 0 < Real.sinh (s * ρ) := Real.sinh_pos_iff.mpr hsρ_pos
    have hlt1 : Real.cosh (s * ρ) + ρ * Real.sinh (s * ρ) < Real.exp (s * ρ) := by
      rw [← Real.cosh_add_sinh (s * ρ)]
      nlinarith
    have hlt2 : Real.exp (s * ρ) < Real.exp s :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hprod : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-s)]

/-- **Remasking process Hadamard comparison (`appendix/proofs_main.tex`, lines 545–579)**:
for $0 < p_M < 1$, $0 < u \le t \le \ell$, and $\ell - u \le \kappa \min(1, u)$
($0 \le \kappa \le 1$), the sum of the KL divergence and inflow-weighted Itakura–Saito divergence
at time $t$ is at most $625$ times its value at time $\ell$. -/
theorem remask_hadamard_comparison (S : ℕ) [NeZero S] {pM u t ℓ κ : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (hu : 0 < u) (hut : u ≤ t) (htℓ : t ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u)
    {p0 p0Hat : Fin S → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1)
    (hp0Hat_nn : ∀ c, 0 ≤ p0Hat c) (hp0Hat_sum : ∑ c, p0Hat c = 1) :
    let p_s := fun s : ℝ ↦ estTimeCondProb (remaskTokenLift p0) (remaskNu S pM s) s
    let pHat_s := fun s : ℝ ↦ estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S pM s) s
    InformationTheory.discreteKLDiv (p_s t) (pHat_s t) +
        ∑ b : RemaskState S, remaskInflow S pM t b * bregmanIS (p_s t b) (pHat_s t b) ≤
      625 * (InformationTheory.discreteKLDiv (p_s ℓ) (pHat_s ℓ) +
        ∑ b : RemaskState S, remaskInflow S pM ℓ b * bregmanIS (p_s ℓ b) (pHat_s ℓ b)) := by
  intro p_s pHat_s
  have ht_pos : 0 < t := lt_of_lt_of_le hu hut
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos htℓ
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hp_pos : ∀ {q : Fin S → ℝ}, (∀ c, 0 ≤ q c) → ∀ {s : ℝ}, 0 < s →
      ∀ b : RemaskState S,
        0 < estTimeCondProb (remaskTokenLift q) (remaskNu S pM s) s b := by
    intro q hq s hs b
    rw [estTimeCondProb_apply]
    have h1s : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg hq b) (Real.exp_pos _).le)
      (mul_pos (remaskNu_pos_of_lt_one S hp0 hp1 hs b) h1s)
  have hsum_ps : ∀ {q : Fin S → ℝ}, ∑ c, q c = 1 → ∀ {s : ℝ}, 0 < s →
      ∑ b : RemaskState S, estTimeCondProb (remaskTokenLift q) (remaskNu S pM s) s b = 1 := by
    intro q hq s hs
    exact sum_estTimeCondProb ((sum_remaskTokenLift q).trans hq) (sum_remaskNu S pM hs.ne') s
  have hKL_red : ∀ {s : ℝ}, 0 < s →
      InformationTheory.discreteKLDiv (p_s s) (pHat_s s) =
        ∑ c : Fin S, klTerm (p_s s (.token c)) (pHat_s s (.token c)) := by
    intro s hs
    rw [discreteKLDiv_eq_sum_klTerm (hsum_ps hp0_sum hs) (hsum_ps hp0Hat_sum hs)
      (hp_pos hp0Hat_nn hs), sum_remaskState]
    have hrem : p_s s .remask = pHat_s s .remask := by
      dsimp only [p_s, pHat_s]; simp
    have hmsk : p_s s .mask = pHat_s s .mask := by
      dsimp only [p_s, pHat_s]; simp
    change (∑ a : Fin S, klTerm (p_s s (.token a)) (pHat_s s (.token a))) +
      klTerm (p_s s .remask) (pHat_s s .remask) +
      klTerm (p_s s .mask) (pHat_s s .mask) = _
    rw [hrem, klTerm_self, hmsk, klTerm_self, add_zero, add_zero]
  have hIS_red : ∀ {s : ℝ}, 0 < s →
      ∑ b : RemaskState S, remaskInflow S pM s b * bregmanIS (p_s s b) (pHat_s s b) =
        ∑ c : Fin S,
          remaskInflow S pM s (.token c) * bregmanIS (p_s s (.token c)) (pHat_s s (.token c)) := by
    intro s hs
    rw [sum_remaskState]
    have hrem : p_s s .remask = pHat_s s .remask := by dsimp only [p_s, pHat_s]; simp
    have hmsk : p_s s .mask = pHat_s s .mask := by dsimp only [p_s, pHat_s]; simp
    rw [hrem, bregmanIS_self (hp_pos hp0Hat_nn hs .remask).ne',
      hmsk, bregmanIS_self (hp_pos hp0Hat_nn hs .mask).ne',
      mul_zero, mul_zero, add_zero, add_zero]
  rw [hKL_red ht_pos, hKL_red hℓ_pos, hIS_red ht_pos, hIS_red hℓ_pos,
    ← sum_add_distrib, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  obtain ⟨_, hrat_le⟩ := exp_step_and_ratio_bounds hu hut hκ0 hκ1 hstep
  set ρ := Real.sqrt (1 - pM) with hρ_def
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_le : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  set R := (Real.exp ℓ - 1) / (Real.exp t - 1)
  have hR_pos : 0 < R := div_pos
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ_pos))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos))
  set M := Real.exp (-2 * (ℓ - t)) * R ^ 2
  set K := Real.exp (2 * (ℓ - t))
  have hK_nn : 0 ≤ K := (Real.exp_pos _).le
  have hKM : K * M ≤ 625 := by
    have hid : K * M = R ^ 2 := by
      dsimp only [K, M]
      rw [← mul_assoc, ← Real.exp_add]
      have hz : 2 * (ℓ - t) + -2 * (ℓ - t) = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    rw [hid]
    have hR2 : R ^ 2 ≤ 25 := by nlinarith
    linarith
  have hKM2 : Real.exp (ℓ - t) * (K * M ^ 2) ≤ 625 := by
    have hid : Real.exp (ℓ - t) * (K * M ^ 2) = Real.exp (-(ℓ - t)) * R ^ 4 := by
      dsimp only [K, M]
      have hpow : (Real.exp (-2 * (ℓ - t)) * R ^ 2) ^ 2 =
          Real.exp (-4 * (ℓ - t)) * R ^ 4 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1
        · congr 1; ring
        · ring
      rw [hpow]
      calc Real.exp (ℓ - t) * (Real.exp (2 * (ℓ - t)) * (Real.exp (-4 * (ℓ - t)) * R ^ 4))
          = (Real.exp (ℓ - t) * (Real.exp (2 * (ℓ - t)) * Real.exp (-4 * (ℓ - t)))) * R ^ 4 := by
            ring
        _ = Real.exp (-(ℓ - t)) * R ^ 4 := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    rw [hid]
    have hexp_le_one : Real.exp (-(ℓ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hR2 : R ^ 2 ≤ 25 := by nlinarith
    have hR4 : R ^ 4 ≤ 625 := by
      calc R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ ≤ 25 ^ 2 := pow_le_pow_left₀ (sq_nonneg R) hR2 2
        _ = 625 := by norm_num
    calc Real.exp (-(ℓ - t)) * R ^ 4
        ≤ 1 * R ^ 4 := mul_le_mul_of_nonneg_right hexp_le_one (by positivity)
      _ ≤ 625 := by linarith
  refine sum_le_sum fun c _ ↦ ?_
  have hat : 0 < p_s t (.token c) := hp_pos hp0_nn ht_pos (.token c)
  have hbt : 0 < pHat_s t (.token c) := hp_pos hp0Hat_nn ht_pos (.token c)
  have hal : 0 < p_s ℓ (.token c) := hp_pos hp0_nn hℓ_pos (.token c)
  have hbl : 0 < pHat_s ℓ (.token c) := hp_pos hp0Hat_nn hℓ_pos (.token c)
  have htok_eval : ∀ (q : Fin S → ℝ) {s : ℝ}, 0 < s →
      estTimeCondProb (remaskTokenLift q) (remaskNu S pM s) s (.token c) =
        q c * Real.exp (-s) + Real.exp (-s) / (S : ℝ) * (Real.cosh (s * ρ) - 1) := by
    intro q s hs
    have h1s : 1 - Real.exp (-s) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    rw [estTimeCondProb_apply, remaskTokenLift_token, remaskNu_token, ← hρ_def,
      mul_right_comm, inv_mul_cancel₀ h1s, one_mul]
  have hdiff : (p_s t (.token c) - pHat_s t (.token c)) ^ 2 =
      K * (p_s ℓ (.token c) - pHat_s ℓ (.token c)) ^ 2 := by
    dsimp only [p_s, pHat_s, K]
    rw [htok_eval p0 ht_pos, htok_eval p0Hat ht_pos,
      htok_eval p0 hℓ_pos, htok_eval p0Hat hℓ_pos]
    have hexp : Real.exp (-t) = Real.exp (ℓ - t) * Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : Real.exp (2 * (ℓ - t)) = Real.exp (ℓ - t) ^ 2 := by
      simpa using Real.exp_nat_mul (ℓ - t) 2
    rw [hexp, hsq]
    ring
  have hlin : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      r * p_s ℓ (.token c) + (1 - r) * pHat_s ℓ (.token c) ≤
        M * (r * p_s t (.token c) + (1 - r) * pHat_s t (.token c)) := by
    intro r hr
    let νt := Real.exp (-t) / (S : ℝ) * (Real.cosh (t * ρ) - 1)
    let νℓ := Real.exp (-ℓ) / (S : ℝ) * (Real.cosh (ℓ * ρ) - 1)
    have hct_pos : 0 < Real.cosh (t * ρ) - 1 :=
      sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos ht_pos hρ_pos).ne')
    have hνt_pos : 0 < νt := by dsimp only [νt]; positivity
    have hexp_mul : Real.exp (-(ℓ - t)) * Real.exp (-t) = Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcosh_mono : Real.cosh (t * ρ) ≤ Real.cosh (ℓ * ρ) := by
      rw [Real.cosh_le_cosh, abs_of_pos (mul_pos ht_pos hρ_pos),
        abs_of_pos (mul_pos hℓ_pos hρ_pos)]
      exact mul_le_mul_of_nonneg_right htℓ hρ_pos.le
    have hrem_nn : 0 ≤ νℓ - Real.exp (-(ℓ - t)) * νt := by
      have hid : νℓ - Real.exp (-(ℓ - t)) * νt =
          Real.exp (-ℓ) / (S : ℝ) * (Real.cosh (ℓ * ρ) - Real.cosh (t * ρ)) := by
        dsimp only [νℓ, νt]
        rw [← hexp_mul]
        ring
      rw [hid]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hcosh_mono)
    have hzt_ge : νt ≤ r * p_s t (.token c) + (1 - r) * pHat_s t (.token c) := by
      have ha_ge : νt ≤ p_s t (.token c) := by
        dsimp only [p_s]; rw [htok_eval p0 ht_pos]
        linarith [mul_nonneg (hp0_nn c) (Real.exp_pos (-t)).le]
      have hb_ge : νt ≤ pHat_s t (.token c) := by
        dsimp only [pHat_s]; rw [htok_eval p0Hat ht_pos]
        linarith [mul_nonneg (hp0Hat_nn c) (Real.exp_pos (-t)).le]
      nlinarith [hr.1, hr.2]
    have hcomb : r * p_s ℓ (.token c) + (1 - r) * pHat_s ℓ (.token c) =
        Real.exp (-(ℓ - t)) * (r * p_s t (.token c) + (1 - r) * pHat_s t (.token c)) +
          (νℓ - Real.exp (-(ℓ - t)) * νt) := by
      dsimp only [p_s, pHat_s, νt, νℓ]
      rw [htok_eval p0 ht_pos, htok_eval p0Hat ht_pos,
        htok_eval p0 hℓ_pos, htok_eval p0Hat hℓ_pos, ← hexp_mul]
      ring
    have hstep1 : r * p_s ℓ (.token c) + (1 - r) * pHat_s ℓ (.token c) ≤
        (νℓ / νt) * (r * p_s t (.token c) + (1 - r) * pHat_s t (.token c)) := by
      have h1 : νℓ - Real.exp (-(ℓ - t)) * νt ≤
          ((νℓ - Real.exp (-(ℓ - t)) * νt) / νt) *
            (r * p_s t (.token c) + (1 - r) * pHat_s t (.token c)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hνt_pos]
        exact mul_le_mul_of_nonneg_left hzt_ge hrem_nn
      have hsum_div : Real.exp (-(ℓ - t)) + (νℓ - Real.exp (-(ℓ - t)) * νt) / νt = νℓ / νt := by
        field_simp [hνt_pos.ne']; ring
      rw [hcomb, ← hsum_div, add_mul]
      linarith
    have hν_le_M : νℓ / νt ≤ M := by
      have hν_ratio : νℓ / νt =
          Real.exp (-(ℓ - t)) * ((Real.cosh (ℓ * ρ) - 1) / (Real.cosh (t * ρ) - 1)) := by
        dsimp only [νℓ, νt]
        rw [← hexp_mul]
        field_simp [hS_pos.ne', (Real.exp_pos (-t)).ne', hct_pos.ne']
      have hc1_pos : 0 < Real.cosh t - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr ht_pos.ne')
      have hM_alt : M = Real.exp (-(ℓ - t)) * ((Real.cosh ℓ - 1) / (Real.cosh t - 1)) := by
        have h1 : (Real.exp (-ℓ) * (Real.cosh ℓ - 1)) /
            (Real.exp (-t) * (Real.cosh t - 1)) = M := by
          rw [exp_neg_mul_cosh_sub_one ℓ, exp_neg_mul_cosh_sub_one t]
          have hsq : ((1 - Real.exp (-ℓ)) ^ 2 / 2) / ((1 - Real.exp (-t)) ^ 2 / 2) =
              ((1 - Real.exp (-ℓ)) / (1 - Real.exp (-t))) ^ 2 := by
            have h1t : 1 - Real.exp (-t) ≠ 0 :=
              (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
            field_simp [h1t]
          rw [hsq, one_sub_exp_neg_div_eq ht_pos, mul_pow, ← Real.exp_nat_mul]
          dsimp only [M, R]
          congr 2; ring
        rw [← h1, ← hexp_mul]
        field_simp [(Real.exp_pos (-t)).ne', hc1_pos.ne']
      rw [hν_ratio, hM_alt]
      exact mul_le_mul_of_nonneg_left
        (cosh_sub_one_div_le_of_le_one ht_pos htℓ hρ_pos hρ_le) (Real.exp_pos _).le
    have hzt_pos : 0 < r * p_s t (.token c) + (1 - r) * pHat_s t (.token c) :=
      convex_combo_pos hat hbt hr
    exact hstep1.trans (mul_le_mul_of_nonneg_right hν_le_M hzt_pos.le)
  obtain ⟨hkl_le, his_le⟩ :=
    klTerm_and_bregmanIS_le_of_step hat hbt hal hbl hK_nn hdiff hlin
  have hinflow_le : remaskInflow S pM t (.token c) ≤
      Real.exp (ℓ - t) * remaskInflow S pM ℓ (.token c) := by
    rw [remaskInflow_token, remaskInflow_token, ← hρ_def]
    have hexp_t : Real.exp (-t) = Real.exp (ℓ - t) * Real.exp (-ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsinh_mono : Real.sinh (t * ρ) ≤ Real.sinh (ℓ * ρ) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right htℓ hρ_pos.le)
    rw [hexp_t]
    calc Real.exp (ℓ - t) * Real.exp (-ℓ) / (S : ℝ) * ρ * Real.sinh (t * ρ)
        = (Real.exp (ℓ - t) * Real.exp (-ℓ) / (S : ℝ) * ρ) * Real.sinh (t * ρ) := rfl
      _ ≤ (Real.exp (ℓ - t) * Real.exp (-ℓ) / (S : ℝ) * ρ) * Real.sinh (ℓ * ρ) :=
          mul_le_mul_of_nonneg_left hsinh_mono (by positivity)
      _ = Real.exp (ℓ - t) * (Real.exp (-ℓ) / (S : ℝ) * ρ * Real.sinh (ℓ * ρ)) := by ring
  have hinflow_ℓ_nn : 0 ≤ remaskInflow S pM ℓ (.token c) := by
    rw [remaskInflow_token, ← hρ_def]
    have hsh : 0 < Real.sinh (ℓ * ρ) := Real.sinh_pos_iff.mpr (mul_pos hℓ_pos hρ_pos)
    positivity
  have hkl_625 : klTerm (p_s t (.token c)) (pHat_s t (.token c)) ≤
      625 * klTerm (p_s ℓ (.token c)) (pHat_s ℓ (.token c)) :=
    hkl_le.trans (mul_le_mul_of_nonneg_right hKM (klTerm_nonneg hal.le hbl))
  have his_625 : remaskInflow S pM t (.token c) *
        bregmanIS (p_s t (.token c)) (pHat_s t (.token c)) ≤
      625 * (remaskInflow S pM ℓ (.token c) *
        bregmanIS (p_s ℓ (.token c)) (pHat_s ℓ (.token c))) := by
    calc remaskInflow S pM t (.token c) * bregmanIS (p_s t (.token c)) (pHat_s t (.token c))
        ≤ (Real.exp (ℓ - t) * remaskInflow S pM ℓ (.token c)) *
            ((K * M ^ 2) * bregmanIS (p_s ℓ (.token c)) (pHat_s ℓ (.token c))) :=
          mul_le_mul hinflow_le his_le (bregmanIS_nonneg hat hbt)
            (mul_nonneg (Real.exp_pos _).le hinflow_ℓ_nn)
      _ = (Real.exp (ℓ - t) * (K * M ^ 2)) *
            (remaskInflow S pM ℓ (.token c) *
              bregmanIS (p_s ℓ (.token c)) (pHat_s ℓ (.token c))) := by ring
      _ ≤ 625 * (remaskInflow S pM ℓ (.token c) *
            bregmanIS (p_s ℓ (.token c)) (pHat_s ℓ (.token c))) :=
          mul_le_mul_of_nonneg_right hKM2 (mul_nonneg hinflow_ℓ_nn (bregmanIS_nonneg hal hbl))
  linarith

/-- **Masking process ($p_M = 1$) Hadamard comparison (`appendix/proofs_main.tex`, line 562)**:
at the pure-masking boundary $p_M = 1$ (where $\nu(s, \mathrm{token}\, c) = 0$ and
$\mathcal{F}(s, \mathrm{token}\, c) = 0$), the inflow-weighted Itakura–Saito sum vanishes
identically for $s > 0$ and the KL divergence scales as $e^{-s} \mathrm{KL}(p_0 \| \widehat{p}_0)$,
yielding a comparison ratio $e^{\ell - t} \le 3 \le 625$. -/
theorem mask_hadamard_comparison (S : ℕ) {u t ℓ κ : ℝ}
    (hu : 0 < u) (hut : u ≤ t) (htℓ : t ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u)
    {p0 p0Hat : Fin S → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1)
    (hp0Hat_pos : ∀ c, 0 < p0Hat c) (hp0Hat_sum : ∑ c, p0Hat c = 1) :
    let p_s := fun s : ℝ ↦ estTimeCondProb (remaskTokenLift p0) (remaskNu S 1 s) s
    let pHat_s := fun s : ℝ ↦ estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S 1 s) s
    InformationTheory.discreteKLDiv (p_s t) (pHat_s t) +
        ∑ b : RemaskState S, remaskInflow S 1 t b * bregmanIS (p_s t b) (pHat_s t b) ≤
      625 * (InformationTheory.discreteKLDiv (p_s ℓ) (pHat_s ℓ) +
        ∑ b : RemaskState S, remaskInflow S 1 ℓ b * bregmanIS (p_s ℓ b) (pHat_s ℓ b)) := by
  intro p_s pHat_s
  have ht_pos : 0 < t := lt_of_lt_of_le hu hut
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le ht_pos htℓ
  have hKL_eq : ∀ {s : ℝ}, 0 < s →
      InformationTheory.discreteKLDiv (p_s s) (pHat_s s) =
        Real.exp (-s) * InformationTheory.discreteKLDiv p0 p0Hat := by
    intro s hs
    obtain ⟨hnu_tok, hnu_rem, hnu_msk⟩ := remaskNu_of_pM_eq_one S hs.ne'
    have h1s : 1 - Real.exp (-s) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
      sum_remaskState]
    have hrem : p_s s .remask = 0 := by
      dsimp only [p_s]; rw [estTimeCondProb_apply, remaskTokenLift_remask, hnu_rem]; ring
    have hmsk_p : p_s s .mask = 1 - Real.exp (-s) := by
      dsimp only [p_s]; rw [estTimeCondProb_apply, remaskTokenLift_mask, hnu_msk]; ring
    have hmsk_q : pHat_s s .mask = 1 - Real.exp (-s) := by
      dsimp only [pHat_s]; rw [estTimeCondProb_apply, remaskTokenLift_mask, hnu_msk]; ring
    change (∑ a : Fin S, p_s s (.token a) * Real.log (p_s s (.token a) / pHat_s s (.token a))) +
      p_s s .remask * Real.log (p_s s .remask / pHat_s s .remask) +
      p_s s .mask * Real.log (p_s s .mask / pHat_s s .mask) = _
    rw [hrem, zero_mul, hmsk_p, hmsk_q, div_self h1s, Real.log_one, mul_zero,
      add_zero, add_zero, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    dsimp only [p_s, pHat_s]
    rw [estTimeCondProb_apply, estTimeCondProb_apply, remaskTokenLift_token, remaskTokenLift_token,
      hnu_tok c, zero_mul, add_zero, add_zero, mul_div_mul_right _ _ (Real.exp_pos (-s)).ne']
    ring
  have hIS_zero : ∀ {s : ℝ}, 0 < s →
      ∑ b : RemaskState S, remaskInflow S 1 s b * bregmanIS (p_s s b) (pHat_s s b) = 0 := by
    intro s hs
    obtain ⟨_, _, hnu_msk⟩ := remaskNu_of_pM_eq_one S hs.ne'
    have h1s : 1 - Real.exp (-s) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    rw [sum_remaskState]
    have htok : ∀ c : Fin S, remaskInflow S 1 s (.token c) = 0 := fun c ↦ by
      simp [remaskInflow_token]
    have hrem : remaskInflow S 1 s .remask = 0 := by simp [remaskInflow_remask]
    have hmsk_p : p_s s .mask = 1 - Real.exp (-s) := by
      dsimp only [p_s]; rw [estTimeCondProb_apply, remaskTokenLift_mask, hnu_msk]; ring
    have hmsk_q : pHat_s s .mask = 1 - Real.exp (-s) := by
      dsimp only [pHat_s]; rw [estTimeCondProb_apply, remaskTokenLift_mask, hnu_msk]; ring
    simp_rw [htok, zero_mul, sum_const_zero, hrem, zero_mul, hmsk_p, hmsk_q,
      bregmanIS_self h1s, mul_zero, add_zero]
  rw [hKL_eq ht_pos, hKL_eq hℓ_pos, hIS_zero ht_pos, hIS_zero hℓ_pos, add_zero, add_zero]
  obtain ⟨hexp_le, _⟩ := exp_step_and_ratio_bounds hu hut hκ0 hκ1 hstep
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p0 p0Hat :=
    InformationTheory.discreteKLDiv_nonneg hp0_nn (fun c ↦ (hp0Hat_pos c).le) hp0_sum hp0Hat_sum
      (fun c hc ↦ absurd hc (hp0Hat_pos c).ne')
  have hexp_t : Real.exp (-t) = Real.exp (ℓ - t) * Real.exp (-ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_t]
  have hle3 : Real.exp (ℓ - t) ≤ 625 := hexp_le.trans (by norm_num)
  calc Real.exp (ℓ - t) * Real.exp (-ℓ) * InformationTheory.discreteKLDiv p0 p0Hat
      = Real.exp (ℓ - t) * (Real.exp (-ℓ) * InformationTheory.discreteKLDiv p0 p0Hat) := by ring
    _ ≤ 625 * (Real.exp (-ℓ) * InformationTheory.discreteKLDiv p0 p0Hat) :=
        mul_le_mul_of_nonneg_right hle3 (mul_nonneg (Real.exp_pos _).le hkl_nn)

end RemaskComparison

end Papers.arxiv_2608_23554
