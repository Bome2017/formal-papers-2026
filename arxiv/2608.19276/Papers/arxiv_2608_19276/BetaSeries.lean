module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19276.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Beta
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Beta-Integral Series Expansions and ${}_5F_4$ Evaluation

This module establishes the analytic Beta-series foundations for `arXiv:2608.19276v1` under
standard Lean axioms:

* Uniform bounds on $x^p (1 - x)^q$ over $[0, 1]$ with sharp upper bound
  $(\mathrm{criticalThreshold}\ p\ q)^{-1}$;
* Natural-number Beta factorial evaluation via `TauCeti.integral_rpow_mul_one_sub_rpow`;
* Interval integrability and term-by-term Beta series expansion of `baseIntegral p q z`
  for $|z| < \mathrm{criticalThreshold}\ p\ q$;
* Reciprocal central binomial series and ${}_5F_4$ evaluation of `quarticIntegral z`
  for $|z| < 256 / 27$;
* The exact integer factor identity relating the $(1 - x)^{-1}$ and $x^{-1}$ weights, and the
  symmetric weight evaluation for $x(1 - x)$.

## Main declarations

* `baseMonomial_bounds`, `abs_mul_baseMonomial_le`, `abs_mul_baseMonomial_lt_one`
* `integral_pow_mul_one_sub_pow`
* `intervalIntegrable_baseIntegrand`, `hasSum_baseSeriesTerm`, `summable_baseSeriesTerm`,
  `baseIntegral_eq_tsum`
* `quarticIntegral_eq_neg_tsum_choose`, `quarticIntegral_eq_hypergeom5F4`
* `intervalIntegrable_log_one_sub_div_one_sub`, `exact_integer_factor_integral`
* `intervalIntegrable_symmetric_weight`, `symmetric_weight_baseIntegral`,
  `intervalIntegrable_symmetric_weight_quartic`, `symmetric_weight_quarticIntegral`

## Source correspondence

* Section 1: equations `eq:series`, `eq:5F4` (`main.tex:53-74`)
* Section 3 (`sec:proof`): Lemma `lem:factor`, equation `eq:sym-weight` (`main.tex:170-197`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open MeasureTheory
open scoped Nat

section UniformBounds

/-- Uniform nonnegativity and upper bound on $x^p (1 - x)^q$ for $x \in [0, 1]$ and
$p, q \ge 1$. -/
theorem baseMonomial_bounds {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x ^ p * (1 - x) ^ q ∧ x ^ p * (1 - x) ^ q ≤ (criticalThreshold p q)⁻¹ := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  refine ⟨mul_nonneg (pow_nonneg hx0 p) (pow_nonneg hx1 q), ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let s : ℝ := (p : ℝ) + (q : ℝ)
  have hs0 : 0 < s := add_pos hp0 hq0
  let w : Fin 2 → ℝ := ![(p : ℝ) / s, (q : ℝ) / s]
  let y : Fin 2 → ℝ := ![s * x / (p : ℝ), s * (1 - x) / (q : ℝ)]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> dsimp [w] <;> positivity
  have hw' : ∑ i : Fin 2, w i = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    rw [← add_div, div_self hs0.ne']
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ y i := fun i _ ↦ by
    fin_cases i <;> dsimp [y] <;> positivity
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w y hw hw' hy
  have hrhs : ∑ i : Fin 2, w i * y i = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w, y]
    field_simp
    ring
  have hlhs : ∏ i : Fin 2, y i ^ w i =
      (s * x / (p : ℝ)) ^ ((p : ℝ) / s) * (s * (1 - x) / (q : ℝ)) ^ ((q : ℝ) / s) := by
    simp [Fin.prod_univ_two, w, y]
  rw [hrhs, hlhs] at hgm
  have hpow :
      ((s * x / (p : ℝ)) ^ ((p : ℝ) / s) *
        (s * (1 - x) / (q : ℝ)) ^ ((q : ℝ) / s)) ^ (p + q) ≤ 1 := by
    have hnonneg : 0 ≤ (s * x / (p : ℝ)) ^ ((p : ℝ) / s) *
        (s * (1 - x) / (q : ℝ)) ^ ((q : ℝ) / s) := by positivity
    simpa only [one_pow] using pow_le_pow_left₀ hnonneg hgm (p + q)
  have hy0 : 0 ≤ s * x / (p : ℝ) := by positivity
  have hy1 : 0 ≤ s * (1 - x) / (q : ℝ) := by positivity
  have hs_cast : ((p + q : ℕ) : ℝ) = s := by push_cast; rfl
  have hexp0 : ((s * x / (p : ℝ)) ^ ((p : ℝ) / s)) ^ (p + q) = (s * x / (p : ℝ)) ^ p := by
    rw [← Real.rpow_natCast _ (p + q), ← Real.rpow_mul hy0, hs_cast,
      div_mul_cancel₀ _ hs0.ne', Real.rpow_natCast]
  have hexp1 : ((s * (1 - x) / (q : ℝ)) ^ ((q : ℝ) / s)) ^ (p + q) =
      (s * (1 - x) / (q : ℝ)) ^ q := by
    rw [← Real.rpow_natCast _ (p + q), ← Real.rpow_mul hy1, hs_cast,
      div_mul_cancel₀ _ hs0.ne', Real.rpow_natCast]
  rw [mul_pow, hexp0, hexp1] at hpow
  have hprod :
      (s * x / (p : ℝ)) ^ p * (s * (1 - x) / (q : ℝ)) ^ q =
        criticalThreshold p q * (x ^ p * (1 - x) ^ q) := by
    rw [criticalThreshold_def]
    simp only [s, div_pow, mul_pow, pow_add]
    have hp_pow : (p : ℝ) ^ p ≠ 0 := pow_ne_zero p hp0.ne'
    have hq_pow : (q : ℝ) ^ q ≠ 0 := pow_ne_zero q hq0.ne'
    field_simp [hp_pow, hq_pow]
  rw [hprod] at hpow
  have hct : 0 < criticalThreshold p q := criticalThreshold_pos hp hq
  rw [← one_div, le_div_iff₀ hct]
  linarith

/-- The monomial $x^p (1 - x)^q$ attains $(\mathrm{criticalThreshold}\ p\ q)^{-1}$ at
$x_0 = p / (p + q) \in [0, 1]$ for $p, q \ge 1$. -/
theorem baseMonomial_eq_inv_criticalThreshold {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let x₀ : ℝ := (p : ℝ) / ((p : ℝ) + (q : ℝ))
    x₀ ∈ Set.Icc (0 : ℝ) 1 ∧ x₀ ^ p * (1 - x₀) ^ q = (criticalThreshold p q)⁻¹ := by
  intro x₀
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) < (p : ℝ) + (q : ℝ) := add_pos hp0 hq0
  refine ⟨⟨div_nonneg hp0.le hs0.le, (div_le_one hs0).mpr (le_add_of_nonneg_right hq0.le)⟩, ?_⟩
  have h1x : 1 - x₀ = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    dsimp only [x₀]
    rw [one_sub_div hs0.ne', add_sub_cancel_left]
  rw [h1x]
  dsimp only [x₀]
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, criticalThreshold_def, inv_div]

/-- The value $(\mathrm{criticalThreshold}\ p\ q)^{-1}$ is the maximum of $x^p (1 - x)^q$ on
$[0, 1]$ for $p, q \ge 1$. -/
theorem isGreatest_baseMonomial_Icc {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsGreatest ((fun x : ℝ ↦ x ^ p * (1 - x) ^ q) '' Set.Icc 0 1)
      (criticalThreshold p q)⁻¹ := by
  have hx₀ := baseMonomial_eq_inv_criticalThreshold hp hq
  dsimp only at hx₀
  refine ⟨⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)), hx₀.1, hx₀.2⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (baseMonomial_bounds hp hq hx).2

/-- Uniform bound $|z x^p (1 - x)^q| \le |z| / z_c$ for $x \in [0, 1]$ and $p, q \ge 1$. -/
theorem abs_mul_baseMonomial_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (z : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |z * x ^ p * (1 - x) ^ q| ≤ |z| / criticalThreshold p q := by
  have hb := baseMonomial_bounds hp hq hx
  calc
    |z * x ^ p * (1 - x) ^ q|
      = |z| * |x ^ p * (1 - x) ^ q| := by rw [mul_assoc, abs_mul]
    _ = |z| * (x ^ p * (1 - x) ^ q) := by rw [abs_of_nonneg hb.1]
    _ ≤ |z| * (criticalThreshold p q)⁻¹ :=
        mul_le_mul_of_nonneg_left hb.2 (abs_nonneg z)
    _ = |z| / criticalThreshold p q := (div_eq_mul_inv _ _).symm

/-- Strict bound $|z x^p (1 - x)^q| < 1$ on $[0, 1]$ whenever $|z| < z_c$ and $p, q \ge 1$. -/
theorem abs_mul_baseMonomial_lt_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z x : ℝ}
    (hz : |z| < criticalThreshold p q) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |z * x ^ p * (1 - x) ^ q| < 1 := by
  have hct : 0 < criticalThreshold p q := criticalThreshold_pos hp hq
  calc
    |z * x ^ p * (1 - x) ^ q|
      ≤ |z| / criticalThreshold p q := abs_mul_baseMonomial_le hp hq z hx
    _ < criticalThreshold p q / criticalThreshold p q := div_lt_div_of_pos_right hz hct
    _ = 1 := div_self hct.ne'

private theorem abs_log_one_sub_le {u r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : |u| ≤ r) :
    |Real.log (1 - u)| ≤ |u| / (1 - r) := by
  have hur : u ≤ r := (abs_le.mp hu).2
  have hru : -r ≤ u := (abs_le.mp hu).1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1u : 0 < 1 - u := by linarith
  by_cases hu0 : 0 ≤ u
  · have hlog : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
    have hinv : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    rw [abs_of_nonpos hlog, abs_of_nonneg hu0]
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      rw [inv_eq_one_div, div_sub_one h1u.ne']
      ring
    rw [heq] at hinv
    exact hinv.trans (div_le_div_of_nonneg_left hu0 h1r (by linarith))
  · have hu_lt : u < 0 := lt_of_not_ge hu0
    have hlog : 0 ≤ Real.log (1 - u) := Real.log_nonneg (by linarith)
    have hsub : Real.log (1 - u) ≤ (1 - u) - 1 := Real.log_le_sub_one_of_pos h1u
    rw [abs_of_nonneg hlog]
    have habs : |u| = -u := abs_of_neg hu_lt
    have hle1 : |u| ≤ |u| / (1 - r) := by
      rw [le_div_iff₀ h1r]
      nlinarith [abs_nonneg u]
    linarith

end UniformBounds

section BetaFactorial

/-- Euler's Beta integral at natural-number parameters $a, b \ge 1$ in factorial form. -/
theorem integral_pow_mul_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      ((a - 1)! * (b - 1)! : ℝ) / ((a + b - 1)! : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have ha_cast : (a : ℝ) - 1 = ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  have hb_cast : (b : ℝ) - 1 = ((b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb, Nat.cast_one]
  have hcongr :
      ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
        ∫ x in (0 : ℝ)..1, x ^ ((a : ℝ) - 1) * (1 - x) ^ ((b : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [ha_cast, hb_cast, Real.rpow_natCast, Real.rpow_natCast]
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow ha0 hb0, ProbabilityTheory.beta]
  have ha_succ : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by linarith
  have hb_succ : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by linarith
  have hab1 : 1 ≤ a + b := by omega
  have hab_succ : (a : ℝ) + (b : ℝ) = ((a + b - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hab1, Nat.cast_add, Nat.cast_one]
    ring
  rw [hab_succ, ha_succ, hb_succ, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

end BetaFactorial

section BetaSeriesExpansion

private theorem baseIntegrand_norm_bound {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z x : ℝ}
    (hz : |z| < criticalThreshold p q) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ‖Real.log (1 - z * x ^ p * (1 - x) ^ q) / x‖ ≤
      |z| / (1 - |z| / criticalThreshold p q) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  have hct : 0 < criticalThreshold p q := criticalThreshold_pos hp hq
  let r : ℝ := |z| / criticalThreshold p q
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg z) hct.le
  have hr1 : r < 1 := (div_lt_one hct).mpr hz
  have hu : |z * x ^ p * (1 - x) ^ q| ≤ r := abs_mul_baseMonomial_le hp hq z hxIcc
  have hlog : |Real.log (1 - z * x ^ p * (1 - x) ^ q)| ≤
      |z * x ^ p * (1 - x) ^ q| / (1 - r) :=
    abs_log_one_sub_le hr0 hr1 hu
  have hxp : x ^ p ≤ x := by
    have hpow : x ^ (p - 1) ≤ 1 := pow_le_one₀ hx0.le hx1
    calc
      x ^ p = x * x ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hpow hx0.le
      _ = x := mul_one x
  have h1xq : (1 - x) ^ q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)
  have hu_le : |z * x ^ p * (1 - x) ^ q| ≤ |z| * x := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le p)
      (pow_nonneg (sub_nonneg.mpr hx1) q))]
    calc
      |z| * (x ^ p * (1 - x) ^ q) ≤ |z| * (x * 1) := by gcongr
      _ = |z| * x := by rw [mul_one]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0]
  calc
    |Real.log (1 - z * x ^ p * (1 - x) ^ q)| / x
      ≤ (|z * x ^ p * (1 - x) ^ q| / (1 - r)) / x :=
        div_le_div_of_nonneg_right hlog hx0.le
    _ ≤ ((|z| * x) / (1 - r)) / x := by
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hu_le (sub_pos.mpr hr1).le) hx0.le
    _ = |z| / (1 - r) := by
        rw [div_div, mul_comm (1 - r) x, ← div_div, mul_div_cancel_right₀ _ hx0.ne']

/-- Interval integrability of $\ln(1 - z x^p (1 - x)^q) / x$ on $[0, 1]$ for
$|z| < \mathrm{criticalThreshold}\ p\ q$ and $p, q \ge 1$. -/
theorem intervalIntegrable_baseIntegrand {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x ^ p * (1 - x) ^ q) / x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (|z| / (1 - |z| / criticalThreshold p q)) ?_
  · have hm : Measurable (fun x : ℝ ↦ Real.log (1 - z * x ^ p * (1 - x) ^ q) / x) :=
      (Real.measurable_log.comp (by fun_prop)).div measurable_id
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact baseIntegrand_norm_bound hp hq hz hx

private noncomputable def betaSeriesIntegrand (p q : ℕ) (z : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else -(z ^ n * x ^ (p * n - 1) * (1 - x) ^ (q * n) / (n : ℝ))

private theorem betaSeriesIntegrand_integrable {p q : ℕ} (z : ℝ) (n : ℕ) :
    Integrable (betaSeriesIntegrand p q z n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  by_cases hn : n = 0
  · have h0 : betaSeriesIntegrand p q z n = 0 := by
      ext x
      simp [betaSeriesIntegrand, hn]
    rw [h0]
    exact integrable_zero _ _ _
  · have heq : betaSeriesIntegrand p q z n = fun x : ℝ ↦
        -(z ^ n * x ^ (p * n - 1) * (1 - x) ^ (q * n) / (n : ℝ)) := by
      ext x
      simp [betaSeriesIntegrand, hn]
    have hcont : Continuous (betaSeriesIntegrand p q z n) := by
      rw [heq]
      fun_prop
    exact hcont.integrableOn_Ioc

private theorem betaSeriesIntegrand_integral_eq {p q : ℕ} (hp : 1 ≤ p) (z : ℝ) (n : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, betaSeriesIntegrand p q z n x = baseSeriesTerm p q z n := by
  rcases n with _ | k
  · simp [betaSeriesIntegrand]
  · have hstep :
        (fun x : ℝ ↦ betaSeriesIntegrand p q z (k + 1) x) =
          fun x : ℝ ↦ -(z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
            (x ^ (p * (k + 1) - 1) * (1 - x) ^ (q * (k + 1))) := by
      ext x
      simp only [betaSeriesIntegrand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      ring
    rw [← intervalIntegral.integral_of_le zero_le_one, hstep, intervalIntegral.integral_const_mul]
    have ha : 1 ≤ p * (k + 1) := Nat.mul_pos hp (Nat.succ_pos k)
    have hb : 1 ≤ q * (k + 1) + 1 := Nat.le_add_left 1 _
    have hbeta := integral_pow_mul_one_sub_pow ha hb
    have hsub : q * (k + 1) + 1 - 1 = q * (k + 1) := by omega
    have hadd : p * (k + 1) + (q * (k + 1) + 1) - 1 = (p + q) * (k + 1) := by
      rw [add_mul]
      omega
    rw [hsub, hadd] at hbeta
    rw [hbeta, baseSeriesTerm_succ]
    ring

private theorem betaSeriesIntegrand_norm_summable {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    Summable (fun n : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖betaSeriesIntegrand p q z n x‖) := by
  have hct : 0 < criticalThreshold p q := criticalThreshold_pos hp hq
  let r : ℝ := |z| / criticalThreshold p q
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg z) hct.le
  have hr1 : r < 1 := (div_lt_one hct).mpr hz
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else |z| * r ^ (n - 1)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ |z| * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left |z|
    simpa [bound] using hgeom
  refine hbound_sum.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) ?_
  intro n
  rcases n with _ | k
  · simp [betaSeriesIntegrand, bound]
  · have hpoint : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖betaSeriesIntegrand p q z (k + 1) x‖ ≤ |z| * r ^ k := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
      have hm := baseMonomial_bounds hp hq hxIcc
      have hdiv1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.succ_pos k
      have hpow_le : x ^ (p * (k + 1) - 1) * (1 - x) ^ (q * (k + 1)) ≤
          (x ^ p * (1 - x) ^ q) ^ k := by
        have hpeq : p * (k + 1) - 1 = p * k + (p - 1) := by
          rw [mul_add, mul_one]
          omega
        have hqeq : q * (k + 1) = q * k + q := by rw [mul_add, mul_one]
        rw [hpeq, hqeq, pow_add, pow_add, mul_pow]
        have hrem : x ^ (p - 1) * (1 - x) ^ q ≤ 1 := by
          have h1 : x ^ (p - 1) ≤ 1 := pow_le_one₀ hx0 hx.2
          have h2 : (1 - x) ^ q ≤ 1 := pow_le_one₀ hx1 (by linarith [hx.1])
          calc
            x ^ (p - 1) * (1 - x) ^ q ≤ 1 * 1 :=
              mul_le_mul h1 h2 (pow_nonneg hx1 q) zero_le_one
            _ = 1 := mul_one 1
        calc
          x ^ (p * k) * x ^ (p - 1) * ((1 - x) ^ (q * k) * (1 - x) ^ q)
            = ((x ^ p) ^ k * ((1 - x) ^ q) ^ k) * (x ^ (p - 1) * (1 - x) ^ q) := by
                rw [pow_mul, pow_mul]; ring
          _ ≤ ((x ^ p) ^ k * ((1 - x) ^ q) ^ k) * 1 :=
              mul_le_mul_of_nonneg_left hrem
                (mul_nonneg (pow_nonneg (pow_nonneg hx0 p) k)
                  (pow_nonneg (pow_nonneg hx1 q) k))
          _ = (x ^ p) ^ k * ((1 - x) ^ q) ^ k := mul_one _
      have hmono_k : (x ^ p * (1 - x) ^ q) ^ k ≤ ((criticalThreshold p q)⁻¹) ^ k :=
        pow_le_pow_left₀ hm.1 hm.2 k
      simp only [betaSeriesIntegrand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_pow]
      rw [abs_of_nonneg hx0, abs_of_nonneg hx1,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      calc
        |z| ^ (k + 1) * x ^ (p * (k + 1) - 1) * (1 - x) ^ (q * (k + 1)) / ((k + 1 : ℕ) : ℝ)
          = |z| * (|z| ^ k * (x ^ (p * (k + 1) - 1) * (1 - x) ^ (q * (k + 1)))) *
              (1 / ((k + 1 : ℕ) : ℝ)) := by rw [pow_succ']; ring
        _ ≤ |z| * (|z| ^ k * ((criticalThreshold p q)⁻¹) ^ k) * 1 := by
            have hinner : x ^ (p * (k + 1) - 1) * (1 - x) ^ (q * (k + 1)) ≤
                ((criticalThreshold p q)⁻¹) ^ k := hpow_le.trans hmono_k
            refine mul_le_mul ?_ hdiv1 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinner (pow_nonneg (abs_nonneg z) k)) (abs_nonneg z)
        _ = |z| * r ^ k := by
            rw [mul_one, ← mul_pow, ← div_eq_mul_inv]
    have hconst : ∫ _x in Set.Ioc (0 : ℝ) 1, (|z| * r ^ k : ℝ) = |z| * r ^ k := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    calc
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖betaSeriesIntegrand p q z (k + 1) x‖
        ≤ ∫ _x in Set.Ioc (0 : ℝ) 1, (|z| * r ^ k : ℝ) := by
          refine setIntegral_mono_on (betaSeriesIntegrand_integrable z (k + 1)).norm
            (integrableOn_const (by simp)) measurableSet_Ioc hpoint
      _ = |z| * r ^ k := hconst
      _ = bound (k + 1) := by simp [bound]

private theorem betaSeriesIntegrand_tsum_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z x : ℝ}
    (hz : |z| < criticalThreshold p q) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (∑' n : ℕ, betaSeriesIntegrand p q z n x) =
      Real.log (1 - z * x ^ p * (1 - x) ^ q) / x := by
  by_cases hx1 : x = 1
  · subst hx1
    have hq0 : q ≠ 0 := by omega
    have h0 : ∀ n : ℕ, betaSeriesIntegrand p q z n 1 = 0 := fun n ↦ by
      rcases n with _ | k
      · simp [betaSeriesIntegrand]
      · have hqk : q * (k + 1) ≠ 0 := Nat.mul_ne_zero hq0 (Nat.succ_ne_zero k)
        simp [betaSeriesIntegrand, hqk]
    simp [h0, zero_pow hq0]
  · have hx0 : 0 < x := hx.1
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx.2⟩
    let u : ℝ := z * x ^ p * (1 - x) ^ q
    have hu : |u| < 1 := abs_mul_baseMonomial_lt_one hp hq hz hxIcc
    have hsum_u : HasSum (fun n : ℕ ↦ u ^ n / (n : ℝ)) (-Real.log (1 - u)) :=
      Real.hasSum_pow_div_natCast hu
    have hsum_div : HasSum (fun n : ℕ ↦ -(u ^ n / (n : ℝ)) / x) (Real.log (1 - u) / x) := by
      simpa using (hsum_u.neg.div_const x)
    have hterm : (fun n : ℕ ↦ -(u ^ n / (n : ℝ)) / x) =
        fun n ↦ betaSeriesIntegrand p q z n x := by
      ext n
      rcases n with _ | k
      · simp [betaSeriesIntegrand]
      · have hpk : 1 ≤ p * (k + 1) := Nat.mul_pos hp (Nat.succ_pos k)
        have hxp_eq : x ^ (p * (k + 1)) / x = x ^ (p * (k + 1) - 1) := by
          conv_lhs => rw [show p * (k + 1) = (p * (k + 1) - 1) + 1 by omega, pow_succ]
          exact mul_div_cancel_right₀ _ hx0.ne'
        have hsimp : -(u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / x =
            -(z ^ (k + 1) * (x ^ (p * (k + 1)) / x) *
              (1 - x) ^ (q * (k + 1)) / ((k + 1 : ℕ) : ℝ)) := by
          simp only [u, mul_pow, ← pow_mul]
          ring
        rw [hsimp, hxp_eq]
        simp [betaSeriesIntegrand]
    rw [hterm] at hsum_div
    exact hsum_div.tsum_eq

/-- Power-series convergence `HasSum` for `baseIntegral p q z` when
$|z| < \mathrm{criticalThreshold}\ p\ q$ and $p, q \ge 1$. -/
theorem hasSum_baseSeriesTerm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    HasSum (baseSeriesTerm p q z) (baseIntegral p q z) := by
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun n ↦ betaSeriesIntegrand_integrable z n) (betaSeriesIntegrand_norm_summable hp hq hz)
  have hlhs : (fun n ↦ ∫ x in Set.Ioc (0 : ℝ) 1, betaSeriesIntegrand p q z n x) =
      baseSeriesTerm p q z := funext fun n ↦ betaSeriesIntegrand_integral_eq hp z n
  have hrhs : ∫ x in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, betaSeriesIntegrand p q z n x =
      baseIntegral p q z := by
    rw [baseIntegral_def, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc
      fun x hx ↦ betaSeriesIntegrand_tsum_eq hp hq hz hx
  rwa [hlhs, hrhs] at hsum

/-- Summability of `baseSeriesTerm p q z` for $|z| < \mathrm{criticalThreshold}\ p\ q$
and $p, q \ge 1$. -/
theorem summable_baseSeriesTerm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    Summable (baseSeriesTerm p q z) :=
  (hasSum_baseSeriesTerm hp hq hz).summable

/-- Series representation of `baseIntegral p q z` for $|z| < \mathrm{criticalThreshold}\ p\ q$
and $p, q \ge 1$. -/
theorem baseIntegral_eq_tsum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    baseIntegral p q z = ∑' n : ℕ, baseSeriesTerm p q z n :=
  (hasSum_baseSeriesTerm hp hq hz).tsum_eq.symm

/-- Series representation of `baseIntegral p q z` indexed over $n \ge 1$ for
$|z| < \mathrm{criticalThreshold}\ p\ q$ and $p, q \ge 1$. -/
theorem baseIntegral_eq_neg_tsum_succ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    baseIntegral p q z =
      -∑' n : ℕ,
        ((((p * (n + 1) - 1).factorial : ℝ) * ((q * (n + 1)).factorial : ℝ)) /
          (((p + q) * (n + 1)).factorial : ℝ)) * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hhas := hasSum_baseSeriesTerm hp hq hz
  have hhas_shift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, baseSeriesTerm_zero, sub_zero] at hhas_shift
  have hneg := hhas_shift.neg
  have hterm :
      (fun n : ℕ ↦ -baseSeriesTerm p q z (n + 1)) =
        fun n : ℕ ↦
          ((((p * (n + 1) - 1).factorial : ℝ) * ((q * (n + 1)).factorial : ℝ)) /
            (((p + q) * (n + 1)).factorial : ℝ)) * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    ext n
    rw [baseSeriesTerm_succ, neg_mul, neg_neg]
  rw [hterm] at hneg
  linarith [hneg.tsum_eq]

end BetaSeriesExpansion

section QuarticAnd5F4

private theorem baseSeriesTerm_one_three_succ (z : ℝ) (n : ℕ) :
    baseSeriesTerm 1 3 z (n + 1) =
      -(z ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))) := by
  rw [baseSeriesTerm_succ]
  have hm : 1 * (n + 1) - 1 = n := by omega
  have hsub : 4 * (n + 1) - (n + 1) = 3 * (n + 1) := by omega
  have hcho := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 4 * (n + 1) by omega)
  rw [hsub] at hcho
  have hcho_pos : (0 : ℝ) < (Nat.choose (4 * (n + 1)) (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n + 1 ≤ 4 * (n + 1) by omega)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hfac_n : ((n + 1)! : ℝ) = (n + 1 : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h4fac : ((4 * (n + 1))! : ℝ) =
      (Nat.choose (4 * (n + 1)) (n + 1) : ℝ) * ((n + 1)! : ℝ) * ((3 * (n + 1))! : ℝ) := by
    exact_mod_cast hcho.symm
  rw [hm]
  change -(((n ! : ℝ) * ((3 * (n + 1))! : ℝ)) / (((1 + 3) * (n + 1))! : ℝ)) *
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
    -(z ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ)))
  rw [show (1 + 3) * (n + 1) = 4 * (n + 1) by omega, h4fac, hfac_n]
  push_cast
  have h3fac_pos : ((3 * (n + 1))! : ℝ) ≠ 0 := by positivity
  have hnfac_pos : (n ! : ℝ) ≠ 0 := by positivity
  field_simp [hcho_pos.ne', hn_pos.ne', h3fac_pos, hnfac_pos]

/-- Reciprocal central binomial series evaluation of `quarticIntegral z` for
$|z| < 256 / 27$. -/
theorem quarticIntegral_eq_neg_tsum_choose {z : ℝ} (hz : |z| < 256 / 27) :
    quarticIntegral z =
      -∑' n : ℕ, z ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ)) := by
  have hz' : |z| < criticalThreshold 1 3 := by rwa [criticalThreshold_one_three]
  have hhas := hasSum_baseSeriesTerm (p := 1) (q := 3) le_rfl (by omega) hz'
  have hhas_shift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, baseSeriesTerm_zero, sub_zero,
    ← quarticIntegral_def] at hhas_shift
  have hneg := hhas_shift.neg
  have hterm : (fun n : ℕ ↦ -baseSeriesTerm 1 3 z (n + 1)) =
      fun n : ℕ ↦ z ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ)) :=
    funext fun n ↦ by rw [baseSeriesTerm_one_three_succ, neg_neg]
  rw [hterm] at hneg
  linarith [hneg.tsum_eq]

private theorem generalizedCoeff_5F4_eq (z : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3]
      ![(5 / 4 : ℝ), 3 / 2, 7 / 4, 2] (27 * z / 256) k =
      4 * (((k ! : ℝ) * ((3 * (k + 1))! : ℝ)) /
        ((k + 1 : ℝ) * ((4 * (k + 1))! : ℝ))) * z ^ k := by
  let a : Fin 5 → ℝ := ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3]
  let b : Fin 4 → ℝ := ![(5 / 4 : ℝ), 3 / 2, 7 / 4, 2]
  change Hypergeometric.generalizedCoeff a b (27 * z / 256) k = _
  induction k with
  | zero =>
    rw [Hypergeometric.generalizedCoeff_zero]
    norm_num [Nat.factorial]
  | succ k ih =>
    have hfac_ne : (((k + 1).factorial : ℝ)) ≠ 0 := by positivity
    have hb_ne : ∀ j : Fin 4, (ascPochhammer ℝ (k + 1)).eval (b j) ≠ 0 := fun j ↦ by
      have hbj : 0 < b j := by fin_cases j <;> norm_num [b]
      exact (ascPochhammer_pos (k + 1) (b j) hbj).ne'
    rw [Hypergeometric.generalizedCoeff_succ a b (27 * z / 256) k hfac_ne hb_ne, ih]
    have hprod_a : (∏ i : Fin 5, (a i + (k : ℝ))) =
        ((k : ℝ) + 1) ^ 3 * ((k : ℝ) + 4 / 3) * ((k : ℝ) + 5 / 3) := by
      simp only [Fin.prod_univ_five, a, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hprod_b : (∏ j : Fin 4, (b j + (k : ℝ))) =
        ((k : ℝ) + 5 / 4) * ((k : ℝ) + 3 / 2) * ((k : ℝ) + 7 / 4) * ((k : ℝ) + 2) := by
      simp only [Fin.prod_univ_four, b, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hfac_k : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_3 : ((3 * (k + 1 + 1))! : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * (3 * (k : ℝ) + 4) * ((3 * (k + 1))! : ℝ) := by
      have h3 : 3 * (k + 1 + 1) = 3 * (k + 1) + 3 := by omega
      rw [h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hfac_4 : ((4 * (k + 1 + 1))! : ℝ) =
        (4 * (k : ℝ) + 8) * (4 * (k : ℝ) + 7) * (4 * (k : ℝ) + 6) * (4 * (k : ℝ) + 5) *
          ((4 * (k + 1))! : ℝ) := by
      have h4 : 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by omega
      rw [h4, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hprod_a, hprod_b, hfac_k, hfac_3, hfac_4, pow_succ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h4fac_pos : ((4 * (k + 1))! : ℝ) ≠ 0 := by positivity
    have hb1 : (k : ℝ) + 5 / 4 ≠ 0 := by positivity
    have hb2 : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
    have hb3 : (k : ℝ) + 7 / 4 ≠ 0 := by positivity
    have hd1 : 4 * (k : ℝ) + 8 ≠ 0 := by positivity
    have hd2 : 4 * (k : ℝ) + 7 ≠ 0 := by positivity
    have hd3 : 4 * (k : ℝ) + 6 ≠ 0 := by positivity
    have hd4 : 4 * (k : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hk1, hk2, h4fac_pos, hb1, hb2, hb3, hd1, hd2, hd3, hd4]
    ring

/-- Evaluation of `quarticIntegral z` as a ${}_5F_4$ hypergeometric series for
$|z| < 256 / 27$. -/
theorem quarticIntegral_eq_hypergeom5F4 {z : ℝ} (hz : |z| < 256 / 27) :
    quarticIntegral z = hypergeom5F4 z := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  have hz' : |z| < criticalThreshold 1 3 := by rwa [criticalThreshold_one_three]
  have hhas := hasSum_baseSeriesTerm (p := 1) (q := 3) le_rfl (by omega) hz'
  have hhas_shift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, baseSeriesTerm_zero, sub_zero,
    ← quarticIntegral_def] at hhas_shift
  have hterm : (fun k : ℕ ↦ baseSeriesTerm 1 3 z (k + 1)) = fun k : ℕ ↦
      -(z / 4) * Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3]
        ![(5 / 4 : ℝ), 3 / 2, 7 / 4, 2] (27 * z / 256) k := funext fun k ↦ by
    rw [generalizedCoeff_5F4_eq, baseSeriesTerm_succ]
    have hm : 1 * (k + 1) - 1 = k := by omega
    rw [hm, show (1 + 3) * (k + 1) = 4 * (k + 1) by omega]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h4fac : ((4 * (k + 1))! : ℝ) ≠ 0 := by positivity
    field_simp [hk1, h4fac]
    ring
  have hc : -(z / 4) ≠ 0 := by
    intro h
    apply hz0
    linarith
  rw [hterm] at hhas_shift
  have hhas_coeff := hhas_shift.mul_left (-(z / 4))⁻¹
  have hcancel :
      (fun k : ℕ ↦ (-(z / 4))⁻¹ * (-(z / 4) * Hypergeometric.generalizedCoeff
        ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3] ![(5 / 4 : ℝ), 3 / 2, 7 / 4, 2]
        (27 * z / 256) k)) =
      fun k : ℕ ↦ Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1, 4 / 3, 5 / 3]
        ![(5 / 4 : ℝ), 3 / 2, 7 / 4, 2] (27 * z / 256) k :=
    funext fun k ↦ inv_mul_cancel_left₀ hc _
  rw [hcancel] at hhas_coeff
  rw [hypergeom5F4_def, Hypergeometric.generalized_def, hhas_coeff.tsum_eq]
  field_simp [hc]

end QuarticAnd5F4

section ExactIntegerFactorAndSymmetricWeight

private theorem criticalThreshold_comm (p q : ℕ) :
    criticalThreshold p q = criticalThreshold q p := by
  rw [criticalThreshold_def, criticalThreshold_def, add_comm p q,
    add_comm (p : ℝ) (q : ℝ), mul_comm ((p : ℝ) ^ p)]

/-- Interval integrability of $\ln(1 - z x^p (1 - x)^q) / (1 - x)$ on $[0, 1]$ for
$|z| < \mathrm{criticalThreshold}\ p\ q$ and $p, q \ge 1$. -/
theorem intervalIntegrable_log_one_sub_div_one_sub {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {z : ℝ} (hz : |z| < criticalThreshold p q) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x ^ p * (1 - x) ^ q) / (1 - x))
      volume 0 1 := by
  have hz' : |z| < criticalThreshold q p := by rwa [criticalThreshold_comm]
  have hint := (intervalIntegrable_baseIntegrand hq hp hz').comp_sub_left 1
  have hint' : IntervalIntegrable
      (fun x : ℝ ↦ Real.log (1 - z * (1 - x) ^ q * (1 - (1 - x)) ^ p) / (1 - x)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using hint.symm
  refine hint'.congr fun x _ ↦ ?_
  rw [sub_sub_cancel]
  congr 2
  ring

/-- Exact integer factor identity (Lemma `lem:factor`, `main.tex:170-175`): for $p, q \ge 1$ and
$|z| < \mathrm{criticalThreshold}\ p\ q$,
$$\int_0^1 \frac{\ln(1 - z x^p (1 - x)^q)}{1 - x}\,dx = \frac{p}{q} \mathcal{I}_{p,q}(z).$$ -/
theorem exact_integer_factor_integral {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / (1 - x) =
      ((p : ℝ) / (q : ℝ)) * baseIntegral p q z := by
  have hsub :
      ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / (1 - x) =
        baseIntegral q p z := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.log (1 - z * u ^ q * (1 - u) ^ p) / u) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    rw [baseIntegral_def, ← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_sub_cancel]
    congr 2
    ring
  have hterm : ∀ n : ℕ,
      baseSeriesTerm q p z n = ((p : ℝ) / (q : ℝ)) * baseSeriesTerm p q z n := fun n ↦ by
    rcases n with _ | k
    · simp
    · rw [baseSeriesTerm_succ, baseSeriesTerm_succ]
      have hpk_pos : p * (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp (Nat.succ_pos k))
      have hqk_pos : q * (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hq (Nat.succ_pos k))
      have hpf : (p * (k + 1))! = p * (k + 1) * (p * (k + 1) - 1)! :=
        (Nat.mul_factorial_pred hpk_pos).symm
      have hqf : (q * (k + 1))! = q * (k + 1) * (q * (k + 1) - 1)! :=
        (Nat.mul_factorial_pred hqk_pos).symm
      rw [hpf, hqf, add_comm q p]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hs0 : (((p + q) * (k + 1))! : ℝ) ≠ 0 := by positivity
      field_simp [hp0, hq0, hk0, hs0]
  have hz' : |z| < criticalThreshold q p := by rwa [criticalThreshold_comm]
  rw [hsub, baseIntegral_eq_tsum hq hp hz', baseIntegral_eq_tsum hp hq hz,
    ← (summable_baseSeriesTerm hp hq hz).tsum_mul_left ((p : ℝ) / (q : ℝ))]
  exact tsum_congr hterm

private theorem log_one_sub_div_mul_eq (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (z x : ℝ) :
    Real.log (1 - z * x ^ p * (1 - x) ^ q) / (x * (1 - x)) =
      Real.log (1 - z * x ^ p * (1 - x) ^ q) / x +
        Real.log (1 - z * x ^ p * (1 - x) ^ q) / (1 - x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [zero_pow (by omega : p ≠ 0)]
  · by_cases hx1 : x = 1
    · subst hx1
      simp [zero_pow (by omega : q ≠ 0)]
    · have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      field_simp [hx0, h1x]
      ring

/-- Interval integrability of the symmetric-weight integrand
$\ln(1 - z x^p (1 - x)^q) / (x(1 - x))$ on $[0, 1]$. -/
theorem intervalIntegrable_symmetric_weight {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x ^ p * (1 - x) ^ q) / (x * (1 - x)))
      volume 0 1 := by
  have hsum := (intervalIntegrable_baseIntegrand hp hq hz).add
    (intervalIntegrable_log_one_sub_div_one_sub hp hq hz)
  refine hsum.congr fun x _ ↦ ?_
  exact (log_one_sub_div_mul_eq p q hp hq z x).symm

/-- Symmetric weight identity for general $(p, q)$ with $p, q \ge 1$ and $|z| < z_c$. -/
theorem symmetric_weight_baseIntegral {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℝ}
    (hz : |z| < criticalThreshold p q) :
    ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / (x * (1 - x)) =
      (((p : ℝ) + (q : ℝ)) / (q : ℝ)) * baseIntegral p q z := by
  have hcongr :
      ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ p * (1 - x) ^ q) / (x * (1 - x)) =
        ∫ x in (0 : ℝ)..1,
          (Real.log (1 - z * x ^ p * (1 - x) ^ q) / x +
            Real.log (1 - z * x ^ p * (1 - x) ^ q) / (1 - x)) :=
    intervalIntegral.integral_congr fun x _ ↦ log_one_sub_div_mul_eq p q hp hq z x
  rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_baseIntegrand hp hq hz)
    (intervalIntegrable_log_one_sub_div_one_sub hp hq hz), ← baseIntegral_def,
    exact_integer_factor_integral hp hq hz]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  field_simp [hq0]
  ring

/-- Interval integrability of the symmetric-weight quartic integrand
$\ln(1 - z x(1 - x)^3) / (x(1 - x))$ on $[0, 1]$ for $|z| < 256 / 27$. -/
theorem intervalIntegrable_symmetric_weight_quartic {z : ℝ} (hz : |z| < 256 / 27) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)))
      volume 0 1 := by
  have hz' : |z| < criticalThreshold 1 3 := by rwa [criticalThreshold_one_three]
  simpa only [pow_one] using intervalIntegrable_symmetric_weight (p := 1) (q := 3)
    le_rfl (by omega) hz'

/-- Symmetric weight identity `eq:sym-weight` (`main.tex:193-196`) for the quartic base
$x(1 - x)^3$ when $|z| < 256 / 27$. -/
theorem symmetric_weight_quarticIntegral {z : ℝ} (hz : |z| < 256 / 27) :
    ∫ x in (0 : ℝ)..1, Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)) =
      (4 / 3 : ℝ) * quarticIntegral z := by
  have hz' : |z| < criticalThreshold 1 3 := by rwa [criticalThreshold_one_three]
  have h := symmetric_weight_baseIntegral (p := 1) (q := 3) le_rfl (by omega) hz'
  simp only [pow_one, Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, quarticIntegral_def]
  ring

/-- Mirror-base integral identity via the substitution $x \mapsto 1 - x$:
$\int_0^1 \frac{\ln(1 - z x^3 (1 - x))}{1 - x}\,dx = \mathcal{I}(z)$. -/
theorem mirror_quarticIntegral_eq (z : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.log (1 - z * x ^ 3 * (1 - x)) / (1 - x) = quarticIntegral z := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ Real.log (1 - z * u ^ 1 * (1 - u) ^ 3) / u) 1 (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hcomp
  rw [quarticIntegral_def, baseIntegral_def, ← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [sub_sub_cancel]
  congr 2
  ring

/-- Mirror-base relation $\mathcal{I}_{3,1}(z) = \tfrac{1}{3} \mathcal{I}(z)$ for
$|z| < 256 / 27$. -/
theorem baseIntegral_three_one_eq {z : ℝ} (hz : |z| < 256 / 27) :
    baseIntegral 3 1 z = (1 / 3 : ℝ) * quarticIntegral z := by
  have hz' : |z| < criticalThreshold 3 1 := by
    rw [criticalThreshold_comm, criticalThreshold_one_three]
    exact hz
  have h := exact_integer_factor_integral (p := 3) (q := 1) (by omega) le_rfl hz'
  simp only [pow_one] at h
  rw [mirror_quarticIntegral_eq] at h
  have h3 : (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 3 := by norm_num
  rw [h3] at h
  linarith

end ExactIntegerFactorAndSymmetricWeight

end Papers.arxiv_2608_19276
