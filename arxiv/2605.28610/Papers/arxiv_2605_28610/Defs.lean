module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Bernoulli Identities for Analytic Continuation of `\zeta(s)`

This module defines the step-function sums, Faulhaber and Bernoulli subtraction polynomials,
periodic Bernoulli remainders, iterated antiderivatives, rational continuation polynomials,
series coefficients, and Gamma-Pochhammer ratios used across the formalization of
Paolo Valtancoli, *On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`).

## Main declarations

* `heaviside`: right-continuous Heaviside step function `\Theta(x) = \mathbf{1}_{[0, \infty)}(x)`.
* `stepPowerSum`: the step-function sum `\sum_{n=1}^\infty (x - n)^{p - 1} \Theta(x - n)`.
* `faulhaberSum`: the power sum `P_m(n) = \sum_{i=1}^n i^m`.
* `bernoulliSubPoly`: the subtraction polynomial `f_p(x) = (B_p(x) - B_p(0)) / p`.
* `periodicBernoulliRemainder`: the `1`-periodic remainder `(B_p(0) - B_p(\{x\})) / p`.
* `stepPowerSum_sub_bernoulliSubPoly_eq`: pointwise periodicity identity
  `\sum_{n=1}^\infty (x - n)^{p - 1} \Theta(x - n) - f_p(x) = (B_p(0) - B_p(\{x\})) / p`.
* `zetaRationalPoly`: the polynomial `Q_p(s) = 1 + \sum_{m=1}^{p-1} (B_m / m!) (s)_{m-1}`.
* `zetaSeriesCoeff`: the rational coefficient `A_{p, k} = -\sum_{r=0}^{p-1} \binom{k+1}{r} B_r`.
* `gammaPochhammerRatio`: the ratio `\Gamma(s + k) / (\Gamma(k + 2) \Gamma(s))` and its identity
  with `(s)_k / (k + 1)!` on `\{s \in \mathbb{C} \mid -k < \mathrm{Re}\, s\}`.
* `iteratedBernoulliAntideriv`: iterated antiderivatives `G_{p, m}(t)` of `B_p(0) - B_p(t)`
  vanishing at `0`, with explicit polynomial expansion, uniform bound, and endpoint evaluation.

## Source correspondence

Corresponds to the step-function, Faulhaber/Bernoulli polynomial, and Gamma-ratio notation
introduced in Sections 2–9 (`Riemann.tex`, equations `(2.2)`–`(9.4)` of `arXiv:2605.28610`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators
open MeasureTheory Set intervalIntegral

/-! ### Heaviside step function and step-power sums -/

/-- The right-continuous Heaviside step function `\Theta(x) = \mathbf{1}_{[0, \infty)}(x)`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x

lemma heaviside_def (x : ℝ) :
    heaviside x = Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x := by
  rfl

@[simp]
lemma heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  rw [heaviside_def, Set.indicator_of_mem hx]

@[simp]
lemma heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  rw [heaviside_def, Set.indicator_of_notMem (not_le.mpr hx)]

lemma heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [not_le.mp hx]

lemma measurable_heaviside : Measurable heaviside := by
  rw [show heaviside = Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) from funext heaviside_def]
  exact measurable_const.indicator measurableSet_Ici

/-- The step-function power sum `\sum_{n=1}^\infty (x - n)^{p - 1} \Theta(x - n)` of order `p`. -/
noncomputable def stepPowerSum (p : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) * heaviside (x - ((n + 1 : ℕ) : ℝ))

lemma stepPowerSum_def (p : ℕ) (x : ℝ) :
    stepPowerSum p x =
      ∑' n : ℕ, (x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) * heaviside (x - ((n + 1 : ℕ) : ℝ)) := by
  rfl

/-- For `x ≥ 0`, the infinite step-function sum reduces to the finite sum over `n < ⌊x⌋₊`. -/
lemma stepPowerSum_eq_sum_range (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum p x = ∑ n ∈ Finset.range ⌊x⌋₊, (x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) := by
  rw [stepPowerSum_def, tsum_eq_sum (s := Finset.range ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : ((n + 1 : ℕ) : ℝ) ≤ x := by
      have hnat : n + 1 ≤ ⌊x⌋₊ := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
      exact le_trans (Nat.cast_le.mpr hnat) (Nat.floor_le hx)
    rw [heaviside_of_nonneg (sub_nonneg.mpr hle), mul_one]
  · intro n hn
    have hlt : x < ((n + 1 : ℕ) : ℝ) := by
      have hge : ⌊x⌋₊ ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      exact lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast Nat.succ_le_succ hge)
    rw [heaviside_of_neg (sub_neg.mpr hlt), mul_zero]

/-! ### Bernoulli shift, Faulhaber polynomials, and periodic remainders -/

/-- The Bernoulli polynomial shift identity `B_p(x + 1) = B_p(x) + p x^{p - 1}` on `ℝ`. -/
lemma bernoulliFun_add_one (p : ℕ) (x : ℝ) :
    bernoulliFun p (x + 1) = bernoulliFun p x + (p : ℝ) * x ^ (p - 1) := by
  have hpoly := Polynomial.bernoulli_comp_one_add_X p
  have hev := congr_arg (Polynomial.aeval x) hpoly
  simp only [Polynomial.aeval_comp, Polynomial.aeval_add, Polynomial.aeval_one, Polynomial.aeval_X,
    nsmul_eq_mul] at hev
  simpa [bernoulliFun, Polynomial.eval_map_algebraMap, add_comm] using hev

/-- Telescoping sum of shifted powers via Bernoulli polynomials:
`\sum_{j=0}^{N-1} (j + t)^{p - 1} = (B_p(N + t) - B_p(t)) / p`. -/
lemma sum_range_add_pow_eq_bernoulliFun {p : ℕ} (hp : 1 ≤ p) (N : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + t) ^ (p - 1) =
      (bernoulliFun p ((N : ℝ) + t) - bernoulliFun p t) / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hp0]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ]
    have hshift := bernoulliFun_add_one p ((N : ℝ) + t)
    have harg : (N : ℝ) + 1 + t = ((N : ℝ) + t) + 1 := by ring
    rw [harg, hshift]
    ring

/-- The Faulhaber power sum `P_m(n) = \sum_{i=1}^n i^m`. -/
noncomputable def faulhaberSum (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ m

lemma faulhaberSum_def (m n : ℕ) :
    faulhaberSum m n = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ m := by
  rfl

/-- The Bernoulli subtraction polynomial `f_p(x) = (B_p(x) - B_p(0)) / p`. -/
noncomputable def bernoulliSubPoly (p : ℕ) (x : ℝ) : ℝ :=
  (bernoulliFun p x - (bernoulli p : ℝ)) / (p : ℝ)

lemma bernoulliSubPoly_def (p : ℕ) (x : ℝ) :
    bernoulliSubPoly p x = (bernoulliFun p x - (bernoulli p : ℝ)) / (p : ℝ) := by
  rfl

private lemma finset_Ico_succ_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp

/-- Expansion of `f_p(x)` in powers of `x`:
`f_p(x) = (1 / p) \sum_{j=1}^p \binom{p}{j} B_{p - j} x^j`. -/
lemma bernoulliSubPoly_eq_sum (p : ℕ) (x : ℝ) :
    bernoulliSubPoly p x =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 p,
        ((p.choose j : ℝ) * (bernoulli (p - j) : ℝ)) * x ^ j := by
  rw [bernoulliSubPoly_def, one_div, inv_mul_eq_div]
  congr 1
  have hbf : bernoulliFun p x =
      ∑ j ∈ Finset.range (p + 1), ((bernoulli (p - j) : ℝ) * (p.choose j : ℝ)) * x ^ j := by
    simp only [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.map_monomial,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_mul, eq_ratCast, map_natCast]
  rw [hbf, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    add_sub_cancel_left]
  rw [finset_Ico_succ_eq_Icc]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `p ≥ 2` and `n : ℕ`, `f_p(n + 1) = P_{p - 1}(n)`. -/
lemma bernoulliSubPoly_nat_add_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    bernoulliSubPoly p ((n + 1 : ℕ) : ℝ) = faulhaberSum (p - 1) n := by
  rw [bernoulliSubPoly_def, faulhaberSum_def]
  have hsum := sum_range_add_pow_eq_bernoulliFun (by omega : 1 ≤ p) (n + 1) 0
  simp only [add_zero, bernoulliFun_eval_zero] at hsum
  rw [← hsum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hp0 : p - 1 ≠ 0 := by omega
  simp only [Nat.cast_zero, zero_pow hp0, zero_add]
  rw [finset_Ico_succ_eq_Icc]

/-- The `1`-periodic Bernoulli remainder `(B_p(0) - B_p(\{x\})) / p`. -/
noncomputable def periodicBernoulliRemainder (p : ℕ) (x : ℝ) : ℝ :=
  ((bernoulli p : ℝ) - bernoulliFun p (Int.fract x)) / (p : ℝ)

lemma periodicBernoulliRemainder_def (p : ℕ) (x : ℝ) :
    periodicBernoulliRemainder p x =
      ((bernoulli p : ℝ) - bernoulliFun p (Int.fract x)) / (p : ℝ) := by
  rfl

/-- The periodic Bernoulli remainder is `1`-periodic on `ℝ`. -/
@[simp]
lemma periodicBernoulliRemainder_add_one (p : ℕ) (x : ℝ) :
    periodicBernoulliRemainder p (x + 1) = periodicBernoulliRemainder p x := by
  rw [periodicBernoulliRemainder_def, periodicBernoulliRemainder_def]
  have hfr : Int.fract (x + 1) = Int.fract x := by simp
  rw [hfr]

/-- The periodic Bernoulli remainder is invariant under adding any natural number. -/
lemma periodicBernoulliRemainder_add_nat (p : ℕ) (x : ℝ) (n : ℕ) :
    periodicBernoulliRemainder p (x + n) = periodicBernoulliRemainder p x := by
  rw [periodicBernoulliRemainder_def, periodicBernoulliRemainder_def]
  have hfr : Int.fract (x + (n : ℝ)) = Int.fract x := by simp
  rw [hfr]

/-- Pointwise evaluation of the step-power sum for `x ≥ 0`:
`\sum_{n=1}^\infty (x - n)^{p - 1} \Theta(x - n) = (B_p(x) - B_p(\{x\})) / p`. -/
lemma stepPowerSum_eq_bernoulliFun_sub {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum p x = (bernoulliFun p x - bernoulliFun p (Int.fract x)) / (p : ℝ) := by
  rw [stepPowerSum_eq_sum_range p hx]
  have hfloor : ((⌊x⌋₊ : ℕ) : ℝ) + Int.fract x = x := by
    have hfl : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)).symm
    have := Int.floor_add_fract x
    linarith
  have hrev : ∑ n ∈ Finset.range ⌊x⌋₊, (x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) =
      ∑ j ∈ Finset.range ⌊x⌋₊, ((j : ℝ) + Int.fract x) ^ (p - 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ ((j : ℝ) + Int.fract x) ^ (p - 1)) ⌊x⌋₊]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n < ⌊x⌋₊ := Finset.mem_range.mp hn
    have hsub : ((⌊x⌋₊ - 1 - n : ℕ) : ℝ) + Int.fract x = x - ((n + 1 : ℕ) : ℝ) := by
      have hcast : ((⌊x⌋₊ - 1 - n : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, Nat.cast_add, Nat.cast_one]
      linarith
    rw [hsub]
  rw [hrev, sum_range_add_pow_eq_bernoulliFun hp ⌊x⌋₊ (Int.fract x), hfloor]

/-- Subtracting `f_p(x)` turns the step-function sum into the `1`-periodic Bernoulli remainder:
`\sum_{n=1}^\infty (x - n)^{p - 1} \Theta(x - n) - f_p(x) = (B_p(0) - B_p(\{x\})) / p`. -/
theorem stepPowerSum_sub_bernoulliSubPoly_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum p x - bernoulliSubPoly p x = periodicBernoulliRemainder p x := by
  rw [stepPowerSum_eq_bernoulliFun_sub hp hx, bernoulliSubPoly_def, periodicBernoulliRemainder_def]
  ring

/-- The subtracted step function `x ↦ stepPowerSum p x - bernoulliSubPoly p x` is `1`-periodic
on `[0, \infty)`. -/
theorem stepPowerSum_sub_bernoulliSubPoly_periodic {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum p (x + 1) - bernoulliSubPoly p (x + 1) =
      stepPowerSum p x - bernoulliSubPoly p x := by
  rw [stepPowerSum_sub_bernoulliSubPoly_eq hp (by linarith),
    stepPowerSum_sub_bernoulliSubPoly_eq hp hx, periodicBernoulliRemainder_add_one]

/-! ### Rational continuation polynomial `Q_p(s)` and series coefficients `A_{p, k}` -/

/-- The polynomial part `Q_p(s) = 1 + \sum_{m=1}^{p-1} (B_m / m!) (s)_{m-1}` of the order-`p`
analytic continuation of `\zeta(s)`. -/
noncomputable def zetaRationalPoly (p : ℕ) (s : ℂ) : ℂ :=
  1 + ∑ m ∈ Finset.Ico 1 p,
    ((bernoulli m : ℚ) : ℂ) / (m ! : ℂ) * (ascPochhammer ℂ (m - 1)).eval s

lemma zetaRationalPoly_def (p : ℕ) (s : ℂ) :
    zetaRationalPoly p s =
      1 + ∑ m ∈ Finset.Ico 1 p,
        ((bernoulli m : ℚ) : ℂ) / (m ! : ℂ) * (ascPochhammer ℂ (m - 1)).eval s := by
  rfl

@[simp]
lemma zetaRationalPoly_one (s : ℂ) : zetaRationalPoly 1 s = 1 := by
  simp [zetaRationalPoly_def]

lemma zetaRationalPoly_succ {p : ℕ} (hp : 1 ≤ p) (s : ℂ) :
    zetaRationalPoly (p + 1) s =
      zetaRationalPoly p s +
        ((bernoulli p : ℚ) : ℂ) / (p ! : ℂ) * (ascPochhammer ℂ (p - 1)).eval s := by
  rw [zetaRationalPoly_def, zetaRationalPoly_def, Finset.sum_Ico_succ_top hp]
  ring

/-- For odd `p ≥ 3`, `Q_{p + 1}(s) = Q_p(s)` since `B_p = 0`. -/
lemma zetaRationalPoly_succ_of_odd {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (s : ℂ) :
    zetaRationalPoly (p + 1) s = zetaRationalPoly p s := by
  rw [zetaRationalPoly_succ (by omega), bernoulli_eq_zero_of_odd hodd (by omega)]
  simp

/-- `zetaRationalPoly p` is entire (complex-differentiable everywhere). -/
lemma differentiable_zetaRationalPoly (p : ℕ) : Differentiable ℂ (zetaRationalPoly p) := by
  have hfun : zetaRationalPoly p = fun s : ℂ ↦
      1 + ∑ m ∈ Finset.Ico 1 p,
        ((bernoulli m : ℚ) : ℂ) / (m ! : ℂ) * (ascPochhammer ℂ (m - 1)).eval s :=
    funext (zetaRationalPoly_def p)
  rw [hfun]
  refine (differentiable_const _).add (Differentiable.fun_sum fun m _ ↦ ?_)
  exact (differentiable_const _).mul (Polynomial.differentiable _)

/-- Algebraic bridge identity linking the integrated Bernoulli subtraction polynomial to
`1 / (s - 1) + Q_p(s)`:
for `p ≥ 1` and `s` avoiding `{1, 0, -1, ..., -(p - 2)}`,
`((s)_p / p!) \sum_{r=0}^{p-1} \binom{p}{r} B_r / (s + r - 1) = 1 / (s - 1) + Q_p(s)`. -/
theorem ascPochhammer_mul_sum_bernoulli_div_eq {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : ∀ r < p, s + (r : ℂ) - 1 ≠ 0) :
    (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
      ∑ r ∈ Finset.range p, ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1) =
    1 / (s - 1) + zetaRationalPoly p s := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hs1 : s - 1 ≠ 0 := by simpa using hs 0 (by omega)
    simp only [Nat.factorial_one, Nat.cast_one, div_one, ascPochhammer_one, Polynomial.eval_X,
      Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, bernoulli_zero, Rat.cast_one,
      mul_one, Nat.cast_zero, add_zero, zetaRationalPoly_one]
    field_simp [hs1]
    ring
  | succ p hp ih =>
    have hs_prev : ∀ r < p, s + (r : ℂ) - 1 ≠ 0 := fun r hr ↦ hs r (Nat.lt_succ_of_lt hr)
    have hsp : s + (p : ℂ) - 1 ≠ 0 := hs p (Nat.lt_succ_self p)
    have hp1_ne : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    have hpfact_ne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    rw [zetaRationalPoly_succ hp, ← add_assoc, ← ih hs_prev]
    have hpoch_succ : (ascPochhammer ℂ (p + 1)).eval s =
        (ascPochhammer ℂ p).eval s * (s + (p : ℂ)) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
    have hpoch_prev : (ascPochhammer ℂ p).eval s =
        (ascPochhammer ℂ (p - 1)).eval s * (s + (p : ℂ) - 1) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.succ_sub_one]
      push_cast
      ring
    have hfact_succ : ((p + 1)! : ℂ) = ((p + 1 : ℕ) : ℂ) * (p ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hpoch_succ, hfact_succ, Finset.sum_range_succ]
    have hsum_bern :
        ∑ r ∈ Finset.range p, (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) =
          -(((p + 1 : ℕ) : ℂ) * ((bernoulli p : ℚ) : ℂ)) := by
      have hsb := sum_bernoulli (p + 1)
      have hne1 : p + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsb
      have hsbC : (∑ r ∈ Finset.range p, (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ))) +
          ((p + 1 : ℕ) : ℂ) * ((bernoulli p : ℚ) : ℂ) = 0 := by
        exact_mod_cast hsb
      linear_combination hsbC
    have hdiff_sum :
        ((s + (p : ℂ)) / ((p + 1 : ℕ) : ℂ)) *
            (∑ r ∈ Finset.range p,
              (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) -
          (∑ r ∈ Finset.range p,
            ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) =
        - ((bernoulli p : ℚ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ r ∈ Finset.range p,
          ((s + (p : ℂ)) / ((p + 1 : ℕ) : ℂ)) *
              ((((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) -
            ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1) =
          (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / ((p + 1 : ℕ) : ℂ) := by
        intro r hr
        have hlt : r < p := Finset.mem_range.mp hr
        have hsr : s + (r : ℂ) - 1 ≠ 0 := hs_prev r hlt
        have hchoose_nat : (p + 1).choose r * (p + 1 - r) = (p + 1) * p.choose r := by
          have hsym := Nat.choose_symm_of_eq_add (n := p + 1) (a := r) (b := p + 1 - r) (by omega)
          have hsym2 := Nat.choose_symm_of_eq_add (n := p) (a := r) (b := p - r) (by omega)
          rw [hsym, hsym2]
          have hsub : p + 1 - r = (p - r) + 1 := by omega
          rw [hsub, Nat.add_one_mul_choose_eq p (p - r)]
        have hchooseC : (((p + 1).choose r : ℂ) * ((p : ℂ) + 1 - (r : ℂ))) =
            ((p : ℂ) + 1) * (p.choose r : ℂ) := by
          have hcast : (((p + 1 - r : ℕ) : ℂ)) = (p : ℂ) + 1 - (r : ℂ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          rw [← hcast]
          have : (((p + 1).choose r * (p + 1 - r) : ℕ) : ℂ) = (((p + 1) * p.choose r : ℕ) : ℂ) := by
            exact_mod_cast hchoose_nat
          simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
        have hp1_ne' : (p : ℂ) + 1 ≠ 0 := by simpa [Nat.cast_add, Nat.cast_one] using hp1_ne
        push_cast
        field_simp [hp1_ne', hsr]
        linear_combination ((bernoulli r : ℚ) : ℂ) * hchooseC
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_bern]
      field_simp [hp1_ne]
    have hmain :
        (ascPochhammer ℂ p).eval s * (s + (p : ℂ)) / (((p + 1 : ℕ) : ℂ) * (p ! : ℂ)) *
          ((∑ r ∈ Finset.range p,
              (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) +
            (((p + 1).choose p : ℂ) * ((bernoulli p : ℚ) : ℂ)) / (s + (p : ℂ) - 1)) -
        (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
          (∑ r ∈ Finset.range p,
            ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) =
        ((bernoulli p : ℚ) : ℂ) / (p ! : ℂ) * (ascPochhammer ℂ (p - 1)).eval s := by
      have hchp : ((p + 1).choose p : ℂ) = ((p + 1 : ℕ) : ℂ) := by
        rw [Nat.choose_succ_self_right]
      rw [hchp]
      have hstep1 :
          (ascPochhammer ℂ p).eval s * (s + (p : ℂ)) / (((p + 1 : ℕ) : ℂ) * (p ! : ℂ)) *
            ((∑ r ∈ Finset.range p,
                (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) +
              (((p + 1 : ℕ) : ℂ) * ((bernoulli p : ℚ) : ℂ)) / (s + (p : ℂ) - 1)) -
          (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
            (∑ r ∈ Finset.range p,
              ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) =
          (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
            ((((s + (p : ℂ)) / ((p + 1 : ℕ) : ℂ)) *
                (∑ r ∈ Finset.range p,
                  (((p + 1).choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1)) -
              (∑ r ∈ Finset.range p,
                ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1))) +
              (s + (p : ℂ)) * ((bernoulli p : ℚ) : ℂ) / (s + (p : ℂ) - 1)) := by
        field_simp [hp1_ne, hpfact_ne, hsp]
        ring
      rw [hstep1, hdiff_sum, hpoch_prev]
      field_simp [hpfact_ne, hsp]
      ring
    linear_combination hmain

/-- The rational series coefficient
`A_{p, k} = -\sum_{r=0}^{p-1} \binom{k + 1}{r} B_r` appearing in the order-`p` series
identity for `\zeta(s)`. -/
def zetaSeriesCoeff (p k : ℕ) : ℚ :=
  - ∑ r ∈ Finset.range p, (((k + 1).choose r : ℚ) * bernoulli r)

lemma zetaSeriesCoeff_def (p k : ℕ) :
    zetaSeriesCoeff p k =
      - ∑ r ∈ Finset.range p, (((k + 1).choose r : ℚ) * bernoulli r) := by
  rfl

lemma zetaSeriesCoeff_succ_p (p k : ℕ) :
    zetaSeriesCoeff (p + 1) k =
      zetaSeriesCoeff p k - ((k + 1).choose p : ℚ) * bernoulli p := by
  rw [zetaSeriesCoeff_def, zetaSeriesCoeff_def, Finset.sum_range_succ]
  ring

/-- For odd `p ≥ 3`, `A_{p + 1, k} = A_{p, k}` for all `k` since `B_p = 0`. -/
lemma zetaSeriesCoeff_succ_of_odd {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (k : ℕ) :
    zetaSeriesCoeff (p + 1) k = zetaSeriesCoeff p k := by
  rw [zetaSeriesCoeff_succ_p, bernoulli_eq_zero_of_odd hodd (by omega)]
  ring

/-- For odd `p ≥ 3`, the leading coefficient `A_{p, p}` vanishes. -/
lemma zetaSeriesCoeff_self_of_odd {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    zetaSeriesCoeff p p = 0 := by
  rw [zetaSeriesCoeff_def]
  have hsb := sum_bernoulli (p + 1)
  have hne1 : p + 1 ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, Finset.sum_range_succ] at hsb
  rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero, add_zero] at hsb
  rw [hsb, neg_zero]

/-! ### Gamma-Pochhammer ratio -/

/-- The Gamma ratio `\Gamma(s + k) / (\Gamma(k + 2) \Gamma(s))` appearing in the series
identities for `\zeta(s)`. -/
noncomputable def gammaPochhammerRatio (s : ℂ) (k : ℕ) : ℂ :=
  Complex.Gamma (s + (k : ℂ)) / (Complex.Gamma ((k : ℂ) + 2) * Complex.Gamma s)

lemma gammaPochhammerRatio_def (s : ℂ) (k : ℕ) :
    gammaPochhammerRatio s k =
      Complex.Gamma (s + (k : ℂ)) / (Complex.Gamma ((k : ℂ) + 2) * Complex.Gamma s) := by
  rfl

/-- Functional equation of `Complex.Gamma` iterated `k` times: if `s` is not a non-positive
integer, then `\Gamma(s + k) = (s)_k \Gamma(s)`. -/
lemma gamma_add_nat_eq_ascPochhammer_mul {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (k : ℕ) :
    Complex.Gamma (s + (k : ℂ)) = (ascPochhammer ℂ k).eval s * Complex.Gamma s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : s + (k : ℂ) ≠ 0 := by
      intro h0
      exact hs k (eq_neg_of_add_eq_zero_left h0)
    have harg : s + ((k + 1 : ℕ) : ℂ) = (s + (k : ℂ)) + 1 := by push_cast; ring
    rw [harg, Complex.Gamma_add_one _ hsk, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

/-- On the half-plane `-(k : ℝ) < s.re`, the Gamma ratio coincides pointwise (including at
non-positive integers `s = 0, -1, ..., -(k - 1)`) with `(s)_k / (k + 1)!`. -/
theorem gammaPochhammerRatio_eq_ascPochhammer_div {s : ℂ} {k : ℕ} (hs : -(k : ℝ) < s.re) :
    gammaPochhammerRatio s k = (ascPochhammer ℂ k).eval s / ((k + 1)! : ℂ) := by
  rw [gammaPochhammerRatio_def]
  have hgam_k2 : Complex.Gamma ((k : ℂ) + 2) = ((k + 1)! : ℂ) := by
    have harg : ((k : ℂ) + 2) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [harg, Complex.Gamma_nat_eq_factorial]
  rw [hgam_k2]
  by_cases hneg : ∃ m : ℕ, s = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    have hmk : m < k := by
      have : -(k : ℝ) < (-(m : ℂ)).re := hs
      simp only [Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff, Nat.cast_lt] at this
      exact this
    rw [Complex.Gamma_neg_nat_eq_zero m, mul_zero, div_zero,
      ascPochhammer_eval_neg_natCast_of_lt hmk, zero_div]
  · push Not at hneg
    have hgam_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hneg
    rw [gamma_add_nat_eq_ascPochhammer_mul hneg k, mul_div_mul_right _ _ hgam_ne]

/-- At `s = 0`, for every `k ≥ 1`, `s ↦ \Gamma(s + k) / (\Gamma(k + 2) \Gamma(s))` has derivative
`1 / (k (k + 1))`. -/
theorem hasDerivAt_gammaPochhammerRatio_zero {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (fun s : ℂ ↦ gammaPochhammerRatio s k)
      (1 / ((k : ℂ) * ((k : ℂ) + 1))) 0 := by
  have hev : (fun s : ℂ ↦ gammaPochhammerRatio s k) =ᶠ[nhds (0 : ℂ)]
      fun s : ℂ ↦ (ascPochhammer ℂ k).eval s / ((k + 1)! : ℂ) := by
    have hopen : IsOpen {s : ℂ | -(k : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (0 : ℂ) ∈ {s : ℂ | -(k : ℝ) < s.re} := by
      simp only [Set.mem_ofPred_eq, Complex.zero_re, Left.neg_neg_iff]
      exact_mod_cast hk
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact gammaPochhammerRatio_eq_ascPochhammer_div hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hpoly : (fun s : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval s) =
      fun s : ℂ ↦ s * (ascPochhammer ℂ n).eval (s + 1) := by
    ext s
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hd_inner : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (s + 1))
      ((Polynomial.derivative (ascPochhammer ℂ n)).eval (0 + 1)) 0 := by
    have hcomp := (Polynomial.hasDerivAt (ascPochhammer ℂ n) (0 + 1)).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))
    simpa [Function.comp_def] using hcomp
  have hd_prod : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval s)
      ((n ! : ℂ)) 0 := by
    rw [hpoly]
    have h := (hasDerivAt_id (0 : ℂ)).mul hd_inner
    simp only [id_eq, one_mul, zero_add, zero_mul, add_zero, ascPochhammer_eval_one] at h
    exact h
  have hd_div := hd_prod.div_const (((n + 1 + 1)! : ℂ))
  convert hd_div using 1
  have hfact : (((n + 1 + 1)! : ℂ)) =
      (((n + 1 : ℕ) : ℂ) + 1) * ((n + 1 : ℕ) : ℂ) * (n ! : ℂ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    ring
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn2 : ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfact]
  field_simp [hn1, hn2, hnf]

/-! ### Iterated antiderivatives of `B_p(0) - B_p(t)` -/

/-- The `m`-th iterated antiderivative `G_{p, m}(t)` of `t ↦ B_p(0) - B_p(t)` vanishing at `0`. -/
noncomputable def iteratedBernoulliAntideriv (p : ℕ) : ℕ → ℝ → ℝ
  | 0, t => (bernoulli p : ℝ) - bernoulliFun p t
  | m + 1, t => ∫ u in (0 : ℝ)..t, iteratedBernoulliAntideriv p m u

@[simp]
lemma iteratedBernoulliAntideriv_zero (p : ℕ) (t : ℝ) :
    iteratedBernoulliAntideriv p 0 t = (bernoulli p : ℝ) - bernoulliFun p t := by
  rfl

lemma iteratedBernoulliAntideriv_succ (p m : ℕ) (t : ℝ) :
    iteratedBernoulliAntideriv p (m + 1) t =
      ∫ u in (0 : ℝ)..t, iteratedBernoulliAntideriv p m u := by
  rfl

/-- Explicit polynomial expansion of `G_{p, m}(t)`:
`G_{p, m}(t) = -\sum_{j=1}^p \binom{p}{j} B_{p - j} \frac{j!}{(j + m)!} t^{j + m}`. -/
theorem iteratedBernoulliAntideriv_eq_sum (p m : ℕ) (t : ℝ) :
    iteratedBernoulliAntideriv p m t =
      - ∑ j ∈ Finset.Icc 1 p,
        ((p.choose j : ℝ) * (bernoulli (p - j) : ℝ)) *
          ((j ! : ℝ) / ((j + m)! : ℝ)) * t ^ (j + m) := by
  induction m generalizing t with
  | zero =>
    rw [iteratedBernoulliAntideriv_zero]
    have hbf : bernoulliFun p t =
        ∑ j ∈ Finset.range (p + 1), ((bernoulli (p - j) : ℝ) * (p.choose j : ℝ)) * t ^ j := by
      simp only [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum,
        Polynomial.map_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
        map_mul, eq_ratCast, map_natCast]
    rw [hbf, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      sub_add_cancel_left, add_zero]
    rw [finset_Ico_succ_eq_Icc]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [div_self hjf, mul_one]
    ring
  | succ m ih =>
    rw [iteratedBernoulliAntideriv_succ]
    simp_rw [ih]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
      have hfact : ((j + m + 1)! : ℝ) = ((j + m : ℝ) + 1) * ((j + m)! : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h1 : ((j + m : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((j + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← add_assoc, hfact]
      push_cast
      field_simp [h1, h2]
    · intro j _
      exact (continuous_const.mul (continuous_pow (j + m))).intervalIntegrable 0 t

@[continuity, fun_prop]
lemma continuous_iteratedBernoulliAntideriv (p m : ℕ) :
    Continuous (iteratedBernoulliAntideriv p m) := by
  have hfun : iteratedBernoulliAntideriv p m = fun t : ℝ ↦
      - ∑ j ∈ Finset.Icc 1 p,
        ((p.choose j : ℝ) * (bernoulli (p - j) : ℝ)) *
          ((j ! : ℝ) / ((j + m)! : ℝ)) * t ^ (j + m) :=
    funext (iteratedBernoulliAntideriv_eq_sum p m)
  rw [hfun]
  fun_prop

@[simp]
lemma iteratedBernoulliAntideriv_eval_zero (p m : ℕ) :
    iteratedBernoulliAntideriv p m 0 = 0 := by
  cases m with
  | zero => simp [iteratedBernoulliAntideriv_zero, bernoulliFun_eval_zero]
  | succ m => simp [iteratedBernoulliAntideriv_succ]

lemma hasDerivAt_iteratedBernoulliAntideriv (p m : ℕ) (t : ℝ) :
    HasDerivAt (iteratedBernoulliAntideriv p (m + 1)) (iteratedBernoulliAntideriv p m t) t := by
  have hfun : iteratedBernoulliAntideriv p (m + 1) =
      fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, iteratedBernoulliAntideriv p m u :=
    funext (iteratedBernoulliAntideriv_succ p m)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_iteratedBernoulliAntideriv p m).intervalIntegrable 0 t)
    ((continuous_iteratedBernoulliAntideriv p m).stronglyMeasurableAtFilter _ _)
    (continuous_iteratedBernoulliAntideriv p m).continuousAt

/-- Exact endpoint evaluation of `G_{p, m + 1}(1)` in terms of `zetaSeriesCoeff p (p + m)`:
`((p + m + 1)! / p!) * G_{p, m + 1}(1) = A_{p, p + m}`. -/
theorem iteratedBernoulliAntideriv_eval_one (p m : ℕ) :
    ((p + m + 1)! : ℝ) / (p ! : ℝ) * iteratedBernoulliAntideriv p (m + 1) 1 =
      (zetaSeriesCoeff p (p + m) : ℝ) := by
  rw [iteratedBernoulliAntideriv_eq_sum, zetaSeriesCoeff_def]
  simp only [one_pow, mul_one, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
    mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 : (p.choose j : ℝ) * (j ! : ℝ) / (p ! : ℝ) = 1 / ((p - j)! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hj.2
      have hcast : (p.choose j : ℝ) * (j ! : ℝ) * ((p - j)! : ℝ) = (p ! : ℝ) := by
        exact_mod_cast hnat
      have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hpj_ne : ((p - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - j))
      field_simp [hp_ne, hpj_ne]
      linarith
    have h2 : ((p + m + 1)! : ℝ) / (((p - j)! : ℝ) * ((j + (m + 1))! : ℝ)) =
        ((p + m + 1).choose (p - j) : ℝ) := by
      have hle : p - j ≤ p + m + 1 := by omega
      have hsub : p + m + 1 - (p - j) = j + (m + 1) := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hnat
      have hcast : ((p + m + 1).choose (p - j) : ℝ) * ((p - j)! : ℝ) * ((j + (m + 1))! : ℝ) =
          ((p + m + 1)! : ℝ) := by
        exact_mod_cast hnat
      have hpj_ne : ((p - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - j))
      have hjm_ne : ((j + (m + 1))! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + (m + 1)))
      field_simp [hpj_ne, hjm_ne]
      linarith
    have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hjm_ne : ((j + (m + 1))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + (m + 1)))
    have hpj_ne : ((p - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - j))
    calc
      ((p + m + 1)! : ℝ) / (p ! : ℝ) *
          ((p.choose j : ℝ) * (bernoulli (p - j) : ℝ) *
            ((j ! : ℝ) / ((j + (m + 1))! : ℝ)))
        = (((p.choose j : ℝ) * (j ! : ℝ) / (p ! : ℝ)) *
            (((p + m + 1)! : ℝ) / ((j + (m + 1))! : ℝ))) * (bernoulli (p - j) : ℝ) := by
          field_simp [hp_ne, hjm_ne]
      _ = (((p + m + 1)! : ℝ) / (((p - j)! : ℝ) * ((j + (m + 1))! : ℝ))) *
            (bernoulli (p - j) : ℝ) := by
          rw [h1]
          field_simp [hpj_ne, hjm_ne]
      _ = ((p + m + 1).choose (p - j) : ℝ) * (bernoulli (p - j) : ℝ) := by
          rw [h2]

/-- Uniform bound on `[0, 1]` for the iterated antiderivatives `G_{p, m}`:
if `|B_p(0) - B_p(t)| ≤ C` on `[0, 1]`, then `|G_{p, m}(t)| ≤ C * t ^ m / m!` on `[0, 1]`. -/
theorem abs_iteratedBernoulliAntideriv_le {p : ℕ} {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedBernoulliAntideriv p 0 t| ≤ C) (m : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedBernoulliAntideriv p m t| ≤ C * t ^ m / (m ! : ℝ) := by
  induction m with
  | zero =>
    intro t ht
    simpa using hbound t ht
  | succ m ih =>
    intro t ht
    rw [iteratedBernoulliAntideriv_succ]
    have hmono : ∀ u ∈ Set.Ioc (0 : ℝ) t,
        ‖iteratedBernoulliAntideriv p m u‖ ≤ C * u ^ m / (m ! : ℝ) := by
      intro u hu
      rw [Real.norm_eq_abs]
      exact ih u ⟨le_of_lt hu.1, le_trans hu.2 ht.2⟩
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ C * u ^ m / (m ! : ℝ)) volume 0 t :=
      ((continuous_const.mul (continuous_pow m)).div_const _).intervalIntegrable 0 t
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ hmono) hint2
    rw [Real.norm_eq_abs] at hle
    refine le_trans hle ?_
    have heval : ∫ u in (0 : ℝ)..t, C * u ^ m / (m ! : ℝ) = C * t ^ (m + 1) / ((m + 1)! : ℝ) := by
      have hdiv : (fun u : ℝ ↦ C * u ^ m / (m ! : ℝ)) = fun u : ℝ ↦ (C / (m ! : ℝ)) * u ^ m := by
        ext u; ring
      rw [hdiv, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast
      field_simp [hm1, hmf]
    rw [heval]

/-- Existence of a non-negative uniform bound `C` for `|B_p(0) - B_p(t)|` on `[0, 1]`. -/
lemma exists_bound_iteratedBernoulliAntideriv_zero (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedBernoulliAntideriv p 0 t| ≤ C := by
  have hcont : ContinuousOn (fun t : ℝ ↦ |iteratedBernoulliAntideriv p 0 t|) (Set.Icc 0 1) :=
    (continuous_iteratedBernoulliAntideriv p 0).abs.continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
  exact ⟨|iteratedBernoulliAntideriv p 0 t₀|, abs_nonneg _, fun t ht ↦ hmax ht⟩

/-! ### Explicit Bernoulli numbers for even indices `6, 8, 10` -/

private lemma bernoulli_three : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]

private lemma bernoulli_five : bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)

/-- Explicit value of the sixth Bernoulli number `B_6 = 1 / 42`. -/
lemma bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [show (7 : ℕ) ≠ 1 by omega, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four,
    bernoulli_five] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_seven : bernoulli 7 = 0 :=
  bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)

/-- Explicit value of the eighth Bernoulli number `B_8 = -1 / 30`. -/
lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [show (9 : ℕ) ≠ 1 by omega, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four,
    bernoulli_five, bernoulli_six, bernoulli_seven] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_nine : bernoulli 9 = 0 :=
  bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)

/-- Explicit value of the tenth Bernoulli number `B_{10} = 5 / 66`. -/
lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [show (11 : ℕ) ≠ 1 by omega, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four,
    bernoulli_five, bernoulli_six, bernoulli_seven, bernoulli_eight, bernoulli_nine] at h
  norm_num [Nat.choose] at h
  linarith

end Papers.arxiv_2605_28610
