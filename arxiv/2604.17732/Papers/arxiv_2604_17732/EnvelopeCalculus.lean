module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quadratic Envelope Calculus for Tempered Stable Rejection Bounds

This module develops the one-dimensional calculus estimates underlying the half-normal rejection
sampling envelopes for fully left-skewed tempered stable distributions in the infinite-variation
regime ($\alpha \in [1, 2)$):

1. **Power-tilt quadratic upper bound**: for $p > 2$ and $a, b > 0$, the function
   $L(x) = a x - b x^p$ attains its positive stationary point at
   $m = (a / (b p))^{1 / (p - 1)}$ and satisfies the concave quadratic upper bound
   $L(x) \le L(m) - \frac{|L''(m)|}{2} (x - m)^2$ for all $x \ge m$, with
   $|L''(m)| = b p (p - 1) m^{p - 2}$. We also prove that the threshold $p > 2$ is sharp by
   exhibiting an explicit violation at $p = 3 / 2$.
2. **Sharp gamma-mode upper bound**: for all $t \ge 0$ and $a, b > 0$,
   $t^a e^{-b t} \le (a / b)^a e^{-a}$, with equality at $t = a / b$.
3. **Exponential-tilt quadratic upper bound**: for $a, b, c > 0$, the function
   $L(x) = a x - c e^{b x}$ attains its global stationary point at
   $m = \frac{1}{b} \log\left(\frac{a}{b c}\right)$ and satisfies
   $L(x) \le L(m) - \frac{a b}{2} (x - m)^2 =
     \frac{a}{b}\left(\log\left(\frac{a}{b c}\right) - 1\right) - \frac{a b}{2} (x - m)^2$
   for all $x \ge m$.

## Main declarations

- `powerTilt`, `powerTilt_def`, `powerTilt_apply`: the power-tilted function
  $L(x) = a x - b x^p$.
- `powerTiltMode`, `powerTiltMode_def`, `powerTiltMode_apply`, `powerTiltMode_pos`: the positive
  stationary point $m = (a / (b p))^{1 / (p - 1)}$ and its strict positivity.
- `deriv_powerTilt`, `deriv_powerTilt_mode_eq_zero`, `iteratedDeriv_two_powerTilt`,
  `abs_iteratedDeriv_two_powerTilt_mode`, `powerTilt_mode_eq`: first and second derivatives and
  modal value of `powerTilt`.
- `powerTilt_le_quadratic_iteratedDeriv`, `powerTilt_le_quadratic`: quadratic upper envelope of
  `powerTilt` on $[m, \infty)$ for $p > 2$.
- `not_powerTilt_le_quadratic_of_lt_two`: sharpness witness showing the quadratic upper bound fails
  on $[m, \infty)$ when $p = 3 / 2 < 2$.
- `rpow_mul_exp_neg_mul_le`, `rpow_mul_exp_neg_mul_eq_at_mode`: sharp upper bound
  $t^a e^{-b t} \le (a / b)^a e^{-a}$ for $t \ge 0$, $a, b > 0$, and attainment at $t = a / b$.
- `expTilt`, `expTilt_def`, `expTilt_apply`: the exponentially tilted function
  $L(x) = a x - c e^{b x}$.
- `expTiltMode`, `expTiltMode_def`, `expTiltMode_apply`: the stationary point
  $m = \frac{1}{b} \log\left(\frac{a}{b c}\right)$.
- `deriv_expTilt`, `deriv_expTilt_mode_eq_zero`, `expTilt_mode_eq`: derivative and modal value of
  `expTilt`.
- `expTilt_le_quadratic`, `expTilt_le_explicit_quadratic`: quadratic upper envelope of `expTilt` on
  $[m, \infty)$ for $a, b, c > 0$.

## Source correspondence

- `SimInfVar.tex`:
  - `\label{lemma: Taylor}` (part 1): `powerTilt`, `powerTiltMode`, `powerTiltMode_pos`,
    `deriv_powerTilt`, `deriv_powerTilt_mode_eq_zero`, `iteratedDeriv_two_powerTilt`,
    `abs_iteratedDeriv_two_powerTilt_mode`, `powerTilt_mode_eq`,
    `powerTilt_le_quadratic_iteratedDeriv`, `powerTilt_le_quadratic`,
    `not_powerTilt_le_quadratic_of_lt_two`.
  - `\label{eq: bound with exp}` (`\label{lemma: Taylor}`, part 2):
    `rpow_mul_exp_neg_mul_le`, `rpow_mul_exp_neg_mul_eq_at_mode`.
  - `\label{lemma: Taylor a1}`: `expTilt`, `expTiltMode`, `deriv_expTilt`,
    `deriv_expTilt_mode_eq_zero`, `expTilt_mode_eq`, `expTilt_le_quadratic`,
    `expTilt_le_explicit_quadratic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Set

/-! ### Elementary Second-Derivative Envelope Principle on Half-Lines -/

private lemma le_zero_on_Ici_of_second_deriv_nonpos (g g' g'' : ℝ → ℝ) {m x : ℝ}
    (hm0 : g m = 0) (hm1 : g' m = 0)
    (hg : ∀ u ∈ Set.Ici m, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Ici m, HasDerivAt g' (g'' u) u)
    (hg'' : ∀ u ∈ Set.Ici m, g'' u ≤ 0)
    (hx : m ≤ x) :
    g x ≤ 0 := by
  have hg'_anti : AntitoneOn g' (Set.Ici m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici m)
      (fun u hu ↦ (hg' u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg' u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hg' u (interior_subset hu)).deriv]
    exact hg'' u (interior_subset hu)
  have hg_anti : AntitoneOn g (Set.Ici m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici m)
      (fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hg u (interior_subset hu)).deriv, ← hm1]
    exact hg'_anti (le_rfl : m ∈ Set.Ici m) (interior_subset hu) (interior_subset hu)
  simpa only [hm0] using hg_anti (le_rfl : m ∈ Set.Ici m) hx hx

/-! ### Power-Tilt Quadratic Envelope (`p > 2`) -/

/-- The power-tilted function `L(x) = a * x - b * x ^ p` on `ℝ`. -/
def powerTilt (a b p x : ℝ) : ℝ :=
  a * x - b * x ^ p

/-- Definitional unfolding of `powerTilt`. -/
lemma powerTilt_def (a b p x : ℝ) : powerTilt a b p x = a * x - b * x ^ p :=
  rfl

/-- Evaluation of `powerTilt` at `x`. -/
@[simp, grind =]
lemma powerTilt_apply (a b p x : ℝ) : powerTilt a b p x = a * x - b * x ^ p :=
  rfl

/-- Stationary point `m = (a / (b * p)) ^ (1 / (p - 1))` of `powerTilt a b p` on `(0, ∞)`. -/
def powerTiltMode (a b p : ℝ) : ℝ :=
  (a / (b * p)) ^ (1 / (p - 1))

/-- Definitional unfolding of `powerTiltMode`. -/
lemma powerTiltMode_def (a b p : ℝ) : powerTiltMode a b p = (a / (b * p)) ^ (1 / (p - 1)) :=
  rfl

/-- Evaluation of `powerTiltMode`. -/
@[simp, grind =]
lemma powerTiltMode_apply (a b p : ℝ) : powerTiltMode a b p = (a / (b * p)) ^ (1 / (p - 1)) :=
  rfl

/-- For `2 < p`, `0 < a`, and `0 < b`, the mode `powerTiltMode a b p` is strictly positive. -/
theorem powerTiltMode_pos {a b p : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    0 < powerTiltMode a b p := by
  have hp0 : 0 < p := by linarith
  rw [powerTiltMode_def]
  exact Real.rpow_pos_of_pos (div_pos ha (mul_pos hb hp0)) (1 / (p - 1))

private lemma hasDerivAt_powerTilt (a b p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerTilt a b p) (a - b * p * x ^ (p - 1)) x := by
  have h1 := ((hasDerivAt_id' x).const_mul a).congr_deriv (mul_one a)
  have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul b
  exact (h1.fun_sub h2).congr_deriv (by ring)

/-- First derivative of `powerTilt a b p` at any `x > 0`. -/
theorem deriv_powerTilt (a b p : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (powerTilt a b p) x = a - b * p * x ^ (p - 1) :=
  (hasDerivAt_powerTilt a b p hx).deriv

private lemma powerTiltMode_rpow_sub_one {a b p : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    (powerTiltMode a b p) ^ (p - 1) = a / (b * p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hbase : 0 ≤ a / (b * p) := (div_pos ha (mul_pos hb hp0)).le
  rw [powerTiltMode_def, ← Real.rpow_mul hbase, one_div_mul_cancel hp1, Real.rpow_one]

/-- For `2 < p`, `0 < a`, and `0 < b`, the first derivative of `powerTilt a b p` vanishes at
`powerTiltMode a b p`. -/
theorem deriv_powerTilt_mode_eq_zero {a b p : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    deriv (powerTilt a b p) (powerTiltMode a b p) = 0 := by
  have hp0 : 0 < p := by linarith
  have hbp : b * p ≠ 0 := (mul_pos hb hp0).ne'
  rw [deriv_powerTilt a b p (powerTiltMode_pos hp ha hb), powerTiltMode_rpow_sub_one hp ha hb,
    mul_div_cancel₀ a hbp, sub_self]

/-- Second iterated derivative of `powerTilt a b p` at any `x > 0`. -/
theorem iteratedDeriv_two_powerTilt (a b p : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (powerTilt a b p) x = -b * p * (p - 1) * x ^ (p - 2) := by
  have h_eq : deriv (powerTilt a b p) =ᶠ[nhds x] fun y ↦ a - b * p * y ^ (p - 1) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ deriv_powerTilt a b p hy
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h_eq.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ ↦ a - b * p * y ^ (p - 1))
      (0 - b * p * ((p - 1) * x ^ (p - 1 - 1))) x :=
    (hasDerivAt_const x a).sub ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (b * p))
  rw [hd.deriv, show p - 1 - 1 = p - 2 by ring]
  ring

/-- Absolute value of the second derivative of `powerTilt a b p` evaluated at
`powerTiltMode a b p` when `2 < p`, `0 < a`, and `0 < b`. -/
theorem abs_iteratedDeriv_two_powerTilt_mode {a b p : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    |iteratedDeriv 2 (powerTilt a b p) (powerTiltMode a b p)| =
      b * p * (p - 1) * (powerTiltMode a b p) ^ (p - 2) := by
  have hm : 0 < powerTiltMode a b p := powerTiltMode_pos hp ha hb
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpos : 0 ≤ b * p * (p - 1) * (powerTiltMode a b p) ^ (p - 2) := by positivity
  rw [iteratedDeriv_two_powerTilt a b p hm,
    show -b * p * (p - 1) * (powerTiltMode a b p) ^ (p - 2) =
      -(b * p * (p - 1) * (powerTiltMode a b p) ^ (p - 2)) by ring,
    abs_neg, abs_of_nonneg hpos]

/-- Value of `powerTilt a b p` at its stationary point `powerTiltMode a b p` when `2 < p`, `0 < a`,
and `0 < b`. -/
theorem powerTilt_mode_eq {a b p : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    powerTilt a b p (powerTiltMode a b p) =
      a * ((p - 1) / p) * powerTiltMode a b p := by
  have hm : 0 < powerTiltMode a b p := powerTiltMode_pos hp ha hb
  have hp0 : p ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hmp : (powerTiltMode a b p) ^ p = (a / (b * p)) * powerTiltMode a b p := by
    have h_add := Real.rpow_add hm (p - 1) 1
    rw [show p - 1 + 1 = p by ring, powerTiltMode_rpow_sub_one hp ha hb, Real.rpow_one] at h_add
    exact h_add
  rw [powerTilt_def, hmp]
  field_simp

/-- Explicit concave quadratic upper bound for `a * x - b * x ^ p` on `[powerTiltMode a b p, ∞)`
when `2 < p`, `0 < a`, and `0 < b`. -/
theorem powerTilt_le_quadratic {a b p x : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hx : powerTiltMode a b p ≤ x) :
    a * x - b * x ^ p ≤
      (a * powerTiltMode a b p - b * (powerTiltMode a b p) ^ p) -
        (b * p * (p - 1) * (powerTiltMode a b p) ^ (p - 2)) / 2 *
          (x - powerTiltMode a b p) ^ 2 := by
  set m := powerTiltMode a b p
  set c := b * p * (p - 1) * m ^ (p - 2)
  have hm : 0 < m := powerTiltMode_pos hp ha hb
  let g : ℝ → ℝ := fun u ↦ (a * u - b * u ^ p) - (a * m - b * m ^ p) + c / 2 * (u - m) ^ 2
  let g' : ℝ → ℝ := fun u ↦ (a - b * p * u ^ (p - 1)) + c * (u - m)
  let g'' : ℝ → ℝ := fun u ↦ -b * p * (p - 1) * u ^ (p - 2) + c
  have hg_le : g x ≤ 0 := by
    refine le_zero_on_Ici_of_second_deriv_nonpos g g' g'' ?_ ?_ ?_ ?_ ?_ hx
    · dsimp only [g]
      ring
    · have hdm := deriv_powerTilt_mode_eq_zero hp ha hb
      rw [deriv_powerTilt a b p hm] at hdm
      dsimp only [g']
      linarith
    · intro u hu
      have hu0 : 0 < u := hm.trans_le hu
      have hquad :=
        ((HasDerivAt.fun_pow ((hasDerivAt_id' u).sub_const m) 2).const_mul (c / 2)).congr_deriv
          (g' := c * (u - m)) (by ring)
      exact ((hasDerivAt_powerTilt a b p hu0).sub_const (a * m - b * m ^ p)).fun_add hquad
    · intro u hu
      have hu0 : 0 < u := hm.trans_le hu
      have h1 :=
        ((hasDerivAt_const u a).fun_sub
          ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu0.ne')).const_mul
            (b * p))).congr_deriv
          (g' := -b * p * (p - 1) * u ^ (p - 2))
          (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
      have h2 :=
        (((hasDerivAt_id' u).sub_const m).const_mul c).congr_deriv (mul_one c)
      exact h1.fun_add h2
    · intro u hu
      have hp0 : 0 < p := by linarith
      have hp1 : 0 < p - 1 := by linarith
      have hp2 : 0 ≤ p - 2 := by linarith
      have hrpow : m ^ (p - 2) ≤ u ^ (p - 2) := Real.rpow_le_rpow hm.le hu hp2
      have hcoef : 0 ≤ b * p * (p - 1) := by positivity
      have hmul : b * p * (p - 1) * m ^ (p - 2) ≤ b * p * (p - 1) * u ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hrpow hcoef
      dsimp only [g'', c]
      linarith
  dsimp only [g] at hg_le
  linarith

/-- Quadratic upper bound for `powerTilt a b p` on `[powerTiltMode a b p, ∞)` expressed via the
second derivative at the mode when `2 < p`, `0 < a`, and `0 < b`. -/
theorem powerTilt_le_quadratic_iteratedDeriv {a b p x : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hx : powerTiltMode a b p ≤ x) :
    powerTilt a b p x ≤
      powerTilt a b p (powerTiltMode a b p) -
        |iteratedDeriv 2 (powerTilt a b p) (powerTiltMode a b p)| / 2 *
          (x - powerTiltMode a b p) ^ 2 := by
  rw [powerTilt_def, powerTilt_def, abs_iteratedDeriv_two_powerTilt_mode hp ha hb]
  exact powerTilt_le_quadratic hp ha hb hx

/-- Sharpness of the hypothesis `2 < p`: for `p = 3 / 2 < 2`, `a = 3 / 2 > 0`, and `b = 1 > 0`,
there exists `x ≥ powerTiltMode (3 / 2) 1 (3 / 2)` where `powerTilt (3 / 2) 1 (3 / 2) x` strictly
exceeds its second-order Taylor quadratic model around the mode. -/
theorem not_powerTilt_le_quadratic_of_lt_two :
    ∃ x ≥ powerTiltMode (3 / 2) 1 (3 / 2),
      powerTilt (3 / 2) 1 (3 / 2) (powerTiltMode (3 / 2) 1 (3 / 2)) -
          |iteratedDeriv 2 (powerTilt (3 / 2) 1 (3 / 2))
            (powerTiltMode (3 / 2) 1 (3 / 2))| / 2 *
            (x - powerTiltMode (3 / 2) 1 (3 / 2)) ^ 2 <
        powerTilt (3 / 2) 1 (3 / 2) x := by
  have hm : powerTiltMode (3 / 2) 1 (3 / 2) = 1 := by
    rw [powerTiltMode_def]
    norm_num
  refine ⟨4, by linarith [hm], ?_⟩
  rw [hm, iteratedDeriv_two_powerTilt (3 / 2) 1 (3 / 2) zero_lt_one, powerTilt_def, powerTilt_def]
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h4]
  norm_num

/-! ### Sharp Gamma-Mode Upper Bound (`t ^ a * exp (-b * t)`) -/

/-- For all `t ≥ 0`, `a > 0`, and `b > 0`, `t ^ a * exp (-b * t) ≤ (a / b) ^ a * exp (-a)`. -/
theorem rpow_mul_exp_neg_mul_le {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    t ^ a * Real.exp (-b * t) ≤ (a / b) ^ a * Real.exp (-a) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow ha.ne', zero_mul]
    positivity
  · set u := b * t / a
    have hu : 0 < u := div_pos (mul_pos hb ht_pos) ha
    have hu_exp : u ≤ Real.exp (u - 1) := by
      linarith [Real.add_one_le_exp (u - 1)]
    have hrpow : u ^ a ≤ Real.exp (b * t - a) := by
      calc
        u ^ a ≤ (Real.exp (u - 1)) ^ a := Real.rpow_le_rpow hu.le hu_exp ha.le
        _ = Real.exp ((u - 1) * a) := (Real.exp_mul (u - 1) a).symm
        _ = Real.exp (b * t - a) := by
          congr 1
          dsimp only [u]
          field_simp [ha.ne']
    have ht_eq : t ^ a = (a / b) ^ a * u ^ a := by
      have htu : t = a / b * u := by
        dsimp only [u]
        field_simp [ha.ne', hb.ne']
      nth_rw 1 [htu]
      exact Real.mul_rpow (div_pos ha hb).le hu.le
    calc
      t ^ a * Real.exp (-b * t) = (a / b) ^ a * u ^ a * Real.exp (-b * t) := by rw [ht_eq]
      _ ≤ (a / b) ^ a * Real.exp (b * t - a) * Real.exp (-b * t) := by
        gcongr
      _ = (a / b) ^ a * (Real.exp (b * t - a) * Real.exp (-b * t)) := by ring
      _ = (a / b) ^ a * Real.exp (-a) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- At the positive mode `t = a / b` (`0 < a`, `0 < b`), `t ^ a * exp (-b * t)` attains the upper
bound `(a / b) ^ a * exp (-a)`. -/
theorem rpow_mul_exp_neg_mul_eq_at_mode {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ a * Real.exp (-b * (a / b)) = (a / b) ^ a * Real.exp (-a) := by
  have hab : 0 < a / b := div_pos ha hb
  rw [Real.rpow_def_of_pos hab, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hb.ne']

/-! ### Exponential-Tilt Quadratic Envelope (`α = 1` Case) -/

/-- The exponentially tilted linear function `L(x) = a * x - c * exp (b * x)` on `ℝ`. -/
def expTilt (a b c x : ℝ) : ℝ :=
  a * x - c * Real.exp (b * x)

/-- Definitional unfolding of `expTilt`. -/
lemma expTilt_def (a b c x : ℝ) : expTilt a b c x = a * x - c * Real.exp (b * x) :=
  rfl

/-- Evaluation of `expTilt` at `x`. -/
@[simp, grind =]
lemma expTilt_apply (a b c x : ℝ) : expTilt a b c x = a * x - c * Real.exp (b * x) :=
  rfl

/-- Stationary point `m = (1 / b) * log (a / (b * c))` of `expTilt a b c`. -/
def expTiltMode (a b c : ℝ) : ℝ :=
  (1 / b) * Real.log (a / (b * c))

/-- Definitional unfolding of `expTiltMode`. -/
lemma expTiltMode_def (a b c : ℝ) : expTiltMode a b c = (1 / b) * Real.log (a / (b * c)) :=
  rfl

/-- Evaluation of `expTiltMode`. -/
@[simp, grind =]
lemma expTiltMode_apply (a b c : ℝ) : expTiltMode a b c = (1 / b) * Real.log (a / (b * c)) :=
  rfl

private lemma hasDerivAt_expTilt (a b c x : ℝ) :
    HasDerivAt (expTilt a b c) (a - b * c * Real.exp (b * x)) x := by
  have h1 := ((hasDerivAt_id' x).const_mul a).congr_deriv (mul_one a)
  have hexp := (((hasDerivAt_id' x).const_mul b).congr_deriv (mul_one b)).exp
  exact (h1.fun_sub (hexp.const_mul c)).congr_deriv (by ring)

/-- First derivative of `expTilt a b c` at `x`. -/
theorem deriv_expTilt (a b c x : ℝ) :
    deriv (expTilt a b c) x = a - b * c * Real.exp (b * x) :=
  (hasDerivAt_expTilt a b c x).deriv

private lemma exp_mul_expTiltMode {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.exp (b * expTiltMode a b c) = a / (b * c) := by
  have habc : 0 < a / (b * c) := div_pos ha (mul_pos hb hc)
  rw [expTiltMode_def, ← mul_assoc, mul_one_div_cancel hb.ne', one_mul, Real.exp_log habc]

/-- For `0 < a`, `0 < b`, and `0 < c`, the first derivative of `expTilt a b c` vanishes at
`expTiltMode a b c`. -/
theorem deriv_expTilt_mode_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    deriv (expTilt a b c) (expTiltMode a b c) = 0 := by
  have hbc : b * c ≠ 0 := (mul_pos hb hc).ne'
  rw [deriv_expTilt, exp_mul_expTiltMode ha hb hc, mul_div_cancel₀ a hbc, sub_self]

/-- Value of `expTilt a b c` at its stationary point `expTiltMode a b c` when `0 < a`, `0 < b`,
and `0 < c`. -/
theorem expTilt_mode_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    expTilt a b c (expTiltMode a b c) = (a / b) * (Real.log (a / (b * c)) - 1) := by
  rw [expTilt_def, exp_mul_expTiltMode ha hb hc, expTiltMode_def]
  field_simp [hb.ne', hc.ne']

/-- Concave quadratic upper bound for `expTilt a b c` on `[expTiltMode a b c, ∞)` when `0 < a`,
`0 < b`, and `0 < c`. -/
theorem expTilt_le_quadratic {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : expTiltMode a b c ≤ x) :
    expTilt a b c x ≤
      expTilt a b c (expTiltMode a b c) - (a * b / 2) * (x - expTiltMode a b c) ^ 2 := by
  set m := expTiltMode a b c
  let g : ℝ → ℝ := fun u ↦ expTilt a b c u - expTilt a b c m + (a * b / 2) * (u - m) ^ 2
  let g' : ℝ → ℝ := fun u ↦ (a - b * c * Real.exp (b * u)) + a * b * (u - m)
  let g'' : ℝ → ℝ := fun u ↦ -(b ^ 2 * c * Real.exp (b * u)) + a * b
  have hg_le : g x ≤ 0 := by
    refine le_zero_on_Ici_of_second_deriv_nonpos g g' g'' ?_ ?_ ?_ ?_ ?_ hx
    · dsimp only [g]
      ring
    · have hdm := deriv_expTilt_mode_eq_zero ha hb hc
      rw [deriv_expTilt] at hdm
      dsimp only [g']
      linarith
    · intro u _
      have hquad :=
        ((HasDerivAt.fun_pow ((hasDerivAt_id' u).sub_const m) 2).const_mul (a * b / 2)).congr_deriv
          (g' := a * b * (u - m)) (by ring)
      exact ((hasDerivAt_expTilt a b c u).sub_const (expTilt a b c m)).fun_add hquad
    · intro u _
      have hexp := (((hasDerivAt_id' u).const_mul b).congr_deriv (mul_one b)).exp
      have h1 :=
        ((hasDerivAt_const u a).fun_sub (hexp.const_mul (b * c))).congr_deriv
          (g' := -(b ^ 2 * c * Real.exp (b * u))) (by ring)
      have h2 :=
        (((hasDerivAt_id' u).sub_const m).const_mul (a * b)).congr_deriv (mul_one (a * b))
      exact h1.fun_add h2
    · intro u hu
      have hexp_le : a / (b * c) ≤ Real.exp (b * u) := by
        rw [← exp_mul_expTiltMode ha hb hc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hb.le)
      have hmul : b ^ 2 * c * (a / (b * c)) ≤ b ^ 2 * c * Real.exp (b * u) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hcancel : b ^ 2 * c * (a / (b * c)) = a * b := by
        field_simp [hb.ne', hc.ne']
      dsimp only [g'']
      linarith
  dsimp only [g] at hg_le
  linarith

/-- Explicit concave quadratic upper bound for `a * x - c * exp (b * x)` on
`[expTiltMode a b c, ∞)` when `0 < a`, `0 < b`, and `0 < c`. -/
theorem expTilt_le_explicit_quadratic {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : expTiltMode a b c ≤ x) :
    a * x - c * Real.exp (b * x) ≤
      (a / b) * (Real.log (a / (b * c)) - 1) -
        (a * b / 2) * (x - expTiltMode a b c) ^ 2 := by
  have h := expTilt_le_quadratic ha hb hc hx
  rwa [expTilt_def, expTilt_mode_eq ha hb hc] at h

end Papers.arxiv_2604_17732

end
