module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15272.DeformedBinomial

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# Section 4 (Part I): Lucas-Pantograph Exponential Function & Functional-Differential Equations

This file formalizes Section 4 (lines 439–485) and the Pantograph ODE specialization of
Section 1 (Eqs. (1)–(3)) of Ronald
Orozco López, *Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic Functions*
(`arXiv:2601.15272`, v1, 2026-01-21).

We cover:
* Power-series complex and Lucas differentiation helpers (`hasDerivAt_powerSeries`,
  `differentiable_powerSeries`, `lucasDerivST_powerSeries`);
* Definition 5 (`\label{def_uexp}`, Eqs. (35)–(39)): the Lucas-Pantograph exponential function
  `lucasExp s t u z` and its canonical specializations `lucasExpOne` (`u = 1`), `lucasExpNegT`
  (`u = -t`), `lucasExpPlus` (`u = φ`), and `lucasExpMinus` (`u = ϕ`), plus the classical
  Pantograph specialization `s = 2, t = -1` and its functional-differential
  equation `f'(x) = f(u * x), f(0) = 1`;
* entire convergence (`‖u‖ < ‖φ‖`) and disk convergence (`‖u‖ ≤ ‖φ‖`) via `q`-factorial lower
  bounds, termwise complex differentiability, the Lucas-Pantograph functional-differential
  equation `D_{s,t}(z ↦ lucasExp s t u (a * z)) z = a * lucasExp s t u (a * u * z)`, its
  definite Lucas-antiderivative (Eq. (40)), and Theorem 4 (Eq. (41), `k`-th iterated Lucas
  derivative).

## Source correspondence

* `main.tex` (Section 1 lines 107–117; Section 4 lines 439–485):
  * Definition 5 (`\label{def_uexp}`, Eqs. (35)–(39)): `lucasExp`, `lucasExpOne`, `lucasExpNegT`,
    `lucasExpPlus`, `lucasExpMinus`
  * Classical Pantograph specialization (`\label{P-exp}`, Eqs. (2)–(3)):
    `lucasU_two_one`, `lucasFactorial_two_one`, `lucasExp_two_neg_one_eq_pantograph`,
    `hasDerivAt_lucasExp_two_neg_one`, `deriv_lucasExp_two_neg_one`,
    `lucasExp_two_neg_one_zero`
  * Functional-differential equation & Eq. (40): `lucasDerivST_lucasExp_mul`,
    `lucasDerivST_lucasExp`, `lucasIntegral_lucasExp_mul`, `lucasIntegral_lucasExp`
  * Theorem 4 (Eq. (41), lines 472–484): `iterate_lucasDerivST_lucasExp`
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Power-Series Calculus Helpers for Lucas Differentiation -/

section PowerSeriesHelpers

/-- Elementary bound `(m + 1) * R ^ m ≤ (R + 1) ^ (m + 1)` for `0 < R`, via Bernoulli's
inequality. -/
private lemma nat_succ_mul_pow_le_add_one_pow {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * R ^ m ≤ (R + 1) ^ (m + 1) := by
  have hx : (-2 : ℝ) ≤ 1 / R := by linarith [show (0 : ℝ) < 1 / R by positivity]
  have hbern := one_add_mul_le_pow hx (m + 1)
  have h1 : ((m + 1 : ℕ) : ℝ) * (1 / R) ≤ (1 + 1 / R) ^ (m + 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (pow_pos hR (m + 1)).le
  have hlhs : ((m + 1 : ℕ) : ℝ) * (1 / R) * R ^ (m + 1) = ((m + 1 : ℕ) : ℝ) * R ^ m := by
    rw [pow_succ]
    field_simp [hR.ne']
  have hrhs : (1 + 1 / R) ^ (m + 1) * R ^ (m + 1) = (R + 1) ^ (m + 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hR.ne']
  linarith

/-- Product expansion of `QAnalogue.qFactorial` over `Finset.range n`. -/
private lemma qFactorial_eq_prod_range (q : ℂ) (n : ℕ) :
    QAnalogue.qFactorial q n = ∏ k ∈ Finset.range n, QAnalogue.qInt q (k + 1) := by
  induction n with
  | zero => simp [QAnalogue.qFactorial_zero]
  | succ k ih =>
    rw [QAnalogue.qFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

/-- Any pair `(φ, ϕ)` with `φ + ϕ = s` and `φ * ϕ = -t` computes the same Lucas derivative
`lucasDeriv φ ϕ f x = lucasDerivST s t f x` (by symmetry `lucasDeriv_swap`). -/
theorem lucasDeriv_eq_lucasDerivST {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (f : ℂ → ℂ) (x : ℂ) :
    lucasDeriv φ ϕ f x = lucasDerivST s t f x := by
  rw [lucasDerivST_def]
  have hsq : (φ - ϕ) ^ 2 = (lucasRootPlus s t - lucasRootMinus s t) ^ 2 := by
    have h1 : (φ - ϕ) ^ 2 = (φ + ϕ) ^ 2 - 4 * (φ * ϕ) := by ring
    have h2 :
        (lucasRootPlus s t - lucasRootMinus s t) ^ 2 =
          (lucasRootPlus s t + lucasRootMinus s t) ^ 2 -
            4 * (lucasRootPlus s t * lucasRootMinus s t) := by ring
    rw [h1, h2, hsum, hprod, lucasRootPlus_add_lucasRootMinus, lucasRootPlus_mul_lucasRootMinus]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hd | hd
  · have hφ : φ = lucasRootPlus s t := by
      have hs := hsum.trans (lucasRootPlus_add_lucasRootMinus s t).symm
      linear_combination (hs + hd) / 2
    have hϕ : ϕ = lucasRootMinus s t := by
      have hs := hsum.trans (lucasRootPlus_add_lucasRootMinus s t).symm
      linear_combination (hs - hd) / 2
    rw [hφ, hϕ]
  · have hφ : φ = lucasRootMinus s t := by
      have hs := hsum.trans (lucasRootPlus_add_lucasRootMinus s t).symm
      linear_combination (hs + hd) / 2
    have hϕ : ϕ = lucasRootPlus s t := by
      have hs := hsum.trans (lucasRootPlus_add_lucasRootMinus s t).symm
      linear_combination (hs - hd) / 2
    rw [hφ, hϕ, lucasDeriv_swap]

/-- Termwise complex differentiation of an entire power series `∑' n : ℕ, c n * z ^ n`. -/
theorem hasDerivAt_powerSeries {c : ℕ → ℂ}
    (hsumm : ∀ R : ℝ, 0 < R → Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ n) z := by
  set R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hR1 : 0 < R + 1 := by positivity
  have hu : Summable fun n : ℕ ↦ (n : ℝ) * ‖c n‖ * R ^ (n - 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hsumm (R + 1) hR1)
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      calc
        ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * R ^ m
          = ‖c (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * R ^ m) := by ring
        _ ≤ ‖c (m + 1)‖ * (R + 1) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (nat_succ_mul_pow_le_add_one_pow hR m) (norm_nonneg _)
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun w : ℂ ↦ c n * w ^ n) ((n : ℂ) * c n * y ^ (n - 1)) y := by
    intro n y _
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_pow n y).const_mul (c n))
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      ‖(n : ℂ) * c n * y ^ (n - 1)‖ ≤ (n : ℝ) * ‖c n‖ * R ^ (n - 1) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_natCast, norm_pow]
    gcongr
  have hg0 : Summable fun n : ℕ ↦ c n * (0 : ℂ) ^ n := by
    refine Summable.of_norm ?_
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hg0 hz_mem
  have hshift :
      (∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1)) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ n := by
    have hterm_summ : Summable fun n : ℕ ↦ (n : ℂ) * c n * z ^ (n - 1) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hg' n z hz_mem) hu
    rw [hterm_summ.tsum_eq_zero_add]
    simp
  rwa [hshift] at hd

/-- Complex differentiability on `ℂ` of an entire power series `∑' n : ℕ, c n * z ^ n`. -/
theorem differentiable_powerSeries {c : ℕ → ℂ}
    (hsumm : ∀ R : ℝ, 0 < R → Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    Differentiable ℂ fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n :=
  fun z ↦ (hasDerivAt_powerSeries hsumm z).differentiableAt

/-- Derivative at `0` of an entire power series `∑' n : ℕ, c n * z ^ n` equals `c 1`. -/
theorem deriv_powerSeries_zero {c : ℕ → ℂ}
    (hsumm : ∀ R : ℝ, 0 < R → Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    deriv (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) 0 = c 1 := by
  rw [(hasDerivAt_powerSeries hsumm 0).deriv, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Termwise Lucas differentiation `D_{s,t}` of an entire power series `∑' n : ℕ, c n * z ^ n`
at every `x : ℂ` (both `x ≠ 0` and `x = 0`). -/
theorem lucasDerivST_powerSeries {s t : ℂ} (hΔ : s ^ 2 + 4 * t ≠ 0) {c : ℕ → ℂ}
    (hsumm : ∀ R : ℝ, 0 < R → Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) (x : ℂ) :
    lucasDerivST s t (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) x =
      ∑' n : ℕ, lucasU s (-t) (n + 1) * c (n + 1) * x ^ n := by
  have hsumm_pt : ∀ w : ℂ, Summable fun n : ℕ ↦ c n * w ^ n := by
    intro w
    refine Summable.of_norm ?_
    have h1 := hsumm (‖w‖ + 1) (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [norm_mul, norm_pow]
    gcongr
    linarith
  by_cases hx : x = 0
  · subst hx
    rw [lucasDerivST_zero, deriv_powerSeries_zero hsumm, tsum_eq_single 0]
    · simp [lucasU_one]
    · intro n hn
      simp [hn]
  · have hne : lucasRootPlus s t ≠ lucasRootMinus s t :=
      (lucasRootPlus_ne_lucasRootMinus_iff s t).mpr hΔ
    rw [lucasDerivST_of_ne_zero s t _ hx]
    have hdiff :
        (∑' n : ℕ, c n * (lucasRootPlus s t * x) ^ n) -
          (∑' n : ℕ, c n * (lucasRootMinus s t * x) ^ n) =
        ∑' n : ℕ,
          (c n * (lucasRootPlus s t * x) ^ n - c n * (lucasRootMinus s t * x) ^ n) :=
      (Summable.tsum_sub (hsumm_pt _) (hsumm_pt _)).symm
    have hsub_summ :
        Summable fun n : ℕ ↦
          c n * (lucasRootPlus s t * x) ^ n - c n * (lucasRootMinus s t * x) ^ n :=
      (hsumm_pt _).sub (hsumm_pt _)
    rw [hdiff, ← tsum_div_const, (hsub_summ.div_const _).tsum_eq_zero_add]
    simp only [pow_zero, sub_self, zero_div, zero_add]
    refine tsum_congr fun n ↦ ?_
    have hterm :
        (c (n + 1) * (lucasRootPlus s t * x) ^ (n + 1) -
            c (n + 1) * (lucasRootMinus s t * x) ^ (n + 1)) /
          ((lucasRootPlus s t - lucasRootMinus s t) * x) =
        ((lucasRootPlus s t ^ (n + 1) - lucasRootMinus s t ^ (n + 1)) /
          (lucasRootPlus s t - lucasRootMinus s t)) * c (n + 1) * x ^ n := by
      rw [mul_pow, mul_pow, pow_succ x]
      field_simp [sub_ne_zero.mpr hne, hx]
    rw [hterm, ← lucasU_binet_distinct
      (lucasRootPlus_add_lucasRootMinus s t) (lucasRootPlus_mul_lucasRootMinus s t) hne]

/-- Complex differentiability and derivative `c 1` at `0` for any power series converging on a
positive radius `R₀ > 0`. -/
theorem hasDerivAt_powerSeries_zero_of_summable {c : ℕ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsumm : Summable fun n : ℕ ↦ ‖c n‖ * R₀ ^ n) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n) (c 1) 0 := by
  set r : ℝ := R₀ / 2
  have hr : 0 < r := by positivity
  have hu : Summable fun n : ℕ ↦ (n : ℝ) * ‖c n‖ * r ^ (n - 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hsumm.mul_left (2 / R₀))
    rcases n with _ | m
    · simp only [CharP.cast_eq_zero, zero_mul]
      positivity
    · simp only [Nat.add_sub_cancel]
      have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
      have hrpow : ((m + 1 : ℕ) : ℝ) * r ^ m ≤ (2 / R₀) * R₀ ^ (m + 1) := by
        dsimp only [r]
        rw [div_pow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        calc
          ((m + 1 : ℕ) : ℝ) * (R₀ ^ m / (2 : ℝ) ^ m)
            ≤ (2 : ℝ) ^ (m + 1) * (R₀ ^ m / (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right hm2 (by positivity)
          _ = (2 / R₀) * R₀ ^ (m + 1) := by
              rw [pow_succ (2 : ℝ) m, pow_succ R₀ m]
              field_simp [hR₀.ne', h2pos.ne']
      calc
        ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * r ^ m
          = ‖c (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * r ^ m) := by ring
        _ ≤ ‖c (m + 1)‖ * ((2 / R₀) * R₀ ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
        _ = (2 / R₀) * (‖c (m + 1)‖ * R₀ ^ (m + 1)) := by ring
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun w : ℂ ↦ c n * w ^ n) ((n : ℂ) * c n * y ^ (n - 1)) y := by
    intro n y _
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow n y).const_mul (c n))
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖(n : ℂ) * c n * y ^ (n - 1)‖ ≤ (n : ℝ) * ‖c n‖ * r ^ (n - 1) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_natCast, norm_pow]
    gcongr
  have hg0 : Summable fun n : ℕ ↦ c n * (0 : ℂ) ^ n := by
    refine Summable.of_norm (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_)
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr) hg0
    (Metric.mem_ball_self hr)
  have htsum : (∑' n : ℕ, (n : ℂ) * c n * (0 : ℂ) ^ (n - 1)) = c 1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      rcases n with _ | _ | k
      · simp
      · exact absurd rfl hn
      · simp
  rwa [htsum] at hd

end PowerSeriesHelpers

/-! ### 2. The Lucas-Pantograph Exponential, Specializations & Pantograph ODE -/

section LucasExpDef

/-- The Lucas-Pantograph exponential function `exp_{s,t}(z, u)`, defined as `1 + z` when
`u = 0` and `∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / {n}_{s,t}!)` when `u ≠ 0`. -/
noncomputable def lucasExp (s t u z : ℂ) : ℂ :=
  if u = 0 then 1 + z else ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)

/-- Definitional formula for `lucasExp`. -/
theorem lucasExp_def (s t u z : ℂ) :
    lucasExp s t u z =
      if u = 0 then 1 + z else ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  unfold lucasExp
  rfl

/-- At `u = 0`, `lucasExp s t 0 z = 1 + z`. -/
@[simp]
theorem lucasExp_zero_param (s t z : ℂ) : lucasExp s t 0 z = 1 + z := by
  simp [lucasExp]

/-- For `u ≠ 0`, `lucasExp s t u z` equals its defining infinite series. -/
theorem lucasExp_of_ne_zero (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    lucasExp s t u z = ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  simp [lucasExp, hu]

/-- Unified series representation valid for all `u : ℂ` (including `u = 0`, since
`0 ^ (n.choose 2) = 0` for all `n ≥ 2`). -/
theorem lucasExp_eq_tsum (s t u z : ℂ) :
    lucasExp s t u z = ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  by_cases hu : u = 0
  · subst hu
    have hsumm :
        Summable fun n : ℕ ↦ (0 : ℂ) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hc : 1 ≤ n.choose 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
        exact Nat.div_pos (by nlinarith) two_pos
      rw [zero_pow (by omega : n.choose 2 ≠ 0), zero_mul]
    have hsumm1 :
        Summable fun n : ℕ ↦
          (0 : ℂ) ^ ((n + 1).choose 2) * (z ^ (n + 1) / lucasFactorial s (-t) (n + 1)) :=
      hsumm.comp_injective (add_left_injective 1)
    rw [lucasExp_zero_param, hsumm.tsum_eq_zero_add, hsumm1.tsum_eq_zero_add]
    have hrest :
        (∑' n : ℕ,
          (0 : ℂ) ^ ((n + 1 + 1).choose 2) *
            (z ^ (n + 1 + 1) / lucasFactorial s (-t) (n + 1 + 1))) = 0 := by
      have h0 :
          (fun n : ℕ ↦
            (0 : ℂ) ^ ((n + 1 + 1).choose 2) *
              (z ^ (n + 1 + 1) / lucasFactorial s (-t) (n + 1 + 1))) = fun _ ↦ 0 := by
        funext n
        have hc : 1 ≤ (n + 1 + 1).choose 2 := by
          rw [Nat.choose_two_right, show n + 1 + 1 - 1 = n + 1 by omega]
          exact Nat.div_pos (by nlinarith) two_pos
        rw [zero_pow (by omega : (n + 1 + 1).choose 2 ≠ 0), zero_mul]
      rw [h0, tsum_zero]
    rw [hrest]
    simp [lucasFactorial_one]
  · exact lucasExp_of_ne_zero s t hu z

/-- At `z = 0`, `lucasExp s t u 0 = 1` for all `s, t, u : ℂ`. -/
@[simp]
theorem lucasExp_zero (s t u : ℂ) : lucasExp s t u 0 = 1 := by
  rw [lucasExp_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Specialization `u = 1`: `e_{s,t}(z) = exp_{s,t}(z, 1)`. -/
noncomputable def lucasExpOne (s t z : ℂ) : ℂ :=
  lucasExp s t 1 z

/-- Definitional formula for `lucasExpOne`. -/
theorem lucasExpOne_def (s t z : ℂ) : lucasExpOne s t z = lucasExp s t 1 z := by
  unfold lucasExpOne
  rfl

/-- Unfolding lemma for `lucasExpOne`. -/
@[simp]
theorem lucasExpOne_apply (s t z : ℂ) : lucasExpOne s t z = lucasExp s t 1 z :=
  lucasExpOne_def s t z

/-- Series expansion of `lucasExpOne`. -/
theorem lucasExpOne_eq_tsum (s t z : ℂ) :
    lucasExpOne s t z = ∑' n : ℕ, z ^ n / lucasFactorial s (-t) n := by
  simp [lucasExpOne, lucasExp_eq_tsum]

/-- Specialization `u = -t`: `E_{s,t}(z) = exp_{s,t}(z, -t)`. -/
noncomputable def lucasExpNegT (s t z : ℂ) : ℂ :=
  lucasExp s t (-t) z

/-- Definitional formula for `lucasExpNegT`. -/
theorem lucasExpNegT_def (s t z : ℂ) : lucasExpNegT s t z = lucasExp s t (-t) z := by
  unfold lucasExpNegT
  rfl

/-- Unfolding lemma for `lucasExpNegT`. -/
@[simp]
theorem lucasExpNegT_apply (s t z : ℂ) : lucasExpNegT s t z = lucasExp s t (-t) z :=
  lucasExpNegT_def s t z

/-- Series expansion of `lucasExpNegT`. -/
theorem lucasExpNegT_eq_tsum (s t z : ℂ) :
    lucasExpNegT s t z =
      ∑' n : ℕ, (-t) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  rw [lucasExpNegT_def, lucasExp_eq_tsum]

/-- Specialization `u = φ`: `Exp_{s,t}(z) = exp_{s,t}(z, φ)`. -/
noncomputable def lucasExpPlus (s t z : ℂ) : ℂ :=
  lucasExp s t (lucasRootPlus s t) z

/-- Definitional formula for `lucasExpPlus`. -/
theorem lucasExpPlus_def (s t z : ℂ) :
    lucasExpPlus s t z = lucasExp s t (lucasRootPlus s t) z := by
  unfold lucasExpPlus
  rfl

/-- Unfolding lemma for `lucasExpPlus`. -/
@[simp]
theorem lucasExpPlus_apply (s t z : ℂ) :
    lucasExpPlus s t z = lucasExp s t (lucasRootPlus s t) z :=
  lucasExpPlus_def s t z

/-- Series expansion of `lucasExpPlus`. -/
theorem lucasExpPlus_eq_tsum (s t z : ℂ) :
    lucasExpPlus s t z =
      ∑' n : ℕ, (lucasRootPlus s t) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  rw [lucasExpPlus_def, lucasExp_eq_tsum]

/-- Specialization `u = ϕ`: `Exp'_{s,t}(z) = exp_{s,t}(z, ϕ)`. -/
noncomputable def lucasExpMinus (s t z : ℂ) : ℂ :=
  lucasExp s t (lucasRootMinus s t) z

/-- Definitional formula for `lucasExpMinus`. -/
theorem lucasExpMinus_def (s t z : ℂ) :
    lucasExpMinus s t z = lucasExp s t (lucasRootMinus s t) z := by
  unfold lucasExpMinus
  rfl

/-- Unfolding lemma for `lucasExpMinus`. -/
@[simp]
theorem lucasExpMinus_apply (s t z : ℂ) :
    lucasExpMinus s t z = lucasExp s t (lucasRootMinus s t) z :=
  lucasExpMinus_def s t z

/-- Series expansion of `lucasExpMinus`. -/
theorem lucasExpMinus_eq_tsum (s t z : ℂ) :
    lucasExpMinus s t z =
      ∑' n : ℕ, (lucasRootMinus s t) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) := by
  rw [lucasExpMinus_def, lucasExp_eq_tsum]

/-- Classical Lucas evaluation at `(s, t) = (2, -1)`: `{n}_{2,-1} = n`. -/
theorem lucasU_two_one (n : ℕ) : lucasU 2 (-(-1 : ℂ)) n = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [lucasU_add_two, ih0, ih1]
    push_cast
    ring

/-- Classical Lucastorial evaluation at `(s, t) = (2, -1)`: `{n}_{2,-1}! = n!`. -/
theorem lucasFactorial_two_one (n : ℕ) :
    lucasFactorial 2 (-(-1 : ℂ)) n = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [lucasFactorial_succ, ih, lucasU_two_one, Nat.factorial_succ]
    push_cast
    ring

/-- Classical Pantograph specialization (`s = 2, t = -1`): `lucasExp 2 (-1) u z` equals the
classical Pantograph exponential `∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / n!)`. -/
theorem lucasExp_two_neg_one_eq_pantograph (u z : ℂ) :
    lucasExp 2 (-1) u z = ∑' n : ℕ, u ^ (n.choose 2) * (z ^ n / (n.factorial : ℂ)) := by
  rw [lucasExp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [lucasFactorial_two_one]

/-- Entire power-series majorant for the classical Pantograph exponential `lucasExp 2 (-1) u`
whenever `‖u‖ ≤ 1`. -/
theorem summable_norm_lucasExp_two_neg_one {u : ℂ} (hu : ‖u‖ ≤ 1) (R : ℝ) (hR : 0 < R) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) / (n.factorial : ℂ)‖ * R ^ n := by
  have hreal : Summable fun n : ℕ ↦ R ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial R
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hreal
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hu_pow : ‖u‖ ^ (n.choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    (‖u‖ ^ (n.choose 2) / (n.factorial : ℝ)) * R ^ n
      ≤ (1 / (n.factorial : ℝ)) * R ^ n := by gcongr
    _ = R ^ n / (n.factorial : ℝ) := by ring

/-- Classical Pantograph exponential `lucasExp 2 (-1) u` satisfies `f'(x) = f(u * x)` for every
`‖u‖ ≤ 1` and `x : ℂ`. -/
theorem hasDerivAt_lucasExp_two_neg_one {u : ℂ} (hu : ‖u‖ ≤ 1) (x : ℂ) :
    HasDerivAt (lucasExp 2 (-1) u) (lucasExp 2 (-1) u (u * x)) x := by
  have heq : lucasExp 2 (-1) u =
      fun w : ℂ ↦ ∑' n : ℕ, (u ^ (n.choose 2) / (n.factorial : ℂ)) * w ^ n := by
    funext w
    rw [lucasExp_two_neg_one_eq_pantograph]
    refine tsum_congr fun _ ↦ ?_
    ring
  rw [heq]
  have hd := hasDerivAt_powerSeries (summable_norm_lucasExp_two_neg_one hu) x
  have hrhs :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
          (u ^ ((n + 1).choose 2) / ((n + 1).factorial : ℂ)) * x ^ n) =
        ∑' n : ℕ, (u ^ (n.choose 2) / (n.factorial : ℂ)) * (u * x) ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [choose_two_add n 1]
      norm_num
    rw [hch, pow_add u, mul_pow, Nat.factorial_succ]
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast
    field_simp [hfn, hn1]
  rwa [hrhs] at hd

/-- Classical Pantograph ODE in `deriv` form:
`deriv (lucasExp 2 (-1) u) x = lucasExp 2 (-1) u (u * x)` for `‖u‖ ≤ 1` and all `x : ℂ`. -/
theorem deriv_lucasExp_two_neg_one {u : ℂ} (hu : ‖u‖ ≤ 1) (x : ℂ) :
    deriv (lucasExp 2 (-1) u) x = lucasExp 2 (-1) u (u * x) :=
  (hasDerivAt_lucasExp_two_neg_one hu x).deriv

/-- Initial condition for the classical Pantograph exponential: `lucasExp 2 (-1) u 0 = 1`. -/
theorem lucasExp_two_neg_one_zero (u : ℂ) : lucasExp 2 (-1) u 0 = 1 :=
  lucasExp_zero 2 (-1) u

end LucasExpDef

/-! ### 3. Convergence, Analyticity & Pantograph Functional-Differential Equations -/

section ConvergenceAndFDE

/-- Discriminant nonvanishing from `φ + ϕ = s`, `φ * ϕ = -t`, and `‖ϕ‖ < ‖φ‖`. -/
theorem disc_ne_zero_of_norm_lt {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hlt : ‖ϕ‖ < ‖φ‖) :
    s ^ 2 + 4 * t ≠ 0 := by
  have hne : φ ≠ ϕ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have h4t : 4 * t = -4 * (φ * ϕ) := by linear_combination 4 * hprod
  rw [← hsum, h4t]
  intro hz
  apply hne
  have hsq : (φ - ϕ) ^ 2 = 0 := by linear_combination hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Lower bound on `‖lucasFactorial s (-t) n‖` when `φ + ϕ = s`, `φ * ϕ = -t`, `φ ≠ 0`, and
`‖ϕ‖ < ‖φ‖`:
`‖lucasFactorial s (-t) n‖ ≥ ‖φ‖ ^ (n.choose 2) * ((1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) ^ n`. -/
theorem norm_lucasFactorial_ge {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (n : ℕ) :
    ‖φ‖ ^ (n.choose 2) * ((1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) ^ n ≤
      ‖lucasFactorial s (-t) n‖ := by
  set q : ℂ := ϕ / φ
  have hq_lt : ‖q‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have hq_ne1 : q ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hq_lt
    exact lt_irrefl 1 hq_lt
  have hfac : lucasFactorial s (-t) n = φ ^ (n.choose 2) * QAnalogue.qFactorial q n := by
    rw [← hsum, ← hprod]
    exact lucasFactorial_eq_pow_mul_qFactorial hφ n
  rw [hfac, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [qFactorial_eq_prod_range, norm_prod]
  have hcard : ((Finset.range n).card : ℕ) = n := Finset.card_range n
  calc
    ((1 - ‖q‖) / ‖1 - q‖) ^ n
      = ∏ _ ∈ Finset.range n, ((1 - ‖q‖) / ‖1 - q‖) := by
        rw [Finset.prod_const, hcard]
    _ ≤ ∏ k ∈ Finset.range n, ‖QAnalogue.qInt q (k + 1)‖ := by
        have hpos : 0 ≤ (1 - ‖q‖) / ‖1 - q‖ := by
          have : 0 < 1 - ‖q‖ := sub_pos.mpr hq_lt
          positivity
        clear hcard hfac
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          refine mul_le_mul ihm ?_ hpos (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          rw [QCalculus.qInt_eq_one_sub_pow_div hq_ne1, norm_div (1 - q ^ (m + 1))]
          refine div_le_div_of_nonneg_right (?_ : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖) (norm_nonneg (1 - q))
          have hpow : ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
            simpa using pow_le_pow_of_le_one (norm_nonneg q) hq_lt.le (Nat.succ_pos m)
          have htri : 1 - ‖q‖ ^ (m + 1) ≤ ‖1 - q ^ (m + 1)‖ := by
            simpa using norm_sub_norm_le (1 : ℂ) (q ^ (m + 1))
          linarith

/-- Disk convergence (`‖u‖ ≤ ‖φ‖` and `‖z‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`): covers both the
boundary disk `‖u‖ = ‖φ‖` and `‖u‖ < ‖φ‖`. -/
theorem summable_norm_lucasExp_disk {s t φ ϕ u z : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ ≤ ‖φ‖)
    (hz : ‖z‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)‖ := by
  set q : ℂ := ϕ / φ
  have hq_lt : ‖q‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hq_lt; exact lt_irrefl 1 hq_lt
  have h1q_pos : 0 < (1 - ‖q‖) / ‖1 - q‖ :=
    div_pos (sub_pos.mpr hq_lt) (norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne1.symm))
  set r : ℝ := ‖z‖ / ((1 - ‖q‖) / ‖1 - q‖)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one h1q_pos).mpr hz
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hr_nonneg hr_lt)
  rw [norm_mul, norm_div, norm_pow, norm_pow]
  have hfac_lb := norm_lucasFactorial_ge hsum hprod hφ hlt n
  have hfac_pos : 0 < ‖φ‖ ^ (n.choose 2) * ((1 - ‖q‖) / ‖1 - q‖) ^ n := by
    have : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    positivity
  have hu_pow : ‖u‖ ^ (n.choose 2) ≤ ‖φ‖ ^ (n.choose 2) :=
    pow_le_pow_left₀ (norm_nonneg u) hu _
  calc
    ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / ‖lucasFactorial s (-t) n‖)
      ≤ ‖φ‖ ^ (n.choose 2) *
          (‖z‖ ^ n / (‖φ‖ ^ (n.choose 2) * ((1 - ‖q‖) / ‖1 - q‖) ^ n)) := by
        gcongr
    _ = r ^ n := by
        dsimp only [r]
        simp only [div_pow]
        have hφ_pow : ‖φ‖ ^ (n.choose 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hφ)
        have h1q_ne : ‖1 - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne1.symm)
        field_simp [hφ_pow, h1q_ne]

/-- Entire convergence (`‖u‖ < ‖φ‖`): `lucasExp s t u z` converges absolutely for EVERY
`z : ℂ`. -/
theorem summable_norm_lucasExp_entire {s t φ ϕ u z : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)‖ := by
  set q : ℂ := ϕ / φ
  have hq_lt : ‖q‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hq_lt; exact lt_irrefl 1 hq_lt
  have h1q_pos : 0 < (1 - ‖q‖) / ‖1 - q‖ :=
    div_pos (sub_pos.mpr hq_lt) (norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne1.symm))
  set ρ : ℝ := ‖u‖ / ‖φ‖
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := (div_lt_one (norm_pos_iff.mpr hφ)).mpr hu
  set C : ℝ := ‖z‖ / ((1 - ‖q‖) / ‖1 - q‖)
  have hC_nonneg : 0 ≤ C := by positivity
  have ht : Filter.Tendsto (fun m : ℕ ↦ ρ ^ m * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg hρ_nonneg])).mul_const C
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine (summable_geometric_of_lt_one
    (r := 1 / 2) (by norm_num) (by norm_num)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨2 * M + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_pow, norm_pow]
  have hfac_lb := norm_lucasFactorial_ge hsum hprod hφ hlt n
  have hfac_pos : 0 < ‖φ‖ ^ (n.choose 2) * ((1 - ‖q‖) / ‖1 - q‖) ^ n := by
    have : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    positivity
  have hstep1 :
      ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / ‖lucasFactorial s (-t) n‖) ≤
        ρ ^ (n.choose 2) * C ^ n := by
    calc
      ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / ‖lucasFactorial s (-t) n‖)
        ≤ ‖u‖ ^ (n.choose 2) *
            (‖z‖ ^ n / (‖φ‖ ^ (n.choose 2) * ((1 - ‖q‖) / ‖1 - q‖) ^ n)) := by
          gcongr
      _ = ρ ^ (n.choose 2) * C ^ n := by
          dsimp only [ρ, C]
          simp only [div_pow]
          have hφ_pow : ‖φ‖ ^ (n.choose 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hφ)
          have h1q_ne : ‖1 - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne1.symm)
          field_simp [hφ_pow, h1q_ne]
  have hch_ge : M * n ≤ n.choose 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : 2 * (M * (m + 1)) ≤ 2 * (m + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd]
      simp only [Nat.add_sub_cancel]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 two_pos
  have hρ_pow : ρ ^ (n.choose 2) ≤ (ρ ^ M) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ_nonneg hρ_lt.le hch_ge
  calc
    ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / ‖lucasFactorial s (-t) n‖)
      ≤ ρ ^ (n.choose 2) * C ^ n := hstep1
    _ ≤ (ρ ^ M) ^ n * C ^ n := mul_le_mul_of_nonneg_right hρ_pow (by positivity)
    _ = (ρ ^ M * C) ^ n := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (hM M (le_refl M)).le n

/-- Entire majorant `∑' n, ‖u ^ (n.choose 2) / lucasFactorial s (-t) n‖ * R ^ n` for `‖u‖ < ‖φ‖`. -/
theorem summable_lucasExp_coeff_pow {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (R : ℝ) (hR : 0 < R) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) / lucasFactorial s (-t) n‖ * R ^ n := by
  have h := summable_norm_lucasExp_entire (z := (R : ℂ)) hsum hprod hφ hlt hu
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  ring_nf
  exact le_refl _

/-- `lucasExp s t u` is entire (`Differentiable ℂ`) whenever `‖u‖ < ‖φ‖` and `‖ϕ‖ < ‖φ‖`. -/
theorem differentiable_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Differentiable ℂ (lucasExp s t u) := by
  have heq : lucasExp s t u =
      fun z : ℂ ↦ ∑' n : ℕ, (u ^ (n.choose 2) / lucasFactorial s (-t) n) * z ^ n := by
    funext z
    rw [lucasExp_eq_tsum]
    refine tsum_congr fun _ ↦ ?_
    ring
  rw [heq]
  exact differentiable_powerSeries (summable_lucasExp_coeff_pow hsum hprod hφ hlt hu)

/-- Lucas-Pantograph functional-differential equation:
`D_{s,t}(z ↦ lucasExp s t u (a * z)) z = a * lucasExp s t u (a * u * z)` for all `z : ℂ`. -/
theorem lucasDerivST_lucasExp_mul {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (a z : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExp s t u (a * w)) z =
      a * lucasExp s t u (a * u * z) := by
  have hΔ : s ^ 2 + 4 * t ≠ 0 := disc_ne_zero_of_norm_lt hsum hprod hlt
  have hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
    (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
      (regularLucasParams_of_norm_lt hsum hprod hlt)
  have heq : (fun w : ℂ ↦ lucasExp s t u (a * w)) =
      fun w : ℂ ↦ ∑' n : ℕ, (u ^ (n.choose 2) * a ^ n / lucasFactorial s (-t) n) * w ^ n := by
    funext w
    rw [lucasExp_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow]
    ring
  have hsumm : ∀ R : ℝ, 0 < R →
      Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * a ^ n / lucasFactorial s (-t) n‖ * R ^ n := by
    intro R hR
    have h1 := summable_lucasExp_coeff_pow hsum hprod hφ hlt hu ((‖a‖ + 1) * R) (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h1
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    have ha : ‖a‖ ^ n ≤ (‖a‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg a) (by linarith) n
    calc
      ‖u‖ ^ (n.choose 2) * ‖a‖ ^ n / ‖lucasFactorial s (-t) n‖ * R ^ n
        = (‖u‖ ^ (n.choose 2) / ‖lucasFactorial s (-t) n‖) * (‖a‖ ^ n * R ^ n) := by ring
      _ ≤ (‖u‖ ^ (n.choose 2) / ‖lucasFactorial s (-t) n‖) * ((‖a‖ + 1) ^ n * R ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
      _ = ‖u ^ (n.choose 2) / lucasFactorial s (-t) n‖ * ((‖a‖ + 1) * R) ^ n := by
          rw [norm_div, norm_pow, mul_pow]
  rw [heq, lucasDerivST_powerSeries hΔ hsumm z, lucasExp_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [choose_two_add n 1]
    norm_num
  rw [lucasFactorial_succ, hch, pow_add u, pow_succ a, mul_pow, mul_pow]
  have hu_ne : lucasU s (-t) (n + 1) ≠ 0 := fun hz ↦
    hreg (n + 1) (by rw [lucasFactorial_succ, hz, mul_zero])
  have hf_ne : lucasFactorial s (-t) n ≠ 0 := hreg n
  field_simp [hu_ne, hf_ne]

/-- Special case `a = 1` of the Lucas-Pantograph FDE (`D_{s,t} y = y(u * x)`):
`lucasDerivST s t (lucasExp s t u) z = lucasExp s t u (u * z)`. -/
theorem lucasDerivST_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (z : ℂ) :
    lucasDerivST s t (lucasExp s t u) z = lucasExp s t u (u * z) := by
  have h := lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu 1 z
  simpa using h

/-- Definite Lucas-antiderivative of `exp_{s,t}(a * y, u)`: for `a ≠ 0`, `u ≠ 0`, and
`‖u‖ < ‖φ‖`,
`lucasIntegral φ ϕ (fun y ↦ lucasExp s t u (a * y)) x =`
`(u / a) * (lucasExp s t u ((a / u) * x) - 1)`. -/
theorem lucasIntegral_lucasExp_mul {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {a : ℂ} (ha : a ≠ 0) (hu0 : u ≠ 0) (hu : ‖u‖ < ‖φ‖)
    (x : ℂ) :
    lucasIntegral φ ϕ (fun y : ℂ ↦ lucasExp s t u (a * y)) x =
      (u / a) * (lucasExp s t u ((a / u) * x) - 1) := by
  set F : ℂ → ℂ := fun y : ℂ ↦ (u / a) * lucasExp s t u ((a / u) * y)
  have hF_diff : DifferentiableAt ℂ F 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hu).comp
      (differentiable_id.const_mul (a / u))).const_mul (u / a) 0
  have hDF : lucasDeriv φ ϕ F = fun y : ℂ ↦ lucasExp s t u (a * y) := by
    funext y
    dsimp only [F]
    rw [lucasDeriv_eq_lucasDerivST hsum hprod, lucasDerivST_def, lucasDeriv_const_mul,
      ← lucasDerivST_def, lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (a / u) y]
    have harg : (a / u) * u * y = a * y := by field_simp [hu0]
    rw [harg]
    field_simp [ha, hu0]
  rw [← hDF, lucasIntegral_lucasDeriv_of_differentiableAt_zero hlt hF_diff x]
  simp [F, mul_sub]

/-- Special case `a = 1` of the definite Lucas-antiderivative:
`lucasIntegral φ ϕ (lucasExp s t u) x = u * (lucasExp s t u (x / u) - 1)`. -/
theorem lucasIntegral_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu0 : u ≠ 0) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasIntegral φ ϕ (lucasExp s t u) x = u * (lucasExp s t u (x / u) - 1) := by
  have h := lucasIntegral_lucasExp_mul hsum hprod hφ hlt (one_ne_zero : (1 : ℂ) ≠ 0) hu0 hu x
  simpa [one_div, div_eq_mul_inv, mul_comm] using h

/-- Iterated `k`-th Lucas derivative of `z ↦ lucasExp s t u (a * z)`:
`D_{s,t}^k (z ↦ lucasExp s t u (a * z)) z =`
`a ^ k * u ^ (k.choose 2) * lucasExp s t u (a * u ^ k * z)`. -/
theorem iterate_lucasDerivST_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (a z : ℂ) (k : ℕ) :
    (lucasDerivST s t)^[k] (fun w : ℂ ↦ lucasExp s t u (a * w)) z =
      a ^ k * u ^ (k.choose 2) * lucasExp s t u (a * u ^ k * z) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hinner :
        lucasDerivST s t (fun w : ℂ ↦ lucasExp s t u (a * w)) =
          fun w : ℂ ↦ a * lucasExp s t u ((a * u) * w) := by
      funext w
      exact lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu a w
    rw [hinner]
    have hconst :
        (lucasDerivST s t)^[k] (fun w : ℂ ↦ a * lucasExp s t u ((a * u) * w)) z =
        a * (lucasDerivST s t)^[k] (fun w : ℂ ↦ lucasExp s t u ((a * u) * w)) z := by
      clear ih
      induction k generalizing z with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfn :
            (fun w : ℂ ↦ a * (lucasDerivST s t)^[m] (fun y ↦ lucasExp s t u (a * u * y)) w) =
            (lucasDerivST s t)^[m] (fun w : ℂ ↦ a * lucasExp s t u (a * u * w)) := by
          funext w
          exact (ihm w).symm
        rw [← hfn, lucasDerivST_def, lucasDeriv_const_mul, ← lucasDerivST_def]
    rw [hconst, ih (a * u)]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [choose_two_add k 1]
      norm_num
    have harg : a * u ^ (k + 1) * z = a * u * u ^ k * z := by
      rw [pow_succ]
      ring
    rw [harg]
    simp only [hch, pow_add, pow_succ, mul_pow]
    ring

end ConvergenceAndFDE

end Papers.arxiv_2601_15272
