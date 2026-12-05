module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Lerner, "The Irrationality of $e$ and
   $π$", arXiv:2607.19418 (v1), https://arxiv.org/abs/2607.19418v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2607_19418.EulerIntegrals

import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued-Fraction Expansion, Error Bounds, and Irrationality of $e$

Formalization of the remainder integral on $[-1, 1]$, its Beta-function series expansion and
asymptotic $\sqrt{\pi / (n + 1)}$, convergence of all continued-fraction convergents to $e$,
identification of the simple continued fraction of $e$, factorial relative error bounds, and
the irrationality of $e$ from Section 2 (part 3) of L. Lerner, "The Irrationality of $e$ and $\pi$"
(`arXiv:2607.19418v1`), under standard Lean axioms.

## Main declarations

- **Remainder integral on $[-1, 1]$**: `remainderIntegral`, `remainderIntegral_def`,
  `fullEulerIntegral_sub_upperEulerIntegral`, `integral_Ioi_neg_one_sub_Ioi_one`,
  `remainderIntegral_pos`, `remainderIntegral_lt`.
- **Beta-series expansion and asymptotic**: `remainderIntegral_eq_tsum_beta`,
  `tendsto_remainderIntegral_mul_sqrt_div_pi`.
- **Convergence and continued-fraction expansion of $e$**: `tendsto_convergent_three_mul_add_one`,
  `tendsto_seqB_div_seqB'`, `tendsto_seqC_div_seqC'`, `tendsto_convergent_e`,
  `infEval_eCFSeq_eq_exp_one`, `of_h_exp_one`, `of_partDens_exp_one`.
- **Relative error bounds and irrationality of $e$**: `integral_pow_two_mul_exp_neg_div_two`,
  `upper_integral_lt_pow_two_mul`, `relError`, `relError_def`, `relError_eq_integral_ratio`,
  `relError_lt`, `relErrorSeqA`, `relErrorSeqA_def`, `relErrorSeqA_lt`, `irrational_e`.
- **Source erratum counterexample**: `errata_footnote_series_counterexample`.

## Source correspondence

In `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`,
Section 2):
- Remainder integral $\int_{-1}^1 (1 - u^2)^n e^{-u/2}\,du < 2 e^{1/2}$: `remainderIntegral`,
  `fullEulerIntegral_sub_upperEulerIntegral`, `integral_Ioi_neg_one_sub_Ioi_one`,
  `remainderIntegral_pos`, `remainderIntegral_lt`.
- Beta-series expansion $\sum_{m=0}^\infty 4^{-m} ((2m)!)^{-1} B(n + 1, m + 1/2)$ and
  asymptotic $\sqrt{\pi / (n + 1)}$: `remainderIntegral_eq_tsum_beta`,
  `tendsto_remainderIntegral_mul_sqrt_div_pi`.
- Convergence $p_{3n+1} / q_{3n+1} \to e$, $B_i / B_i' \to e$, $C_i / C_i' \to e$,
  $p_n / q_n \to e$, and continued-fraction expansion
  $e = [2; 1, 2, 1, 1, 4, 1, 1, 6, \ldots]$: `tendsto_convergent_three_mul_add_one`,
  `tendsto_seqB_div_seqB'`, `tendsto_seqC_div_seqC'`, `tendsto_convergent_e`,
  `infEval_eCFSeq_eq_exp_one`, `of_h_exp_one`, `of_partDens_exp_one`.
- Relative error bound $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ and irrationality of $e$:
  `integral_pow_two_mul_exp_neg_div_two`, `upper_integral_lt_pow_two_mul`, `relError`,
  `relError_eq_integral_ratio`, `relError_lt`, `relErrorSeqA`, `relErrorSeqA_lt`, `irrational_e`.

## Formalization Notes

In `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`, Section 2):
- Footnote 2 writes $(2m!)^{-1}$ without parentheses around $2m$. Reading `(2m!)^{-1}` literally
  as `(2 * m!)⁻¹` instead of `((2 * m)!)⁻¹` yields a series bounded above by $4 / 3$ at
  $n = 0$, whereas `remainderIntegral 0 > 2` (`errata_footnote_series_counterexample`).
- Continuing the one-block shift $(p_{3i-1}, p_{3i}, p_{3i+1}) \equiv (B_i, C_i, A_i)$, the
  relative-error display for $r_n = |p_{3n+1} / q_{3n+1} - e| / e$ writes exponent $n$ rather
  than $n + 1$ in the integral ratio (`relError_eq_integral_ratio` has exponent $n + 1$,
  whereas exponent $n$ corresponds to $A_n / A_n' = p_{3n-2} / q_{3n-2}$ for $n \ge 1$). In
  addition, the bound $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ is justified in the text by
  citing the upper bound $\int_1^\infty (u^2 - 1)^n e^{-u/2}\,du < 2^{2n+1}(2n)!$, whereas
  bounding the denominator from below requires a lower bound on the improper integral (such as
  $2^{2n+1} e^{1/2} n!\, A_n' \ge e^{1/2} 4^n (2n)!$); nevertheless, the inequality
  $r_n < e^{1/2} / (4^n (2n)! - e^{1/2})$ holds for every $n \ge 1$ (`relError_lt` and
  `relErrorSeqA_lt`).
-/

public section

namespace Papers.arxiv_2607_19418

open Filter MeasureTheory Topology
open scoped Interval Nat

/-! ### Remainder Integral on $[-1, 1]$ -/

/-- Remainder integral `∫ u in (-1)..1, (1 - u ^ 2) ^ n * Real.exp (-u / 2)`. -/
@[expose] noncomputable def remainderIntegral (n : ℕ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n * Real.exp (-u / 2)

/-- Definitional unfolding of `remainderIntegral`. -/
theorem remainderIntegral_def (n : ℕ) :
    remainderIntegral n = ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n * Real.exp (-u / 2) :=
  rfl

/-- Splitting identity `fullEulerIntegral n 2 - upperEulerIntegral n 2 = remainderIntegral n`. -/
theorem fullEulerIntegral_sub_upperEulerIntegral (n : ℕ) :
    fullEulerIntegral n 2 - upperEulerIntegral n 2 = remainderIntegral n := by
  rw [fullEulerIntegral_def, upperEulerIntegral_def, remainderIntegral_def]
  exact intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_eulerIntegrand (-1) n (by norm_num)) (by norm_num)

/-- Difference of improper integrals `(u ^ 2 - 1) ^ n * exp (-u / 2)`
over `(-1, ∞)` and `(1, ∞)`. -/
theorem integral_Ioi_neg_one_sub_Ioi_one (n : ℕ) :
    (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) -
      (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) =
      (-1 : ℝ) ^ n * remainderIntegral n := by
  have heq : (fun u : ℝ ↦ (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) =
      fun u : ℝ ↦ (-1 : ℝ) ^ n * ((1 - u ^ 2) ^ n * Real.exp (-u / 2)) := by
    ext u
    have hpow : (u ^ 2 - 1) ^ n = (-1 : ℝ) ^ n * (1 - u ^ 2) ^ n := by
      rw [← mul_pow]
      ring_nf
    rw [hpow, mul_assoc]
  rw [heq, integral_const_mul, integral_const_mul, ← upperEulerIntegral_def,
    ← fullEulerIntegral_def, ← mul_sub, fullEulerIntegral_sub_upperEulerIntegral]

/-- Strict positivity `0 < remainderIntegral n` for all `n : ℕ`. -/
theorem remainderIntegral_pos (n : ℕ) : 0 < remainderIntegral n := by
  rw [remainderIntegral_def]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.exp (-u / 2))
      (Set.Icc (-1) 1) :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u ^ 2) ^ n * Real.exp (-u / 2)).continuousOn
  have hnonneg : ∀ u ∈ Set.Ioc (-1 : ℝ) 1,
      0 ≤ (1 - u ^ 2) ^ n * Real.exp (-u / 2) := by
    intro u ⟨hu1, hu2⟩
    exact mul_nonneg (pow_nonneg (by nlinarith) n) (Real.exp_pos _).le
  exact intervalIntegral.integral_pos (by norm_num) hcont hnonneg ⟨0, by norm_num, by simp⟩

private lemma remainderIntegral_mono_zero (n : ℕ) :
    remainderIntegral n ≤ remainderIntegral 0 := by
  rw [remainderIntegral_def, remainderIntegral_def]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.exp (-u / 2))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u ^ 2) ^ n * Real.exp (-u / 2)).intervalIntegrable (-1) 1
  have h0 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ 0 * Real.exp (-u / 2))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u ^ 2) ^ 0 * Real.exp (-u / 2)).intervalIntegrable (-1) 1
  refine intervalIntegral.integral_mono_on (by norm_num) h1 h0 fun u ⟨hu1, hu2⟩ ↦ ?_
  have hpow : (1 - u ^ 2) ^ n ≤ (1 - u ^ 2) ^ 0 := by
    rw [pow_zero]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

private lemma remainderIntegral_zero_eq :
    remainderIntegral 0 = 2 * Real.exp (1 / 2) - 2 * Real.exp (-1 / 2) := by
  rw [remainderIntegral_def]
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t / 2))
        ((1 - u ^ 2) ^ 0 * Real.exp (-u / 2)) u := by
    intro u _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        (Real.exp (-u / 2) * (-1 / 2)) u :=
      ((hasDerivAt_id u).neg.div_const 2).exp
    convert hd.const_mul (-2) using 1
    simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ 0 * Real.exp (-u / 2))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u ^ 2) ^ 0 * Real.exp (-u / 2)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring_nf

/-- Strict upper bound `remainderIntegral n < 2 * Real.exp (1 / 2)` for all `n : ℕ`. -/
theorem remainderIntegral_lt (n : ℕ) : remainderIntegral n < 2 * Real.exp (1 / 2) := by
  have hmono := remainderIntegral_mono_zero n
  have h0 := remainderIntegral_zero_eq
  have hexp : 0 < 2 * Real.exp (-1 / 2) := by positivity
  linarith

/-! ### Beta-Series Expansion and Asymptotic Limit -/

private lemma re_nat_add_one_pos (n : ℕ) : 0 < ((n : ℂ) + 1).re := by
  have h : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_nat_add_half_pos (m : ℕ) : 0 < ((m : ℂ) + 1 / 2).re := by
  have h : ((m : ℂ) + 1 / 2).re = (m : ℝ) + 1 / 2 := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma integral_neg_one_one_odd {f : ℝ → ℝ} (hf : ∀ u, f (-u) = -f u) :
    ∫ u in (-1 : ℝ)..1, f u = 0 := by
  have hcomp : ∫ u in (-1 : ℝ)..1, f (-u) = ∫ u in (-1 : ℝ)..1, f u := by
    simp [intervalIntegral.integral_comp_neg f (a := -1) (b := 1)]
  have hneg : ∫ u in (-1 : ℝ)..1, f (-u) = -∫ u in (-1 : ℝ)..1, f u := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private lemma integral_neg_one_one_even {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-1) 1) (hf : ∀ u, f (-u) = f u) :
    ∫ u in (-1 : ℝ)..1, f u = 2 * ∫ u in (0 : ℝ)..1, f u := by
  have hleft : IntervalIntegrable f volume (-1) 0 :=
    hf_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have hright : IntervalIntegrable f volume 0 1 :=
    hf_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))
  have hadd := (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
  have hcomp : ∫ u in (-1 : ℝ)..0, f u = ∫ u in (0 : ℝ)..1, f u := by
    have h0 : ∫ u in (-1 : ℝ)..0, f (-u) = ∫ u in (0 : ℝ)..1, f u := by
      simp [intervalIntegral.integral_comp_neg f (a := -1) (b := 0)]
    simpa [hf] using h0
  linarith

private lemma cpow_nat_add_one_sub_one (x : ℝ) (n : ℕ) :
    (x : ℂ) ^ (((n : ℂ) + 1) - 1) = ((x ^ n : ℝ) : ℂ) := by
  have hexp : ((n : ℂ) + 1) - 1 = (n : ℕ) := by ring
  rw [hexp, Complex.cpow_natCast]
  push_cast
  rfl

private lemma cpow_nat_add_half_sub_one {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (y : ℂ) ^ (((m : ℂ) + 1 / 2) - 1) = (((y ^ ((m : ℝ) - 1 / 2) : ℝ) : ℂ)) := by
  have hexp : ((m : ℂ) + 1 / 2) - 1 = (((m : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.ofReal_cpow hy]

private lemma re_betaIntegral_eq_real_integral (n m : ℕ) :
    (Complex.betaIntegral (n + 1) (m + 1 / 2)).re =
      ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ ((m : ℝ) - 1 / 2) := by
  have hint := Complex.betaIntegral_convergent (re_nat_add_one_pos n) (re_nat_add_half_pos m)
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply, Complex.betaIntegral] at hre ⊢
  rw [← hre]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [cpow_nat_add_one_sub_one x n, hsub, cpow_nat_add_half_sub_one (by linarith [hx.2]) m,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma re_betaIntegral_eq_two_mul_integral (n m : ℕ) :
    (Complex.betaIntegral (n + 1) (m + 1 / 2)).re =
      2 * ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ n * u ^ (2 * m) := by
  rw [Complex.betaIntegral_symm]
  have hint := Complex.betaIntegral_convergent (re_nat_add_half_pos m) (re_nat_add_one_pos n)
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply, Complex.betaIntegral] at hre ⊢
  have hbeta : (∫ x : ℝ in 0..1,
      ((x : ℂ) ^ (((m : ℂ) + 1 / 2) - 1) * (1 - (x : ℂ)) ^ (((n : ℂ) + 1) - 1)).re) =
      ∫ x in (0 : ℝ)..1, x ^ ((m : ℝ) - 1 / 2) * (1 - x) ^ n := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [cpow_nat_add_half_sub_one hx.1 m, hsub, cpow_nat_add_one_sub_one (1 - x) n,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre, hbeta]
  let g : ℝ → ℝ := fun x ↦ x ^ ((m : ℝ) - 1 / 2) * (1 - x) ^ n
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun u : ℝ ↦ u ^ 2) (f' := fun u : ℝ ↦ 2 * u) (g := g)
    (by fun_prop)
    (fun u _ ↦ ((hasDerivAt_id u).pow 2).congr_deriv (by simp))
    (fun u hu ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
      linarith [hu.1])
  norm_num at hsub
  rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hrpow : (u ^ 2) ^ ((m : ℝ) - 1 / 2) * u = u ^ (2 * m) := by
    rw [show u ^ 2 = u ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hu0.le]
    conv_lhs => rhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    have hexp : 2 * ((m : ℝ) - 1 / 2) + 1 = ((2 * m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  dsimp only [g, Function.comp_def]
  calc
    (u ^ 2) ^ ((m : ℝ) - 1 / 2) * (1 - u ^ 2) ^ n * (2 * u)
        = 2 * ((1 - u ^ 2) ^ n * ((u ^ 2) ^ ((m : ℝ) - 1 / 2) * u)) := by ring
    _ = 2 * ((1 - u ^ 2) ^ n * u ^ (2 * m)) := by rw [hrpow]

/-- Beta-function series expansion of `remainderIntegral n`. -/
theorem remainderIntegral_eq_tsum_beta (n : ℕ) :
    remainderIntegral n =
      ∑' m : ℕ, (1 / (4 ^ m * ((2 * m)! : ℝ))) *
        (Complex.betaIntegral (n + 1) (m + 1 / 2)).re := by
  rw [remainderIntegral_def]
  let F : ℕ → ℝ → ℝ := fun k u ↦ (1 - u ^ 2) ^ n * ((-u / 2) ^ k / (k ! : ℝ))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ k / (k ! : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have h_bound : ∀ k, ∀ᵐ u ∂volume, u ∈ Ι (-1 : ℝ) 1 → ‖F k u‖ ≤ bound k u := by
    intro k
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have h1 : |1 - u ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have h2 : |-u / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    have hfac_abs : |(k ! : ℝ)| = (k ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_pow, hfac_abs]
    have hpow1 : |1 - u ^ 2| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have hpow2 : |-u / 2| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) h2 k
    calc
      |1 - u ^ 2| ^ n * (|-u / 2| ^ k / (k ! : ℝ))
          ≤ 1 * ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) :=
            mul_le_mul hpow1 (div_le_div_of_nonneg_right hpow2 (Nat.cast_nonneg _))
              (by positivity) zero_le_one
      _ = bound k u := one_mul _
  have h_sum_bound : ∀ᵐ u ∂volume, u ∈ Ι (-1 : ℝ) 1 → Summable fun k ↦ bound k u :=
    ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial (1 / 2)
  have h_int_bound : IntervalIntegrable (fun u ↦ ∑' k, bound k u) volume (-1) 1 :=
    intervalIntegrable_const (c := ∑' k : ℕ, (1 / 2 : ℝ) ^ k / (k ! : ℝ))
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (-1 : ℝ) 1 →
      HasSum (fun k ↦ F k u) ((1 - u ^ 2) ^ n * Real.exp (-u / 2)) := by
    refine ae_of_all _ fun u _ ↦ ?_
    have hexp : HasSum (fun k : ℕ ↦ (-u / 2) ^ k / (k ! : ℝ)) (Real.exp (-u / 2)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (-u / 2)).hasSum
    exact hexp.mul_left ((1 - u ^ 2) ^ n)
  have hhasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound h_sum_bound h_int_bound h_lim
  have hsum_all : Summable fun k ↦ ∫ u in (-1 : ℝ)..1, F k u := hhasSum.summable
  have heven_sum : Summable fun m : ℕ ↦ ∫ u in (-1 : ℝ)..1, F (2 * m) u :=
    hsum_all.comp_injective fun _ _ h ↦ by omega
  have hodd_sum : Summable fun m : ℕ ↦ ∫ u in (-1 : ℝ)..1, F (2 * m + 1) u :=
    hsum_all.comp_injective fun _ _ h ↦ by omega
  have hodd_zero : ∀ m : ℕ, ∫ u in (-1 : ℝ)..1, F (2 * m + 1) u = 0 := by
    intro m
    refine integral_neg_one_one_odd fun u ↦ ?_
    dsimp only [F]
    have h1 : -(-u) / 2 = u / 2 := by ring
    have h2 : (-u / 2 : ℝ) = -(u / 2) := by ring
    rw [neg_sq, h1, h2, Odd.neg_pow ⟨m, rfl⟩]
    ring
  have heven_eq : ∀ m : ℕ, ∫ u in (-1 : ℝ)..1, F (2 * m) u =
      (1 / (4 ^ m * ((2 * m)! : ℝ))) * (Complex.betaIntegral (n + 1) (m + 1 / 2)).re := by
    intro m
    have hF_eq : (fun u : ℝ ↦ F (2 * m) u) =
        fun u : ℝ ↦ (1 / (4 ^ m * ((2 * m)! : ℝ))) * ((1 - u ^ 2) ^ n * u ^ (2 * m)) := by
      ext u
      simp only [F]
      have hpow : (-u / 2) ^ (2 * m) = u ^ (2 * m) / 4 ^ m := by
        rw [pow_mul, pow_mul]
        have hsq : (-u / 2) ^ 2 = u ^ 2 / 4 := by ring
        rw [hsq, div_pow]
      rw [hpow]
      ring
    have hint_even : IntervalIntegrable
        (fun u : ℝ ↦ (1 - u ^ 2) ^ n * u ^ (2 * m)) volume (-1) 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        (1 - u ^ 2) ^ n * u ^ (2 * m)).intervalIntegrable (-1) 1
    rw [hF_eq, intervalIntegral.integral_const_mul,
      integral_neg_one_one_even hint_even (fun u ↦ by simp [pow_mul]),
      re_betaIntegral_eq_two_mul_integral]
  rw [← hhasSum.tsum_eq, ← tsum_even_add_odd heven_sum hodd_sum]
  simp [hodd_zero, heven_eq]

private lemma intervalIntegrable_real_beta_integrand (n m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (1 - x) ^ ((m : ℝ) - 1 / 2)) volume 0 1 := by
  have hint := Complex.betaIntegral_convergent (re_nat_add_one_pos n) (re_nat_add_half_pos m)
  have hfun : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ((x : ℂ) ^ (((n : ℂ) + 1) - 1) * (1 - (x : ℂ)) ^ (((m : ℂ) + 1 / 2) - 1)).re =
        x ^ n * (1 - x) ^ ((m : ℝ) - 1 / 2) := by
    intro x hx
    have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [cpow_nat_add_one_sub_one x n, hsub, cpow_nat_add_half_sub_one (by linarith [hx.2]) m,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨hint.1.re.congr_fun hfun measurableSet_Ioc,
    hint.2.re.congr_fun (fun x hx ↦ absurd hx (fun h ↦ by linarith [h.1, h.2])) measurableSet_Ioc⟩

private lemma re_betaIntegral_nonneg_and_le (n m : ℕ) :
    0 ≤ (Complex.betaIntegral (n + 1) (m + 1 / 2)).re ∧
      (Complex.betaIntegral (n + 1) (m + 1 / 2)).re ≤
        (Complex.betaIntegral (n + 1) (1 / 2)).re := by
  have hm_eq := re_betaIntegral_eq_real_integral n m
  have h0_eq : (Complex.betaIntegral (n + 1) (1 / 2)).re =
      ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ ((0 : ℕ) - 1 / 2 : ℝ) := by
    simpa using re_betaIntegral_eq_real_integral n 0
  have hint_m := intervalIntegrable_real_beta_integrand n m
  have hint_0 := intervalIntegrable_real_beta_integrand n 0
  rw [hm_eq, h0_eq]
  constructor
  · refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ ?_
    exact mul_nonneg (pow_nonneg hx.1 n) (Real.rpow_nonneg (by linarith [hx.2]) _)
  · refine intervalIntegral.integral_mono_on zero_le_one hint_m hint_0 fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx.1 n)
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · cases m with
      | zero => exact le_rfl
      | succ k =>
        simp only [sub_self, Nat.cast_zero, zero_sub]
        have hexp_ne : (((k + 1 : ℕ) : ℝ) - 1 / 2) ≠ 0 := by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          push_cast
          linarith
        rw [Real.zero_rpow hexp_ne]
        exact Real.rpow_nonneg le_rfl _
    · have hpos : 0 < 1 - x := by linarith
      have hle1 : 1 - x ≤ 1 := by linarith [hx.1]
      rw [show ((m : ℝ) - 1 / 2) = ((0 : ℕ) - 1 / 2 : ℝ) + (m : ℝ) by simp; ring,
        Real.rpow_add hpos, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (pow_le_one₀ hpos.le hle1)

private lemma tendsto_re_betaIntegral_mul_sqrt (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      (Complex.betaIntegral (n + 1) (m + 1 / 2)).re * Real.sqrt (((n : ℝ) + 1) / Real.pi))
      atTop (𝓝 (if m = 0 then 1 else 0)) := by
  have hgamma_lim : Tendsto
      (fun n : ℕ ↦ (Complex.GammaSeq ((m : ℂ) + 1 / 2) n).re)
      atTop (𝓝 (Complex.Gamma ((m : ℂ) + 1 / 2)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (Complex.GammaSeq_tendsto_Gamma ((m : ℂ) + 1 / 2))
  have hsqrt_lim : Tendsto
      (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / n) / Real.sqrt Real.pi)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / n = 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [tendsto_congr' h1]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using (hdiv.sqrt).div_const (Real.sqrt Real.pi)
  have hev : ∀ᶠ n : ℕ in atTop,
      (Complex.betaIntegral (n + 1) (m + 1 / 2)).re * Real.sqrt (((n : ℝ) + 1) / Real.pi) =
        ((n : ℝ) ^ m)⁻¹ * (Complex.GammaSeq ((m : ℂ) + 1 / 2) n).re *
          (Real.sqrt (((n : ℝ) + 1) / n) / Real.sqrt Real.pi) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hseq := Complex.GammaSeq_eq_betaIntegral_of_re_pos (re_nat_add_half_pos m) n
    rw [Complex.betaIntegral_symm] at hseq
    have hpow_c : (n : ℂ) ^ ((m : ℂ) + 1 / 2) =
        (((n : ℝ) ^ m * Real.sqrt n : ℝ) : ℂ) := by
      have h1 : (n : ℂ) ^ ((m : ℂ) + 1 / 2) =
          (((n : ℝ) ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) := by
        have hcast : ((m : ℂ) + 1 / 2) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hn_pos.le]
      rw [h1, Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hpow_c] at hseq
    have hseq_re : (Complex.GammaSeq ((m : ℂ) + 1 / 2) n).re =
        ((n : ℝ) ^ m * Real.sqrt n) *
          (Complex.betaIntegral (n + 1) ((m : ℂ) + 1 / 2)).re := by
      rw [hseq, Complex.re_ofReal_mul]
    have hsqrt_split : Real.sqrt (((n : ℝ) + 1) / Real.pi) =
        Real.sqrt n * (Real.sqrt (((n : ℝ) + 1) / n) / Real.sqrt Real.pi) := by
      have harg : ((n : ℝ) + 1) / Real.pi =
          (n : ℝ) * (((n : ℝ) + 1) / n) / Real.pi := by
        field_simp [hn_pos.ne']
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le]
      ring
    rw [hseq_re, hsqrt_split]
    have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m hn_pos.ne'
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp
  rw [tendsto_congr' hev]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, pow_zero, inv_one, one_mul]
    have hhalf : (Complex.Gamma (((0 : ℕ) : ℂ) + 1 / 2)).re = Real.sqrt Real.pi := by
      simp only [Nat.cast_zero, zero_add, Complex.Gamma_one_half_eq]
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_re, ← Real.sqrt_eq_rpow]
    have hprod := hgamma_lim.mul hsqrt_lim
    rw [hhalf] at hprod
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simpa only [one_div, mul_inv_cancel₀ hpi_ne] using hprod
  · simp only [hm0, ↓reduceIte]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop hm0).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
    simpa using (hinv.mul hgamma_lim).mul hsqrt_lim

/-- Asymptotic limit `remainderIntegral n * Real.sqrt ((n + 1) / Real.pi) → 1` as `n → ∞`. -/
theorem tendsto_remainderIntegral_mul_sqrt_div_pi :
    Filter.Tendsto
      (fun n : ℕ ↦ remainderIntegral n * Real.sqrt (((n : ℝ) + 1) / Real.pi))
      Filter.atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun m ↦ 1 / (4 ^ m * ((2 * m)! : ℝ))
  have heq : (fun n : ℕ ↦ remainderIntegral n * Real.sqrt (((n : ℝ) + 1) / Real.pi)) =
      fun n : ℕ ↦ ∑' m : ℕ, c m *
        ((Complex.betaIntegral (n + 1) (m + 1 / 2)).re *
          Real.sqrt (((n : ℝ) + 1) / Real.pi)) := by
    ext n
    rw [remainderIntegral_eq_tsum_beta n, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    simp only [c]
    ring
  rw [heq]
  have hc_sum : Summable c := by
    have hsub : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * m) / ((2 * m)! : ℝ)) :=
      (Real.summable_pow_div_factorial (1 / 2)).comp_injective fun _ _ h ↦ by omega
    refine hsub.congr fun m ↦ ?_
    simp only [c]
    rw [pow_mul]
    have hq : ((1 / 2 : ℝ) ^ 2) ^ m = (1 / 4 : ℝ) ^ m := by norm_num
    rw [hq, one_div, one_div, inv_pow, div_eq_mul_inv, ← mul_inv]
  have h0_lim := tendsto_re_betaIntegral_mul_sqrt 0
  simp only [↓reduceIte, Nat.cast_zero, zero_add] at h0_lim
  have h0_bdd : ∀ᶠ n : ℕ in atTop,
      (Complex.betaIntegral (n + 1) (1 / 2)).re *
        Real.sqrt (((n : ℝ) + 1) / Real.pi) ≤ 2 :=
    ((tendsto_order.1 h0_lim).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have h_bound : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      ‖c m * ((Complex.betaIntegral (n + 1) (m + 1 / 2)).re *
        Real.sqrt (((n : ℝ) + 1) / Real.pi))‖ ≤ 2 * c m := by
    filter_upwards [h0_bdd] with n hn m
    obtain ⟨hm_nonneg, hm_le⟩ := re_betaIntegral_nonneg_and_le n m
    have hc_nonneg : 0 ≤ c m := by positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt (((n : ℝ) + 1) / Real.pi) := Real.sqrt_nonneg _
    have hterm_nonneg : 0 ≤ c m * ((Complex.betaIntegral (n + 1) (m + 1 / 2)).re *
        Real.sqrt (((n : ℝ) + 1) / Real.pi)) :=
      mul_nonneg hc_nonneg (mul_nonneg hm_nonneg hsqrt_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
    calc
      c m * ((Complex.betaIntegral (n + 1) (m + 1 / 2)).re *
          Real.sqrt (((n : ℝ) + 1) / Real.pi))
          ≤ c m * ((Complex.betaIntegral (n + 1) (1 / 2)).re *
              Real.sqrt (((n : ℝ) + 1) / Real.pi)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm_le hsqrt_nonneg) hc_nonneg
      _ ≤ c m * 2 := mul_le_mul_of_nonneg_left hn hc_nonneg
      _ = 2 * c m := mul_comm _ _
  have hab : ∀ m : ℕ, Tendsto
      (fun n : ℕ ↦ c m * ((Complex.betaIntegral (n + 1) (m + 1 / 2)).re *
        Real.sqrt (((n : ℝ) + 1) / Real.pi)))
      atTop (𝓝 (if m = 0 then 1 else 0)) := by
    intro m
    have hm := (tendsto_re_betaIntegral_mul_sqrt m).const_mul (c m)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hc0 : c 0 = 1 := by simp [c]
      simpa [hc0] using hm
    · simpa [hm0] using hm
  have htsum := tendsto_tsum_of_dominated_convergence (hc_sum.mul_left 2) hab h_bound
  simpa only [c, tsum_ite_eq] using htsum

/-! ### Convergence of Convergents and Continued-Fraction Expansion of $e$ -/

private lemma full_integral_pos (n : ℕ) :
    0 < ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) := by
  have hS' : 0 < seqS' n := by
    rw [seqS'_eq_exp_mul_seqA' n]
    exact mul_pos (Real.exp_pos 1) (Int.cast_pos.mpr (seqA'_pos n))
  rw [seqS'_def n] at hS'
  have hcoef : 0 < Real.exp (1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ)) := by positivity
  exact (mul_pos_iff_of_pos_left hcoef).mp hS'

private lemma tendsto_inv_two_mul_add_one :
    Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have h : (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (2 * ((k : ℝ) + 1))⁻¹ := by
    ext k
    rw [one_div]
  rw [h]
  exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop

/-- Convergence of the subsequence `p_{3n+1} / q_{3n+1}` to `Real.exp 1`. -/
theorem tendsto_convergent_three_mul_add_one :
    Filter.Tendsto
      (fun n : ℕ ↦ (pSeq (3 * (n : ℤ) + 1) : ℝ) / (qSeq (3 * (n : ℤ) + 1) : ℝ))
      Filter.atTop (𝓝 (Real.exp 1)) := by
  let I₁ : ℕ → ℝ := fun k ↦ ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2)
  let I₂ : ℕ → ℝ := fun k ↦ ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2)
  have hI₂_atTop : Tendsto (fun n : ℕ ↦ I₂ (n + 1)) atTop atTop := by
    have hge : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ I₂ (n + 1) := by
      intro n
      have hq := qSeq_three_mul_add_one_eq_integral n
      have hq1 : (1 : ℝ) ≤ (qSeq (3 * (n : ℤ) + 1) : ℝ) := by
        exact_mod_cast qSeq_pos (3 * n + 1)
      have hfac : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1)! : ℝ) := by
        exact_mod_cast Nat.self_le_factorial (n + 1)
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (n + 1) + 1) := one_le_pow₀ (by norm_num)
      have hexp : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
      set P : ℝ := (2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1)! : ℝ)
      have hI₂_eq : I₂ (n + 1) =
          Real.exp (1 / 2) * P * (qSeq (3 * (n : ℤ) + 1) : ℝ) := by
        have hden_ne : P ≠ 0 := by positivity
        dsimp only [I₂]
        change (qSeq (3 * (n : ℤ) + 1) : ℝ) = Real.exp (-1 / 2) / P * I₂ (n + 1) at hq
        rw [hq]
        have hexp1 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]
          norm_num
        calc
          I₂ (n + 1) = 1 * I₂ (n + 1) := (one_mul _).symm
          _ = (Real.exp (1 / 2) * Real.exp (-1 / 2)) * I₂ (n + 1) := by rw [hexp1]
          _ = Real.exp (1 / 2) * P * (Real.exp (-1 / 2) / P * I₂ (n + 1)) := by
              field_simp [hden_ne]
      rw [hI₂_eq]
      have h12 : ((n + 1 : ℕ) : ℝ) ≤ P := by
        calc
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 1)! : ℝ) := hfac
          _ = 1 * ((n + 1)! : ℝ) := (one_mul _).symm
          _ ≤ P := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      have h123 : ((n + 1 : ℕ) : ℝ) ≤ Real.exp (1 / 2) * P := by
        calc
          ((n + 1 : ℕ) : ℝ) ≤ P := h12
          _ = 1 * P := (one_mul _).symm
          _ ≤ Real.exp (1 / 2) * P := mul_le_mul_of_nonneg_right hexp (by positivity)
      calc
        ((n + 1 : ℕ) : ℝ) ≤ Real.exp (1 / 2) * P := h123
        _ = Real.exp (1 / 2) * P * 1 := (mul_one _).symm
        _ ≤ Real.exp (1 / 2) * P * (qSeq (3 * (n : ℤ) + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hq1 (by positivity)
    exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrem_div : Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * remainderIntegral (n + 1) / I₂ (n + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (2 * Real.exp (1 / 2)) / I₂ (n + 1)) ?_ ?_
    · filter_upwards with n
      have hpos := full_integral_pos (n + 1)
      have hrpos := remainderIntegral_pos (n + 1)
      have hrlt := remainderIntegral_lt (n + 1)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hrpos, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right hrlt.le hpos.le
    · simpa using tendsto_const_nhds.div_atTop hI₂_atTop
  have hratio : Tendsto (fun n : ℕ ↦ Real.exp 1 * (1 -
      (-1 : ℝ) ^ (n + 1) * remainderIntegral (n + 1) / I₂ (n + 1)))
      atTop (𝓝 (Real.exp 1)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hrem_div).const_mul (Real.exp 1)
  refine hratio.congr' ?_
  filter_upwards with n
  have hpos := full_integral_pos (n + 1)
  have hdiff := integral_Ioi_neg_one_sub_Ioi_one (n + 1)
  rw [convergent_three_mul_add_one_eq_ratio n]
  change Real.exp 1 * (1 - (-1 : ℝ) ^ (n + 1) * remainderIntegral (n + 1) / I₂ (n + 1)) =
    Real.exp 1 * I₁ (n + 1) / I₂ (n + 1)
  have hI₁ : I₁ (n + 1) = I₂ (n + 1) - (-1 : ℝ) ^ (n + 1) * remainderIntegral (n + 1) := by
    linarith
  have hI₂_ne : I₂ (n + 1) ≠ 0 := hpos.ne'
  rw [hI₁]
  field_simp [hI₂_ne]

private lemma tendsto_div_two_mul_add_one_mul_ratio {num den : ℕ → ℝ}
    (hnum : ∀ k, 0 < num k) (hden : ∀ k, 0 < den k) (hle : ∀ k, num k ≤ den k) :
    Tendsto (fun k : ℕ ↦ (1 / (2 * ((k : ℝ) + 1))) * (num k / den k)) atTop (𝓝 0) :=
  squeeze_zero (g := fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1)))
    (fun k ↦ by have h1 := hnum k; have h2 := hden k; positivity)
    (fun k ↦ mul_le_of_le_one_right (by positivity) ((div_le_one (hden k)).mpr (hle k)))
    tendsto_inv_two_mul_add_one

/-- Convergence of `seqB i / seqB' i` to `Real.exp 1`. -/
theorem tendsto_seqB_div_seqB' :
    Filter.Tendsto (fun i : ℕ ↦ (seqB i : ℝ) / (seqB' i : ℝ)) Filter.atTop (𝓝 (Real.exp 1)) := by
  have hB'_pos : ∀ k : ℕ, (0 : ℝ) < (seqB' (k + 1) : ℝ) := by
    intro k
    rw [seqB'_def]
    have hidx : 3 * ((k + 1 : ℕ) : ℤ) - 1 = ((3 * k + 2 : ℕ) : ℤ) := by omega
    rw [hidx]
    exact Int.cast_pos.mpr (qSeq_pos (3 * k + 2))
  have hC'_pos : ∀ k : ℕ, (0 : ℝ) < (seqC' k : ℝ) := by
    intro k
    rw [seqC'_def]
    have hidx : 3 * (k : ℤ) = ((3 * k : ℕ) : ℤ) := by omega
    rw [hidx]
    exact Int.cast_pos.mpr (qSeq_pos (3 * k))
  have hB'_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ (seqB' k : ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ m => exact (hB'_pos m).le
  have hC_pos : ∀ k : ℕ, (0 : ℝ) < (seqC k : ℝ) := by
    intro k
    rw [seqC_def]
    have hidx : 3 * (k : ℤ) = ((3 * k : ℕ) : ℤ) := by omega
    rw [hidx]
    exact Int.cast_pos.mpr (pSeq_pos (3 * k))
  have hB_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ (seqB k : ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      rw [seqB_def]
      have hidx : 3 * ((m + 1 : ℕ) : ℤ) - 1 = ((3 * m + 2 : ℕ) : ℤ) := by omega
      rw [hidx]
      exact_mod_cast (pSeq_pos (3 * m + 2)).le
  have hA_lim : Tendsto (fun k : ℕ ↦ (seqA (k + 1) : ℝ) / (seqA' (k + 1) : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
    simpa [seqA_succ, seqA'_succ] using tendsto_convergent_three_mul_add_one
  have hC_lim : Tendsto
      (fun k : ℕ ↦ (1 / (2 * ((k : ℝ) + 1))) *
        ((seqC k : ℝ) / (seqA (k + 1) : ℝ)) * ((seqA (k + 1) : ℝ) / (seqA' (k + 1) : ℝ)))
      atTop (𝓝 0) := by
    have h0 := tendsto_div_two_mul_add_one_mul_ratio hC_pos
      (fun k ↦ Int.cast_pos.mpr (seqA_pos (k + 1))) fun k ↦ by
        have hAeq : (seqA (k + 1) : ℝ) = (seqC k : ℝ) + (seqB k : ℝ) := by
          exact_mod_cast seqA_eq (by omega : 1 ≤ k + 1)
        linarith [hB_nonneg k]
    simpa using h0.mul hA_lim
  have hC'_lim : Tendsto
      (fun k : ℕ ↦ (1 / (2 * ((k : ℝ) + 1))) * ((seqC' k : ℝ) / (seqA' (k + 1) : ℝ)))
      atTop (𝓝 0) :=
    tendsto_div_two_mul_add_one_mul_ratio hC'_pos
      (fun k ↦ Int.cast_pos.mpr (seqA'_pos (k + 1))) fun k ↦ by
        have hAeq : (seqA' (k + 1) : ℝ) = (seqC' k : ℝ) + (seqB' k : ℝ) := by
          exact_mod_cast seqA'_eq (by omega : 1 ≤ k + 1)
        linarith [hB'_nonneg k]
  rw [← tendsto_add_atTop_iff_nat 1]
  have hquot : Tendsto
      (fun k : ℕ ↦ ((seqA (k + 1) : ℝ) / (seqA' (k + 1) : ℝ) +
        (1 / (2 * ((k : ℝ) + 1))) *
          ((seqC k : ℝ) / (seqA (k + 1) : ℝ)) * ((seqA (k + 1) : ℝ) / (seqA' (k + 1) : ℝ))) /
        (1 + (1 / (2 * ((k : ℝ) + 1))) * ((seqC' k : ℝ) / (seqA' (k + 1) : ℝ))))
      atTop (𝓝 (Real.exp 1)) := by
    have hnum := hA_lim.add hC_lim
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hC'_lim
    simpa only [Pi.div_def, add_zero, div_one] using hnum.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards with k
  have hB : (seqB (k + 1) : ℝ) = 2 * ((k : ℝ) + 1) * (seqA (k + 1) : ℝ) + (seqC k : ℝ) := by
    have h := seqB_eq (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hB' : (seqB' (k + 1) : ℝ) = 2 * ((k : ℝ) + 1) * (seqA' (k + 1) : ℝ) + (seqC' k : ℝ) := by
    have h := seqB'_eq (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hA_ne : (seqA (k + 1) : ℝ) ≠ 0 := (Int.cast_pos.mpr (seqA_pos (k + 1))).ne'
  have hA'_ne : (seqA' (k + 1) : ℝ) ≠ 0 := (Int.cast_pos.mpr (seqA'_pos (k + 1))).ne'
  have hk_ne : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hB, hB']
  field_simp [hA_ne, hA'_ne, hk_ne]

/-- Convergence of `seqC i / seqC' i` to `Real.exp 1`. -/
theorem tendsto_seqC_div_seqC' :
    Filter.Tendsto (fun i : ℕ ↦ (seqC i : ℝ) / (seqC' i : ℝ)) Filter.atTop (𝓝 (Real.exp 1)) := by
  have hA'_div_B' : Tendsto (fun i : ℕ ↦ (seqA' i : ℝ) / (seqB' i : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun i : ℕ ↦ 1 / (2 * (i : ℝ))) atTop (𝓝 0) := by
      have h : (fun i : ℕ ↦ 1 / (2 * (i : ℝ))) = fun i : ℕ ↦ (2 * (i : ℝ))⁻¹ := by
        ext i
        rw [one_div]
      rw [h]
      exact ((tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
    refine squeeze_zero' (g := fun i : ℕ ↦ 1 / (2 * (i : ℝ))) ?_ ?_ hinv
    · filter_upwards [eventually_ge_atTop 1] with i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have h1 : (0 : ℝ) < (seqA' (k + 1) : ℝ) := Int.cast_pos.mpr (seqA'_pos (k + 1))
      have h2 : (0 : ℝ) < (seqB' (k + 1) : ℝ) := by
        rw [seqB'_def]
        have hidx : 3 * ((k + 1 : ℕ) : ℤ) - 1 = ((3 * k + 2 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact Int.cast_pos.mpr (qSeq_pos (3 * k + 2))
      positivity
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hB' : (seqB' i : ℝ) = 2 * (i : ℝ) * (seqA' i : ℝ) + (seqC' (i - 1) : ℝ) := by
        exact_mod_cast seqB'_eq hi
      have hC'_nonneg : (0 : ℝ) ≤ (seqC' (i - 1) : ℝ) := by
        rw [seqC'_def]
        have hidx : 3 * ((i - 1 : ℕ) : ℤ) = ((3 * (i - 1) : ℕ) : ℤ) := by omega
        rw [hidx]
        exact_mod_cast (qSeq_pos (3 * (i - 1))).le
      have hA'_pos : (0 : ℝ) < (seqA' i : ℝ) := Int.cast_pos.mpr (seqA'_pos i)
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB'_ge : 2 * (i : ℝ) * (seqA' i : ℝ) ≤ (seqB' i : ℝ) := by linarith
      have hB'_pos : 0 < (seqB' i : ℝ) := by nlinarith
      rw [div_le_div_iff₀ hB'_pos (by positivity)]
      calc
        (seqA' i : ℝ) * (2 * (i : ℝ)) = 1 * (2 * (i : ℝ) * (seqA' i : ℝ)) := by ring
        _ ≤ 1 * (seqB' i : ℝ) := mul_le_mul_of_nonneg_left hB'_ge zero_le_one
  have hA_div_A' : Tendsto (fun i : ℕ ↦ (seqA i : ℝ) / (seqA' i : ℝ)) atTop (𝓝 (Real.exp 1)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [seqA_succ, seqA'_succ] using tendsto_convergent_three_mul_add_one
  have hA_div_B' : Tendsto (fun i : ℕ ↦ (seqA i : ℝ) / (seqB' i : ℝ)) atTop (𝓝 0) := by
    have hprod : Tendsto
        (fun i : ℕ ↦ ((seqA i : ℝ) / (seqA' i : ℝ)) * ((seqA' i : ℝ) / (seqB' i : ℝ)))
        atTop (𝓝 (Real.exp 1 * 0)) := hA_div_A'.mul hA'_div_B'
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i _
    have hA'_ne : (seqA' i : ℝ) ≠ 0 := (Int.cast_pos.mpr (seqA'_pos i)).ne'
    field_simp
  have hquot : Tendsto
      (fun i : ℕ ↦ ((seqA i : ℝ) / (seqB' i : ℝ) + (seqB i : ℝ) / (seqB' i : ℝ)) /
        ((seqA' i : ℝ) / (seqB' i : ℝ) + 1))
      atTop (𝓝 (Real.exp 1)) := by
    have hnum := hA_div_B'.add tendsto_seqB_div_seqB'
    have hden := hA'_div_B'.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Pi.div_def, zero_add, div_one] using hnum.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hB'_ne : (seqB' (k + 1) : ℝ) ≠ 0 := by
    rw [seqB'_def]
    have hidx : 3 * ((k + 1 : ℕ) : ℤ) - 1 = ((3 * k + 2 : ℕ) : ℤ) := by omega
    rw [hidx]
    exact (Int.cast_pos.mpr (qSeq_pos (3 * k + 2))).ne'
  have hC : (seqC (k + 1) : ℝ) = (seqA (k + 1) : ℝ) + (seqB (k + 1) : ℝ) := by
    exact_mod_cast seqC_eq (k + 1)
  have hC' : (seqC' (k + 1) : ℝ) = (seqA' (k + 1) : ℝ) + (seqB' (k + 1) : ℝ) := by
    exact_mod_cast seqC'_eq (k + 1)
  rw [hC, hC']
  field_simp [hB'_ne]

/-- Convergence of all continued-fraction convergents `pSeq n / qSeq n` to `Real.exp 1`. -/
theorem tendsto_convergent_e :
    Filter.Tendsto (fun n : ℕ ↦ (pSeq n : ℝ) / (qSeq n : ℝ)) Filter.atTop (𝓝 (Real.exp 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp tendsto_convergent_three_mul_add_one ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp tendsto_seqB_div_seqB' ε hε
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp tendsto_seqC_div_seqC' ε hε
  refine ⟨3 * max (max N₁ N₂) N₃ + 3, fun n hn ↦ ?_⟩
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hdiv : n = 3 * (n / 3) := by omega
    have hk : N₃ ≤ n / 3 := by omega
    have hC : (pSeq n : ℝ) / (qSeq n : ℝ) = (seqC (n / 3) : ℝ) / (seqC' (n / 3) : ℝ) := by
      rw [hdiv]
      simp [seqC_def, seqC'_def]
    rw [hC]
    exact hN₃ (n / 3) hk
  · have hdiv : n = 3 * (n / 3) + 1 := by omega
    have hk : N₁ ≤ n / 3 := by omega
    rw [hdiv]
    push_cast
    exact hN₁ (n / 3) hk
  · have hdiv : (n : ℤ) = 3 * ((n / 3 + 1 : ℕ) : ℤ) - 1 := by omega
    have hk : N₂ ≤ n / 3 + 1 := by omega
    have hB : (pSeq n : ℝ) / (qSeq n : ℝ) =
        (seqB (n / 3 + 1) : ℝ) / (seqB' (n / 3 + 1) : ℝ) := by
      rw [seqB_def, seqB'_def, ← hdiv]
    rw [hB]
    exact hN₂ (n / 3 + 1) hk

/-- Infinite continued-fraction evaluation `GenContFract.infEval eCFSeq = Real.exp 1`. -/
theorem infEval_eCFSeq_eq_exp_one : GenContFract.infEval eCFSeq = Real.exp 1 := by
  have hfin := GenContFract.tendsto_finEval (a := eCFSeq) fun i _ ↦ one_le_eCFSeq i
  exact tendsto_nhds_unique (hfin.congr finEval_eCFSeq_eq_div) tendsto_convergent_e

/-- Irrationality of `Real.exp 1` deduced from its infinite simple continued fraction. -/
theorem irrational_e : Irrational (Real.exp 1) := by
  rw [← infEval_eCFSeq_eq_exp_one]
  exact GenContFract.irrational_infEval fun i _ ↦ one_le_eCFSeq i

private lemma pSeq_one_eq : pSeq 1 = 3 := by
  have h := pSeq_rec (n := 1) le_rfl
  rw [show ((1 : ℕ) : ℤ) - 2 = -1 by rfl, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl,
    pSeq_neg_one, eCFSeq_one, pSeq_zero] at h
  exact h

private lemma qSeq_one_eq : qSeq 1 = 1 := by
  have h := qSeq_rec (n := 1) le_rfl
  rw [show ((1 : ℕ) : ℤ) - 2 = -1 by rfl, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl,
    qSeq_neg_one, eCFSeq_one, qSeq_zero] at h
  exact h

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hlt := GenContFract.infEvalInt_lt_finEvalInt_odd 2 (fun i _ ↦ one_le_eCFSeq i) 0
  have hfin : GenContFract.finEval eCFSeq 1 = 3 := by
    rw [finEval_eCFSeq_eq_div 1, show ((1 : ℕ) : ℤ) = 1 from rfl, pSeq_one_eq, qSeq_one_eq]
    norm_num
  have h1 : GenContFract.finEvalInt 2 eCFSeq (2 * 0 + 1) = GenContFract.finEval eCFSeq 1 := by
    rw [GenContFract.finEval_def, eCFSeq_zero]
    rfl
  have hinf : GenContFract.infEvalInt 2 eCFSeq = GenContFract.infEval eCFSeq := by
    rw [GenContFract.infEval_def, eCFSeq_zero]
    rfl
  rw [h1, hfin, hinf, infEval_eCFSeq_eq_exp_one] at hlt
  exact hlt

private lemma floor_exp_one : ⌊Real.exp 1⌋ = 2 := by
  have hlo : (2 : ℝ) < Real.exp 1 := by
    have hlt := GenContFract.finEvalInt_even_lt_infEvalInt 2 (fun i _ ↦ one_le_eCFSeq i) 1
    have hfin : GenContFract.finEval eCFSeq 2 = 8 / 3 := by
      rw [finEval_eCFSeq_eq_div 2]
      have hp2 : pSeq 2 = 8 := by
        have h := pSeq_rec (n := 2) (by omega)
        rw [show ((2 : ℕ) : ℤ) - 2 = 0 by rfl, show ((2 : ℕ) : ℤ) - 1 = 1 by rfl,
          pSeq_zero, pSeq_one_eq, eCFSeq_three_mul_add_two 0] at h
        exact h
      have hq2 : qSeq 2 = 3 := by
        have h := qSeq_rec (n := 2) (by omega)
        rw [show ((2 : ℕ) : ℤ) - 2 = 0 by rfl, show ((2 : ℕ) : ℤ) - 1 = 1 by rfl,
          qSeq_zero, qSeq_one_eq, eCFSeq_three_mul_add_two 0] at h
        exact h
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl, hp2, hq2]
      norm_num
    have h2 : GenContFract.finEvalInt 2 eCFSeq (2 * 1) = GenContFract.finEval eCFSeq 2 := by
      rw [GenContFract.finEval_def, eCFSeq_zero]
      rfl
    have hinf : GenContFract.infEvalInt 2 eCFSeq = GenContFract.infEval eCFSeq := by
      rw [GenContFract.infEval_def, eCFSeq_zero]
      rfl
    rw [h2, hfin, hinf, infEval_eCFSeq_eq_exp_one] at hlt
    linarith
  have hhi := exp_one_lt_three
  rw [Int.floor_eq_iff]
  exact ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Head partial quotient `(GenContFract.of (Real.exp 1)).h = 2`. -/
theorem of_h_exp_one : (GenContFract.of (Real.exp 1)).h = 2 := by
  rw [GenContFract.of_h_eq_floor, floor_exp_one]
  norm_num

/-- Partial denominators
`(GenContFract.of (Real.exp 1)).partDens.get? k = some (eCFSeq (k + 1) : ℝ)`. -/
theorem of_partDens_exp_one (k : ℕ) :
    (GenContFract.of (Real.exp 1)).partDens.get? k = some (eCFSeq (k + 1) : ℝ) := by
  rw [GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate irrational_e k]
  have hfract : Int.fract (Real.exp 1) = GenContFract.infEvalInt 0 eCFSeq := by
    rw [Int.fract, floor_exp_one, ← infEval_eCFSeq_eq_exp_one, GenContFract.infEval_def,
      GenContFract.infEvalInt_eq_add (eCFSeq 0 : ℤ) (fun i _ ↦ one_le_eCFSeq i), eCFSeq_zero]
    simp
  rw [hfract, GenContFract.iterate_gaussMap_infEvalInt_zero (fun i _ ↦ one_le_eCFSeq i) k,
    GenContFract.gaussDigit_infEvalInt_zero fun i _ ↦ one_le_eCFSeq (k + i)]
  simp

/-! ### Relative Error Bounds -/

/-- Exact evaluation
`∫ u in Set.Ioi 0, u ^ (2 * n) * Real.exp (-u / 2) = 2 ^ (2 * n + 1) * (2 * n)!`. -/
theorem integral_pow_two_mul_exp_neg_div_two (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Real.exp (-u / 2) =
      2 ^ (2 * n + 1) * ((2 * n)! : ℝ) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ u ^ (2 * n) * Real.exp (-u / 2)) 0 (by norm_num : (0 : ℝ) < 2)
  simp only [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp]
  have heq : (fun x : ℝ ↦ (2 * x) ^ (2 * n) * Real.exp (-(2 * x) / 2)) =
      fun x : ℝ ↦ (2 : ℝ) ^ (2 * n) * (x ^ (2 * n) * Real.exp (-x)) := by
    ext x
    rw [mul_pow, show -(2 * x) / 2 = -x by ring]
    ring
  rw [heq, integral_const_mul, ← gammaFactorialIntegral_def (2 * n),
    gammaFactorialIntegral_eq_factorial (2 * n)]
  ring

private lemma integrableOn_pow_two_mul_exp (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (2 * n) * Real.exp (-u / 2)) (Set.Ioi (0 : ℝ)) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (((2 * n : ℕ) : ℝ) + 1 - 1))
      (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent (by positivity)
  have hgam' : IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    refine hgam.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ u ^ (2 * n) * Real.exp (-u / 2)) 0 (by norm_num : (0 : ℝ) < 2)).mp
  simp only [mul_zero] at hcomp
  refine hcomp ?_
  have heq : (fun x : ℝ ↦ (2 * x) ^ (2 * n) * Real.exp (-(2 * x) / 2)) =
      fun x : ℝ ↦ (2 : ℝ) ^ (2 * n) * (x ^ (2 * n) * Real.exp (-x)) := by
    ext x
    rw [mul_pow, show -(2 * x) / 2 = -x by ring]
    ring
  rw [heq]
  exact hgam'.const_mul _

/-- Strict upper bound on `∫ u in Set.Ioi 1, (u ^ 2 - 1) ^ n * Real.exp (-u / 2)`. -/
theorem upper_integral_lt_pow_two_mul (n : ℕ) :
    ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) <
      2 ^ (2 * n + 1) * ((2 * n)! : ℝ) := by
  rw [← integral_pow_two_mul_exp_neg_div_two n]
  have hint0 := integrableOn_pow_two_mul_exp n
  have hint1 : IntegrableOn (fun u : ℝ ↦ (u ^ 2 - 1) ^ n * Real.exp (-u / 2))
      (Set.Ioi (1 : ℝ)) := by
    have heq : (fun u : ℝ ↦ (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * ((1 - u ^ 2) ^ n * Real.exp (-u / 2)) := by
      ext u
      have hpow : (u ^ 2 - 1) ^ n = (-1 : ℝ) ^ n * (1 - u ^ 2) ^ n := by
        rw [← mul_pow]
        ring_nf
      rw [hpow, mul_assoc]
    rw [heq]
    exact (integrableOn_eulerIntegrand 1 n (by norm_num)).const_mul _
  have hmono : (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) ≤
      ∫ u in Set.Ioi (1 : ℝ), u ^ (2 * n) * Real.exp (-u / 2) := by
    refine setIntegral_mono_on hint1 (hint0.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi fun u hu ↦ ?_
    have hu1 : 1 < u := hu
    have hle : (u ^ 2 - 1) ^ n ≤ u ^ (2 * n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) n
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hint0 zero_le_one
  have hpos01 : 0 < ∫ u in (0 : ℝ)..1, u ^ (2 * n) * Real.exp (-u / 2) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (2 * n) * Real.exp (-u / 2))
        (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ (2 * n) * Real.exp (-u / 2)).continuousOn
    refine intervalIntegral.integral_pos zero_lt_one hcont
      (fun u hu ↦ mul_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le)
      ⟨1 / 2, by norm_num, by positivity⟩
  linarith

/-- Relative error `|(pSeq (3 * n + 1) : ℝ) / (qSeq (3 * n + 1) : ℝ) - Real.exp 1| / Real.exp 1`. -/
@[expose] noncomputable def relError (n : ℕ) : ℝ :=
  |(pSeq (3 * (n : ℤ) + 1) : ℝ) / (qSeq (3 * (n : ℤ) + 1) : ℝ) - Real.exp 1| / Real.exp 1

/-- Definitional unfolding of `relError`. -/
theorem relError_def (n : ℕ) :
    relError n =
      |(pSeq (3 * (n : ℤ) + 1) : ℝ) / (qSeq (3 * (n : ℤ) + 1) : ℝ) - Real.exp 1| /
        Real.exp 1 :=
  rfl

private lemma relError_of_ratio_eq {x : ℝ} (k : ℕ)
    (hx : x = Real.exp 1 *
      (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2)) /
      (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2))) :
    |x - Real.exp 1| / Real.exp 1 =
      remainderIntegral k /
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2) := by
  let I₁ := ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2)
  let I₂ := ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ k * Real.exp (-u / 2)
  have hI₂_pos : 0 < I₂ := full_integral_pos k
  have hdiff := integral_Ioi_neg_one_sub_Ioi_one k
  change I₂ - I₁ = (-1 : ℝ) ^ k * remainderIntegral k at hdiff
  have h1 : I₁ - I₂ = (-1 : ℝ) ^ (k + 1) * remainderIntegral k := by
    rw [pow_succ]
    linarith
  have hsub : x - Real.exp 1 =
      Real.exp 1 * ((-1 : ℝ) ^ (k + 1) * remainderIntegral k / I₂) := by
    change x = Real.exp 1 * I₁ / I₂ at hx
    rw [hx, ← h1]
    field_simp [hI₂_pos.ne']
  have hrpos := remainderIntegral_pos k
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos 1),
    mul_div_cancel_left₀ _ (Real.exp_pos 1).ne', abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos hrpos, abs_of_pos hI₂_pos]

/-- Exact integral-ratio representation of `relError n`. -/
theorem relError_eq_integral_ratio (n : ℕ) :
    relError n =
      remainderIntegral (n + 1) /
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ (n + 1) * Real.exp (-u / 2) := by
  rw [relError_def]
  exact relError_of_ratio_eq (n + 1) (convergent_three_mul_add_one_eq_ratio n)

private lemma remainderIntegral_lt_exp_one (m : ℕ) :
    remainderIntegral m < Real.exp 1 := by
  have hmono := remainderIntegral_mono_zero m
  have h0 := remainderIntegral_zero_eq
  have hexp_lt : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
  set x := Real.exp (1 / 2)
  have hx_pos : 0 < x := Real.exp_pos (1 / 2)
  have hx_sq : x * x = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hx_inv : Real.exp (-1 / 2) = x⁻¹ := by
    rw [← Real.exp_neg]
    norm_num
  have hx_lt_two : x < 2 := by nlinarith
  have hinv_gt_one : 1 < 2 * x⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div hx_pos]
    exact hx_lt_two
  have hsq_ge : 2 * x - 1 ≤ x * x := by nlinarith [sq_nonneg (x - 1)]
  linarith

private lemma full_integral_ge_four_pow_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / 2) * 4 ^ m * ((2 * m)! : ℝ) ≤
      ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2) := by
  have hS' := seqS'_eq_exp_mul_seqA' m
  rw [seqS'_def m] at hS'
  have hI₂ : (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2)) =
      Real.exp (1 / 2) * 4 ^ m * (2 * (m ! : ℝ) * (seqA' m : ℝ)) := by
    have hexp_ne : Real.exp (1 / 2) ≠ 0 := Real.exp_ne_zero _
    have hden_ne : (2 : ℝ) ^ (2 * m + 1) * (m ! : ℝ) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_add, pow_mul]
      ring
    have hexp : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    field_simp [hexp_ne, hden_ne] at hS'
    have hcongr : (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-(u / 2))) =
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [neg_div]
    rw [hcongr] at hS'
    have hI₂' : (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2)) =
        (2 ^ (2 * m + 1) * (m ! : ℝ) * Real.exp 1 * (seqA' m : ℝ)) / Real.exp (1 / 2) :=
      (eq_div_iff hexp_ne).mpr (by linarith [hS'])
    rw [hI₂', hpow, hexp]
    field_simp [hexp_ne]
  have hfac : ((2 * m)! : ℝ) ≤ 2 * (m ! : ℝ) * (seqA' m : ℝ) := by
    exact_mod_cast factorial_bound_seqA' hm
  rw [hI₂]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

private lemma error_bound_of_integral_ratio {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    remainderIntegral m /
        (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2)) <
      Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ) - Real.exp (1 / 2)) := by
  have hm1 : 1 ≤ m := le_trans hn hnm
  have hnum : remainderIntegral m < Real.exp 1 := remainderIntegral_lt_exp_one m
  have hden_m := full_integral_ge_four_pow_mul_factorial hm1
  have hpow_le : (4 : ℝ) ^ n ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hnm
  have hfac_le : ((2 * n)! : ℝ) ≤ ((2 * m)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hden_n : Real.exp (1 / 2) * 4 ^ n * ((2 * n)! : ℝ) ≤
      ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2) := by
    calc
      Real.exp (1 / 2) * 4 ^ n * ((2 * n)! : ℝ)
          ≤ Real.exp (1 / 2) * 4 ^ m * ((2 * m)! : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
              hfac_le (Nat.cast_nonneg _) (by positivity)
      _ ≤ ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2) := hden_m
  have hexp_lt : Real.exp (1 / 2) < 4 ^ n * ((2 * n)! : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 ^ n := by
      have h := pow_le_pow_right₀ (a := (4 : ℝ)) (by norm_num) hn
      simpa using h
    have h2 : (2 : ℝ) ≤ ((2 * n)! : ℝ) := by
      have h : 2 ≤ (2 * n)! := by
        have := Nat.factorial_le (by omega : 2 ≤ 2 * n)
        simpa using this
      exact_mod_cast h
    have hx2 : Real.exp (1 / 2) < 2 := by
      have h4e : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
      have hx_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    nlinarith
  have hI₂_pos : 0 < ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2) :=
    full_integral_pos m
  have hsub_pos : 0 < 4 ^ n * ((2 * n)! : ℝ) - Real.exp (1 / 2) := sub_pos.mpr hexp_lt
  have hstep1 :
      remainderIntegral m /
          (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2)) <
        Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ)) := by
    rw [div_lt_div_iff₀ hI₂_pos (by positivity)]
    have hexp_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    calc
      remainderIntegral m * (4 ^ n * ((2 * n)! : ℝ))
          < Real.exp 1 * (4 ^ n * ((2 * n)! : ℝ)) :=
            mul_lt_mul_of_pos_right hnum (by positivity)
      _ = Real.exp (1 / 2) * (Real.exp (1 / 2) * 4 ^ n * ((2 * n)! : ℝ)) := by
            rw [hexp_eq]
            ring
      _ ≤ Real.exp (1 / 2) *
            (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ m * Real.exp (-u / 2)) :=
            mul_le_mul_of_nonneg_left hden_n (Real.exp_pos _).le
  have hstep2 :
      Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ)) <
        Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ) - Real.exp (1 / 2)) := by
    rw [div_lt_div_iff₀ (by positivity) hsub_pos]
    nlinarith [Real.exp_pos (1 / 2)]
  exact lt_trans hstep1 hstep2

/-- Relative error upper bound
`relError n < Real.exp (1 / 2) / (4 ^ n * (2 * n)! - Real.exp (1 / 2))` for `1 ≤ n`. -/
theorem relError_lt {n : ℕ} (hn : 1 ≤ n) :
    relError n < Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ) - Real.exp (1 / 2)) := by
  rw [relError_eq_integral_ratio n]
  exact error_bound_of_integral_ratio hn (Nat.le_succ n)

/-- Relative error `|(seqA n : ℝ) / (seqA' n : ℝ) - Real.exp 1| / Real.exp 1` for `seqA`. -/
@[expose] noncomputable def relErrorSeqA (n : ℕ) : ℝ :=
  |(seqA n : ℝ) / (seqA' n : ℝ) - Real.exp 1| / Real.exp 1

/-- Definitional unfolding of `relErrorSeqA`. -/
theorem relErrorSeqA_def (n : ℕ) :
    relErrorSeqA n = |(seqA n : ℝ) / (seqA' n : ℝ) - Real.exp 1| / Real.exp 1 :=
  rfl

/-- Relative error upper bound
`relErrorSeqA n < Real.exp (1 / 2) / (4 ^ n * (2 * n)! - Real.exp (1 / 2))` for `1 ≤ n`. -/
theorem relErrorSeqA_lt {n : ℕ} (hn : 1 ≤ n) :
    relErrorSeqA n < Real.exp (1 / 2) / (4 ^ n * ((2 * n)! : ℝ) - Real.exp (1 / 2)) := by
  rw [relErrorSeqA_def]
  have hratio : (seqA n : ℝ) / (seqA' n : ℝ) =
      Real.exp 1 *
        (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) /
        (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) := by
    have hS' : Real.exp 1 * (seqA' n : ℝ) = seqS' n := (seqS'_eq_exp_mul_seqA' n).symm
    have hA'_eq : (seqA' n : ℝ) = Real.exp (-1) * seqS' n := by
      rw [← hS', ← mul_assoc, ← Real.exp_add]
      norm_num
    rw [seqA_eq_mul_seqS n, seqS_def, hA'_eq, seqS'_def n]
    have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by
      rw [pow_add, pow_mul]
      ring
    have hden_ne : (4 : ℝ) ^ n * (n ! : ℝ) ≠ 0 := by positivity
    have hexp_all : Real.exp (1 / 2) = Real.exp 1 * (Real.exp (-1) * Real.exp (1 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have hexp_one : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hpow, hexp_all]
    field_simp [hden_ne, Real.exp_ne_zero]
    rw [hexp_one, one_mul]
  rw [relError_of_ratio_eq n hratio]
  exact error_bound_of_integral_ratio hn le_rfl

/-! ### Source Erratum Counterexample -/

/-- Counterexample showing that reading `(2m!)^{-1}` in Footnote 2 literally as `(2 * m!)⁻¹`
instead of `((2 * m)!)⁻¹` makes the Beta-function series strictly smaller than
`remainderIntegral 0` (`≤ 4 / 3 < 2 < remainderIntegral 0`). -/
theorem errata_footnote_series_counterexample :
    (∑' m : ℕ, (1 / (4 ^ m * (2 * (m ! : ℝ)))) *
        (Complex.betaIntegral 1 (m + 1 / 2)).re) < 2 ∧
      2 < remainderIntegral 0 := by
  have hbeta : ∀ m : ℕ,
      (Complex.betaIntegral 1 (m + 1 / 2)).re = 2 / (2 * (m : ℝ) + 1) := by
    intro m
    have hb := re_betaIntegral_eq_two_mul_integral 0 m
    simp only [Nat.cast_zero, zero_add] at hb
    rw [hb]
    have hint : (∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ 0 * u ^ (2 * m)) =
        1 / (2 * (m : ℝ) + 1) := by
      simp only [pow_zero, one_mul, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
      push_cast
      ring
    rw [hint]
    ring
  have hterm_le : ∀ m : ℕ,
      (1 / (4 ^ m * (2 * (m ! : ℝ)))) * (Complex.betaIntegral 1 (m + 1 / 2)).re ≤
        (1 / 4 : ℝ) ^ m := by
    intro m
    rw [hbeta m]
    have hfac : (1 : ℝ) ≤ (m ! : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
    have hden : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hprod : (4 : ℝ) ^ m ≤ 4 ^ m * ((m ! : ℝ) * (2 * (m : ℝ) + 1)) := by
      have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
      have h12 : (1 : ℝ) ≤ (m ! : ℝ) * (2 * (m : ℝ) + 1) :=
        one_le_mul_of_one_le_of_one_le hfac hden
      exact le_mul_of_one_le_right h4 h12
    have h4pos : (0 : ℝ) < 4 ^ m := by positivity
    calc
      (1 / (4 ^ m * (2 * (m ! : ℝ)))) * (2 / (2 * (m : ℝ) + 1))
          = (4 ^ m * ((m ! : ℝ) * (2 * (m : ℝ) + 1)))⁻¹ := by field_simp
      _ ≤ (4 ^ m)⁻¹ := inv_anti₀ h4pos hprod
      _ = (1 / 4 : ℝ) ^ m := by rw [one_div, inv_pow]
  have hterm_nonneg : ∀ m : ℕ,
      0 ≤ (1 / (4 ^ m * (2 * (m ! : ℝ)))) *
        (Complex.betaIntegral 1 (m + 1 / 2)).re := by
    intro m
    rw [hbeta m]
    positivity
  have hgeom_sum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hser_sum : Summable (fun m : ℕ ↦
      (1 / (4 ^ m * (2 * (m ! : ℝ)))) * (Complex.betaIntegral 1 (m + 1 / 2)).re) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hgeom_sum
  have htsum_le : (∑' m : ℕ, (1 / (4 ^ m * (2 * (m ! : ℝ)))) *
      (Complex.betaIntegral 1 (m + 1 / 2)).re) ≤ 4 / 3 := by
    calc
      (∑' m : ℕ, (1 / (4 ^ m * (2 * (m ! : ℝ)))) *
          (Complex.betaIntegral 1 (m + 1 / 2)).re)
          ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ m := hser_sum.tsum_le_tsum hterm_le hgeom_sum
      _ = (1 - (1 / 4 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 4 / 3 := by norm_num
  constructor
  · linarith
  · have hexp_sum :
        HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / (k ! : ℝ)) (Real.exp (1 / 2)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (1 / 2)).hasSum
    have hpartial :
        (∑ k ∈ Finset.range 5, (1 / 2 : ℝ) ^ k / (k ! : ℝ)) ≤ Real.exp (1 / 2) := by
      rw [← hexp_sum.tsum_eq]
      exact (Real.summable_pow_div_factorial (1 / 2)).sum_le_tsum (Finset.range 5)
        (fun k _ ↦ by positivity)
    have hpartial_val :
        (∑ k ∈ Finset.range 5, (1 / 2 : ℝ) ^ k / (k ! : ℝ)) = 633 / 384 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    set x := Real.exp (1 / 2)
    have hx_gt : (79 / 48 : ℝ) < x := by linarith
    have hx_pos : 0 < x := Real.exp_pos (1 / 2)
    have hx_inv : Real.exp (-1 / 2) = x⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    have hquad : 0 < (x - 79 / 48) ^ 2 + (110 / 48) * (x - 79 / 48) + 145 / 2304 := by
      have h1 : 0 < x - 79 / 48 := sub_pos.mpr hx_gt
      positivity
    have hpoly : 0 < x ^ 2 - x - 1 := by linarith
    have hmul_pos : 0 < 2 * (x ^ 2 - x - 1) := by linarith
    have hdiff : remainderIntegral 0 - 2 = 2 * (x ^ 2 - x - 1) / x := by
      rw [remainderIntegral_zero_eq, hx_inv]
      change 2 * x - 2 * x⁻¹ - 2 = 2 * (x ^ 2 - x - 1) / x
      field_simp [hx_pos.ne']
      ring
    have hgt : 0 < remainderIntegral 0 - 2 := by
      rw [hdiff]
      exact div_pos hmul_pos hx_pos
    linarith

end Papers.arxiv_2607_19418

end
