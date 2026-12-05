module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miraj Samarakkody, "Formalizing the
   Classical Isoperimetric Inequality in the Two-Dimensional Case", arXiv:2603.14663,
   https://arxiv.org/abs/2603.14663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Classical Fourier Series Foundations

This module formalizes Section 3 of Miraj Samarakkody, *Formalizing the Classical Isoperimetric
Inequality in the Two-Dimensional Case* (`arXiv:2603.14663`), under standard Lean axioms.

Given arbitrary real coefficient sequences `a b : ℕ → ℝ`, we define classical real Fourier
coefficients on `[-π, π]`, the oscillatory trigonometric series `fourierSum`, the full classical
Fourier series `fourierSeries`, their finite partial sums `fourierSumPartial` and
`fourierPartialSum`, and the formal term-by-term derivative series `fourierDeriv`. We establish
`2π`-periodicity, full trigonometric orthogonality on `[-π, π]`, uniform convergence via the
Weierstrass M-test, continuity, interval integrability, recovery of Fourier coefficients from
uniformly convergent series, and term-by-term differentiability under weighted `ℓ¹` summability.

## Main declarations

- `Papers.arxiv_2603_14663.fourierCosCoeff`, `Papers.arxiv_2603_14663.fourierSinCoeff`:
  classical cosine and sine Fourier coefficients on `[-π, π]`.
- `Papers.arxiv_2603_14663.fourierSum`, `Papers.arxiv_2603_14663.fourierSeries`:
  oscillatory part and full classical real Fourier series associated with sequences `a, b : ℕ → ℝ`.
- `Papers.arxiv_2603_14663.fourierSumPartial`, `Papers.arxiv_2603_14663.fourierPartialSum`:
  finite partial sums of `fourierSum` and `fourierSeries`.
- `Papers.arxiv_2603_14663.fourierDeriv`: formal term-by-term derivative series.
- `Papers.arxiv_2603_14663.integration_cos_cos`, `Papers.arxiv_2603_14663.integration_sin_sin`,
  `Papers.arxiv_2603_14663.integration_cos_sin_zero`: trigonometric orthogonality on `[-π, π]`.
- `Papers.arxiv_2603_14663.fourierSeries_uniformlyConvergence`,
  `Papers.arxiv_2603_14663.fourierSeries_continuous`,
  `Papers.arxiv_2603_14663.fourierSeries_integrable`: Weierstrass M-test uniform convergence,
  continuity, and interval integrability.
- `Papers.arxiv_2603_14663.fourierCosCoeff_fourierSeries_zero`,
  `Papers.arxiv_2603_14663.fourierCosCoeff_fourierSeries_pnat`,
  `Papers.arxiv_2603_14663.fourierSinCoeff_fourierSeries_pnat`: coefficient recovery under
  absolute summability.
- `Papers.arxiv_2603_14663.fourierSeries_hasDerivAt`,
  `Papers.arxiv_2603_14663.deriv_fourierSeries`: term-by-term differentiability of classical
  Fourier series.

## Source correspondence

All source references below refer to `main.tex` (Section 3):
- `eq:fourier-series` (and coefficient formulas, lines 261–308): `fourierCosCoeff`,
  `fourierSinCoeff`, `fourierSum`, `fourierSeries`, `fourierSeries_eq`, `fourierSumPartial`,
  `fourierPartialSum`, `fourierDeriv`, `fourierDeriv_eq_tsum_pnat`, `fourierSum_periodic`,
  `fourierSeries_periodic`, `fourierPartialSum_periodic`, `fourierDeriv_periodic`.
- `lem:orthogonality` (`eq:cos-cos`, `eq:sin-sin`, `eq:cos-sin`, lines 315–359):
  `integral_cos_pnat_eq_zero`, `integral_sin_pnat_eq_zero`, `integral_fourierTerm_eq_zero`,
  `integration_cos_cos_zero`, `integration_cos_cos_pi`, `integration_cos_cos`,
  `integration_sin_sin_zero`, `integration_sin_sin_pi`, `integration_sin_sin`,
  `integration_cos_sin_zero`, `integration_sin_cos_zero`.
- `lem:term-bound` (lines 364–377): `term_bound`.
- `lem:uniform-conv` (lines 379–411): `summable_pnat_norm_iff`, `fourierSum_uniformConvergence`,
  `fourierSeries_uniformlyConvergence`.
- `lem:continuous` (lines 415–450): `fourierSum_continuous`, `fourierSeries_continuous`,
  `fourierSeries_integrable`, together with coefficient recovery
  `fourierCosCoeff_fourierSeries_zero`, `fourierCosCoeff_fourierSeries_pnat`,
  `fourierSinCoeff_fourierSeries_pnat`.
- `lem:diff-term` (lines 456–476): `hasDerivAt_term`.
- `lem:deriv-unif` (lines 478–484): `fourierDeriv_uniformConvergence`.
- `thm:fourier-deriv` (lines 485–521): `summable_norm_of_summable_mul_norm`,
  `fourierSeries_hasDerivAt`, `deriv_fourierSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14663

/-! ### Classical Fourier coefficients, series, partial sums, and periodicity -/

/-- Classical cosine Fourier coefficient of `f` on `[-π, π]`, defined by
`(1 / π) * ∫ x in (-π)..π, f x * cos (n * x)`. -/
noncomputable def fourierCosCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((n : ℝ) * x)

theorem fourierCosCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierCosCoeff f n =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((n : ℝ) * x) := by
  unfold fourierCosCoeff; rfl

@[simp]
theorem fourierCosCoeff_zero (f : ℝ → ℝ) :
    fourierCosCoeff f 0 = (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x := by
  simp [fourierCosCoeff]

/-- Classical sine Fourier coefficient of `f` on `[-π, π]`, defined by
`(1 / π) * ∫ x in (-π)..π, f x * sin (n * x)`. -/
noncomputable def fourierSinCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((n : ℝ) * x)

theorem fourierSinCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierSinCoeff f n =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((n : ℝ) * x) := by
  unfold fourierSinCoeff; rfl

@[simp]
theorem fourierSinCoeff_zero (f : ℝ → ℝ) : fourierSinCoeff f 0 = 0 := by
  simp [fourierSinCoeff]

/-- Oscillatory part of a classical real Fourier series without its constant term,
`∑' n : ℕ+, (a n * cos (n * x) + b n * sin (n * x))`. -/
noncomputable def fourierSum (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ+, (a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x))

theorem fourierSum_def (a b : ℕ → ℝ) (x : ℝ) :
    fourierSum a b x =
      ∑' n : ℕ+, (a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x)) := by
  unfold fourierSum; rfl

/-- Classical real Fourier series associated with coefficient sequences `a` and `b`,
`(1 / 2) * a 0 + ∑' n : ℕ+, (a n * cos (n * x) + b n * sin (n * x))`. -/
noncomputable def fourierSeries (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * a 0 + ∑' n : ℕ+, (a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x))

theorem fourierSeries_def (a b : ℕ → ℝ) (x : ℝ) :
    fourierSeries a b x =
      (1 / 2) * a 0 + ∑' n : ℕ+, (a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x)) := by
  unfold fourierSeries; rfl

/-- Decomposition of `fourierSeries` into its constant term `(1 / 2) * a 0` and oscillatory part
`fourierSum`. -/
@[simp]
theorem fourierSeries_eq (a b : ℕ → ℝ) (x : ℝ) :
    fourierSeries a b x = (1 / 2) * a 0 + fourierSum a b x := by
  unfold fourierSeries fourierSum; rfl

/-- `N`-th partial sum of the oscillatory part of a classical real Fourier series, summing harmonic
modes `1` through `N`. -/
noncomputable def fourierSumPartial (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
      b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))

theorem fourierSumPartial_def (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    fourierSumPartial a b x N =
      ∑ n ∈ Finset.range N,
        (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
          b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
  unfold fourierSumPartial; rfl

@[simp]
theorem fourierSumPartial_zero (a b : ℕ → ℝ) (x : ℝ) :
    fourierSumPartial a b x 0 = 0 := by
  simp [fourierSumPartial]

theorem fourierSumPartial_succ (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    fourierSumPartial a b x (N + 1) =
      fourierSumPartial a b x N +
        (a (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * x) +
          b (N + 1) * Real.sin (((N + 1 : ℕ) : ℝ) * x)) := by
  simp only [fourierSumPartial_def, Finset.sum_range_succ]

/-- `N`-th partial sum of a classical real Fourier series, including the constant term
`(1 / 2) * a 0` and harmonic modes `1` through `N`. -/
noncomputable def fourierPartialSum (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  (1 / 2) * a 0 +
    ∑ n ∈ Finset.range N,
      (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
        b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))

theorem fourierPartialSum_def (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    fourierPartialSum a b x N =
      (1 / 2) * a 0 +
        ∑ n ∈ Finset.range N,
          (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
            b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
  unfold fourierPartialSum; rfl

@[simp]
theorem fourierPartialSum_eq_add (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    fourierPartialSum a b x N = (1 / 2) * a 0 + fourierSumPartial a b x N := by
  unfold fourierPartialSum fourierSumPartial; rfl

@[simp high]
theorem fourierPartialSum_zero (a b : ℕ → ℝ) (x : ℝ) :
    fourierPartialSum a b x 0 = (1 / 2) * a 0 := by
  simp [fourierPartialSum]

theorem fourierPartialSum_succ (a b : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    fourierPartialSum a b x (N + 1) =
      fourierPartialSum a b x N +
        (a (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * x) +
          b (N + 1) * Real.sin (((N + 1 : ℕ) : ℝ) * x)) := by
  rw [fourierPartialSum_eq_add, fourierPartialSum_eq_add, fourierSumPartial_succ, add_assoc]

/-- Formal term-by-term derivative series of a classical real Fourier series,
`∑' n : ℕ, (-(n : ℝ) * a n * sin (n * x) + (n : ℝ) * b n * cos (n * x))`. -/
noncomputable def fourierDeriv (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x))

theorem fourierDeriv_def (a b : ℕ → ℝ) (x : ℝ) :
    fourierDeriv a b x =
      ∑' n : ℕ,
        (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x)) := by
  unfold fourierDeriv; rfl

/-- Because the `n = 0` term vanishes identically, the `ℕ`-indexed formal derivative series
`fourierDeriv` coincides with the corresponding `ℕ+`-indexed series. -/
theorem fourierDeriv_eq_tsum_pnat (a b : ℕ → ℝ) (x : ℝ) :
    fourierDeriv a b x =
      ∑' n : ℕ+,
        (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x)) := by
  rw [fourierDeriv_def, ← tsum_pnat_eq_tsum_of_eq_zero]
  simp

private lemma cos_nat_mul_add_two_pi (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x) := by
  rw [mul_add, Real.cos_add_nat_mul_two_pi]

private lemma sin_nat_mul_add_two_pi (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * (x + 2 * Real.pi)) = Real.sin ((n : ℝ) * x) := by
  rw [mul_add, Real.sin_add_nat_mul_two_pi]

/-- The oscillatory Fourier sum `fourierSum a b` is `2π`-periodic for any sequences `a, b`. -/
theorem fourierSum_periodic (a b : ℕ → ℝ) :
    Function.Periodic (fourierSum a b) (2 * Real.pi) := by
  intro x
  simp only [fourierSum_def, cos_nat_mul_add_two_pi, sin_nat_mul_add_two_pi]

/-- The classical Fourier series `fourierSeries a b` is `2π`-periodic for any sequences `a, b`. -/
theorem fourierSeries_periodic (a b : ℕ → ℝ) :
    Function.Periodic (fourierSeries a b) (2 * Real.pi) := by
  intro x
  rw [fourierSeries_eq, fourierSeries_eq, fourierSum_periodic a b x]

/-- Every finite partial sum `fourierPartialSum a b · N` is `2π`-periodic. -/
theorem fourierPartialSum_periodic (a b : ℕ → ℝ) (N : ℕ) :
    Function.Periodic (fun x ↦ fourierPartialSum a b x N) (2 * Real.pi) := by
  intro x
  simp only [fourierPartialSum_def, cos_nat_mul_add_two_pi, sin_nat_mul_add_two_pi]

/-- The formal derivative series `fourierDeriv a b` is `2π`-periodic for any sequences `a, b`. -/
theorem fourierDeriv_periodic (a b : ℕ → ℝ) :
    Function.Periodic (fourierDeriv a b) (2 * Real.pi) := by
  intro x
  simp only [fourierDeriv_def, cos_nat_mul_add_two_pi, sin_nat_mul_add_two_pi]

/-! ### Trigonometric orthogonality on `[-π, π]` -/

private lemma cint {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi :=
  hg.intervalIntegrable (-Real.pi) Real.pi

private lemma integral_cos_int_mul_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hk', integral_cos, mul_neg,
    Real.sin_neg, Real.sin_int_mul_pi]
  simp

private lemma integral_symm_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (r : ℝ) :
    ∫ x in (-r)..r, f x = 0 := by
  have hneg : ∫ x in (-r)..r, f (-x) = ∫ x in (-r)..r, f x := by
    simp
  have hodd : ∫ x in (-r)..r, f (-x) = -∫ x in (-r)..r, f x := by
    simp_rw [hf]
    exact intervalIntegral.integral_neg
  linarith

/-- For every positive integer `n`, the integral of `cos (n * x)` over `[-π, π]` vanishes. -/
theorem integral_cos_pnat_eq_zero (n : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) = 0 := by
  have h := integral_cos_int_mul_eq_zero (k := (n : ℕ)) (Nat.cast_ne_zero.mpr n.ne_zero)
  exact mod_cast h

/-- For every positive integer `n`, the integral of `sin (n * x)` over `[-π, π]` vanishes. -/
theorem integral_sin_pnat_eq_zero (n : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) = 0 :=
  integral_symm_eq_zero_of_odd (fun x ↦ by rw [mul_neg, Real.sin_neg]) Real.pi

/-- Every oscillatory Fourier mode `a n * cos (n * x) + b n * sin (n * x)` with `n ≥ 1` has zero
integral over `[-π, π]`. -/
theorem integral_fourierTerm_eq_zero (a b : ℕ → ℝ) (n : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi,
      (a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x)) = 0 := by
  rw [intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pnat_eq_zero, integral_sin_pnat_eq_zero]
  ring

private lemma pnat_sub_ne_zero_and_add_ne_zero {n m : ℕ+} (h : n ≠ m) :
    ((n : ℤ) - (m : ℤ)) ≠ 0 ∧ ((n : ℤ) + (m : ℤ)) ≠ 0 := by
  refine ⟨fun h0 ↦ h (PNat.eq (Int.ofNat.inj (sub_eq_zero.mp h0))), ?_⟩
  have hn : (0 : ℤ) < (n : ℕ) := Int.natCast_pos.mpr n.pos
  have hm : (0 : ℤ) < (m : ℕ) := Int.natCast_pos.mpr m.pos
  omega

/-- Distinct cosine modes `cos (n * x)` and `cos (m * x)` (`n ≠ m` in `ℕ+`) are orthogonal on
`[-π, π]`. -/
theorem integration_cos_cos_zero (n m : ℕ+) (h : n ≠ m) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) = 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) =
        (1 / 2) * Real.cos ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) +
          (1 / 2) * Real.cos ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x) := fun x ↦ by
    have hsub := Real.cos_sub ((n : ℝ) * x) ((m : ℝ) * x)
    have hadd := Real.cos_add ((n : ℝ) * x) ((m : ℝ) * x)
    push_cast
    rw [sub_mul, add_mul]
    linarith
  obtain ⟨hnm, hnp⟩ := pnat_sub_ne_zero_and_add_ne_zero h
  simp_rw [hprod]
  rw [intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_eq_zero hnm, integral_cos_int_mul_eq_zero hnp]
  ring

/-- The squared `L²` integral of `cos (n * x)` over `[-π, π]` equals `π` for every `n : ℕ+`. -/
theorem integration_cos_cos_pi (n : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x) = Real.pi := by
  have hhalf : ∀ x : ℝ,
      Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x) =
        (1 / 2 : ℝ) + (1 / 2) * Real.cos (((2 * (n : ℤ) : ℤ) : ℝ) * x) := fun x ↦ by
    have h2 := Real.cos_two_mul ((n : ℝ) * x)
    push_cast
    rw [mul_assoc]
    linarith [sq (Real.cos ((n : ℝ) * x))]
  have h2n : (2 * (n : ℤ)) ≠ 0 := by
    have hn : (0 : ℤ) < (n : ℕ) := Int.natCast_pos.mpr n.pos
    omega
  simp_rw [hhalf]
  rw [intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_eq_zero h2n]
  simp only [smul_eq_mul]
  ring

/-- Kronecker-delta orthogonality identity for cosine modes on `[-π, π]`. -/
theorem integration_cos_cos (n m : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) =
      if n = m then Real.pi else 0 := by
  split_ifs with h
  · subst h
    exact integration_cos_cos_pi n
  · exact integration_cos_cos_zero n m h

/-- Distinct sine modes `sin (n * x)` and `sin (m * x)` (`n ≠ m` in `ℕ+`) are orthogonal on
`[-π, π]`. -/
theorem integration_sin_sin_zero (n m : ℕ+) (h : n ≠ m) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) = 0 := by
  have hprod : ∀ x : ℝ,
      Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) =
        (1 / 2) * Real.cos ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) -
          (1 / 2) * Real.cos ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x) := fun x ↦ by
    have hsub := Real.cos_sub ((n : ℝ) * x) ((m : ℝ) * x)
    have hadd := Real.cos_add ((n : ℝ) * x) ((m : ℝ) * x)
    push_cast
    rw [sub_mul, add_mul]
    linarith
  obtain ⟨hnm, hnp⟩ := pnat_sub_ne_zero_and_add_ne_zero h
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_eq_zero hnm, integral_cos_int_mul_eq_zero hnp]
  ring

/-- The squared `L²` integral of `sin (n * x)` over `[-π, π]` equals `π` for every `n : ℕ+`. -/
theorem integration_sin_sin_pi (n : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((n : ℝ) * x) = Real.pi := by
  have hpyth : ∀ x : ℝ,
      Real.sin ((n : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        1 - Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x) := by
    intro x
    linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * x), sq (Real.sin ((n : ℝ) * x)),
      sq (Real.cos ((n : ℝ) * x))]
  simp_rw [hpyth]
  rw [intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const, integration_cos_cos_pi]
  simp only [smul_eq_mul]
  ring

/-- Kronecker-delta orthogonality identity for sine modes on `[-π, π]`. -/
theorem integration_sin_sin (n m : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) =
      if n = m then Real.pi else 0 := by
  split_ifs with h
  · subst h
    exact integration_sin_sin_pi n
  · exact integration_sin_sin_zero n m h

/-- Every cosine mode `cos (n * x)` is orthogonal to every sine mode `sin (m * x)` on `[-π, π]`. -/
theorem integration_cos_sin_zero (n m : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) = 0 :=
  integral_symm_eq_zero_of_odd
    (fun x ↦ by rw [mul_neg, mul_neg, Real.cos_neg, Real.sin_neg, mul_neg]) Real.pi

/-- Every sine mode `sin (n * x)` is orthogonal to every cosine mode `cos (m * x)` on `[-π, π]`. -/
theorem integration_sin_cos_zero (n m : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) = 0 := by
  simp_rw [mul_comm (Real.sin _)]
  exact integration_cos_sin_zero m n

/-! ### Weierstrass M-test, uniform convergence, continuity, and coefficient recovery -/

/-- Absolute summability of Fourier coefficient pairs indexed over `ℕ+` is equivalent to
summability over `ℕ`. -/
theorem summable_pnat_norm_iff (a b : ℕ → ℝ) :
    Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖) ↔ Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖) := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff,
    ← summable_nat_add_iff (f := fun k : ℕ ↦ ‖a k‖ + ‖b k‖) 1]
  rfl

private lemma trig_comb_norm_le (u v θ : ℝ) :
    ‖u * Real.cos θ + v * Real.sin θ‖ ≤ ‖u‖ + ‖v‖ := by
  calc
    ‖u * Real.cos θ + v * Real.sin θ‖
      ≤ ‖u * Real.cos θ‖ + ‖v * Real.sin θ‖ := norm_add_le _ _
    _ = ‖u‖ * |Real.cos θ| + ‖v‖ * |Real.sin θ| := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos θ), Real.norm_eq_abs (Real.sin θ)]
    _ ≤ ‖u‖ * 1 + ‖v‖ * 1 := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_sin_le_one θ
    _ = ‖u‖ + ‖v‖ := by ring

/-- Pointwise norm bound on the `(n + 1)`-st oscillatory Fourier term by
`‖a (n + 1)‖ + ‖b (n + 1)‖`. -/
theorem term_bound (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
        b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)‖ ≤
      ‖a (n + 1)‖ + ‖b (n + 1)‖ :=
  trig_comb_norm_le (a (n + 1)) (b (n + 1)) (((n + 1 : ℕ) : ℝ) * x)

/-- Under `∑' n : ℕ+, (‖a n‖ + ‖b n‖) < ∞`, the oscillatory partial sums `fourierSumPartial`
converge uniformly on `ℝ` to `fourierSum`. -/
theorem fourierSum_uniformConvergence (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    TendstoUniformly (fun N x ↦ fourierSumPartial a b x N) (fourierSum a b) Filter.atTop := by
  have hshift : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ + ‖b (n + 1)‖) :=
    Equiv.pnatEquivNat.symm.summable_iff.mpr hsum
  have hcore := tendstoUniformly_tsum_nat hshift (term_bound a b)
  have heq1 : (fun N x ↦ ∑ n ∈ Finset.range N,
        (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
          b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))) =
      fun N x ↦ fourierSumPartial a b x N := by
    ext N x
    rw [fourierSumPartial_def]
  have heq2 : (fun x ↦ ∑' n : ℕ,
        (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
          b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))) = fourierSum a b := by
    ext x
    rw [fourierSum_def, ← Equiv.pnatEquivNat.symm.tsum_eq]
    rfl
  rwa [heq1, heq2] at hcore

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the partial sums `fourierPartialSum` converge uniformly
on `ℝ` to `fourierSeries`. -/
theorem fourierSeries_uniformlyConvergence (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) :
    TendstoUniformly (fun N x ↦ fourierPartialSum a b x N) (fourierSeries a b) Filter.atTop := by
  have hcore := fourierSum_uniformConvergence a b ((summable_pnat_norm_iff a b).mpr hsumab)
  rw [Metric.tendstoUniformly_iff] at hcore ⊢
  intro ε hε
  filter_upwards [hcore ε hε] with N hN x
  rw [fourierSeries_eq, fourierPartialSum_eq_add, dist_add_left]
  exact hN x

private lemma continuous_fourierSumPartial (a b : ℕ → ℝ) (N : ℕ) :
    Continuous (fun x ↦ fourierSumPartial a b x N) := by
  rw [funext (fun x ↦ fourierSumPartial_def a b x N)]
  fun_prop

/-- Under `∑' n : ℕ+, (‖a n‖ + ‖b n‖) < ∞`, the oscillatory Fourier sum `fourierSum a b` is
continuous on `ℝ`. -/
theorem fourierSum_continuous (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    Continuous (fourierSum a b) :=
  (fourierSum_uniformConvergence a b hsum).continuous
    (Filter.Eventually.frequently (Filter.Eventually.of_forall (continuous_fourierSumPartial a b)))

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the classical Fourier series `fourierSeries a b` is
continuous on `ℝ`. -/
theorem fourierSeries_continuous (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) :
    Continuous (fourierSeries a b) := by
  have heq : fourierSeries a b = fun x ↦ (1 / 2) * a 0 + fourierSum a b x :=
    funext (fourierSeries_eq a b)
  rw [heq]
  exact continuous_const.add (fourierSum_continuous a b ((summable_pnat_norm_iff a b).mpr hsumab))

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, `fourierSeries a b` is interval-integrable on `[-π, π]`
with respect to Lebesgue measure. -/
theorem fourierSeries_integrable (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) :
    IntervalIntegrable (fourierSeries a b) MeasureTheory.volume (-Real.pi) Real.pi :=
  (fourierSeries_continuous a b hsumab).intervalIntegrable (-Real.pi) Real.pi

private lemma continuous_fourierPartialSum (a b : ℕ → ℝ) (N : ℕ) :
    Continuous (fun x ↦ fourierPartialSum a b x N) := by
  rw [funext (fun x ↦ fourierPartialSum_eq_add a b x N)]
  exact continuous_const.add (continuous_fourierSumPartial a b N)

private lemma tendsto_integral_fourierPartialSum_mul (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ 1) :
    Filter.Tendsto
      (fun N ↦ ∫ x in (-Real.pi)..Real.pi, fourierPartialSum a b x N * φ x)
      Filter.atTop
      (nhds (∫ x in (-Real.pi)..Real.pi, fourierSeries a b x * φ x)) := by
  have hunif : TendstoUniformly
      (fun N x ↦ fourierPartialSum a b x N * φ x)
      (fun x ↦ fourierSeries a b x * φ x) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hcore := Metric.tendstoUniformly_iff.mp
      (fourierSeries_uniformlyConvergence a b hsumab) ε hε
    filter_upwards [hcore] with N hN x
    rw [dist_eq_norm, ← sub_mul, norm_mul]
    calc
      ‖fourierSeries a b x - fourierPartialSum a b x N‖ * ‖φ x‖
        ≤ ‖fourierSeries a b x - fourierPartialSum a b x N‖ * 1 := by
            gcongr
            exact hφ_bdd x
      _ = dist (fourierSeries a b x) (fourierPartialSum a b x N) := by
            rw [mul_one, dist_eq_norm]
      _ < ε := hN x
  refine hunif.tendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn ?_
  exact Filter.Eventually.of_forall
    (fun N ↦ ((continuous_fourierPartialSum a b N).mul hφ_cont).continuousOn)

private lemma integral_fourierPartialSum_mul (a b : ℕ → ℝ) (N : ℕ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) :
    ∫ x in (-Real.pi)..Real.pi, fourierPartialSum a b x N * φ x =
      (1 / 2) * a 0 * (∫ x in (-Real.pi)..Real.pi, φ x) +
        ∑ k ∈ Finset.range N,
          (a (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * x) * φ x) +
            b (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.sin (((k + 1 : ℕ) : ℝ) * x) * φ x)) := by
  induction N with
  | zero =>
      simp only [fourierPartialSum_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      exact intervalIntegral.integral_const_mul ((1 / 2) * a 0) _
  | succ N ih =>
      have hstep : ∀ x : ℝ,
          fourierPartialSum a b x (N + 1) * φ x =
            fourierPartialSum a b x N * φ x +
              (a (N + 1) * (Real.cos (((N + 1 : ℕ) : ℝ) * x) * φ x) +
                b (N + 1) * (Real.sin (((N + 1 : ℕ) : ℝ) * x) * φ x)) := fun x ↦ by
        rw [fourierPartialSum_succ]
        ring
      have hcN : Continuous (fun x ↦ fourierPartialSum a b x N * φ x) :=
        (continuous_fourierPartialSum a b N).mul hφ_cont
      simp_rw [hstep]
      rw [intervalIntegral.integral_add (cint hcN) (cint (by fun_prop)), ih,
        intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        Finset.sum_range_succ, add_assoc]

private lemma sum_range_nat_pred_ite (N : ℕ) (n : ℕ+) (hN : (n : ℕ) ≤ N) (v : ℝ) :
    (∑ k ∈ Finset.range N, if k = (n : ℕ) - 1 then v else 0) = v := by
  rw [Finset.sum_ite_eq']
  have hmem : (n : ℕ) - 1 ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hn_pos : 0 < (n : ℕ) := n.pos
    omega
  simp [hmem]

private lemma succPNat_eq_iff (k : ℕ) (n : ℕ+) :
    k.succPNat = n ↔ k = (n : ℕ) - 1 := by
  rw [← PNat.coe_inj, Nat.succPNat_coe]
  have hn_pos : 0 < (n : ℕ) := n.pos
  omega

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the zeroth cosine Fourier coefficient of
`fourierSeries a b` recovers `a 0`. -/
theorem fourierCosCoeff_fourierSeries_zero (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) :
    fourierCosCoeff (fourierSeries a b) 0 = a 0 := by
  have hlim := tendsto_integral_fourierPartialSum_mul a b hsumab
    (φ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by simp)
  have heval : ∀ N : ℕ,
      ∫ x in (-Real.pi)..Real.pi, fourierPartialSum a b x N * 1 = Real.pi * a 0 := fun N ↦ by
    rw [integral_fourierPartialSum_mul a b N continuous_const]
    have hsum0 : ∑ k ∈ Finset.range N,
        (a (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * x) * 1) +
          b (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.sin (((k + 1 : ℕ) : ℝ) * x) * 1)) = 0 := by
      refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      let m : ℕ+ := k.succPNat
      simp only [mul_one]
      change a (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * x)) +
        b (k + 1) * (∫ x in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * x)) = 0
      rw [integral_cos_pnat_eq_zero m, integral_sin_pnat_eq_zero m]
      ring
    rw [hsum0, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  simp_rw [heval, mul_one] at hlim
  have hint : ∫ x in (-Real.pi)..Real.pi, fourierSeries a b x = Real.pi * a 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  rw [fourierCosCoeff_zero, hint]
  field_simp [Real.pi_ne_zero]

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the `n`-th cosine Fourier coefficient (`n : ℕ+`) of
`fourierSeries a b` recovers `a n`. -/
theorem fourierCosCoeff_fourierSeries_pnat (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) (n : ℕ+) :
    fourierCosCoeff (fourierSeries a b) n = a n := by
  have hφ_cont : Continuous (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) := by fun_prop
  have hφ_bdd : ∀ x : ℝ, ‖Real.cos ((n : ℝ) * x)‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hlim := tendsto_integral_fourierPartialSum_mul a b hsumab hφ_cont hφ_bdd
  have hev : (fun N ↦ ∫ x in (-Real.pi)..Real.pi,
      fourierPartialSum a b x N * Real.cos ((n : ℝ) * x)) =ᶠ[Filter.atTop]
      fun _ ↦ a n * Real.pi := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨(n : ℕ), fun N hN ↦ ?_⟩
    rw [integral_fourierPartialSum_mul a b N hφ_cont, integral_cos_pnat_eq_zero n, mul_zero,
      zero_add]
    have hterm : ∀ k : ℕ,
        a (k + 1) *
            (∫ x in (-Real.pi)..Real.pi,
              Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos ((n : ℝ) * x)) +
          b (k + 1) *
            (∫ x in (-Real.pi)..Real.pi,
              Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
        if k = (n : ℕ) - 1 then a n * Real.pi else 0 := fun k ↦ by
      let m : ℕ+ := k.succPNat
      change a (k + 1) * (∫ x in (-Real.pi)..Real.pi,
            Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) +
          b (k + 1) * (∫ x in (-Real.pi)..Real.pi,
            Real.sin ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) = _
      rw [integration_sin_cos_zero m n, mul_zero, add_zero]
      split_ifs with hk
      · have hmn : m = n := (succPNat_eq_iff k n).mpr hk
        rw [hmn, integration_cos_cos_pi n, ← hmn]
        rfl
      · rw [integration_cos_cos_zero m n (mt (succPNat_eq_iff k n).mp hk), mul_zero]
    simp_rw [hterm]
    exact sum_range_nat_pred_ite N n hN (a n * Real.pi)
  have hint : ∫ x in (-Real.pi)..Real.pi, fourierSeries a b x * Real.cos ((n : ℝ) * x) =
      a n * Real.pi :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  rw [fourierCosCoeff_def, hint]
  field_simp [Real.pi_ne_zero]

/-- Under `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the `n`-th sine Fourier coefficient (`n : ℕ+`) of
`fourierSeries a b` recovers `b n`. -/
theorem fourierSinCoeff_fourierSeries_pnat (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) (n : ℕ+) :
    fourierSinCoeff (fourierSeries a b) n = b n := by
  have hφ_cont : Continuous (fun x : ℝ ↦ Real.sin ((n : ℝ) * x)) := by fun_prop
  have hφ_bdd : ∀ x : ℝ, ‖Real.sin ((n : ℝ) * x)‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hlim := tendsto_integral_fourierPartialSum_mul a b hsumab hφ_cont hφ_bdd
  have hev : (fun N ↦ ∫ x in (-Real.pi)..Real.pi,
      fourierPartialSum a b x N * Real.sin ((n : ℝ) * x)) =ᶠ[Filter.atTop]
      fun _ ↦ b n * Real.pi := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨(n : ℕ), fun N hN ↦ ?_⟩
    rw [integral_fourierPartialSum_mul a b N hφ_cont, integral_sin_pnat_eq_zero n, mul_zero,
      zero_add]
    have hterm : ∀ k : ℕ,
        a (k + 1) *
            (∫ x in (-Real.pi)..Real.pi,
              Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.sin ((n : ℝ) * x)) +
          b (k + 1) *
            (∫ x in (-Real.pi)..Real.pi,
              Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
        if k = (n : ℕ) - 1 then b n * Real.pi else 0 := fun k ↦ by
      let m : ℕ+ := k.succPNat
      change a (k + 1) * (∫ x in (-Real.pi)..Real.pi,
            Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) +
          b (k + 1) * (∫ x in (-Real.pi)..Real.pi,
            Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) = _
      rw [integration_cos_sin_zero m n, mul_zero, zero_add]
      split_ifs with hk
      · have hmn : m = n := (succPNat_eq_iff k n).mpr hk
        rw [hmn, integration_sin_sin_pi n, ← hmn]
        rfl
      · rw [integration_sin_sin_zero m n (mt (succPNat_eq_iff k n).mp hk), mul_zero]
    simp_rw [hterm]
    exact sum_range_nat_pred_ite N n hN (b n * Real.pi)
  have hint : ∫ x in (-Real.pi)..Real.pi, fourierSeries a b x * Real.sin ((n : ℝ) * x) =
      b n * Real.pi :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  rw [fourierSinCoeff_def, hint]
  field_simp [Real.pi_ne_zero]

/-! ### Term-by-term differentiation of classical Fourier series -/

/-- Derivative of a single trigonometric Fourier mode `a n * cos (n * x) + b n * sin (n * x)`. -/
theorem hasDerivAt_term (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ a n * Real.cos ((n : ℝ) * x) + b n * Real.sin ((n : ℝ) * x))
      (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x)) x := by
  have hnx : HasDerivAt (fun y ↦ (n : ℝ) * y) (n : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have h1 : HasDerivAt (fun y ↦ a n * Real.cos ((n : ℝ) * y))
      (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x)) x :=
    ((hnx.cos).const_mul (a n)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ b n * Real.sin ((n : ℝ) * y))
      ((n : ℝ) * b n * Real.cos ((n : ℝ) * x)) x :=
    ((hnx.sin).const_mul (b n)).congr_deriv (by ring)
  exact h1.add h2

private lemma hasDerivAt_fourierPartialSum (a b : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ fourierPartialSum a b y N)
      (∑ n ∈ Finset.range N,
        (-(((n + 1 : ℕ) : ℝ)) * a (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x) +
          ((n + 1 : ℕ) : ℝ) * b (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x))) x := by
  have heq : (fun y ↦ fourierPartialSum a b y N) =
      fun y ↦ (1 / 2) * a 0 +
        ∑ n ∈ Finset.range N,
          (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * y) +
            b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * y)) :=
    funext (fun y ↦ fourierPartialSum_def a b y N)
  rw [heq]
  exact (HasDerivAt.fun_sum (u := Finset.range N)
    (fun n _ ↦ hasDerivAt_term a b (n + 1) x)).const_add ((1 / 2) * a 0)

/-- Under weighted summability `∑' n : ℕ, n * (‖a n‖ + ‖b n‖) < ∞`, the partial sums of the formal
derivative series converge uniformly on `ℝ` to `fourierDeriv a b`. -/
theorem fourierDeriv_uniformConvergence (a b : ℕ → ℝ)
    (hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖))) :
    TendstoUniformly
      (fun N x ↦ ∑ n ∈ Finset.range N,
        (-(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x)))
      (fourierDeriv a b) Filter.atTop := by
  rw [funext (fourierDeriv_def a b)]
  refine tendstoUniformly_tsum_nat hab' (fun n x ↦ ?_)
  have hrew :
      -(n : ℝ) * a n * Real.sin ((n : ℝ) * x) + (n : ℝ) * b n * Real.cos ((n : ℝ) * x) =
        ((n : ℝ) * b n) * Real.cos ((n : ℝ) * x) + (-(n : ℝ) * a n) * Real.sin ((n : ℝ) * x) := by
    ring
  rw [hrew]
  calc
    ‖((n : ℝ) * b n) * Real.cos ((n : ℝ) * x) + (-(n : ℝ) * a n) * Real.sin ((n : ℝ) * x)‖
      ≤ ‖(n : ℝ) * b n‖ + ‖-(n : ℝ) * a n‖ :=
          trig_comb_norm_le ((n : ℝ) * b n) (-(n : ℝ) * a n) ((n : ℝ) * x)
    _ = (n : ℝ) * (‖a n‖ + ‖b n‖) := by
        rw [neg_mul, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
        ring

/-- Weighted summability `∑' n : ℕ, n * (‖a n‖ + ‖b n‖) < ∞` implies unweighted absolute
summability `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`. -/
theorem summable_norm_of_summable_mul_norm (a b : ℕ → ℝ)
    (hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖))) :
    Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖) := by
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ ‖a n‖ + ‖b n‖) 1]
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (‖a (n + 1)‖ + ‖b (n + 1)‖)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖)) 1).mpr hab'
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hshift
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hnn : 0 ≤ ‖a (n + 1)‖ + ‖b (n + 1)‖ := by positivity
  nlinarith

/-- Under `∑' n : ℕ, n * (‖a n‖ + ‖b n‖) < ∞` and `∑' n : ℕ, (‖a n‖ + ‖b n‖) < ∞`, the classical
Fourier series `fourierSeries a b` is differentiable at every `x : ℝ` with derivative
`fourierDeriv a b x`. -/
theorem fourierSeries_hasDerivAt (a b : ℕ → ℝ)
    (hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖)))
    (hab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) (x : ℝ) :
    HasDerivAt (fourierSeries a b) (fourierDeriv a b x) x := by
  have hderiv_unif : TendstoUniformly
      (fun N y ↦ ∑ n ∈ Finset.range N,
        (-(((n + 1 : ℕ) : ℝ)) * a (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * y) +
          ((n + 1 : ℕ) : ℝ) * b (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * y)))
      (fourierDeriv a b) Filter.atTop := by
    have hshift_sum : ∀ N : ℕ, ∀ y : ℝ,
        (∑ n ∈ Finset.range N,
          (-(((n + 1 : ℕ) : ℝ)) * a (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * y) +
            ((n + 1 : ℕ) : ℝ) * b (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * y))) =
        ∑ n ∈ Finset.range (N + 1),
          (-(n : ℝ) * a n * Real.sin ((n : ℝ) * y) + (n : ℝ) * b n * Real.cos ((n : ℝ) * y)) := by
      intro N y
      rw [Finset.sum_range_succ']
      simp
    simp_rw [hshift_sum]
    intro u hu
    exact (Filter.tendsto_add_atTop_nat 1).eventually
      (fourierDeriv_uniformConvergence a b hab' u hu)
  exact hasDerivAt_of_tendstoUniformly hderiv_unif
    (Filter.Eventually.of_forall (hasDerivAt_fourierPartialSum a b))
    (fun y ↦ (fourierSeries_uniformlyConvergence a b hab).tendsto_at y) x

/-- Under weighted summability `∑' n : ℕ, n * (‖a n‖ + ‖b n‖) < ∞`, the derivative of
`fourierSeries a b` equals `fourierDeriv a b` everywhere on `ℝ`. -/
theorem deriv_fourierSeries (a b : ℕ → ℝ)
    (hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖))) (x : ℝ) :
    deriv (fourierSeries a b) x = fourierDeriv a b x :=
  (fourierSeries_hasDerivAt a b hab' (summable_norm_of_summable_mul_norm a b hab') x).deriv

end Papers.arxiv_2603_14663
end
