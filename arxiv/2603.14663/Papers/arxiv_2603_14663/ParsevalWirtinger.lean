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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2603_14663.FourierSeries

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Parseval's Theorem and Wirtinger's Inequality

This module formalizes Section 4 (Parseval's Theorem) and Section 5 (Wirtinger's Inequality) of
Miraj Samarakkody, *Formalizing the Classical Isoperimetric Inequality in the Two-Dimensional Case*
(`arXiv:2603.14663`), together with the classical `L²` Parseval identity on `[-π, π]` and the
uniform classical Fourier expansion of `2π`-periodic `C¹` functions, in Lean with standard
axioms.

Unlike the conditional formulations in the source listings that take the squared oscillatory
integral or derivative series identity as auxiliary hypotheses, every Parseval and Wirtinger
statement in this module is proved unconditionally from natural summability, square-integrability,
or `C¹` periodicity hypotheses.

## Main declarations

- `Papers.arxiv_2603_14663.fourierSeries_sq`, `Papers.arxiv_2603_14663.expand_square`,
  `Papers.arxiv_2603_14663.expand_cos_sq`: algebraic and double-series expansions of a squared
  classical Fourier series.
- `Papers.arxiv_2603_14663.integration_of_cos_sin`,
  `Papers.arxiv_2603_14663.integral_fourierSum_sq`,
  `Papers.arxiv_2603_14663.parsevals_thm`: unconditional classical Parseval identity for
  absolutely summable real Fourier series on `[-π, π]`.
- `Papers.arxiv_2603_14663.parseval_fourierCoeff`: classical `L²` Parseval theorem on `[-π, π]`
  expressing `(1 / π) * ∫_{-π}^π f(x)² dx` in terms of `fourierCosCoeff f` and `fourierSinCoeff f`.
- `Papers.arxiv_2603_14663.fourierCosCoeff_deriv_zero`,
  `Papers.arxiv_2603_14663.fourierCosCoeff_deriv_pnat`,
  `Papers.arxiv_2603_14663.fourierSinCoeff_deriv_pnat`,
  `Papers.arxiv_2603_14663.summable_fourierCoeff_of_periodic_c1`,
  `Papers.arxiv_2603_14663.fourierSeries_fourierCoeff_eq`: derivative Fourier coefficient
  identities, absolute summability, and exact pointwise Fourier series expansion for `2π`-periodic
  `C¹` functions.
- `Papers.arxiv_2603_14663.wirtingers_inequality_identity`,
  `Papers.arxiv_2603_14663.wirtinger_inequality`,
  `Papers.arxiv_2603_14663.wirtinger_eq_iff`,
  `Papers.arxiv_2603_14663.wirtinger_strict_lt_cos_two_mul`: derivative Parseval identity,
  Wirtinger's inequality on `[0, 2π]` for zero-mean `2π`-periodic `C¹` functions, characterization
  of equality by first-harmonic trigonometric polynomials, and strict inequality on higher modes.

## Source correspondence

All source references below refer to `main.tex` (Sections 4–5 and
the Fourier expansion discussion in Sections 8.6 and 10.2):
- `eq:sq-expand` (lines 558–599): `fourierSeries_sq`, `expand_square`, `expand_cos_sq`,
  `expand_sin_sq`.
- `lem:cross-zero` (lines 613–651): `integration_of_cos_sin`.
- `thm:parseval` and `eq:parseval` (lines 534–541, 655–711): `integral_fourierSum_sq`,
  `parsevals_thm`, `parseval_fourierCoeff`.
- Uniform Fourier expansion of `2π`-periodic `C¹` functions (lines 740–759, 1274–1282, 1365–1371):
  `fourierCosCoeff_deriv_zero`, `fourierCosCoeff_deriv_pnat`, `fourierSinCoeff_deriv_pnat`,
  `summable_fourierCoeff_of_periodic_c1`, `fourierSeries_fourierCoeff_eq`.
- `thm:wirtinger` and `eq:wirtinger` (lines 728–821): `wirtingers_inequality_identity`,
  `tsum_sq_le_tsum_mul_sq`, `wirtinger_inequality`, `wirtinger_eq_iff`,
  `wirtinger_strict_lt_cos_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14663

/-! ### Algebraic expansion of squared Fourier series -/

/-- Pointwise algebraic expansion of `(fourierSeries a b x) ^ 2` into its constant term
`(a 0) ^ 2 / 4`, cross term `a 0 * fourierSum a b x`, and squared oscillatory part
`(fourierSum a b x) ^ 2`. -/
theorem fourierSeries_sq (a b : ℕ → ℝ) (x : ℝ) :
    (fourierSeries a b x) ^ 2 =
      (a 0) ^ 2 / 4 + a 0 * fourierSum a b x + (fourierSum a b x) ^ 2 := by
  rw [fourierSeries_eq]
  ring

/-- Under pointwise summability of the cosine and sine harmonic series, `(fourierSum a b x) ^ 2`
splits into the squared cosine sum, twice their product, and the squared sine sum. -/
theorem expand_square (a b : ℕ → ℝ) (x : ℝ)
    (hc : Summable fun n : ℕ+ ↦ a n * Real.cos ((n : ℝ) * x))
    (hs : Summable fun n : ℕ+ ↦ b n * Real.sin ((n : ℝ) * x)) :
    (fourierSum a b x) ^ 2 =
      (∑' n : ℕ+, a n * Real.cos ((n : ℝ) * x)) ^ 2 +
        2 * (∑' n : ℕ+, a n * Real.cos ((n : ℝ) * x)) *
          (∑' n : ℕ+, b n * Real.sin ((n : ℝ) * x)) +
        (∑' n : ℕ+, b n * Real.sin ((n : ℝ) * x)) ^ 2 := by
  rw [fourierSum_def, hc.tsum_add hs]
  ring

/-- Double-series expansion of the squared cosine Fourier sum under pointwise summability and
product-indexed summability. -/
theorem expand_cos_sq (a : ℕ → ℝ) (x : ℝ)
    (hs1 : Summable fun n : ℕ+ ↦ a n * Real.cos ((n : ℝ) * x))
    (hprod1 : Summable fun z : ℕ+ × ℕ+ ↦
      (a z.1 * Real.cos ((z.1 : ℝ) * x)) * (a z.2 * Real.cos ((z.2 : ℝ) * x))) :
    (∑' n : ℕ+, a n * Real.cos ((n : ℝ) * x)) ^ 2 =
      ∑' n : ℕ+, ∑' m : ℕ+, a n * a m * Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) := by
  have hinner : ∀ n : ℕ+,
      Summable fun m : ℕ+ ↦ (a n * Real.cos ((n : ℝ) * x)) * (a m * Real.cos ((m : ℝ) * x)) :=
    fun n ↦ hs1.mul_left (a n * Real.cos ((n : ℝ) * x))
  rw [sq, hs1.tsum_mul_tsum hs1 hprod1, hprod1.tsum_prod' hinner]
  congr 1; ext n; congr 1; ext m; ring

/-- Double-series expansion of the squared sine Fourier sum under pointwise summability and
product-indexed summability. -/
theorem expand_sin_sq (b : ℕ → ℝ) (x : ℝ)
    (hs2 : Summable fun n : ℕ+ ↦ b n * Real.sin ((n : ℝ) * x))
    (hprod2 : Summable fun z : ℕ+ × ℕ+ ↦
      (b z.1 * Real.sin ((z.1 : ℝ) * x)) * (b z.2 * Real.sin ((z.2 : ℝ) * x))) :
    (∑' n : ℕ+, b n * Real.sin ((n : ℝ) * x)) ^ 2 =
      ∑' n : ℕ+, ∑' m : ℕ+, b n * b m * Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
  have hinner : ∀ n : ℕ+,
      Summable fun m : ℕ+ ↦ (b n * Real.sin ((n : ℝ) * x)) * (b m * Real.sin ((m : ℝ) * x)) :=
    fun n ↦ hs2.mul_left (b n * Real.sin ((n : ℝ) * x))
  rw [sq, hs2.tsum_mul_tsum hs2 hprod2, hprod2.tsum_prod' hinner]
  congr 1; ext n; congr 1; ext m; ring

/-! ### Unconditional Parseval's theorem for absolutely summable Fourier series -/

private lemma cint_pi {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi :=
  hg.intervalIntegrable (-Real.pi) Real.pi

private lemma continuous_fourierSumPartial' (a b : ℕ → ℝ) (N : ℕ) :
    Continuous (fun x ↦ fourierSumPartial a b x N) := by
  rw [funext (fun x ↦ fourierSumPartial_def a b x N)]
  fun_prop

private lemma integral_fourierSumPartial_eq_zero (a b : ℕ → ℝ) (N : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, fourierSumPartial a b x N = 0 := by
  induction N with
  | zero =>
      simp [fourierSumPartial_zero]
  | succ N ih =>
      simp_rw [fourierSumPartial_succ]
      have hcN := continuous_fourierSumPartial' a b N
      rw [intervalIntegral.integral_add (cint_pi hcN) (cint_pi (by fun_prop)), ih, zero_add]
      exact integral_fourierTerm_eq_zero a b N.succPNat

/-- Under absolute summability `∑' n : ℕ+, (‖a n‖ + ‖b n‖) < ∞`, the cross term
`a 0 * fourierSum a b x` integrates to zero over `[-π, π]`. -/
theorem integration_of_cos_sin (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    ∫ x in (-Real.pi)..Real.pi, a 0 * fourierSum a b x = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have hunif := (fourierSum_uniformConvergence a b hsum).tendstoUniformlyOn (s :=
    Set.uIcc (-Real.pi) Real.pi)
  have hlim := hunif.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume)
    (Filter.Eventually.of_forall (fun N ↦ (continuous_fourierSumPartial' a b N).continuousOn))
  simp_rw [integral_fourierSumPartial_eq_zero] at hlim
  rw [tendsto_nhds_unique hlim tendsto_const_nhds, mul_zero]

private lemma integral_fourierMode_mul (u₁ v₁ u₂ v₂ : ℝ) (m₁ m₂ : ℕ+) :
    ∫ x in (-Real.pi)..Real.pi,
      (u₁ * Real.cos ((m₁ : ℝ) * x) + v₁ * Real.sin ((m₁ : ℝ) * x)) *
        (u₂ * Real.cos ((m₂ : ℝ) * x) + v₂ * Real.sin ((m₂ : ℝ) * x)) =
      if m₁ = m₂ then Real.pi * (u₁ * u₂ + v₁ * v₂) else 0 := by
  have hexp : ∀ x : ℝ,
      (u₁ * Real.cos ((m₁ : ℝ) * x) + v₁ * Real.sin ((m₁ : ℝ) * x)) *
          (u₂ * Real.cos ((m₂ : ℝ) * x) + v₂ * Real.sin ((m₂ : ℝ) * x)) =
        (u₁ * u₂ * (Real.cos ((m₁ : ℝ) * x) * Real.cos ((m₂ : ℝ) * x)) +
            u₁ * v₂ * (Real.cos ((m₁ : ℝ) * x) * Real.sin ((m₂ : ℝ) * x))) +
          (v₁ * u₂ * (Real.sin ((m₁ : ℝ) * x) * Real.cos ((m₂ : ℝ) * x)) +
            v₁ * v₂ * (Real.sin ((m₁ : ℝ) * x) * Real.sin ((m₂ : ℝ) * x))) := fun x ↦ by
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (cint_pi (by fun_prop)) (cint_pi (by fun_prop)),
    intervalIntegral.integral_add (cint_pi (by fun_prop)) (cint_pi (by fun_prop)),
    intervalIntegral.integral_add (cint_pi (by fun_prop)) (cint_pi (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integration_cos_cos, integration_sin_sin,
    integration_cos_sin_zero, integration_sin_cos_zero, mul_zero, add_zero, zero_add]
  split_ifs <;> ring

private lemma integral_fourierSumPartial_mul_mode_eq_zero (a b : ℕ → ℝ) (k : ℕ) (m : ℕ+)
    (hkm : k < (m : ℕ)) :
    ∫ x in (-Real.pi)..Real.pi,
      fourierSumPartial a b x k *
        (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) = 0 := by
  induction k with
  | zero =>
      simp [fourierSumPartial_zero]
  | succ k ih =>
      have hexp : ∀ x : ℝ,
          fourierSumPartial a b x (k + 1) *
              (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) =
            fourierSumPartial a b x k *
                (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) +
              (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
                  b (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) *
                (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) := fun x ↦ by
        rw [fourierSumPartial_succ]
        ring
      have hck : Continuous (fun x ↦
          fourierSumPartial a b x k *
            (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x))) :=
        (continuous_fourierSumPartial' a b k).mul (by fun_prop)
      simp_rw [hexp]
      rw [intervalIntegral.integral_add (cint_pi hck) (cint_pi (by fun_prop)),
        ih (Nat.lt_of_succ_lt hkm), zero_add]
      let m₁ : ℕ+ := k.succPNat
      have hne : m₁ ≠ m := by
        intro heq
        have hcoe : (m₁ : ℕ) = (m : ℕ) := congrArg PNat.val heq
        change k + 1 = (m : ℕ) at hcoe
        omega
      change ∫ x in (-Real.pi)..Real.pi,
          (a m₁ * Real.cos ((m₁ : ℝ) * x) + b m₁ * Real.sin ((m₁ : ℝ) * x)) *
            (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) = 0
      rw [integral_fourierMode_mul]
      simp [hne]

private lemma integral_fourierSumPartial_sq_eq (a b : ℕ → ℝ) (N : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, (fourierSumPartial a b x N) ^ 2 =
      Real.pi * ∑ n ∈ Finset.range N, ((a (n + 1)) ^ 2 + (b (n + 1)) ^ 2) := by
  induction N with
  | zero =>
      simp [fourierSumPartial_zero]
  | succ N ih =>
      let m : ℕ+ := N.succPNat
      have hexp : ∀ x : ℝ,
          (fourierSumPartial a b x (N + 1)) ^ 2 =
            (fourierSumPartial a b x N) ^ 2 +
              2 * (fourierSumPartial a b x N *
                (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x))) +
              (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) *
                (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) := fun x ↦ by
        rw [fourierSumPartial_succ]
        change (fourierSumPartial a b x N +
            (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x))) ^ 2 = _
        ring
      have hc1 : Continuous (fun x ↦ (fourierSumPartial a b x N) ^ 2) :=
        (continuous_fourierSumPartial' a b N).pow 2
      have hc2 : Continuous (fun x ↦
          2 * (fourierSumPartial a b x N *
            (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)))) :=
        continuous_const.mul ((continuous_fourierSumPartial' a b N).mul (by fun_prop))
      have hc12 : Continuous (fun x ↦
          (fourierSumPartial a b x N) ^ 2 +
            2 * (fourierSumPartial a b x N *
              (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)))) := hc1.add hc2
      have hc3 : Continuous (fun x ↦
          (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x)) *
            (a m * Real.cos ((m : ℝ) * x) + b m * Real.sin ((m : ℝ) * x))) := by fun_prop
      simp_rw [hexp]
      rw [intervalIntegral.integral_add (cint_pi hc12) (cint_pi hc3),
        intervalIntegral.integral_add (cint_pi hc1) (cint_pi hc2),
        intervalIntegral.integral_const_mul, ih,
        integral_fourierSumPartial_mul_mode_eq_zero a b N m (Nat.lt_succ_self N),
        integral_fourierMode_mul]
      simp only [↓reduceIte, Finset.sum_range_succ]
      change Real.pi * ∑ n ∈ Finset.range N, ((a (n + 1)) ^ 2 + (b (n + 1)) ^ 2) + 2 * 0 +
          Real.pi * (a (N + 1) * a (N + 1) + b (N + 1) * b (N + 1)) =
        Real.pi * (∑ x ∈ Finset.range N, ((a (x + 1)) ^ 2 + (b (x + 1)) ^ 2) +
          ((a (N + 1)) ^ 2 + (b (N + 1)) ^ 2))
      ring

private lemma norm_fourierSumPartial_le (a b : ℕ → ℝ)
    (hshift : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ + ‖b (n + 1)‖)) (N : ℕ) (x : ℝ) :
    ‖fourierSumPartial a b x N‖ ≤ ∑' n : ℕ, (‖a (n + 1)‖ + ‖b (n + 1)‖) := by
  rw [fourierSumPartial_def]
  calc
    ‖∑ n ∈ Finset.range N,
        (a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
          b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))‖
      ≤ ∑ n ∈ Finset.range N,
          ‖a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
            b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, (‖a (n + 1)‖ + ‖b (n + 1)‖) :=
        Finset.sum_le_sum (fun n _ ↦ term_bound a b n x)
    _ ≤ ∑' n : ℕ, (‖a (n + 1)‖ + ‖b (n + 1)‖) :=
        hshift.sum_le_tsum (Finset.range N) (fun n _ ↦ by positivity)

private lemma summable_sq_of_summable_norm_pnat (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    Summable (fun n : ℕ+ ↦ (a n) ^ 2 + (b n) ^ 2) := by
  let M : ℝ := ∑' n : ℕ+, (‖a n‖ + ‖b n‖)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hsum.mul_left M)
  have hle : ‖a n‖ + ‖b n‖ ≤ M := hsum.le_tsum n (fun k _ ↦ by positivity)
  have hsq : (a n) ^ 2 + (b n) ^ 2 ≤ (‖a n‖ + ‖b n‖) ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs (a n), sq_abs (b n), abs_nonneg (a n), abs_nonneg (b n)]
  have hnn : 0 ≤ ‖a n‖ + ‖b n‖ := by positivity
  nlinarith

private lemma tendstoUniformly_fourierSum_sq (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    TendstoUniformly
      (fun N x ↦ (fourierSumPartial a b x N) ^ 2)
      (fun x ↦ (fourierSum a b x) ^ 2) Filter.atTop := by
  have hshift : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ + ‖b (n + 1)‖) :=
    Equiv.pnatEquivNat.symm.summable_iff.mpr hsum
  let M : ℝ := ∑' n : ℕ, (‖a (n + 1)‖ + ‖b (n + 1)‖)
  have hunif_base := fourierSum_uniformConvergence a b hsum
  have hnorm_lim : ∀ x : ℝ, ‖fourierSum a b x‖ ≤ M := fun x ↦
    le_of_tendsto' (hunif_base.tendsto_at x).norm (fun N ↦ norm_fourierSumPartial_le a b hshift N x)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hM_nonneg : 0 ≤ M := tsum_nonneg (fun _ ↦ by positivity)
  have hpos : 0 < 2 * M + 1 := by linarith
  have hcore := Metric.tendstoUniformly_iff.mp hunif_base (ε / (2 * M + 1)) (div_pos hε hpos)
  filter_upwards [hcore] with N hN x
  rw [dist_eq_norm]
  have hfac : (fourierSum a b x) ^ 2 - (fourierSumPartial a b x N) ^ 2 =
      (fourierSum a b x - fourierSumPartial a b x N) *
        (fourierSum a b x + fourierSumPartial a b x N) := by ring
  have hsum_bd : ‖fourierSum a b x + fourierSumPartial a b x N‖ ≤ 2 * M := by
    calc
      ‖fourierSum a b x + fourierSumPartial a b x N‖
        ≤ ‖fourierSum a b x‖ + ‖fourierSumPartial a b x N‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add (hnorm_lim x) (norm_fourierSumPartial_le a b hshift N x)
      _ = 2 * M := by ring
  rw [hfac, norm_mul]
  have hdist : ‖fourierSum a b x - fourierSumPartial a b x N‖ < ε / (2 * M + 1) := by
    simpa [dist_eq_norm] using hN x
  calc
    ‖fourierSum a b x - fourierSumPartial a b x N‖ *
        ‖fourierSum a b x + fourierSumPartial a b x N‖
      ≤ (ε / (2 * M + 1)) * (2 * M) := by
          gcongr
    _ < (ε / (2 * M + 1)) * (2 * M + 1) := by
          gcongr
          linarith
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hpos)

private lemma tendsto_intervalIntegral_fourierSum_sq (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    Filter.Tendsto
      (fun N ↦ ∫ x in (-Real.pi)..Real.pi, (fourierSumPartial a b x N) ^ 2)
      Filter.atTop
      (nhds (∫ x in (-Real.pi)..Real.pi, (fourierSum a b x) ^ 2)) :=
  ((tendstoUniformly_fourierSum_sq a b hsum).tendstoUniformlyOn
    (s := Set.uIcc (-Real.pi) Real.pi)).tendsto_intervalIntegral_of_continuousOn
    (μ := MeasureTheory.volume)
    (Filter.Eventually.of_forall (fun N ↦
      ((continuous_fourierSumPartial' a b N).pow 2).continuousOn))

private lemma tendsto_partial_sq_sum (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    Filter.Tendsto
      (fun N ↦ Real.pi * ∑ n ∈ Finset.range N, ((a (n + 1)) ^ 2 + (b (n + 1)) ^ 2))
      Filter.atTop
      (nhds (Real.pi * ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2))) := by
  have hsq_pnat := summable_sq_of_summable_norm_pnat a b hsum
  have hsq_nat : Summable (fun n : ℕ ↦ (a (n + 1)) ^ 2 + (b (n + 1)) ^ 2) :=
    Equiv.pnatEquivNat.symm.summable_iff.mpr hsq_pnat
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (a n) ^ 2 + (b n) ^ 2)]
  exact (hsq_nat.hasSum.tendsto_sum_nat).const_mul Real.pi

/-- Under absolute summability `∑' n : ℕ+, (‖a n‖ + ‖b n‖) < ∞`, the `L²` integral of the
oscillatory Fourier sum `fourierSum a b` over `[-π, π]` equals
`π * ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2)`. -/
theorem integral_fourierSum_sq (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖)) :
    ∫ x in (-Real.pi)..Real.pi, (fourierSum a b x) ^ 2 =
      Real.pi * ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2) := by
  have hlim_int := tendsto_intervalIntegral_fourierSum_sq a b hsum
  have hlim_int' : Filter.Tendsto
      (fun N ↦ Real.pi * ∑ n ∈ Finset.range N, ((a (n + 1)) ^ 2 + (b (n + 1)) ^ 2))
      Filter.atTop
      (nhds (∫ x in (-Real.pi)..Real.pi, (fourierSum a b x) ^ 2)) :=
    hlim_int.congr (integral_fourierSumPartial_sq_eq a b)
  exact tendsto_nhds_unique hlim_int' (tendsto_partial_sq_sum a b hsum)

/-- Classical Parseval's theorem for absolutely summable real Fourier series on `[-π, π]`:
`(1 / π) * ∫ x in (-π)..π, (fourierSeries a b x) ^ 2` equals
`(1 / 2) * (a 0) ^ 2 + ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2)`. -/
theorem parsevals_thm (a b : ℕ → ℝ)
    (hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖)) :
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, (fourierSeries a b x) ^ 2 =
      (1 / 2) * (a 0) ^ 2 + ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2) := by
  have hsum : Summable (fun n : ℕ+ ↦ ‖a n‖ + ‖b n‖) :=
    (summable_pnat_norm_iff a b).mpr hsumab
  have hS_cont : Continuous (fourierSum a b) := fourierSum_continuous a b hsum
  have hfS_int : IntervalIntegrable (fun x ↦ a 0 * fourierSum a b x)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (continuous_const.mul hS_cont)
  have hfSq_int : IntervalIntegrable (fun x ↦ (fourierSum a b x) ^ 2)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (hS_cont.pow 2)
  simp_rw [fourierSeries_sq]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hfS_int) hfSq_int,
    intervalIntegral.integral_add intervalIntegrable_const hfS_int,
    intervalIntegral.integral_const, integration_of_cos_sin a b hsum,
    integral_fourierSum_sq a b hsum]
  simp only [smul_eq_mul, add_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Classical `L²` Parseval theorem on `[-π, π]` -/

private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact hf.integrable one_le_two

private lemma fourier_exp_neg_pi_pi (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle (Real.pi - -Real.pi)) =
      (Real.cos ((k : ℝ) * x) : ℂ) - (Real.sin ((k : ℝ) * x) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (-k : ℤ) * (x : ℂ) /
      ((Real.pi - -Real.pi : ℝ) : ℂ) = ((-((k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma fourierCoeffOn_real_zero (f : ℝ → ℝ) (hab : -Real.pi < Real.pi) :
    fourierCoeffOn hab (fun x : ℝ ↦ (f x : ℂ)) 0 =
      (((1 / 2 : ℝ) * fourierCosCoeff f 0 : ℝ) : ℂ) := by
  rw [fourierCoeffOn_eq_integral, fourierCosCoeff_zero]
  have hterm : ∀ x : ℝ,
      fourier (-(0 : ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • (f x : ℂ) = (f x : ℂ) := by
    intro x
    simp
  simp_rw [hterm]
  rw [intervalIntegral.integral_ofReal, Complex.real_smul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma fourierCoeffOn_real_pnat (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hab : -Real.pi < Real.pi) (n : ℕ+) :
    fourierCoeffOn hab (fun x : ℝ ↦ (f x : ℂ)) (n : ℤ) =
        (((1 / 2 : ℝ) * fourierCosCoeff f n : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * fourierSinCoeff f n : ℝ) : ℂ) * Complex.I ∧
      fourierCoeffOn hab (fun x : ℝ ↦ (f x : ℂ)) (-(n : ℤ)) =
        (((1 / 2 : ℝ) * fourierCosCoeff f n : ℝ) : ℂ) +
          (((1 / 2 : ℝ) * fourierSinCoeff f n : ℝ) : ℂ) * Complex.I := by
  have hf_int := intervalIntegrable_of_memLp_two hf
  have hcos_int : IntervalIntegrable (fun x ↦ f x * Real.cos ((n : ℝ) * x))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    hf_int.mul_continuousOn (by fun_prop)
  have hsin_int : IntervalIntegrable (fun x ↦ f x * Real.sin ((n : ℝ) * x))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    hf_int.mul_continuousOn (by fun_prop)
  have hcosC : IntervalIntegrable (fun x ↦ ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ⟨hcos_int.1.ofReal, hcos_int.2.ofReal⟩
  have hsinC_base : IntervalIntegrable (fun x ↦ ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ⟨hsin_int.1.ofReal, hsin_int.2.ofReal⟩
  have hsinC : IntervalIntegrable
      (fun x ↦ ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    hsinC_base.mul_const Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [fourierCoeffOn_eq_integral, fourierCosCoeff_def, fourierSinCoeff_def]
    have hpt : ∀ x : ℝ,
        fourier (-(n : ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • (f x : ℂ) =
          ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
            ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I := fun x ↦ by
      rw [fourier_exp_neg_pi_pi (n : ℤ) x, smul_eq_mul]
      push_cast
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hcosC hsinC, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast
    field_simp [hpi]
    ring
  · rw [fourierCoeffOn_eq_integral, fourierCosCoeff_def, fourierSinCoeff_def]
    have hpt : ∀ x : ℝ,
        fourier (- -(n : ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • (f x : ℂ) =
          ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) +
            ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I := fun x ↦ by
      have hexp := fourier_exp_neg_pi_pi (-(n : ℤ)) x
      have hneg : (((-(n : ℤ) : ℤ) : ℝ) * x) = -((n : ℝ) * x) := by push_cast; ring
      rw [hexp, hneg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, smul_eq_mul]
      push_cast
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hcosC hsinC, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast
    field_simp [hpi]
    ring

private lemma complex_norm_sq_sub_mul_I (u v : ℝ) :
    ‖(u : ℂ) - (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Complex.sq_norm]
  have hz : (u : ℂ) - (v : ℂ) * Complex.I = ⟨u, -v⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.normSq_mk]
  ring

private lemma complex_norm_sq_add_mul_I (u v : ℝ) :
    ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Complex.sq_norm]
  have hz : (u : ℂ) + (v : ℂ) * Complex.I = ⟨u, v⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.normSq_mk]
  ring

/-- Classical `L²` Parseval theorem on `[-π, π]`: for any function `f : ℝ → ℝ` square-integrable on
`(-π, π]`, the squared Fourier coefficients `(fourierCosCoeff f n)² + (fourierSinCoeff f n)²` are
summable over `ℕ+` and `(1 / π) * ∫ x in (-π)..π, (f x)²` equals
`(1 / 2) * (fourierCosCoeff f 0)² + ∑' n : ℕ+, ((fourierCosCoeff f n)² + (fourierSinCoeff f n)²)`.
-/
theorem parseval_fourierCoeff (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    Summable (fun n : ℕ+ ↦ (fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) ∧
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 =
        (1 / 2) * (fourierCosCoeff f 0) ^ 2 +
          ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hF : MeasureTheory.MemLp F 2
      (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := hf.ofReal
  have hhas := hasSum_sq_fourierCoeffOn hab hF
  have hZ_sum : Summable (fun i : ℤ ↦ ‖fourierCoeffOn hab F i‖ ^ 2) := hhas.summable
  have h0 : ‖fourierCoeffOn hab F 0‖ ^ 2 = (1 / 4) * (fourierCosCoeff f 0) ^ 2 := by
    rw [fourierCoeffOn_real_zero f hab, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hpnat_pos : ∀ n : ℕ+,
      ‖fourierCoeffOn hab F (n : ℤ)‖ ^ 2 =
        (1 / 4) * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := fun n ↦ by
    rw [(fourierCoeffOn_real_pnat f hf hab n).1, complex_norm_sq_sub_mul_I]
    ring
  have hpnat_neg : ∀ n : ℕ+,
      ‖fourierCoeffOn hab F (-(n : ℤ))‖ ^ 2 =
        (1 / 4) * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := fun n ↦ by
    rw [(fourierCoeffOn_real_pnat f hf hab n).2, complex_norm_sq_add_mul_I]
    ring
  have hinj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : ℤ)) :=
    fun _ _ h ↦ PNat.eq (Int.ofNat.inj h)
  have hquarter_sum : Summable
      (fun n : ℕ+ ↦ (1 / 4) * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
    have hcomp := hZ_sum.comp_injective hinj
    simpa [Function.comp_def, hpnat_pos] using hcomp
  have hcoeff_sum :
      Summable (fun n : ℕ+ ↦ (fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
    simpa using hquarter_sum.mul_left 4
  refine ⟨hcoeff_sum, ?_⟩
  have htsum_Z := hhas.tsum_eq
  rw [tsum_int_eq_zero_add_tsum_pnat hZ_sum, h0] at htsum_Z
  simp_rw [hpnat_pos, hpnat_neg, tsum_mul_left] at htsum_Z
  have hnormF : ∀ x : ℝ, ‖F x‖ ^ 2 = (f x) ^ 2 := fun x ↦ by
    simp [F, Complex.norm_real, sq_abs]
  simp_rw [hnormF, smul_eq_mul] at htsum_Z
  have hpi_sub : (Real.pi - -Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hpi_sub] at htsum_Z
  have h2 : (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 =
      2 * ((1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [h2, ← htsum_Z]
  ring

/-! ### Uniform classical Fourier expansion of `2π`-periodic `C¹` functions -/

private lemma periodic_neg_pi_eq_pi {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) :
    f Real.pi = f (-Real.pi) := by
  have hshift : Real.pi = -Real.pi + 2 * Real.pi := by ring
  conv_lhs => rw [hshift]
  exact hper (-Real.pi)

/-- For a `2π`-periodic `C¹` function `f`, the zeroth cosine Fourier coefficient of `deriv f`
vanishes. -/
theorem fourierCosCoeff_deriv_zero (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) :
    fourierCosCoeff (deriv f) 0 = 0 := by
  rw [fourierCosCoeff_zero]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi)
    (fun x _ ↦ (hf x).hasDerivAt) (cint_pi hf')
  rw [hint, periodic_neg_pi_eq_pi hper, sub_self, mul_zero]

/-- Integration by parts for the `n`-th cosine Fourier coefficient of the derivative of a
`2π`-periodic `C¹` function: `fourierCosCoeff (deriv f) n = n * fourierSinCoeff f n`. -/
theorem fourierCosCoeff_deriv_pnat (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) (n : ℕ+) :
    fourierCosCoeff (deriv f) n = (n : ℝ) * fourierSinCoeff f n := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ f y * Real.cos ((n : ℝ) * y))
        (deriv f x * Real.cos ((n : ℝ) * x) - (n : ℝ) * (f x * Real.sin ((n : ℝ) * x))) x := by
    intro x
    have hcos : HasDerivAt (fun y ↦ Real.cos ((n : ℝ) * y))
        (-(n : ℝ) * Real.sin ((n : ℝ) * x)) x := by
      have hlin : HasDerivAt (fun y ↦ (n : ℝ) * y) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      exact hlin.cos.congr_deriv (by ring)
    exact ((hf x).hasDerivAt.mul hcos).congr_deriv (by ring)
  have hf_cont : Continuous f := hf.continuous
  have hint1 : IntervalIntegrable (fun x ↦ deriv f x * Real.cos ((n : ℝ) * x))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (hf'.mul (by fun_prop))
  have hint2 : IntervalIntegrable (fun x ↦ (n : ℝ) * (f x * Real.sin ((n : ℝ) * x)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (continuous_const.mul (hf_cont.mul (by fun_prop)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi) (fun x _ ↦ hderiv x) (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    periodic_neg_pi_eq_pi hper, mul_neg, Real.cos_neg, sub_self] at hftc
  have heq : ∫ x in (-Real.pi)..Real.pi, deriv f x * Real.cos ((n : ℝ) * x) =
      (n : ℝ) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((n : ℝ) * x) := by
    linarith
  rw [fourierCosCoeff_def, fourierSinCoeff_def, heq]
  ring

/-- Integration by parts for the `n`-th sine Fourier coefficient of `deriv f`:
`fourierSinCoeff (deriv f) n = -n * fourierCosCoeff f n`. Because `sin (±nπ) = 0`, the boundary
terms at `±π` vanish identically for every `C¹` function `f`. -/
theorem fourierSinCoeff_deriv_pnat (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f)) (n : ℕ+) :
    fourierSinCoeff (deriv f) n = -(n : ℝ) * fourierCosCoeff f n := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ f y * Real.sin ((n : ℝ) * y))
        (deriv f x * Real.sin ((n : ℝ) * x) + (n : ℝ) * (f x * Real.cos ((n : ℝ) * x))) x := by
    intro x
    have hsin : HasDerivAt (fun y ↦ Real.sin ((n : ℝ) * y))
        ((n : ℝ) * Real.cos ((n : ℝ) * x)) x := by
      have hlin : HasDerivAt (fun y ↦ (n : ℝ) * y) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      exact hlin.sin.congr_deriv (by ring)
    exact ((hf x).hasDerivAt.mul hsin).congr_deriv (by ring)
  have hf_cont : Continuous f := hf.continuous
  have hint1 : IntervalIntegrable (fun x ↦ deriv f x * Real.sin ((n : ℝ) * x))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (hf'.mul (by fun_prop))
  have hint2 : IntervalIntegrable (fun x ↦ (n : ℝ) * (f x * Real.cos ((n : ℝ) * x)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    cint_pi (continuous_const.mul (hf_cont.mul (by fun_prop)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi) (fun x _ ↦ hderiv x) (hint1.add hint2)
  have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (n : ℕ)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    mul_neg, Real.sin_neg, hsin_pi, neg_zero, mul_zero, mul_zero, sub_self] at hftc
  have heq : ∫ x in (-Real.pi)..Real.pi, deriv f x * Real.sin ((n : ℝ) * x) =
      -(n : ℝ) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((n : ℝ) * x) := by
    linarith
  rw [fourierSinCoeff_def, fourierCosCoeff_def, heq]
  ring

private lemma memLp_two_Ioc_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  (MeasureTheory.memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (hg.pow 2).integrableOn_Ioc

private lemma parseval_deriv_periodic_c1 (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) :
    Summable (fun n : ℕ+ ↦
        (n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) ∧
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, (deriv f x) ^ 2 =
        ∑' n : ℕ+, ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
  obtain ⟨hsum_d, heq_d⟩ := parseval_fourierCoeff (deriv f) (memLp_two_Ioc_of_continuous hf')
  rw [fourierCosCoeff_deriv_zero f hper hf hf'] at heq_d
  have hterm : ∀ n : ℕ+,
      (fourierCosCoeff (deriv f) n) ^ 2 + (fourierSinCoeff (deriv f) n) ^ 2 =
        (n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := fun n ↦ by
    rw [fourierCosCoeff_deriv_pnat f hper hf hf' n, fourierSinCoeff_deriv_pnat f hf hf' n]
    ring
  simp_rw [hterm] at hsum_d heq_d
  refine ⟨hsum_d, ?_⟩
  linarith

/-- For every `2π`-periodic `C¹` function `f`, its Fourier coefficients are absolutely summable:
`∑' n : ℕ, (‖fourierCosCoeff f n‖ + ‖fourierSinCoeff f n‖) < ∞`. -/
theorem summable_fourierCoeff_of_periodic_c1 (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) :
    Summable (fun n : ℕ ↦ ‖fourierCosCoeff f n‖ + ‖fourierSinCoeff f n‖) := by
  rw [← summable_pnat_norm_iff]
  have hsum_d := (parseval_deriv_periodic_c1 f hper hf hf').1
  have hp2_nat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hp2_pnat : Summable (fun n : ℕ+ ↦ 1 / (n : ℝ) ^ 2) := by
    have hcomp := hp2_nat.comp_injective PNat.coe_injective
    simpa [Function.comp_def, one_div] using hcomp
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hsum_d.add (hp2_pnat.mul_left (1 / 2)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let S : ℝ := ‖fourierCosCoeff f n‖ + ‖fourierSinCoeff f n‖
  have h1 : 0 ≤ (‖fourierCosCoeff f n‖ - ‖fourierSinCoeff f n‖) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((n : ℝ) * S - 1 / (n : ℝ)) ^ 2 := sq_nonneg _
  have hexp : ((n : ℝ) * S - 1 / (n : ℝ)) ^ 2 =
      (n : ℝ) ^ 2 * S ^ 2 - 2 * S + 1 / (n : ℝ) ^ 2 := by
    field_simp [hn_ne]
    ring
  have hsa : ‖fourierCosCoeff f n‖ ^ 2 = (fourierCosCoeff f n) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hsb : ‖fourierSinCoeff f n‖ ^ 2 = (fourierSinCoeff f n) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hS2 : S ^ 2 ≤ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
    dsimp only [S]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hS2 (sq_nonneg (n : ℝ))]

private lemma fourierCosCoeff_sub {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (n : ℕ) :
    fourierCosCoeff (fun x ↦ g x - h x) n = fourierCosCoeff g n - fourierCosCoeff h n := by
  rw [fourierCosCoeff_def, fourierCosCoeff_def, fourierCosCoeff_def]
  have hpt : ∀ x : ℝ, (g x - h x) * Real.cos ((n : ℝ) * x) =
      g x * Real.cos ((n : ℝ) * x) - h x * Real.cos ((n : ℝ) * x) := fun _ ↦ sub_mul _ _ _
  simp_rw [hpt]
  have hgc : Continuous (fun x ↦ g x * Real.cos ((n : ℝ) * x)) := hg.mul (by fun_prop)
  have hhc : Continuous (fun x ↦ h x * Real.cos ((n : ℝ) * x)) := hh.mul (by fun_prop)
  rw [intervalIntegral.integral_sub (cint_pi hgc) (cint_pi hhc)]
  ring

private lemma fourierSinCoeff_sub {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (n : ℕ) :
    fourierSinCoeff (fun x ↦ g x - h x) n = fourierSinCoeff g n - fourierSinCoeff h n := by
  rw [fourierSinCoeff_def, fourierSinCoeff_def, fourierSinCoeff_def]
  have hpt : ∀ x : ℝ, (g x - h x) * Real.sin ((n : ℝ) * x) =
      g x * Real.sin ((n : ℝ) * x) - h x * Real.sin ((n : ℝ) * x) := fun _ ↦ sub_mul _ _ _
  simp_rw [hpt]
  have hgs : Continuous (fun x ↦ g x * Real.sin ((n : ℝ) * x)) := hg.mul (by fun_prop)
  have hhs : Continuous (fun x ↦ h x * Real.sin ((n : ℝ) * x)) := hh.mul (by fun_prop)
  rw [intervalIntegral.integral_sub (cint_pi hgs) (cint_pi hhs)]
  ring

private lemma intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ x in (-Real.pi)..Real.pi, g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rwa [h1, h2] at hshift

private lemma periodic_deriv_two_pi {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro x
  rw [← deriv_comp_add_const f (2 * Real.pi) x, funext hper]

private lemma eq_zero_of_continuous_periodic_integral_sq_eq_zero {d : ℝ → ℝ}
    (hd_cont : Continuous d) (hd_per : Function.Periodic d (2 * Real.pi))
    (hd_int : ∫ y in (-Real.pi)..Real.pi, (d y) ^ 2 = 0) (x : ℝ) :
    d x = 0 := by
  by_contra hne
  have hpos : 0 < (d x) ^ 2 := sq_pos_of_ne_zero hne
  have hcont_sq : Continuous (fun y ↦ (d y) ^ 2) := hd_cont.pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_sq.continuousAt
    ((d x) ^ 2 / 2) (half_pos hpos)
  let r : ℝ := min (δ / 2) (Real.pi / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
  have hr_le_pi : r ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hper_sq : Function.Periodic (fun y ↦ (d y) ^ 2) (2 * Real.pi) :=
    fun y ↦ by simp [hd_per y]
  have hint_shift : ∫ y in (x - Real.pi)..(x + Real.pi), (d y) ^ 2 = 0 := by
    have hshift := hper_sq.intervalIntegral_add_eq (x - Real.pi) (-Real.pi)
    have h1 : x - Real.pi + 2 * Real.pi = x + Real.pi := by ring
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h1, h2, hd_int] at hshift
    exact hshift
  have hij1 : IntervalIntegrable (fun y ↦ (d y) ^ 2) MeasureTheory.volume (x - Real.pi) (x - r) :=
    hcont_sq.intervalIntegrable _ _
  have hij2 : IntervalIntegrable (fun y ↦ (d y) ^ 2) MeasureTheory.volume (x - r) (x + r) :=
    hcont_sq.intervalIntegrable _ _
  have hij3 : IntervalIntegrable (fun y ↦ (d y) ^ 2) MeasureTheory.volume (x + r) (x + Real.pi) :=
    hcont_sq.intervalIntegrable _ _
  have hsplit : ∫ y in (x - Real.pi)..(x + Real.pi), (d y) ^ 2 =
      (∫ y in (x - Real.pi)..(x - r), (d y) ^ 2) +
        (∫ y in (x - r)..(x + r), (d y) ^ 2) +
        (∫ y in (x + r)..(x + Real.pi), (d y) ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hij1.trans hij2) hij3,
      ← intervalIntegral.integral_add_adjacent_intervals hij1 hij2]
  have hnn1 : 0 ≤ ∫ y in (x - Real.pi)..(x - r), (d y) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun y _ ↦ sq_nonneg _)
  have hnn3 : 0 ≤ ∫ y in (x + r)..(x + Real.pi), (d y) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun y _ ↦ sq_nonneg _)
  have hmid : r * (d x) ^ 2 ≤ ∫ y in (x - r)..(x + r), (d y) ^ 2 := by
    have hlow : ∀ y ∈ Set.Icc (x - r) (x + r), (d x) ^ 2 / 2 ≤ (d y) ^ 2 := by
      intro y hy
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hclose := hδ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const hij2 hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hstrict : 0 < r * (d x) ^ 2 := mul_pos hr_pos hpos
  linarith

/-- Every `2π`-periodic `C¹` function `f : ℝ → ℝ` equals its classical Fourier series
`fourierSeries (fourierCosCoeff f) (fourierSinCoeff f)` pointwise everywhere on `ℝ`. -/
theorem fourierSeries_fourierCoeff_eq (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) (x : ℝ) :
    fourierSeries (fourierCosCoeff f) (fourierSinCoeff f) x = f x := by
  let a := fourierCosCoeff f
  let b := fourierSinCoeff f
  let g := fourierSeries a b
  have hsumab : Summable (fun n : ℕ ↦ ‖a n‖ + ‖b n‖) :=
    summable_fourierCoeff_of_periodic_c1 f hper hf hf'
  have hg_cont : Continuous g := fourierSeries_continuous a b hsumab
  have hf_cont : Continuous f := hf.continuous
  let d : ℝ → ℝ := fun y ↦ g y - f y
  have hd_cont : Continuous d := hg_cont.sub hf_cont
  have hd_per : Function.Periodic d (2 * Real.pi) := by
    intro y
    dsimp only [d, g]
    rw [fourierSeries_periodic a b y, hper y]
  have hd_cos0 : fourierCosCoeff d 0 = 0 := by
    rw [fourierCosCoeff_sub hg_cont hf_cont 0, fourierCosCoeff_fourierSeries_zero a b hsumab]
    exact sub_self _
  have hd_cos : ∀ n : ℕ+, fourierCosCoeff d n = 0 := fun n ↦ by
    rw [fourierCosCoeff_sub hg_cont hf_cont n, fourierCosCoeff_fourierSeries_pnat a b hsumab n]
    exact sub_self _
  have hd_sin : ∀ n : ℕ+, fourierSinCoeff d n = 0 := fun n ↦ by
    rw [fourierSinCoeff_sub hg_cont hf_cont n, fourierSinCoeff_fourierSeries_pnat a b hsumab n]
    exact sub_self _
  have hparseval := (parseval_fourierCoeff d (memLp_two_Ioc_of_continuous hd_cont)).2
  rw [hd_cos0] at hparseval
  simp_rw [hd_cos, hd_sin] at hparseval
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    tsum_zero] at hparseval
  have hd_int : ∫ y in (-Real.pi)..Real.pi, (d y) ^ 2 = 0 := by
    have hpi : 1 / Real.pi ≠ 0 := one_div_ne_zero Real.pi_ne_zero
    exact (mul_eq_zero.mp hparseval).resolve_left hpi
  have hdx : d x = 0 :=
    eq_zero_of_continuous_periodic_integral_sq_eq_zero hd_cont hd_per hd_int x
  exact sub_eq_zero.mp hdx

/-! ### Wirtinger's derivative identity and Wirtinger's inequality -/

/-- Parseval identity for the term-by-term derivative of a classical Fourier series under weighted
`ℓ¹` summability `∑' n : ℕ, n * (‖a n‖ + ‖b n‖) < ∞`:
`(1 / π) * ∫ x in (-π)..π, (deriv (fourierSeries a b) x)² = ∑' n : ℕ+, n² * (a_n² + b_n²)`. -/
theorem wirtingers_inequality_identity (a b : ℕ → ℝ)
    (hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖))) :
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, (deriv (fourierSeries a b) x) ^ 2 =
      ∑' n : ℕ+, ((n : ℝ) ^ 2 * ((a n) ^ 2 + (b n) ^ 2)) := by
  let a' : ℕ → ℝ := fun n ↦ (n : ℝ) * b n
  let b' : ℕ → ℝ := fun n ↦ -(n : ℝ) * a n
  have hsum_ab' : Summable (fun n : ℕ ↦ ‖a' n‖ + ‖b' n‖) := by
    have heq : (fun n : ℕ ↦ ‖a' n‖ + ‖b' n‖) = fun n : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖) := by
      ext n
      simp only [a', b', neg_mul, norm_neg, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      ring
    rwa [heq]
  have hderiv_eq : ∀ x : ℝ, deriv (fourierSeries a b) x = fourierSeries a' b' x := by
    intro x
    rw [deriv_fourierSeries a b hab' x, fourierDeriv_eq_tsum_pnat, fourierSeries_def]
    have ha'0 : (1 / 2 : ℝ) * a' 0 = 0 := by simp [a']
    rw [ha'0, zero_add]
    congr 1; ext n
    simp only [a', b']
    ring
  simp_rw [hderiv_eq]
  rw [parsevals_thm a' b' hsum_ab']
  have ha'0 : (1 / 2 : ℝ) * (a' 0) ^ 2 = 0 := by simp [a']
  rw [ha'0, zero_add]
  congr 1; ext n
  simp only [a', b']
  ring

/-- Series comparison underlying Wirtinger's inequality: because `1 ≤ n²` for every `n : ℕ+`,
`∑' n : ℕ+, (a_n² + b_n²) ≤ ∑' n : ℕ+, n² * (a_n² + b_n²)` whenever the right-hand series is
summable. -/
theorem tsum_sq_le_tsum_mul_sq (a b : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ 2 * ((a n) ^ 2 + (b n) ^ 2))) :
    ∑' n : ℕ+, ((a n) ^ 2 + (b n) ^ 2) ≤
      ∑' n : ℕ+, ((n : ℝ) ^ 2 * ((a n) ^ 2 + (b n) ^ 2)) := by
  have hpw : ∀ n : ℕ+, (a n) ^ 2 + (b n) ^ 2 ≤ (n : ℝ) ^ 2 * ((a n) ^ 2 + (b n) ^ 2) :=
    fun n ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hnn : (0 : ℝ) ≤ (a n) ^ 2 + (b n) ^ 2 := by positivity
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hsum_left : Summable (fun n : ℕ+ ↦ (a n) ^ 2 + (b n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpw hsum
  exact hsum_left.tsum_le_tsum hpw hsum

private lemma wirtinger_parseval_pair (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    Summable (fun n : ℕ+ ↦ (fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) ∧
      Summable (fun n : ℕ+ ↦
        (n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) ∧
      fourierCosCoeff f 0 = 0 ∧
      ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2 =
        Real.pi * ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) ∧
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2 =
        Real.pi * ∑' n : ℕ+,
          ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
  have ha0 : fourierCosCoeff f 0 = 0 := by
    rw [fourierCosCoeff_zero, intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper, hmean, mul_zero]
  obtain ⟨hsum_f, heq_f⟩ := parseval_fourierCoeff f (memLp_two_Ioc_of_continuous hf.continuous)
  rw [ha0] at heq_f
  obtain ⟨hsum_d, heq_d⟩ := parseval_deriv_periodic_c1 f hper hf hf'
  have hper_f2 : Function.Periodic (fun x ↦ (f x) ^ 2) (2 * Real.pi) :=
    fun x ↦ by simp [hper x]
  have hper_df : Function.Periodic (deriv f) (2 * Real.pi) := periodic_deriv_two_pi hper
  have hper_df2 : Function.Periodic (fun x ↦ (deriv f x) ^ 2) (2 * Real.pi) :=
    fun x ↦ by simp [hper_df x]
  rw [intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_f2] at heq_f
  rw [intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_df2] at heq_d
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_f : ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2 =
      Real.pi * ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
    calc
      ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2
        = Real.pi * ((1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2) := by
            field_simp [hpi]
      _ = Real.pi * ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
            rw [heq_f]; ring
  have hint_d : ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2 =
      Real.pi * ∑' n : ℕ+,
        ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
    calc
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2
        = Real.pi * ((1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2) := by
            field_simp [hpi]
      _ = Real.pi * ∑' n : ℕ+,
            ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) := by
            rw [heq_d]
  exact ⟨hsum_f, hsum_d, ha0, hint_f, hint_d⟩

/-- Wirtinger's inequality: for any `2π`-periodic `C¹` function `f : ℝ → ℝ` with zero mean on
`[0, 2π]`, `∫ x in 0..(2 * π), (f x)² ≤ ∫ x in 0..(2 * π), (deriv f x)²`. -/
theorem wirtinger_inequality (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2 ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2 := by
  obtain ⟨_, hsum_d, _, hint_f, hint_d⟩ := wirtinger_parseval_pair f hper hf hf' hmean
  rw [hint_f, hint_d]
  exact mul_le_mul_of_nonneg_left
    (tsum_sq_le_tsum_mul_sq (fourierCosCoeff f) (fourierSinCoeff f) hsum_d)
    (le_of_lt Real.pi_pos)

/-- Equality characterization in Wirtinger's inequality: for a `2π`-periodic `C¹` function
`f : ℝ → ℝ` with zero mean on `[0, 2π]`, equality
`∫ x in 0..(2 * π), (f x)² = ∫ x in 0..(2 * π), (deriv f x)²` holds if and only if
`f x = a * cos x + b * sin x` for all `x : ℝ` and some constants `a, b : ℝ`. -/
theorem wirtinger_eq_iff (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2 =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv f x) ^ 2 ↔
      ∃ a b : ℝ, ∀ x : ℝ, f x = a * Real.cos x + b * Real.sin x := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨hsum_f, hsum_d, ha0, hint_f, hint_d⟩ := wirtinger_parseval_pair f hper hf hf' hmean
    rw [hint_f, hint_d] at heq
    have htsum_eq :
        ∑' n : ℕ+, ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) =
          ∑' n : ℕ+,
            ((n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)) :=
      mul_left_cancel₀ Real.pi_ne_zero heq
    let w : ℕ+ → ℝ := fun n ↦
      ((n : ℝ) ^ 2 - 1) * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2)
    have hw_eq : w = fun n : ℕ+ ↦
        (n : ℝ) ^ 2 * ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) -
          ((fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2) := by
      ext n; simp only [w]; ring
    have hw_sum : Summable w := by
      rw [hw_eq]
      exact hsum_d.sub hsum_f
    have hw_tsum : ∑' n : ℕ+, w n = 0 := by
      rw [hw_eq, hsum_d.tsum_sub hsum_f, htsum_eq, sub_self]
    have hw_nonneg : ∀ n : ℕ+, 0 ≤ w n := fun n ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      have hnn : 0 ≤ (fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2 := by positivity
      dsimp only [w]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hw_zero : ∀ n : ℕ+, w n = 0 := fun n ↦ by
      have hle : w n ≤ ∑' k : ℕ+, w k := hw_sum.le_tsum n (fun k _ ↦ hw_nonneg k)
      linarith [hw_nonneg n]
    have hhigher : ∀ n : ℕ+, n ≠ 1 →
        fourierCosCoeff f n = 0 ∧ fourierSinCoeff f n = 0 := by
      intro n hn1
      have hn2 : 2 ≤ (n : ℕ) := by
        have hpos := n.pos
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
        omega
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hfac_pos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have hwn := hw_zero n
      dsimp only [w] at hwn
      have hsq0 : (fourierCosCoeff f n) ^ 2 + (fourierSinCoeff f n) ^ 2 = 0 :=
        (mul_eq_zero.mp hwn).resolve_left (ne_of_gt hfac_pos)
      exact ⟨by nlinarith [sq_nonneg (fourierCosCoeff f n), sq_nonneg (fourierSinCoeff f n)],
        by nlinarith [sq_nonneg (fourierCosCoeff f n), sq_nonneg (fourierSinCoeff f n)]⟩
    refine ⟨fourierCosCoeff f (1 : ℕ+), fourierSinCoeff f (1 : ℕ+), fun x ↦ ?_⟩
    rw [← fourierSeries_fourierCoeff_eq f hper hf hf' x, fourierSeries_def, ha0, mul_zero, zero_add]
    rw [tsum_eq_single (1 : ℕ+)]
    · simp
    · intro n hn1
      obtain ⟨hc0, hs0⟩ := hhigher n hn1
      simp [hc0, hs0]
  · rintro ⟨a, b, hfab⟩
    let A : ℕ → ℝ := fun n ↦ if n = 1 then a else 0
    let B : ℕ → ℝ := fun n ↦ if n = 1 then b else 0
    have hfin_supp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
        (n : ℝ) * (‖A n‖ + ‖B n‖) = 0 := by
      intro n hn
      have hne : n ≠ 1 := by simpa using hn
      simp [A, B, hne]
    have hab' : Summable (fun n : ℕ ↦ (n : ℝ) * (‖A n‖ + ‖B n‖)) :=
      summable_of_ne_finset_zero hfin_supp
    have hab : Summable (fun n : ℕ ↦ ‖A n‖ + ‖B n‖) :=
      summable_norm_of_summable_mul_norm A B hab'
    have hf_eq : f = fourierSeries A B := by
      ext x
      rw [hfab x, fourierSeries_def]
      have hA0 : (1 / 2 : ℝ) * A 0 = 0 := by simp [A]
      rw [hA0, zero_add, tsum_eq_single (1 : ℕ+)]
      · simp [A, B]
      · intro n hn1
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
        simp [A, B, hne]
    have hper_f2 : Function.Periodic (fun x ↦ (f x) ^ 2) (2 * Real.pi) :=
      fun x ↦ by simp [hper x]
    have hper_df : Function.Periodic (deriv f) (2 * Real.pi) := periodic_deriv_two_pi hper
    have hper_df2 : Function.Periodic (fun x ↦ (deriv f x) ^ 2) (2 * Real.pi) :=
      fun x ↦ by simp [hper_df x]
    rw [← intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_f2,
      ← intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_df2, hf_eq]
    have hp := parsevals_thm A B hab
    have hw := wirtingers_inequality_identity A B hab'
    have hA0 : (1 / 2 : ℝ) * (A 0) ^ 2 = 0 := by simp [A]
    rw [hA0, zero_add] at hp
    have htsum1 : ∑' n : ℕ+, ((A n) ^ 2 + (B n) ^ 2) = a ^ 2 + b ^ 2 := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [A, B]
      · intro n hn1
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
        simp [A, B, hne]
    have htsum2 : ∑' n : ℕ+, ((n : ℝ) ^ 2 * ((A n) ^ 2 + (B n) ^ 2)) = a ^ 2 + b ^ 2 := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [A, B]
      · intro n hn1
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
        simp [A, B, hne]
    rw [htsum1] at hp
    rw [htsum2] at hw
    have hpi : 1 / Real.pi ≠ 0 := one_div_ne_zero Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (hp.trans hw.symm)

/-- Strict Wirtinger inequality on the second harmonic `cos (2 * x)`: higher Fourier modes satisfy
a strict `L²` gap `π = ∫_0^{2π} cos(2x)² dx < ∫_0^{2π} ((cos(2x))')² dx = 4π`. -/
theorem wirtinger_strict_lt_cos_two_mul :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * x)) ^ 2 <
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv (fun y ↦ Real.cos (2 * y)) x) ^ 2 := by
  let twoP : ℕ+ := ⟨2, by positivity⟩
  have hper_cos2 : Function.Periodic (fun x : ℝ ↦ (Real.cos (2 * x)) ^ 2) (2 * Real.pi) := by
    intro x
    dsimp only
    have harg : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ Real.cos (2 * y)) x = -2 * Real.sin (2 * x) := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact (hlin.cos.congr_deriv (by ring)).deriv
  simp_rw [hderiv]
  have hper_sin2 : Function.Periodic (fun x : ℝ ↦ (-2 * Real.sin (2 * x)) ^ 2) (2 * Real.pi) := by
    intro x
    dsimp only
    have harg : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [← intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_cos2,
    ← intervalIntegral_neg_pi_to_pi_eq_zero_to_two_pi hper_sin2]
  have hlhs : ∫ x in (-Real.pi)..Real.pi, (Real.cos (2 * x)) ^ 2 = Real.pi := by
    have h := integration_cos_cos_pi twoP
    simpa [twoP, sq] using h
  have hrhs : ∫ x in (-Real.pi)..Real.pi, (-2 * Real.sin (2 * x)) ^ 2 = 4 * Real.pi := by
    have hrew : ∀ x : ℝ, (-2 * Real.sin (2 * x)) ^ 2 =
        4 * (Real.sin ((twoP : ℝ) * x) * Real.sin ((twoP : ℝ) * x)) := fun x ↦ by
      simp only [twoP, PNat.mk_coe, Nat.cast_ofNat]
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integration_sin_sin_pi twoP]
  rw [hlhs, hrhs]
  linarith [Real.pi_pos]

end Papers.arxiv_2603_14663
end
