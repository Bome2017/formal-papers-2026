module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2604_15042.Parameters

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Riemann Zeta Pole Bounds and Separable 2D Coordinate Kernels

This module establishes quantitative pole and right-half-plane bounds for `riemannZeta`, defines
the separable 2D coordinate kernel, coordinate integral, medium-prime local factor, and
medium-prime complex and absolute coordinate integrals used in the Euler-product analysis of
Maynard-type sieve weights with parameter $A \ge 0$, and proves integrability, submultiplicative
union bounds, and the main-box ratio and kernel approximations matching `arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.exists_norm_riemannZeta_pole_approx`,
  `Papers.arxiv_2604_15042.norm_riemannZeta_le_of_one_lt_re`,
  `Papers.arxiv_2604_15042.norm_inv_riemannZeta_le_of_one_lt_re`: quantitative pole
  approximation and upper bounds for `riemannZeta` and `(riemannZeta)⁻¹` on `Re s > 1`.
- `Papers.arxiv_2604_15042.complexShift`, `Papers.arxiv_2604_15042.localZetaRatio`,
  `Papers.arxiv_2604_15042.tinyPrimeFactor`, `Papers.arxiv_2604_15042.coordKernel`,
  `Papers.arxiv_2604_15042.coordIntegral`,
  `Papers.arxiv_2604_15042.mediumPrimeLocalFactor`,
  `Papers.arxiv_2604_15042.mediumPrimeCoordIntegral`,
  `Papers.arxiv_2604_15042.mediumPrimeAbsIntegral`:
  separable 2D coordinate shift, zeta ratio, tiny-prime Euler correction, coordinate kernel,
  coordinate integral, medium-prime local factor, and complex/absolute medium-prime coordinate
  integrals (with `_def` and `@[simp, grind =]` API).
- `Papers.arxiv_2604_15042.norm_nat_cpow_neg_shift_le_one`,
  `Papers.arxiv_2604_15042.nat_cpow_neg_shift_eq_cexp`,
  `Papers.arxiv_2604_15042.norm_one_sub_nat_cpow_neg_shift_le`,
  `Papers.arxiv_2604_15042.norm_coordKernel_le`,
  `Papers.arxiv_2604_15042.continuous_complexShift`,
  `Papers.arxiv_2604_15042.continuous_nat_cpow_neg_shift`,
  `Papers.arxiv_2604_15042.continuous_coordKernel`,
  `Papers.arxiv_2604_15042.integrable_coordKernel_of_log_pos`,
  `Papers.arxiv_2604_15042.norm_mediumPrimeLocalFactor_le`,
  `Papers.arxiv_2604_15042.norm_mediumPrimeLocalFactor_le_four_div`,
  `Papers.arxiv_2604_15042.integrable_mediumPrime_mul_coordKernel_of_log_pos`,
  `Papers.arxiv_2604_15042.integrable_mediumPrimeAbs_of_log_pos`,
  `Papers.arxiv_2604_15042.norm_mediumPrimeCoordIntegral_le_abs`,
  `Papers.arxiv_2604_15042.mediumPrimeAbsIntegral_union_le`,
  `Papers.arxiv_2604_15042.eventually_integrable_coordKernel`,
  `Papers.arxiv_2604_15042.eventually_integrable_mul_coordKernel`: pointwise norm bounds,
  continuity, joint Lebesgue integrability on `ℝ × ℝ`, and submultiplicative union bounds for
  `mediumPrimeAbsIntegral`.
- `Papers.arxiv_2604_15042.eventually_localZetaRatio_mul_tinyPrimeFactor_box_approx`,
  `Papers.arxiv_2604_15042.eventually_totientRatio_zeta_tinyPrime_box_approx`,
  `Papers.arxiv_2604_15042.eventually_norm_coordKernel_box_approx`: uniform asymptotic
  approximations on the main box `|t|, |t'| ≤ (log x) ^ (1 / 5)` for fixed `A ≥ 0`.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`, equation `\label{eq:sieve-one-dimensional}`):
  `Papers.arxiv_2604_15042.exists_norm_riemannZeta_pole_approx`,
  `Papers.arxiv_2604_15042.norm_riemannZeta_le_of_one_lt_re`,
  `Papers.arxiv_2604_15042.norm_inv_riemannZeta_le_of_one_lt_re`,
  `Papers.arxiv_2604_15042.complexShift`, `Papers.arxiv_2604_15042.localZetaRatio`,
  `Papers.arxiv_2604_15042.tinyPrimeFactor`, `Papers.arxiv_2604_15042.coordKernel`,
  `Papers.arxiv_2604_15042.coordIntegral`,
  `Papers.arxiv_2604_15042.eventually_integrable_coordKernel`,
  `Papers.arxiv_2604_15042.eventually_integrable_mul_coordKernel`,
  `Papers.arxiv_2604_15042.eventually_localZetaRatio_mul_tinyPrimeFactor_box_approx`,
  `Papers.arxiv_2604_15042.eventually_totientRatio_zeta_tinyPrime_box_approx`,
  `Papers.arxiv_2604_15042.eventually_norm_coordKernel_box_approx`.
- `main__1_.tex` (v3), Subsection 6.4
  (Lemma `\label{lem:sieve-small-primes}`):
  `Papers.arxiv_2604_15042.mediumPrimeLocalFactor`,
  `Papers.arxiv_2604_15042.mediumPrimeCoordIntegral`,
  `Papers.arxiv_2604_15042.mediumPrimeAbsIntegral`,
  `Papers.arxiv_2604_15042.norm_one_sub_nat_cpow_neg_shift_le`,
  `Papers.arxiv_2604_15042.norm_mediumPrimeCoordIntegral_le_abs`,
  `Papers.arxiv_2604_15042.mediumPrimeAbsIntegral_union_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Riemann Zeta Pole & Right-Half-Plane Bounds -/

section ZetaBounds

/-- Quantitative pole approximation for `riemannZeta` near `1`: there exists `C > 0` such that
`‖(z - 1) * riemannZeta z - 1‖ ≤ C * ‖z - 1‖` whenever `‖z - 1‖ ≤ 1 / 10` and `z ≠ 1`. -/
theorem exists_norm_riemannZeta_pole_approx :
    ∃ C > 0, ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 10 → z ≠ 1 →
      ‖(z - 1) * riemannZeta z - 1‖ ≤ C * ‖z - 1‖ := by
  have hcd := (differentiable_riemannZeta₁.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (1 : ℂ) (1 / 10)).exists_bound_of_continuousOn hcd.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun z hz hzne ↦ ?_⟩
  rw [show (z - 1) * riemannZeta z - 1 = riemannZeta₁ z - riemannZeta₁ 1 by
    rw [riemannZeta_eq_inv_sub_mul hzne, riemannZeta₁_one,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hzne)]]
  exact (convex_closedBall (1 : ℂ) (1 / 10)).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ differentiable_riemannZeta₁ w) (fun w hw ↦ (hM w hw).trans (le_max_left M 1))
    (Metric.mem_closedBall_self (by norm_num))
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)

/-- Upper bound for `riemannZeta` on the right half-plane `Re s > 1`:
`‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) :=
  RiemannZeta.norm_riemannZeta_le_one_add_inv hs

/-- Upper bound for `(riemannZeta s)⁻¹` on the right half-plane `Re s > 1`:
`‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem norm_inv_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hmul : riemannZeta s * LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_one_mul_Lseries_moebius hs
  rw [inv_eq_of_mul_eq_one_right hmul, LSeries]
  have hhas := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤ (n : ℝ) ^ (-s.re) := by
    intro n; rw [LSeries.norm_term_eq]; split_ifs with hn
    · subst hn; simp [zero_rpow (by linarith : -s.re ≠ 0)]
    · have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      exact (div_le_div_of_nonneg_right hmu (by positivity)).trans_eq
        (by rw [one_div, rpow_neg (Nat.cast_nonneg n)])
  have hnsum := hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hre_bd := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa using hs)
  exact ((norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hterm hhas.summable)).trans
    (hhas.tsum_eq.trans_le ((Complex.re_le_norm _).trans (by simpa using hre_bd)))

end ZetaBounds

/-! ### 2. Separable 2D Coordinate Kernel & Integral Definitions -/

section Definitions

/-- Normalized complex shift `(1 + i t) / log R_k(x, A)`. -/
noncomputable def complexShift (x A : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I * (t : ℂ)) / (Real.log (RParam x A k) : ℂ)

/-- Defining equation for `complexShift`. -/
lemma complexShift_def (x A : ℝ) (k : ℕ) (t : ℝ) :
    complexShift x A k t = ((1 : ℂ) + Complex.I * (t : ℂ)) / (Real.log (RParam x A k) : ℂ) := rfl

/-- Real part of `complexShift x A k t`. -/
@[simp, grind =] lemma complexShift_re (x A : ℝ) (k : ℕ) (t : ℝ) :
    (complexShift x A k t).re = 1 / Real.log (RParam x A k) := by
  rw [complexShift_def, Complex.div_ofReal_re]; simp

/-- Imaginary part of `complexShift x A k t`. -/
@[simp, grind =] lemma complexShift_im (x A : ℝ) (k : ℕ) (t : ℝ) :
    (complexShift x A k t).im = t / Real.log (RParam x A k) := by
  rw [complexShift_def, Complex.div_ofReal_im]; simp

/-- Value of `complexShift x A k` at `t = 0`. -/
@[simp, grind =] lemma complexShift_zero (x A : ℝ) (k : ℕ) :
    complexShift x A k 0 = 1 / (Real.log (RParam x A k) : ℂ) := by simp [complexShift_def]

/-- Local Riemann zeta ratio `ζ(1 + z + z') / (ζ(1 + z) ζ(1 + z'))` with `z = complexShift`. -/
noncomputable def localZetaRatio (x A : ℝ) (k : ℕ) (t t' : ℝ) : ℂ :=
  riemannZeta (1 + complexShift x A k t + complexShift x A k t') /
    (riemannZeta (1 + complexShift x A k t) * riemannZeta (1 + complexShift x A k t'))

/-- Defining equation for `localZetaRatio`. -/
lemma localZetaRatio_def (x A : ℝ) (k : ℕ) (t t' : ℝ) :
    localZetaRatio x A k t t' =
      riemannZeta (1 + complexShift x A k t + complexShift x A k t') /
        (riemannZeta (1 + complexShift x A k t) * riemannZeta (1 + complexShift x A k t')) := rfl

/-- Tiny-prime Euler correction factor over primes `p ≤ w(x)`. -/
noncomputable def tinyPrimeFactor (x A : ℝ) (k : ℕ) (t t' : ℝ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime,
    ((1 - (p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-(1 + complexShift x A k t + complexShift x A k t'))) /
      ((1 - (p : ℂ) ^ (-(1 + complexShift x A k t))) *
        (1 - (p : ℂ) ^ (-(1 + complexShift x A k t')))))

/-- Defining equation for `tinyPrimeFactor`. -/
lemma tinyPrimeFactor_def (x A : ℝ) (k : ℕ) (t t' : ℝ) :
    tinyPrimeFactor x A k t t' =
      ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime,
        ((1 - (p : ℂ)⁻¹) *
          (1 - (p : ℂ) ^ (-(1 + complexShift x A k t + complexShift x A k t'))) /
          ((1 - (p : ℂ) ^ (-(1 + complexShift x A k t))) *
            (1 - (p : ℂ) ^ (-(1 + complexShift x A k t'))))) := rfl

/-- Separable 2D coordinate kernel for shift `k`. -/
noncomputable def coordKernel (x A : ℝ) (k : ℕ) (t t' : ℝ) : ℂ :=
  ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) * tinyPrimeFactor x A k t t' *
    localZetaRatio x A k t t' * (gevreyAutoconvFourier t : ℂ) * (gevreyAutoconvFourier t' : ℂ)

/-- Defining equation for `coordKernel`. -/
lemma coordKernel_def (x A : ℝ) (k : ℕ) (t t' : ℝ) :
    coordKernel x A k t t' =
      ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) * tinyPrimeFactor x A k t t' *
        localZetaRatio x A k t t' * (gevreyAutoconvFourier t : ℂ) *
        (gevreyAutoconvFourier t' : ℂ) := rfl

/-- Separable 2D coordinate integral with Dirichlet weights `m^(-z) * (m')^(-z')`. -/
noncomputable def coordIntegral (x A : ℝ) (k m m' : ℕ) : ℂ :=
  ∫ t : ℝ, ∫ t' : ℝ,
    (m : ℂ) ^ (-complexShift x A k t) * (m' : ℂ) ^ (-complexShift x A k t') *
      coordKernel x A k t t'

/-- Defining equation for `coordIntegral`. -/
lemma coordIntegral_def (x A : ℝ) (k m m' : ℕ) :
    coordIntegral x A k m m' =
      ∫ t : ℝ, ∫ t' : ℝ,
        (m : ℂ) ^ (-complexShift x A k t) * (m' : ℂ) ^ (-complexShift x A k t') *
          coordKernel x A k t t' := rfl

/-- Local factor `p⁻¹ * (1 - p^(-z)) * (1 - p^(-z'))` attached to a medium prime `p`. -/
noncomputable def mediumPrimeLocalFactor (x A : ℝ) (k p : ℕ) (t t' : ℝ) : ℂ :=
  ((p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-complexShift x A k t)) *
    (1 - (p : ℂ) ^ (-complexShift x A k t'))

/-- Defining equation for `mediumPrimeLocalFactor`. -/
lemma mediumPrimeLocalFactor_def (x A : ℝ) (k p : ℕ) (t t' : ℝ) :
    mediumPrimeLocalFactor x A k p t t' =
      ((p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-complexShift x A k t)) *
        (1 - (p : ℂ) ^ (-complexShift x A k t')) := rfl

/-- Medium-prime weighted 2D coordinate integral for a finite set `P` of primes. -/
noncomputable def mediumPrimeCoordIntegral (x A : ℝ) (k m m' : ℕ) (P : Finset ℕ) : ℂ :=
  ∫ t : ℝ, ∫ t' : ℝ,
    (m : ℂ) ^ (-complexShift x A k t) * (m' : ℂ) ^ (-complexShift x A k t') *
      (∏ p ∈ P, mediumPrimeLocalFactor x A k p t t') * coordKernel x A k t t'

/-- Defining equation for `mediumPrimeCoordIntegral`. -/
lemma mediumPrimeCoordIntegral_def (x A : ℝ) (k m m' : ℕ) (P : Finset ℕ) :
    mediumPrimeCoordIntegral x A k m m' P =
      ∫ t : ℝ, ∫ t' : ℝ,
        (m : ℂ) ^ (-complexShift x A k t) * (m' : ℂ) ^ (-complexShift x A k t') *
          (∏ p ∈ P, mediumPrimeLocalFactor x A k p t t') * coordKernel x A k t t' := rfl

/-- At `P = ∅`, `mediumPrimeCoordIntegral` reduces to `coordIntegral`. -/
@[simp, grind =] lemma mediumPrimeCoordIntegral_empty (x A : ℝ) (k m m' : ℕ) :
    mediumPrimeCoordIntegral x A k m m' ∅ = coordIntegral x A k m m' := by
  simp [mediumPrimeCoordIntegral_def, coordIntegral_def]

/-- Non-negative 2D coordinate integral of `‖coordKernel‖` weighted by
`∏ p ∈ P, ‖mediumPrimeLocalFactor‖` on `ℝ × ℝ`. -/
noncomputable def mediumPrimeAbsIntegral (x A : ℝ) (k : ℕ) (P : Finset ℕ) : ℝ :=
  ∫ q : ℝ × ℝ,
    (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) * ‖coordKernel x A k q.1 q.2‖

/-- Defining equation for `mediumPrimeAbsIntegral`. -/
lemma mediumPrimeAbsIntegral_def (x A : ℝ) (k : ℕ) (P : Finset ℕ) :
    mediumPrimeAbsIntegral x A k P =
      ∫ q : ℝ × ℝ,
        (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) *
          ‖coordKernel x A k q.1 q.2‖ := rfl

/-- At `P = ∅`, `mediumPrimeAbsIntegral` reduces to `∫ q : ℝ × ℝ, ‖coordKernel x A k q.1 q.2‖`. -/
@[simp, grind =] lemma mediumPrimeAbsIntegral_empty (x A : ℝ) (k : ℕ) :
    mediumPrimeAbsIntegral x A k ∅ = ∫ q : ℝ × ℝ, ‖coordKernel x A k q.1 q.2‖ := by
  simp [mediumPrimeAbsIntegral_def]

/-- `mediumPrimeAbsIntegral` is always non-negative. -/
theorem mediumPrimeAbsIntegral_nonneg (x A : ℝ) (k : ℕ) (P : Finset ℕ) :
    0 ≤ mediumPrimeAbsIntegral x A k P := by
  rw [mediumPrimeAbsIntegral_def]
  exact integral_nonneg fun _ ↦
    mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

end Definitions

/-! ### 3. Pointwise Bounds, Continuity, and Integrability of `coordKernel` -/

section Integrability

private lemma norm_one_add_I_mul_le (t : ℝ) : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + |t| :=
  (norm_add_le _ _).trans_eq <| by
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs]

private lemma norm_one_sub_cexp_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖1 - Complex.exp w‖ ≤ ‖w‖ := by
  rw [norm_sub_rev, ← Complex.exp_zero]
  simpa using (convex_segment (𝕜 := ℝ) (0 : ℂ) w).norm_image_sub_le_of_norm_deriv_le
    (f := Complex.exp) (C := 1) (fun z _ ↦ Complex.differentiable_exp z)
    (fun z hz ↦ by
      obtain ⟨_, b, _, hb, _, rfl⟩ := hz
      rw [Complex.deriv_exp, Complex.norm_exp, exp_le_one_iff]
      simp only [smul_zero, zero_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hb hw)
    (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)

private lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (d : ι → ℝ)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hfd : ∀ i ∈ s, ‖f i - 1‖ ≤ d i) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ exp (∑ i ∈ s, d i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha0 := hd0 a (mem_insert_self a s); have hfa := hfd a (mem_insert_self a s)
    have hih := ih (fun i hi ↦ hd0 i (mem_insert_of_mem hi))
      (fun i hi ↦ hfd i (mem_insert_of_mem hi))
    rw [prod_insert has, sum_insert has, exp_add, show f a * (∏ i ∈ s, f i) - 1 =
      (f a - 1) * ((∏ i ∈ s, f i) - 1) + (f a - 1) + ((∏ i ∈ s, f i) - 1) by ring]
    have h1 := norm_add_le ((f a - 1) * ((∏ i ∈ s, f i) - 1) + (f a - 1)) ((∏ i ∈ s, f i) - 1)
    have h2 := norm_add_le ((f a - 1) * ((∏ i ∈ s, f i) - 1)) (f a - 1); rw [norm_mul] at h2
    linarith [mul_le_mul hfa hih (norm_nonneg _) ha0,
      mul_le_mul_of_nonneg_right (add_one_le_exp (d a)) (exp_pos (∑ i ∈ s, d i)).le]

/-- Norm bound `‖(m : ℂ) ^ (-complexShift x A k t)‖ ≤ 1` when `0 < log R_k(x, A)` and
`1 ≤ m`. -/
theorem norm_nat_cpow_neg_shift_le_one {x A : ℝ} {k m : ℕ} (hlog : 0 < log (RParam x A k))
    (hm : 1 ≤ m) (t : ℝ) : ‖(m : ℂ) ^ (-complexShift x A k t)‖ ≤ 1 := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : 0 < m)),
    Complex.neg_re, complexShift_re]
  exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (neg_nonpos.mpr (by positivity))

/-- Exponential rewrite
`(m : ℂ) ^ (-complexShift x A k t) = exp(-(1 + i t) * (log m / log R_k(x, A)))` for `1 ≤ m`. -/
theorem nat_cpow_neg_shift_eq_cexp {x A : ℝ} {k m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (m : ℂ) ^ (-complexShift x A k t) = Complex.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) *
      ((log (m : ℝ) / log (RParam x A k) : ℝ) : ℂ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hm_pos.le, complexShift_def]; congr 1; push_cast; ring

/-- Pointwise bound on `‖1 - (p : ℂ) ^ (-complexShift x A k t)‖` for `1 ≤ p` and
`0 < log R_k(x, A)`. -/
theorem norm_one_sub_nat_cpow_neg_shift_le {x A : ℝ} {k p : ℕ} (hlog : 0 < log (RParam x A k))
    (hp : 1 ≤ p) (t : ℝ) :
    ‖1 - (p : ℂ) ^ (-complexShift x A k t)‖ ≤
      min 2 ((1 + |t|) * log (p : ℝ) / log (RParam x A k)) := by
  refine le_min ((norm_sub_le _ _).trans
    (by rw [norm_one]; linarith [norm_nat_cpow_neg_shift_le_one hlog hp t])) ?_
  rw [nat_cpow_neg_shift_eq_cexp hp t]; set r : ℝ := log (p : ℝ) / log (RParam x A k)
  have hr_nn : 0 ≤ r := div_nonneg (log_nonneg (by exact_mod_cast hp)) hlog.le
  refine (norm_one_sub_cexp_le_of_re_nonpos ?_).trans ?_
  · have : (-((1 : ℂ) + Complex.I * (t : ℂ)) * (r : ℂ)).re = -r := by simp [Complex.mul_re]
    linarith
  · rw [norm_mul, norm_neg, Complex.norm_real, norm_eq_abs, abs_of_nonneg hr_nn]
    simpa only [r, mul_div_assoc] using mul_le_mul_of_nonneg_right (norm_one_add_I_mul_le t) hr_nn

/-- Global pointwise norm bound on `coordKernel x A k t t'` when `0 < log R_k(x, A)`. -/
theorem norm_coordKernel_le {x A : ℝ} {k : ℕ} (hlog : 0 < log (RParam x A k)) (t t' : ℝ) :
    ‖coordKernel x A k t t'‖ ≤ ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 3 *
      (1 + log (RParam x A k)) ^ 3 * gevreyAutoconvFourier t * gevreyAutoconvFourier t' := by
  have htiny : ‖tinyPrimeFactor x A k t t'‖ ≤
      ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 2 := by
    rw [tinyPrimeFactor_def, nat_totient_modulusW_ratio, ← prod_pow, norm_prod]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have h1mp : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have hcp : ∀ w : ℂ, 0 ≤ w.re → ‖(p : ℂ) ^ (-(1 + w))‖ ≤ (p : ℝ)⁻¹ := fun w hw ↦ by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.neg_re, Complex.add_re, Complex.one_re]
      exact (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (rpow_neg_one _)
    have hnum1 : ‖(1 : ℂ) - (p : ℂ)⁻¹‖ = 1 - (p : ℝ)⁻¹ := by
      rw [show (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, norm_eq_abs, abs_of_pos h1mp]
    have hnum2 : ‖1 - (p : ℂ) ^ (-(1 + complexShift x A k t + complexShift x A k t'))‖ ≤
        1 + (p : ℝ)⁻¹ := by
      rw [add_assoc]
      have hle := hcp (complexShift x A k t + complexShift x A k t')
        (by rw [Complex.add_re, complexShift_re, complexShift_re]; positivity)
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have hden : ∀ u : ℝ, 1 - (p : ℝ)⁻¹ ≤ ‖1 - (p : ℂ) ^ (-(1 + complexShift x A k u))‖ :=
      fun u ↦ by
      have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + complexShift x A k u)))
      rw [norm_one] at htri
      linarith [hcp (complexShift x A k u) (by rw [complexShift_re]; positivity)]
    have hdt := hden t; have hdt' := hden t'; rw [norm_div, norm_mul, norm_mul, hnum1]
    have hst : (1 - (p : ℝ)⁻¹) *
          ‖1 - (p : ℂ) ^ (-(1 + complexShift x A k t + complexShift x A k t'))‖ /
        (‖1 - (p : ℂ) ^ (-(1 + complexShift x A k t))‖ *
          ‖1 - (p : ℂ) ^ (-(1 + complexShift x A k t'))‖) ≤ (1 + (p : ℝ)⁻¹) / (1 - (p : ℝ)⁻¹) :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum2 h1mp.le) (mul_pos h1mp h1mp)
        (mul_le_mul hdt hdt' h1mp.le (by linarith))).trans_eq (by field_simp [h1mp.ne'])
    refine hst.trans ?_
    rw [inv_pow, div_le_iff₀ h1mp, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos h1mp)]
    nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  have h1 : ‖riemannZeta (1 + complexShift x A k t + complexShift x A k t')‖ ≤
      1 + log (RParam x A k) :=
    (norm_riemannZeta_le_of_one_lt_re (by
      rw [Complex.add_re, Complex.add_re, Complex.one_re, complexShift_re, complexShift_re]
      linarith [one_div_pos.mpr hlog])).trans (by
      rw [show (1 + complexShift x A k t + complexShift x A k t').re - 1 = 2 / log (RParam x A k) by
        rw [Complex.add_re, Complex.add_re, Complex.one_re, complexShift_re, complexShift_re]; ring,
        one_div_div]; linarith)
  have hinv : ∀ u : ℝ, ‖(riemannZeta (1 + complexShift x A k u))⁻¹‖ ≤ 1 + log (RParam x A k) :=
    fun u ↦ (norm_inv_riemannZeta_le_of_one_lt_re (by
      rw [Complex.add_re, Complex.one_re, complexShift_re]; linarith [one_div_pos.mpr hlog])).trans
      (by rw [show (1 + complexShift x A k u).re - 1 = 1 / log (RParam x A k) by
        rw [Complex.add_re, Complex.one_re, complexShift_re]; ring, one_div_one_div])
  have hzr : ‖localZetaRatio x A k t t'‖ ≤ (1 + log (RParam x A k)) ^ 3 := by
    rw [localZetaRatio_def, div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    exact (mul_le_mul h1 (mul_le_mul (hinv t) (hinv t') (norm_nonneg _) (by linarith))
      (by positivity) (by linarith)).trans_eq (by ring)
  rw [coordKernel_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (gevreyAutoconvFourier_nonneg t), abs_of_nonneg (gevreyAutoconvFourier_nonneg t')]
  have h12 : ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) *
      ‖tinyPrimeFactor x A k t t'‖ * ‖localZetaRatio x A k t t'‖ ≤
      ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 3 * (1 + log (RParam x A k)) ^ 3 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left htiny (by positivity)) hzr (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hft := gevreyAutoconvFourier_nonneg t; have hft' := gevreyAutoconvFourier_nonneg t'; gcongr

/-- Continuity of `t ↦ complexShift x A k t`. -/
theorem continuous_complexShift (x A : ℝ) (k : ℕ) : Continuous (complexShift x A k) := by
  rw [show complexShift x A k =
      fun t : ℝ ↦ ((1 : ℂ) + Complex.I * (t : ℂ)) / (log (RParam x A k) : ℂ)
    from funext (complexShift_def x A k)]; fun_prop

/-- Continuity of `t ↦ (m : ℂ) ^ (-complexShift x A k t)` for `1 ≤ m`. -/
theorem continuous_nat_cpow_neg_shift (x A : ℝ) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun t : ℝ ↦ (m : ℂ) ^ (-complexShift x A k t)) :=
  (continuous_complexShift x A k).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

/-- Joint continuity of `coordKernel x A k` on `ℝ × ℝ` when `0 < log R_k(x, A)`. -/
theorem continuous_coordKernel {x A : ℝ} {k : ℕ} (hlog : 0 < log (RParam x A k)) :
    Continuous (Function.uncurry (coordKernel x A k)) := by
  have hz1 : Continuous (fun p : ℝ × ℝ ↦ complexShift x A k p.1) :=
    (continuous_complexShift x A k).comp continuous_fst
  have hz2 : Continuous (fun p : ℝ × ℝ ↦ complexShift x A k p.2) :=
    (continuous_complexShift x A k).comp continuous_snd
  have htiny : Continuous (Function.uncurry (tinyPrimeFactor x A k)) := by
    rw [show Function.uncurry (tinyPrimeFactor x A k) = fun p : ℝ × ℝ ↦
      ∏ q ∈ (Icc 1 ⌊wParam x⌋₊).filter Nat.Prime,
        ((1 - (q : ℂ)⁻¹) *
          (1 - (q : ℂ) ^ (-(1 + complexShift x A k p.1 + complexShift x A k p.2))) /
          ((1 - (q : ℂ) ^ (-(1 + complexShift x A k p.1))) *
            (1 - (q : ℂ) ^ (-(1 + complexShift x A k p.2))))) from
      funext fun p ↦ tinyPrimeFactor_def x A k p.1 p.2]
    refine continuous_finsetProd _ fun q hq ↦ ?_
    have hpr := (mem_filter.mp hq).2; have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hden_ne : ∀ u : ℝ, 1 - (q : ℂ) ^ (-(1 + complexShift x A k u)) ≠ 0 := fun u h0 ↦ by
      have hn := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
      rw [norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hpr.pos), Complex.neg_re,
        Complex.add_re, Complex.one_re, complexShift_re] at hn
      linarith [rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt : (1 : ℝ) < q)
        (by linarith [one_div_pos.mpr hlog] : -(1 + 1 / log (RParam x A k)) < 0)]
    exact (continuous_const.mul (continuous_const.sub
      (((continuous_const.add hz1).add hz2).neg.const_cpow (Or.inl hq_ne)))).div
      ((continuous_const.sub ((continuous_const.add hz1).neg.const_cpow (Or.inl hq_ne))).mul
        (continuous_const.sub ((continuous_const.add hz2).neg.const_cpow (Or.inl hq_ne))))
      fun p ↦ mul_ne_zero (hden_ne p.1) (hden_ne p.2)
  have hzeta : Continuous (Function.uncurry (localZetaRatio x A k)) := by
    rw [show Function.uncurry (localZetaRatio x A k) = fun p : ℝ × ℝ ↦
      riemannZeta (1 + complexShift x A k p.1 + complexShift x A k p.2) /
        (riemannZeta (1 + complexShift x A k p.1) * riemannZeta (1 + complexShift x A k p.2)) from
      funext fun p ↦ localZetaRatio_def x A k p.1 p.2]
    have hcz : ∀ (g : ℝ × ℝ → ℂ), Continuous g → (∀ p, 1 < (g p).re) →
        Continuous (fun p ↦ riemannZeta (g p)) := fun g hg hre ↦
      differentiableOn_riemannZeta.continuousOn.comp_continuous hg fun p ↦
        Set.mem_compl_singleton_iff.mpr fun h1 ↦ by
          have := hre p; rw [h1, Complex.one_re] at this; exact lt_irrefl 1 this
    have hre1 : ∀ u : ℝ, 1 < (1 + complexShift x A k u).re := fun u ↦ by
      rw [Complex.add_re, Complex.one_re, complexShift_re]; linarith [one_div_pos.mpr hlog]
    exact (hcz _ ((continuous_const.add hz1).add hz2) fun p ↦ by
        dsimp only [Pi.add_apply]
        rw [Complex.add_re, Complex.add_re, Complex.one_re, complexShift_re, complexShift_re]
        linarith [one_div_pos.mpr hlog]).div
      ((hcz _ (continuous_const.add hz1) fun p ↦ hre1 p.1).mul
        (hcz _ (continuous_const.add hz2) fun p ↦ hre1 p.2))
      fun p ↦ mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (hre1 p.1))
        (riemannZeta_ne_zero_of_one_lt_re (hre1 p.2))
  rw [show Function.uncurry (coordKernel x A k) = fun p : ℝ × ℝ ↦
    ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) *
      Function.uncurry (tinyPrimeFactor x A k) p * Function.uncurry (localZetaRatio x A k) p *
      (gevreyAutoconvFourier p.1 : ℂ) * (gevreyAutoconvFourier p.2 : ℂ) from
    funext fun p ↦ coordKernel_def x A k p.1 p.2]
  exact (((continuous_const.mul htiny).mul hzeta).mul
    (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul
    (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_snd))

/-- Joint Lebesgue integrability of `coordKernel x A k` on `ℝ × ℝ` when `0 < log R_k(x, A)`. -/
theorem integrable_coordKernel_of_log_pos {x A : ℝ} {k : ℕ} (hlog : 0 < log (RParam x A k)) :
    Integrable (Function.uncurry (coordKernel x A k)) := by
  let M : ℝ :=
    ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 3 * (1 + log (RParam x A k)) ^ 3
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      M * (gevreyAutoconvFourier p.1 * gevreyAutoconvFourier p.2)) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_gevreyAutoconvFourier.mul_prod integrable_gevreyAutoconvFourier).const_mul M
  exact hdom.mono' (continuous_coordKernel hlog).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      dsimp only [Function.uncurry, M]; linarith [norm_coordKernel_le hlog p.1 p.2])

/-- Refined pointwise norm bound on `mediumPrimeLocalFactor x A k p t t'` when
`0 < log R_k(x, A)` and `1 ≤ p`. -/
theorem norm_mediumPrimeLocalFactor_le {x A : ℝ} {k p : ℕ} (hlog : 0 < log (RParam x A k))
    (hp : 1 ≤ p) (t t' : ℝ) :
    ‖mediumPrimeLocalFactor x A k p t t'‖ ≤
      (2 / (p : ℝ)) * min 2 ((1 + |t|) * log (p : ℝ) / log (RParam x A k)) := by
  rw [mediumPrimeLocalFactor_def, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have ha := norm_one_sub_nat_cpow_neg_shift_le hlog hp t
  have hb := (norm_one_sub_nat_cpow_neg_shift_le hlog hp t').trans (min_le_left _ _)
  calc (p : ℝ)⁻¹ * ‖1 - (p : ℂ) ^ (-complexShift x A k t)‖ *
        ‖1 - (p : ℂ) ^ (-complexShift x A k t')‖
      ≤ (p : ℝ)⁻¹ * min 2 ((1 + |t|) * log (p : ℝ) / log (RParam x A k)) * 2 := by gcongr
    _ = (2 / (p : ℝ)) * min 2 ((1 + |t|) * log (p : ℝ) / log (RParam x A k)) := by ring

/-- Crude pointwise bound `‖mediumPrimeLocalFactor x A k p t t'‖ ≤ 4 / p` when
`0 < log R_k(x, A)` and `1 ≤ p`. -/
theorem norm_mediumPrimeLocalFactor_le_four_div {x A : ℝ} {k p : ℕ}
    (hlog : 0 < log (RParam x A k)) (hp : 1 ≤ p) (t t' : ℝ) :
    ‖mediumPrimeLocalFactor x A k p t t'‖ ≤ 4 / (p : ℝ) :=
  (norm_mediumPrimeLocalFactor_le hlog hp t t').trans <|
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)

private lemma norm_weighted_mediumPrime_le {x A : ℝ} {k m m' : ℕ} (hlog : 0 < log (RParam x A k))
    (hm : 1 ≤ m) (hm' : 1 ≤ m') (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (q : ℝ × ℝ) :
    ‖(m : ℂ) ^ (-complexShift x A k q.1) * (m' : ℂ) ^ (-complexShift x A k q.2) *
        (∏ p ∈ P, mediumPrimeLocalFactor x A k p q.1 q.2) * coordKernel x A k q.1 q.2‖ ≤
      (∏ p ∈ P, (4 / (p : ℝ))) * ‖coordKernel x A k q.1 q.2‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_prod]
  have h1 := norm_nat_cpow_neg_shift_le_one hlog hm q.1
  have h2 := norm_nat_cpow_neg_shift_le_one hlog hm' q.2
  have h3 : ∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖ ≤ ∏ p ∈ P, (4 / (p : ℝ)) :=
    prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      norm_mediumPrimeLocalFactor_le_four_div hlog (hP p hp) q.1 q.2
  have hnn : 0 ≤ ∏ p ∈ P, (4 / (p : ℝ)) := prod_nonneg fun _ _ ↦ by positivity
  calc _ ≤ 1 * 1 * (∏ p ∈ P, (4 / (p : ℝ))) * ‖coordKernel x A k q.1 q.2‖ := by gcongr
    _ = _ := by ring

/-- Joint Lebesgue integrability of the medium-prime weighted coordinate integrand on `ℝ × ℝ`
when `0 < log R_k(x, A)`, `1 ≤ m, m'`, and `∀ p ∈ P, 1 ≤ p`. -/
theorem integrable_mediumPrime_mul_coordKernel_of_log_pos {x A : ℝ} {k m m' : ℕ}
    (hlog : 0 < log (RParam x A k)) (hm : 1 ≤ m) (hm' : 1 ≤ m') (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    Integrable (fun q : ℝ × ℝ ↦
      (m : ℂ) ^ (-complexShift x A k q.1) * (m' : ℂ) ^ (-complexShift x A k q.2) *
        (∏ p ∈ P, mediumPrimeLocalFactor x A k p q.1 q.2) * coordKernel x A k q.1 q.2) := by
  have hcont_P : Continuous (fun q : ℝ × ℝ ↦ ∏ p ∈ P, mediumPrimeLocalFactor x A k p q.1 q.2) := by
    refine continuous_finsetProd P fun p hp ↦ ?_
    rw [show (fun q : ℝ × ℝ ↦ mediumPrimeLocalFactor x A k p q.1 q.2) = fun q ↦
      ((p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-complexShift x A k q.1)) *
        (1 - (p : ℂ) ^ (-complexShift x A k q.2)) from
      funext fun q ↦ mediumPrimeLocalFactor_def x A k p q.1 q.2]
    exact (continuous_const.mul (continuous_const.sub
      ((continuous_nat_cpow_neg_shift x A k (hP p hp)).comp continuous_fst))).mul
      (continuous_const.sub ((continuous_nat_cpow_neg_shift x A k (hP p hp)).comp continuous_snd))
  exact ((integrable_coordKernel_of_log_pos hlog).norm.const_mul (∏ p ∈ P, (4 / (p : ℝ)))).mono'
    (((((continuous_nat_cpow_neg_shift x A k hm).comp continuous_fst).mul
      ((continuous_nat_cpow_neg_shift x A k hm').comp continuous_snd)).mul hcont_P).mul
      (continuous_coordKernel hlog)).aestronglyMeasurable
    (Eventually.of_forall (norm_weighted_mediumPrime_le hlog hm hm' P hP))

/-- Joint Lebesgue integrability of the non-negative integrand of `mediumPrimeAbsIntegral` when
`0 < log R_k(x, A)` and `∀ p ∈ P, 1 ≤ p`. -/
theorem integrable_mediumPrimeAbs_of_log_pos {x A : ℝ} {k : ℕ}
    (hlog : 0 < log (RParam x A k)) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    Integrable (fun q : ℝ × ℝ ↦
      (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) * ‖coordKernel x A k q.1 q.2‖) := by
  refine (integrable_mediumPrime_mul_coordKernel_of_log_pos hlog (m := 1) (m' := 1)
    le_rfl le_rfl P hP).norm.congr (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  simp only [Nat.cast_one, Complex.one_cpow, one_mul, norm_mul, norm_prod]

/-- Triangle-inequality bound
`‖mediumPrimeCoordIntegral x A k m m' P‖ ≤ mediumPrimeAbsIntegral x A k P`
for all `1 ≤ m, m'` when `0 < log R_k(x, A)` and `∀ p ∈ P, 1 ≤ p`. -/
theorem norm_mediumPrimeCoordIntegral_le_abs {x A : ℝ} {k m m' : ℕ}
    (hlog : 0 < log (RParam x A k)) (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ‖mediumPrimeCoordIntegral x A k m m' P‖ ≤ mediumPrimeAbsIntegral x A k P := by
  let H : ℝ × ℝ → ℂ := fun q ↦
    (m : ℂ) ^ (-complexShift x A k q.1) * (m' : ℂ) ^ (-complexShift x A k q.2) *
      (∏ p ∈ P, mediumPrimeLocalFactor x A k p q.1 q.2) * coordKernel x A k q.1 q.2
  have hint : Integrable H :=
    integrable_mediumPrime_mul_coordKernel_of_log_pos hlog hm hm' P hP
  rw [mediumPrimeCoordIntegral_def, ← integral_prod H hint, mediumPrimeAbsIntegral_def]
  refine (norm_integral_le_integral_norm H).trans
    (integral_mono hint.norm (integrable_mediumPrimeAbs_of_log_pos hlog P hP) fun q ↦ ?_)
  dsimp only [H]
  rw [norm_mul, norm_mul, norm_mul, norm_prod]
  have h1 := norm_nat_cpow_neg_shift_le_one hlog hm q.1
  have h2 := norm_nat_cpow_neg_shift_le_one hlog hm' q.2
  calc ‖(m : ℂ) ^ (-complexShift x A k q.1)‖ * ‖(m' : ℂ) ^ (-complexShift x A k q.2)‖ *
        (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) * ‖coordKernel x A k q.1 q.2‖
      ≤ 1 * 1 * (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) *
          ‖coordKernel x A k q.1 q.2‖ := by gcongr
    _ = (∏ p ∈ P, ‖mediumPrimeLocalFactor x A k p q.1 q.2‖) * ‖coordKernel x A k q.1 q.2‖ := by
        ring

/-- Submultiplicative union bound for `mediumPrimeAbsIntegral` on disjoint prime sets: peeling off
`Q₀` multiplies by at most `∏ p ∈ Q₀, 4 / p`. -/
theorem mediumPrimeAbsIntegral_union_le {x A : ℝ} {k : ℕ} (hlog : 0 < log (RParam x A k))
    {Q₀ P' : Finset ℕ} (hdisj : Disjoint Q₀ P')
    (hQ₀ : ∀ p ∈ Q₀, 1 ≤ p) (hP' : ∀ p ∈ P', 1 ≤ p) :
    mediumPrimeAbsIntegral x A k (Q₀ ∪ P') ≤
      (∏ p ∈ Q₀, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A k P' := by
  have hU : ∀ p ∈ Q₀ ∪ P', 1 ≤ p := fun p hp ↦ by
    rcases mem_union.mp hp with hpQ | hpP
    · exact hQ₀ p hpQ
    · exact hP' p hpP
  rw [mediumPrimeAbsIntegral_def, mediumPrimeAbsIntegral_def, ← integral_const_mul]
  refine integral_mono (integrable_mediumPrimeAbs_of_log_pos hlog (Q₀ ∪ P') hU)
    ((integrable_mediumPrimeAbs_of_log_pos hlog P' hP').const_mul _) fun q ↦ ?_
  dsimp only
  rw [prod_union hdisj, mul_assoc]
  refine mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      norm_mediumPrimeLocalFactor_le_four_div hlog (hQ₀ p hp) q.1 q.2)
    (mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))

/-- Eventually, for every `k ∈ [1, K(x)]`, `coordKernel x A k` is jointly integrable on `ℝ × ℝ`. -/
theorem eventually_integrable_coordKernel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x),
      MeasureTheory.Integrable (Function.uncurry (coordKernel x A k)) := by
  filter_upwards [eventually_log_RParam_ge hA,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hRge hL1 k hk
  exact integrable_coordKernel_of_log_pos
    (lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hL1) _))
      (hRge k hk))

/-- Eventually, for every `k ∈ [1, K(x)]` and all `1 ≤ m, m'`, the weighted coordinate integrand
`m^(-z) * (m')^(-z') * coordKernel x A k` is jointly integrable on `ℝ × ℝ`. -/
theorem eventually_integrable_mul_coordKernel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x), ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' →
      MeasureTheory.Integrable (Function.uncurry fun t t' : ℝ ↦
        (m : ℂ) ^ (-complexShift x A k t) * (m' : ℂ) ^ (-complexShift x A k t') *
          coordKernel x A k t t') := by
  filter_upwards [eventually_log_RParam_ge hA,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hRge hL1 k hk m m' hm hm'
  have hlog : 0 < log (RParam x A k) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hL1) _))
      (hRge k hk)
  exact (integrable_mediumPrime_mul_coordKernel_of_log_pos hlog hm hm' ∅ (by simp)).congr
    (Eventually.of_forall fun q ↦ by simp [Function.uncurry])

end Integrability

/-! ### 4. Main-Box Asymptotic Approximation of Ratio Factors and `coordKernel` -/

section BoxApprox

private lemma exists_norm_riemannZeta₁_taylor_approx :
    ∃ C > 0, ∀ w : ℂ, ‖w‖ ≤ 1 / 10 →
      ‖riemannZeta₁ (1 + w) - (1 + deriv riemannZeta₁ 1 * w)‖ ≤ C * ‖w‖ ^ 2 := by
  have hcd2 : ContDiff ℂ 2 riemannZeta₁ := differentiable_riemannZeta₁.contDiff
  have hcont_d2 : Continuous (deriv (deriv riemannZeta₁)) :=
    (hcd2.deriv' (n := 1)).continuous_deriv_one
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (1 : ℂ) (1 / 10)).exists_bound_of_continuousOn hcont_d2.continuousOn
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hd1_diff : Differentiable ℂ (deriv riemannZeta₁) := hcd2.differentiable_deriv_two
  have hd1_lip : ∀ u : ℂ, ‖u‖ ≤ 1 / 10 →
      ‖deriv riemannZeta₁ (1 + u) - deriv riemannZeta₁ 1‖ ≤ C * ‖u‖ := fun u hu ↦ by
    have h1u : 1 + u ∈ Metric.closedBall (1 : ℂ) (1 / 10) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hbd := (convex_closedBall (1 : ℂ) (1 / 10)).norm_image_sub_le_of_norm_deriv_le
      (fun v _ ↦ hd1_diff v) (fun v hv ↦ (hM v hv).trans (le_max_left M 1))
      (Metric.mem_closedBall_self (by norm_num)) h1u
    simpa only [add_sub_cancel_left] using hbd
  refine ⟨C, hC, fun w hw ↦ ?_⟩
  let g : ℂ → ℂ := fun u ↦ riemannZeta₁ (1 + u) - (1 + deriv riemannZeta₁ 1 * u)
  have hg_diff : ∀ u : ℂ, HasDerivAt g (deriv riemannZeta₁ (1 + u) - deriv riemannZeta₁ 1) u :=
    fun u ↦ by
    have h1 : HasDerivAt (fun v : ℂ ↦ riemannZeta₁ (1 + v)) (deriv riemannZeta₁ (1 + u)) u :=
      ((differentiable_riemannZeta₁ (1 + u)).hasDerivAt.comp u
        ((hasDerivAt_id u).const_add 1)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun v : ℂ ↦ 1 + deriv riemannZeta₁ 1 * v) (deriv riemannZeta₁ 1) u := by
      simpa using ((hasDerivAt_id u).const_mul (deriv riemannZeta₁ 1)).const_add 1
    exact h1.sub h2
  have hg0 : g 0 = 0 := by simp [g, riemannZeta₁_one]
  rw [show riemannZeta₁ (1 + w) - (1 + deriv riemannZeta₁ 1 * w) = g w - g 0 by
    rw [hg0, sub_zero]]
  refine ((convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hg_diff u).differentiableAt)
    (fun u hu ↦ by
      have hu_norm : ‖u‖ ≤ ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      rw [(hg_diff u).deriv]
      exact (hd1_lip u (hu_norm.trans hw)).trans (mul_le_mul_of_nonneg_left hu_norm hC.le))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (by simp [Metric.mem_closedBall, dist_zero_right])).trans_eq (by simp [sq, mul_assoc])

private lemma eventually_mul_rpow_neg_le {α : ℝ} (hα : 0 < α) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * (log x) ^ (-α) ≤ ε := by
  have ht : Tendsto (fun x : ℝ ↦ C * (log x) ^ (-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hα).comp tendsto_log_atTop).const_mul C
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with x hx; exact le_of_lt hx

private lemma eventually_log_log_sq_le_rpow {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, (log (log x)) ^ 2 ≤ C * (log x) ^ α := by
  have h := (isLittleO_log_rpow_atTop (half_pos hα)).bound (sqrt_pos.mpr hC)
  filter_upwards [tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hL1),
    abs_of_nonneg (rpow_nonneg hL0.le _)] at hx
  exact (pow_le_pow_left₀ (log_nonneg hL1) hx 2).trans_eq <| by
    rw [mul_pow, sq_sqrt hC.le, ← rpow_natCast, ← rpow_mul hL0.le]; congr 2; push_cast; ring

private lemma norm_tinyPrimeFactor_sub_one_le {x A M : ℝ} {k : ℕ} {t t' : ℝ}
    (hM : 0 < M) (hL1 : 1 ≤ log x) (hw2 : 2 ≤ wParam x)
    (hlogsq : (log (log x)) ^ 2 ≤ (1 / (32 * M ^ 2)) * (log x) ^ (3 / 4 : ℝ))
    (h34 : (log x) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2) (hLk_pos : 0 < log (RParam x A k))
    (hz_le : ‖complexShift x A k t‖ ≤ M * (log x) ^ (-(3 / 4 : ℝ)))
    (hz'_le : ‖complexShift x A k t'‖ ≤ M * (log x) ^ (-(3 / 4 : ℝ))) :
    ‖tinyPrimeFactor x A k t t' - 1‖ ≤ (1 / 4 : ℝ) * (log x) ^ (-(3 / 4 : ℝ)) := by
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  have hadd32 : (log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ)) =
      (log x) ^ (-(3 : ℝ) / 2) := by rw [← rpow_add hL0]; congr 1; norm_num
  let z := complexShift x A k t; let z' := complexShift x A k t'
  let S := (Icc 1 ⌊wParam x⌋₊).filter Nat.Prime
  let d : ℕ → ℝ := fun p ↦ 4 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) * ((log (p : ℝ)) ^ 2 / (p : ℝ))
  have hw_le : wParam x ≤ log x := by rw [wParam_def]; linarith
  have hsum_d : ∑ p ∈ S, d p ≤ (1 / 8 : ℝ) * (log x) ^ (-(3 / 4 : ℝ)) := by
    have hS_mert : ∑ p ∈ S, log (p : ℝ) / (p : ℝ) ≤ log (log x) := by
      have hfl2 : 2 ≤ ⌊wParam x⌋₊ := Nat.le_floor hw2
      rw [show ∑ p ∈ S, log (p : ℝ) / (p : ℝ) = ArithmeticFunction.mertensFirstSum ⌊wParam x⌋₊ from
        (ArithmeticFunction.mertensFirstSum_def ⌊wParam x⌋₊).symm]
      exact (ArithmeticFunction.mertensFirstSum_le_log hfl2).trans
        (log_le_log (by exact_mod_cast (by omega : 0 < ⌊wParam x⌋₊))
          ((Nat.floor_le (by linarith)).trans hw_le))
    have hsum_sq : ∑ p ∈ S, (log (p : ℝ)) ^ 2 / (p : ℝ) ≤ (log (log x)) ^ 2 := by
      rw [sq]; refine (sum_le_sum fun p hp ↦ ?_).trans
        ((mul_sum ..).symm.trans_le (mul_le_mul_of_nonneg_left hS_mert (log_nonneg hL1)))
      have hpr := (mem_filter.mp hp).2
      have hp_le := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp).1).2
      exact (mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast hpr.pos)
        (hp_le.trans hw_le)) (div_nonneg (log_nonneg (by exact_mod_cast hpr.one_le))
          (Nat.cast_nonneg p))).trans_eq' (by ring)
    have hmul : ∑ p ∈ S, d p ≤ 4 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) * (log (log x)) ^ 2 := by
      rw [show ∑ p ∈ S, d p = 4 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) *
        ∑ p ∈ S, (log (p : ℝ)) ^ 2 / (p : ℝ) by dsimp only [d]; rw [← mul_sum]]; gcongr
    have hpow0 : (log x) ^ (-(3 : ℝ) / 2) * (log x) ^ (3 / 4 : ℝ) = (log x) ^ (-(3 / 4 : ℝ)) := by
      rw [← rpow_add hL0]; congr 1; norm_num
    have hbd := hmul.trans (mul_le_mul_of_nonneg_left hlogsq (by positivity))
    calc ∑ p ∈ S, d p
        ≤ 4 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) * ((1 / (32 * M ^ 2)) * (log x) ^ (3 / 4 : ℝ)) :=
          hbd
      _ = (1 / 8 : ℝ) * ((log x) ^ (-(3 : ℝ) / 2) * (log x) ^ (3 / 4 : ℝ)) := by
          field_simp [hM.ne']; ring
      _ = (1 / 8 : ℝ) * (log x) ^ (-(3 / 4 : ℝ)) := by rw [hpow0]
  have hterm_le : ∀ p ∈ S,
      ‖(1 - (p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-(1 + z + z'))) /
        ((1 - (p : ℂ) ^ (-(1 + z))) * (1 - (p : ℂ) ^ (-(1 + z')))) - 1‖ ≤ d p := fun p hp ↦ by
    have hpr := (mem_filter.mp hp).2; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
    have hz_re : 0 ≤ z.re := by dsimp only [z]; rw [complexShift_re]; positivity
    have hz'_re : 0 ≤ z'.re := by dsimp only [z']; rw [complexShift_re]; positivity
    have hden_ge : ∀ w : ℂ, 0 ≤ w.re → (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(1 + w))‖ := fun w hw ↦ by
      have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + w)))
      have hnorm : ‖(p : ℂ) ^ (-(1 + w))‖ = (p : ℝ) ^ (-(1 + w.re)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
          Complex.neg_re, Complex.add_re, Complex.one_re]
      rw [norm_one, hnorm] at htri
      have hle : (p : ℝ) ^ (-(1 + w.re)) ≤ 1 / 2 :=
        ((rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq
          (rpow_neg_one (p : ℝ))).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2)
      linarith
    have halg : (1 - (p : ℂ)⁻¹) * (1 - (p : ℂ) ^ (-(1 + z + z'))) /
        ((1 - (p : ℂ) ^ (-(1 + z))) * (1 - (p : ℂ) ^ (-(1 + z')))) - 1 =
        -(p : ℂ)⁻¹ * (1 - (p : ℂ) ^ (-z)) * (1 - (p : ℂ) ^ (-z')) /
          ((1 - (p : ℂ) ^ (-(1 + z))) * (1 - (p : ℂ) ^ (-(1 + z')))) := by
      have hpz : ∀ w : ℂ, (p : ℂ) ^ (-(1 + w)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-w) := fun w ↦ by
        rw [show -(1 + w) = (-1 : ℂ) + (-w) by ring, Complex.cpow_add _ _ hp_ne,
          Complex.cpow_neg_one]
      have hne1 : 1 - (p : ℂ) ^ (-(1 + z)) ≠ 0 := fun h0 ↦ by
        have := hden_ge z hz_re; rw [h0, norm_zero] at this; norm_num at this
      have hne2 : 1 - (p : ℂ) ^ (-(1 + z')) ≠ 0 := fun h0 ↦ by
        have := hden_ge z' hz'_re; rw [h0, norm_zero] at this; norm_num at this
      rw [div_sub_one (mul_ne_zero hne1 hne2)]; congr 1
      rw [add_assoc, hpz (z + z'), neg_add, Complex.cpow_add _ _ hp_ne, hpz z, hpz z']; ring
    rw [halg, norm_div, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_mul]
    have h1mz : ∀ w : ℂ, 0 ≤ w.re → ‖1 - (p : ℂ) ^ (-w)‖ ≤ ‖w‖ * log (p : ℝ) := fun w hw ↦ by
      rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le]
      refine (norm_one_sub_cexp_le_of_re_nonpos ?_).trans_eq ?_
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          zero_mul, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hlogp_nn (neg_nonpos.mpr hw)
      · rw [norm_mul, norm_neg, Complex.norm_real, norm_eq_abs, abs_of_nonneg hlogp_nn]; ring
    have hnum : (p : ℝ)⁻¹ * ‖1 - (p : ℂ) ^ (-z)‖ * ‖1 - (p : ℂ) ^ (-z')‖ ≤
        (p : ℝ)⁻¹ * (M * (log x) ^ (-(3 / 4 : ℝ)) * log (p : ℝ)) *
          (M * (log x) ^ (-(3 / 4 : ℝ)) * log (p : ℝ)) := by
      gcongr
      · exact (h1mz z hz_re).trans (mul_le_mul_of_nonneg_right hz_le hlogp_nn)
      · exact (h1mz z' hz'_re).trans (mul_le_mul_of_nonneg_right hz'_le hlogp_nn)
    exact (div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 4)
      (by nlinarith [hden_ge z hz_re, hden_ge z' hz'_re])).trans_eq
        (by dsimp only [d]; rw [← hadd32]; ring)
  rw [tinyPrimeFactor_def]
  have hsum_nn : 0 ≤ ∑ p ∈ S, d p := sum_nonneg fun _ _ ↦ by dsimp only [d]; positivity
  have hsum_half : ∑ p ∈ S, d p ≤ 1 / 2 := hsum_d.trans (by linarith)
  have h1u : 0 < 1 - ∑ p ∈ S, d p := by linarith
  have hexp_le : exp (∑ p ∈ S, d p) - 1 ≤ 2 * ∑ p ∈ S, d p := by
    have hle : exp (∑ p ∈ S, d p) ≤ (1 - ∑ p ∈ S, d p)⁻¹ := by
      rw [← inv_inv (exp _), ← exp_neg]
      exact inv_anti₀ h1u (by linarith [add_one_le_exp (-∑ p ∈ S, d p)])
    have hdiff : (1 - ∑ p ∈ S, d p)⁻¹ - 1 ≤ 2 * ∑ p ∈ S, d p := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1u]; nlinarith
    linarith
  exact (norm_prod_sub_one_le S _ d (fun _ _ ↦ by dsimp only [d]; positivity) hterm_le).trans
    (hexp_le.trans (by linarith))

private lemma eventually_box_ratio_factor_approx {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x ∧ ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t t' : ℝ,
      |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) → |t'| ≤ (Real.log x) ^ (1 / 5 : ℝ) →
        0 < Real.log (RParam x A k) ∧
        ‖localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
          ((1 / Real.log (RParam x A k) : ℝ) : ℂ) *
            (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
              ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))‖ ≤
          (1 / Real.log (RParam x A k)) *
            ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
              ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖ *
            (Real.log x) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C_ζ, hC_ζ, hpole⟩ := exists_norm_riemannZeta_pole_approx
  obtain ⟨C₂, hC₂, htay⟩ := exists_norm_riemannZeta₁_taylor_approx
  let γ : ℂ := deriv riemannZeta₁ 1
  let M : ℝ := 200 * (A + 1)
  have hM : 0 < M := by dsimp only [M]; positivity
  filter_upwards [eventually_log_RParam_ge hA, eventually_two_le_wParam,
    eventually_log_log_sq_le_rpow (by norm_num : (0 : ℝ) < 3 / 4)
      (by positivity : 0 < 1 / (32 * M ^ 2)),
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4) (2 * M)
      (by norm_num : (0 : ℝ) < 1 / 10),
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4) (C_ζ * (2 * M))
      (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4) (‖γ‖ * M) zero_lt_one,
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4)
      ((16 * C₂ + 2 * ‖γ‖ ^ 2) * M ^ 2) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4) 1 (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hRge hw2 hlogsq hs1 hs2 hγM hquad hs3 hL1
  refine ⟨hL1, fun k hk t t' ht ht' ↦ ?_⟩
  simp only [one_mul] at hs3
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  have hB1 : 1 ≤ (log x) ^ (1 / 5 : ℝ) := one_le_rpow hL1 (by norm_num)
  have hLk_ge := hRge k hk
  have hLk_pos : 0 < log (RParam x A k) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos hL0 _)) hLk_ge
  let z := complexShift x A k t; let z' := complexShift x A k t'
  have hshift : ∀ u : ℝ, |u| ≤ (log x) ^ (1 / 5 : ℝ) →
      ‖complexShift x A k u‖ ≤ M * (log x) ^ (-(3 / 4 : ℝ)) := fun u hu ↦ by
    rw [complexShift_def, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos hLk_pos]
    have hnum : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ≤ 2 * (log x) ^ (1 / 5 : ℝ) :=
      (norm_one_add_I_mul_le u).trans (by linarith)
    refine (div_le_div₀ (by positivity) hnum (by positivity) hLk_ge).trans_eq ?_
    have hpow : (log x) ^ (1 / 5 : ℝ) / (log x) ^ (95 / 100 : ℝ) = (log x) ^ (-(3 / 4 : ℝ)) := by
      rw [← rpow_sub hL0]; congr 1; norm_num
    dsimp only [M]; rw [← hpow]; field_simp [(by positivity : (0 : ℝ) < A + 1)]; ring
  have hz_le := hshift t ht; have hz'_le := hshift t' ht'
  have hzz'_le : ‖z + z'‖ ≤ 2 * M * (log x) ^ (-(3 / 4 : ℝ)) :=
    (norm_add_le z z').trans (by linarith)
  have htiny_sub := norm_tinyPrimeFactor_sub_one_le hM hL1 hw2 hlogsq hs3 hLk_pos hz_le hz'_le
  let a := riemannZeta₁ (1 + z + z'); let b := riemannZeta₁ (1 + z); let c := riemannZeta₁ (1 + z')
  let ε : ℝ := C_ζ * (2 * M * (log x) ^ (-(3 / 4 : ℝ)))
  have hε : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
  have hne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h ↦ by
    rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hZ1_err : ∀ w : ℂ, 0 < w.re → ‖w‖ ≤ 2 * M * (log x) ^ (-(3 / 4 : ℝ)) →
      ‖riemannZeta₁ (1 + w) - 1‖ ≤ ε := fun w hw hwn ↦ by
    have h1w_ne : 1 + w ≠ 1 := fun h ↦ hne w hw (by linear_combination h)
    rw [show riemannZeta₁ (1 + w) - 1 = w * riemannZeta (1 + w) - 1 by
      rw [riemannZeta_eq_inv_sub_mul h1w_ne, add_sub_cancel_left,
        mul_inv_cancel_left₀ (hne w hw)]]
    have hle := hpole (1 + w) (by rw [add_sub_cancel_left]; exact hwn.trans hs1) h1w_ne
    rw [add_sub_cancel_left] at hle; exact hle.trans (mul_le_mul_of_nonneg_left hwn hC_ζ.le)
  have hz_pos : 0 < z.re := by dsimp only [z]; rw [complexShift_re]; positivity
  have hz'_pos : 0 < z'.re := by dsimp only [z']; rw [complexShift_re]; positivity
  have hzz'_pos : 0 < (z + z').re := by rw [Complex.add_re]; linarith
  have hMnn : 0 ≤ M * (log x) ^ (-(3 / 4 : ℝ)) := by positivity
  have hb_err : ‖b - 1‖ ≤ ε := hZ1_err z hz_pos (hz_le.trans (by linarith))
  have hc_err : ‖c - 1‖ ≤ ε := hZ1_err z' hz'_pos (hz'_le.trans (by linarith))
  have hge34 : ∀ w : ℂ, ‖w - 1‖ ≤ ε → (3 / 4 : ℝ) ≤ ‖w‖ := fun w hw ↦ by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one, norm_sub_rev] at this; linarith
  have hc_le : ‖c‖ ≤ 2 := by
    have := norm_sub_le (c - 1) (-1 : ℂ)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this; linarith
  have hbc_ge : (1 / 2 : ℝ) ≤ ‖b * c‖ := by
    rw [norm_mul]; nlinarith [hge34 b hb_err, hge34 c hc_err]
  have hbc_ne : b * c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hbc_ge; norm_num at hbc_ge
  let e₁ : ℂ := a - (1 + γ * (z + z'))
  let e₂ : ℂ := b - (1 + γ * z)
  let e₃ : ℂ := c - (1 + γ * z')
  have hadd32 : (log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ)) =
      (log x) ^ (-(3 : ℝ) / 2) := by rw [← rpow_add hL0]; congr 1; norm_num
  have he₁ : ‖e₁‖ ≤ 4 * C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by
    dsimp only [e₁, a, γ]; rw [add_assoc]
    refine (htay (z + z') (hzz'_le.trans hs1)).trans ?_
    calc C₂ * ‖z + z'‖ ^ 2
        ≤ C₂ * (2 * M * (log x) ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
      _ = 4 * C₂ * M ^ 2 * ((log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ))) := by ring
      _ = 4 * C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by rw [hadd32]
  have he₂ : ‖e₂‖ ≤ C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by
    dsimp only [e₂, b, γ]
    refine (htay z (hz_le.trans (by linarith))).trans ?_
    calc C₂ * ‖z‖ ^ 2 ≤ C₂ * (M * (log x) ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
      _ = C₂ * M ^ 2 * ((log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ))) := by ring
      _ = C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by rw [hadd32]
  have he₃ : ‖e₃‖ ≤ C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by
    dsimp only [e₃, c, γ]
    refine (htay z' (hz'_le.trans (by linarith))).trans ?_
    calc C₂ * ‖z'‖ ^ 2 ≤ C₂ * (M * (log x) ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
      _ = C₂ * M ^ 2 * ((log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ))) := by ring
      _ = C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by rw [hadd32]
  have h1γz : ‖1 + γ * z‖ ≤ 2 :=
    (norm_add_le 1 (γ * z)).trans <| by
      rw [norm_one, norm_mul]
      linarith [(mul_le_mul_of_nonneg_left hz_le (norm_nonneg γ)).trans (by linarith :
        ‖γ‖ * (M * (log x) ^ (-(3 / 4 : ℝ))) ≤ 1)]
  have hγzz : ‖γ ^ 2 * (z * z')‖ ≤ ‖γ‖ ^ 2 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by
    rw [norm_mul, norm_pow, norm_mul]
    calc ‖γ‖ ^ 2 * (‖z‖ * ‖z'‖)
        ≤ ‖γ‖ ^ 2 * (M * (log x) ^ (-(3 / 4 : ℝ)) * (M * (log x) ^ (-(3 / 4 : ℝ)))) := by gcongr
      _ = ‖γ‖ ^ 2 * M ^ 2 * ((log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ))) := by ring
      _ = ‖γ‖ ^ 2 * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by rw [hadd32]
  have hzeta_err : ‖a / (b * c) - 1‖ ≤ (1 / 4 : ℝ) * (log x) ^ (-(3 / 4 : ℝ)) := by
    rw [div_sub_one hbc_ne, norm_div]
    have halg : a - b * c = e₁ - e₂ * c - (1 + γ * z) * e₃ - γ ^ 2 * (z * z') := by
      dsimp only [e₁, e₂, e₃]; ring
    have hnum_le : ‖a - b * c‖ ≤ (8 * C₂ + ‖γ‖ ^ 2) * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) := by
      rw [halg]
      have htri1 := norm_sub_le (e₁ - e₂ * c - (1 + γ * z) * e₃) (γ ^ 2 * (z * z'))
      have htri2 := norm_sub_le (e₁ - e₂ * c) ((1 + γ * z) * e₃)
      have htri3 := norm_sub_le e₁ (e₂ * c)
      rw [norm_mul] at htri2 htri3
      have h2c : ‖e₂‖ * ‖c‖ ≤ 2 * C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) :=
        (mul_le_mul he₂ hc_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h23 : ‖1 + γ * z‖ * ‖e₃‖ ≤ 2 * C₂ * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) :=
        (mul_le_mul h1γz he₃ (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      linarith
    have hdiv_le : ‖a - b * c‖ / ‖b * c‖ ≤
        (16 * C₂ + 2 * ‖γ‖ ^ 2) * M ^ 2 * (log x) ^ (-(3 : ℝ) / 2) :=
      (div_le_div₀ (by positivity) hnum_le (by norm_num) hbc_ge).trans_eq (by ring)
    refine hdiv_le.trans ?_
    rw [← hadd32, show (16 * C₂ + 2 * ‖γ‖ ^ 2) * M ^ 2 *
        ((log x) ^ (-(3 / 4 : ℝ)) * (log x) ^ (-(3 / 4 : ℝ))) =
        ((16 * C₂ + 2 * ‖γ‖ ^ 2) * M ^ 2 * (log x) ^ (-(3 / 4 : ℝ))) *
          (log x) ^ (-(3 / 4 : ℝ)) by ring]
    gcongr
  have hz_ne := hne z hz_pos; have hz'_ne := hne z' hz'_pos; have hzz'_ne := hne (z + z') hzz'_pos
  have hratio_eq : localZetaRatio x A k t t' = ((1 / log (RParam x A k) : ℝ) : ℂ) *
      (((1 + Complex.I * (t : ℂ)) * (1 + Complex.I * (t' : ℂ))) /
        (2 + Complex.I * ((t : ℂ) + (t' : ℂ)))) * (a / (b * c)) := by
    rw [localZetaRatio_def]
    change riemannZeta (1 + z + z') / (riemannZeta (1 + z) * riemannZeta (1 + z')) = _
    rw [riemannZeta_eq_inv_sub_mul (fun h ↦ hzz'_ne (by linear_combination h)),
      riemannZeta_eq_inv_sub_mul (fun h ↦ hz_ne (by linear_combination h)),
      riemannZeta_eq_inv_sub_mul (fun h ↦ hz'_ne (by linear_combination h)),
      show 1 + z + z' - 1 = z + z' by ring, add_sub_cancel_left, add_sub_cancel_left]
    have hLk_ne : (log (RParam x A k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLk_pos.ne'
    have h2it_ne : (2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hsum_z : z + z' = (2 + Complex.I * ((t : ℂ) + (t' : ℂ))) / (log (RParam x A k) : ℂ) := by
      dsimp only [z, z']; rw [complexShift_def, complexShift_def]; ring
    have hzz_id : z * z' / (z + z') = ((1 / log (RParam x A k) : ℝ) : ℂ) *
        (((1 + Complex.I * (t : ℂ)) * (1 + Complex.I * (t' : ℂ))) /
          (2 + Complex.I * ((t : ℂ) + (t' : ℂ)))) := by
      rw [hsum_z]; dsimp only [z, z']; rw [complexShift_def, complexShift_def]
      push_cast; field_simp [hLk_ne, h2it_ne]
    rw [← hzz_id]; dsimp only [a, b, c]; field_simp [hz_ne, hz'_ne, hzz'_ne]
  have hR_err : ‖tinyPrimeFactor x A k t t' * (a / (b * c)) - 1‖ ≤
      (log x) ^ (-(3 / 4 : ℝ)) := by
    rw [show tinyPrimeFactor x A k t t' * (a / (b * c)) - 1 =
      (tinyPrimeFactor x A k t t' - 1) * (a / (b * c) - 1) +
        (tinyPrimeFactor x A k t t' - 1) + (a / (b * c) - 1) by ring]
    have h1 := norm_add_le ((tinyPrimeFactor x A k t t' - 1) * (a / (b * c) - 1) +
      (tinyPrimeFactor x A k t t' - 1)) (a / (b * c) - 1)
    have h2 := norm_add_le ((tinyPrimeFactor x A k t t' - 1) * (a / (b * c) - 1))
      (tinyPrimeFactor x A k t t' - 1); rw [norm_mul] at h2
    have hprod_le :=
      mul_le_mul (htiny_sub.trans (by linarith)) hzeta_err (norm_nonneg _) zero_le_one
    linarith [rpow_nonneg hL0.le (-(3 / 4 : ℝ))]
  have hprod_eq : localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' =
      ((1 / log (RParam x A k) : ℝ) : ℂ) *
        (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
          ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))) *
        (tinyPrimeFactor x A k t t' * (a / (b * c))) := by
    rw [hratio_eq]; ring
  refine ⟨hLk_pos, ?_⟩
  rw [hprod_eq, ← mul_sub_one, norm_mul, norm_mul, Complex.norm_real, norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hR_err (by positivity)

/-- Uniform multiplicative approximation of `localZetaRatio * tinyPrimeFactor` on the main box
`|t|, |t'| ≤ (log x) ^ (1 / 5)` for `k ∈ [1, K(x)]` and fixed `A ≥ 0`, with relative error at most
`(log x) ^ (-(7 / 10 : ℝ))`. -/
theorem eventually_localZetaRatio_mul_tinyPrimeFactor_box_approx {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t t' : ℝ,
      |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) → |t'| ≤ (Real.log x) ^ (1 / 5 : ℝ) →
      ‖localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
        ((1 / Real.log (RParam x A k) : ℝ) : ℂ) *
          (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
            ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))‖ ≤
        (Real.log x) ^ (-(7 / 10 : ℝ)) *
          ((1 / Real.log (RParam x A k)) *
            ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
              ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖) := by
  filter_upwards [eventually_box_ratio_factor_approx hA] with x ⟨hL1, hbox⟩ k hk t t' ht ht'
  obtain ⟨hLk_pos, hbd⟩ := hbox k hk t t' ht ht'
  have hpow_le : (log x) ^ (-(3 / 4 : ℝ)) ≤ (log x) ^ (-(7 / 10 : ℝ)) :=
    rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  exact (hbd.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))).trans_eq (by ring)

/-- Uniform multiplicative approximation of `(W / φ(W)) * localZetaRatio * tinyPrimeFactor` on the
main box `|t|, |t'| ≤ (log x) ^ (1 / 5)` for `k ∈ [1, K(x)]` and fixed `A ≥ 0`, matching
`\eqref{eq:sieve-one-dimensional}` before multiplying by the Fourier weights. -/
theorem eventually_totientRatio_zeta_tinyPrime_box_approx {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t t' : ℝ,
      |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) → |t'| ≤ (Real.log x) ^ (1 / 5 : ℝ) →
      ‖((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) *
          localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
        (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) : ℂ) *
          (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
            ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))‖ ≤
        (Real.log x) ^ (-(7 / 10 : ℝ)) *
          (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
            ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
              ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖) := by
  filter_upwards [eventually_localZetaRatio_mul_tinyPrimeFactor_box_approx hA] with
    x hbox k hk t t' ht ht'
  let M_W : ℝ := (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)
  have hM_W_nn : 0 ≤ M_W := by dsimp only [M_W]; positivity
  rw [show ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) *
        localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
      (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) : ℂ) *
        (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
          ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))) =
      (M_W : ℂ) * (localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
        ((1 / Real.log (RParam x A k) : ℝ) : ℂ) *
          (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
            ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))) by dsimp only [M_W]; push_cast; ring,
    norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hM_W_nn]
  exact (mul_le_mul_of_nonneg_left (hbox k hk t t' ht ht') hM_W_nn).trans_eq
    (by dsimp only [M_W]; ring)

/-- Uniform asymptotic approximation of `coordKernel` by `gevreySieveKernel` on the main box
`|t|, |t'| ≤ (log x) ^ (1 / 5)` for `k ∈ [1, K(x)]` and fixed `A ≥ 0`. -/
theorem eventually_norm_coordKernel_box_approx {A : ℝ} (hA : 0 ≤ A) :
    ∃ C_R > 0, ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t t' : ℝ,
      |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) → |t'| ≤ (Real.log x) ^ (1 / 5 : ℝ) →
        ‖coordKernel x A k t t' -
          (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) :
              ℂ) *
            gevreySieveKernel t t'‖ ≤
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
            ‖gevreySieveKernel t t'‖ * (C_R * (Real.log x) ^ (-(3 / 4 : ℝ))) := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_box_ratio_factor_approx hA] with x ⟨_, hbox⟩ k hk t t' ht ht'
  obtain ⟨_, hbd⟩ := hbox k hk t t' ht ht'
  let M_W : ℝ := (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)
  let F : ℝ := gevreyAutoconvFourier t * gevreyAutoconvFourier t'
  have hM_W_nn : 0 ≤ M_W := by dsimp only [M_W]; positivity
  have hF_nn : 0 ≤ F :=
    mul_nonneg (gevreyAutoconvFourier_nonneg t) (gevreyAutoconvFourier_nonneg t')
  have hgev_norm : ‖gevreySieveKernel t t'‖ =
      ‖((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
        ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ)))‖ * F := by
    rw [gevreySieveKernel_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_eq_abs, norm_eq_abs, abs_of_nonneg (gevreyAutoconvFourier_nonneg t),
      abs_of_nonneg (gevreyAutoconvFourier_nonneg t')]
    dsimp only [F]; ring
  rw [show coordKernel x A k t t' -
      (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) : ℂ) *
        gevreySieveKernel t t' =
      ((M_W * F : ℝ) : ℂ) * (localZetaRatio x A k t t' * tinyPrimeFactor x A k t t' -
        ((1 / Real.log (RParam x A k) : ℝ) : ℂ) *
          (((1 : ℂ) + Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t' : ℂ)) /
            ((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))))) by
      rw [coordKernel_def, gevreySieveKernel_def]; dsimp only [M_W, F]; push_cast; ring,
    norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (mul_nonneg hM_W_nn hF_nn)]
  exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg hM_W_nn hF_nn)).trans_eq
    (by rw [hgev_norm]; dsimp only [M_W]; ring)

end BoxApprox

end Papers.arxiv_2604_15042
