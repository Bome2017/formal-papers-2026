module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.HeatKernel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Heat Kernel Fourier Expansion, Smoothness, Heat Equation, and Log-Hessian for `arXiv:2608.21053`

Poisson-summation Fourier expansion `\eqref{eq:heat-Fourier}`, normalization `∫_E k_t dA_E = 1`,
exponential convergence `k_t → 1`, joint `C^∞` smoothness, the heat equation
`\eqref{eq:heat-equation}`, the lattice probability weights `P_λ`, the logarithmic gradient
identity `\eqref{eq:heat-log-gradient-exact}`, and the lower bound `\cref{lem:heat-fiber}` (2)
`\eqref{eq:log-heat}`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§3.1–3.2:
  `\eqref{eq:heat-Fourier}`, `\eqref{eq:heat-equation}`, `\eqref{eq:heat-log-gradient-exact}`,
  `\cref{lem:heat-fiber}` (2) `\eqref{eq:log-heat}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

/-! ### 1. Polynomial-Weighted Summability and Fourier Expansion -/

private lemma abs_re_ellipticChar_le_one (p q : ℤ) (w : EllipticFiber) :
    |(ellipticChar p q w).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_ellipticChar p q w)

private lemma summable_nat_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  refine (summable_pow_mul_geometric_of_norm_lt_one k hr).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hexp : Real.exp (-c * (n : ℝ) ^ 2) ≤ (Real.exp (-c)) ^ n := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp (pow_nonneg (Nat.cast_nonneg n) k)

private lemma summable_int_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * Real.exp (-c * (m : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa [abs_of_nonneg] using summable_nat_pow_mul_exp_neg_sq hc k,
    by simpa [abs_neg, abs_of_nonneg] using summable_nat_pow_mul_exp_neg_sq hc k⟩

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) h k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        gcongr; rcases le_total a b with h1 | h1 <;> simp [h1, pow_nonneg ha, pow_nonneg hb]

private lemma summable_int_prod_pow_mul_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    Summable fun mn : ℤ × ℤ ↦
      (|(mn.1 : ℝ)| + C * |(mn.2 : ℝ)|) ^ k *
        Real.exp (-a * (mn.1 : ℝ) ^ 2 - b * (mn.2 : ℝ) ^ 2) := by
  have h1 := summable_int_abs_pow_mul_exp_neg_sq ha k
  have h2 := summable_int_abs_pow_mul_exp_neg_sq hb k
  have h10 := summable_int_abs_pow_mul_exp_neg_sq ha 0
  have h20 := summable_int_abs_pow_mul_exp_neg_sq hb 0
  simp only [pow_zero, one_mul] at h10 h20
  have hsum := ((h1.mul_of_nonneg h20 (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)).add
    ((h10.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)).mul_left
      (C ^ k))).mul_left ((2 : ℝ) ^ k)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨m, n⟩ ↦ ?_
  have hpow := (pow_add_le_two_pow_mul (abs_nonneg (m : ℝ))
    (mul_nonneg hC (abs_nonneg (n : ℝ))) k).trans_eq (by rw [mul_pow])
  have hexp : Real.exp (-a * (m : ℝ) ^ 2 - b * (n : ℝ) ^ 2) =
      Real.exp (-a * (m : ℝ) ^ 2) * Real.exp (-b * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)

private lemma norm_nuCoeff_le_abs_add_abs (p q : ℤ) :
    ‖nuCoeff p q‖ ≤ |(p : ℝ)| + |(q : ℝ)| := by
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hsq : ‖nuCoeff p q‖ ^ 2 ≤ (|(p : ℝ)| + |(q : ℝ)|) ^ 2 := by
    rw [norm_nuCoeff_sq]
    have hq : (q : ℝ) ^ 2 / (4 * Real.pi ^ 2) ≤ (q : ℝ) ^ 2 := div_le_self (sq_nonneg _) hpi
    have hp : (p : ℝ) ^ 2 = |(p : ℝ)| ^ 2 := (sq_abs _).symm
    have hq' : (q : ℝ) ^ 2 = |(q : ℝ)| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Arbitrary polynomial-weighted summability of Fourier modes on `EllipticFiber`. -/
theorem summable_norm_nuCoeff_pow_mul_exp {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    Summable fun pq : ℤ × ℤ ↦
      ‖nuCoeff pq.1 pq.2‖ ^ k * Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t₀) := by
  have hsum := summable_int_prod_pow_mul_exp (by positivity : 0 < Real.pi ^ 2 * t₀)
    (by positivity : 0 < t₀ / 4) 1 zero_le_one k
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨p, q⟩ ↦ ?_
  have hexp : Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t₀) =
      Real.exp (-(Real.pi ^ 2 * t₀) * (p : ℝ) ^ 2 - (t₀ / 4) * (q : ℝ) ^ 2) := by
    rw [norm_nuCoeff_sq]; congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_nuCoeff_le_abs_add_abs p q) k
  rw [hexp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- Summability of the Fourier coefficients of `heatKernel t` for `0 < t`. -/
theorem summable_heatKernel_fourier_coeffs {t : ℝ} (ht : 0 < t) :
    Summable fun pq : ℤ × ℤ ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) := by
  simpa using summable_norm_nuCoeff_pow_mul_exp ht 0

private lemma poisson_theta_re {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ((∑' m : ℤ, Real.exp (- (x - m) ^ 2 / t) : ℝ) : ℂ) =
      (Real.sqrt (Real.pi * t) : ℂ) *
        ∑' p : ℤ,
          Complex.exp (-Real.pi ^ 2 * (p : ℂ) ^ 2 * t + 2 * Real.pi * Complex.I * p * x) := by
  have ha : (0 : ℝ) < ((Real.pi * t : ℝ) : ℂ).re := mul_pos Real.pi_pos ht
  have hps := Complex.tsum_exp_neg_quadratic ha (Complex.I * (x : ℂ))
  have hlhs : (∑' p : ℤ, Complex.exp (-Real.pi * ((Real.pi * t : ℝ) : ℂ) * (p : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (x : ℂ)) * (p : ℂ))) =
      ∑' p : ℤ, Complex.exp
        (-Real.pi ^ 2 * (p : ℂ) ^ 2 * t + 2 * Real.pi * Complex.I * p * x) := by
    congr 1 with p; push_cast; ring_nf
  have hrhs : (∑' m : ℤ, Complex.exp (-Real.pi / ((Real.pi * t : ℝ) : ℂ) *
        ((m : ℂ) + Complex.I * (Complex.I * (x : ℂ))) ^ 2)) =
      ((∑' m : ℤ, Real.exp (- (x - m) ^ 2 / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1 with m; rw [Complex.ofReal_exp]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]; push_cast; field_simp; ring
  have hcpow : (((Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt (Real.pi * t) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (mul_pos Real.pi_pos ht).le, Real.sqrt_eq_rpow]
  rw [hlhs, hrhs, hcpow] at hps
  have hsq_ne : (Real.sqrt (Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  rw [hps, ← mul_assoc, mul_one_div_cancel hsq_ne, one_mul]

private lemma poisson_theta_im {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ((∑' n : ℤ, Real.exp (- (y - 2 * Real.pi * n) ^ 2 / t) : ℝ) : ℂ) =
      ((Real.sqrt t / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∑' q : ℤ, Complex.exp (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * y) := by
  have ha : (0 : ℝ) < ((t / (4 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hps := Complex.tsum_exp_neg_quadratic ha (Complex.I * ((y / (2 * Real.pi) : ℝ) : ℂ))
  have hlhs : (∑' q : ℤ, Complex.exp (-Real.pi * ((t / (4 * Real.pi) : ℝ) : ℂ) * (q : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * ((y / (2 * Real.pi) : ℝ) : ℂ)) * (q : ℂ))) =
      ∑' q : ℤ, Complex.exp (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * y) := by
    congr 1 with q
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp
  have hrhs : (∑' n : ℤ, Complex.exp (-Real.pi / ((t / (4 * Real.pi) : ℝ) : ℂ) *
        ((n : ℂ) + Complex.I * (Complex.I * ((y / (2 * Real.pi) : ℝ) : ℂ))) ^ 2)) =
      ((∑' n : ℤ, Real.exp (- (y - 2 * Real.pi * n) ^ 2 / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1 with n; rw [Complex.ofReal_exp]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast; field_simp; ring
  have hcpow : (((t / (4 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt t / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ t / (4 * Real.pi)), ← Real.sqrt_eq_rpow,
      Real.sqrt_div ht.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hlhs, hrhs, hcpow] at hps
  have hsq_ne : ((Real.sqrt t / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hps, ← mul_assoc, mul_one_div_cancel hsq_ne, one_mul]

/-- Complex Fourier expansion `\eqref{eq:heat-Fourier}` of `heatKernelLift t z` for `0 < t`. -/
theorem heatKernelLift_complex_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (heatKernelLift t z : ℂ) =
      ∑' pq : ℤ × ℤ,
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) : ℂ) *
          ellipticCharLift pq.1 pq.2 z := by
  have hfac := congrArg Complex.ofReal (heatKernelLift_factor ht z)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hfac
  rw [poisson_theta_re ht z.re, poisson_theta_im ht z.im] at hfac
  have hcoeff : ((2 : ℝ) / t) * Real.sqrt (Real.pi * t) *
      (Real.sqrt t / (2 * Real.sqrt Real.pi)) = 1 := by
    rw [Real.sqrt_mul Real.pi_pos.le t]
    have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have ht0 : t ≠ 0 := ht.ne'
    calc ((2 : ℝ) / t) * (Real.sqrt Real.pi * Real.sqrt t) *
          (Real.sqrt t / (2 * Real.sqrt Real.pi))
        = (2 * Real.sqrt Real.pi) / (2 * Real.sqrt Real.pi) *
            ((Real.sqrt t * Real.sqrt t) / t) := by ring
      _ = 1 := by rw [div_self (by positivity), hsqt, div_self ht0, mul_one]
  have hcoeffC : ((2 : ℂ) / (t : ℂ)) * (Real.sqrt (Real.pi * t) : ℂ) *
      ((Real.sqrt t / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) = 1 := by exact_mod_cast hcoeff
  have h1 : Summable fun p : ℤ ↦
      ‖Complex.exp (-Real.pi ^ 2 * (p : ℂ) ^ 2 * t + 2 * Real.pi * Complex.I * p * z.re)‖ := by
    refine (summable_int_abs_pow_mul_exp_neg_sq (c := Real.pi ^ 2 * t)
      (by positivity) 0).congr fun p ↦ ?_
    rw [Complex.norm_exp, pow_zero, one_mul]; congr 1
    simp [sq, Complex.mul_re, Complex.mul_im]; ring
  have h2 : Summable fun q : ℤ ↦
      ‖Complex.exp (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * z.im)‖ := by
    refine (summable_int_abs_pow_mul_exp_neg_sq (c := t / 4) (by positivity) 0).congr fun q ↦ ?_
    rw [Complex.norm_exp, pow_zero, one_mul]; congr 1
    have hre : (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * z.im).re =
        -(t / 4) * (q : ℝ) ^ 2 := by
      have : -((t : ℂ) * (q : ℂ) ^ 2 / 4) =
          ((-((t / 4) * (q : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.add_re, Complex.ofReal_re]; simp
    rw [hre]
  have hmul : (heatKernelLift t z : ℂ) =
      (∑' p : ℤ, Complex.exp (-Real.pi ^ 2 * (p : ℂ) ^ 2 * t +
          2 * Real.pi * Complex.I * p * z.re)) *
        (∑' q : ℤ, Complex.exp (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * z.im)) := by
    rw [hfac]; linear_combination
      (∑' p : ℤ, Complex.exp (-Real.pi ^ 2 * (p : ℂ) ^ 2 * t +
          2 * Real.pi * Complex.I * p * z.re)) *
      (∑' q : ℤ, Complex.exp (-((t : ℂ) * (q : ℂ) ^ 2 / 4) + Complex.I * q * z.im)) * hcoeffC
  rw [hmul, tsum_mul_tsum_of_summable_norm h1 h2]
  congr 1 with ⟨p, q⟩
  rw [← Complex.exp_add, ellipticCharLift_def, Complex.ofReal_exp, ← Complex.exp_add,
    norm_nuCoeff_sq]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; ring

/-- Real Fourier expansion `\eqref{eq:heat-Fourier}` of `heatKernelLift t z` for `0 < t`. -/
theorem heatKernelLift_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (z : ℂ) :
    heatKernelLift t z =
      ∑' pq : ℤ × ℤ,
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
          (ellipticCharLift pq.1 pq.2 z).re := by
  have hsum : Summable fun pq : ℤ × ℤ ↦
      (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) : ℂ) *
        ellipticCharLift pq.1 pq.2 z := by
    refine Summable.of_norm_bounded (summable_heatKernel_fourier_coeffs ht) fun pq ↦ ?_
    have hn : ‖ellipticCharLift pq.1 pq.2 z‖ = 1 := by
      simpa [ellipticChar_ellipticProj] using norm_ellipticChar pq.1 pq.2 (ellipticProj z)
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre := congrArg Complex.re (heatKernelLift_complex_eq_tsum_fourier ht z)
  rw [Complex.ofReal_re, Complex.re_tsum hsum] at hre
  rw [hre]; congr 1 with pq; rw [Complex.re_ofReal_mul]

/-- Complex Fourier expansion `\eqref{eq:heat-Fourier}` of `heatKernel t w` on `EllipticFiber`. -/
theorem heatKernel_complex_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    (heatKernel t w : ℂ) =
      ∑' pq : ℤ × ℤ,
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) : ℂ) *
          ellipticChar pq.1 pq.2 w := by
  induction w using Quotient.inductionOn with | h z =>
  simp only [heatKernel_ellipticProj, ellipticChar_ellipticProj]
  exact heatKernelLift_complex_eq_tsum_fourier ht z

/-- Real Fourier expansion `\eqref{eq:heat-Fourier}` of `heatKernel t w` on `EllipticFiber`. -/
theorem heatKernel_eq_tsum_fourier {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    heatKernel t w =
      ∑' pq : ℤ × ℤ,
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
          (ellipticChar pq.1 pq.2 w).re := by
  induction w using Quotient.inductionOn with | h z =>
  simp only [heatKernel_ellipticProj, ellipticChar_ellipticProj]
  exact heatKernelLift_eq_tsum_fourier ht z

/-- Fourier coefficients of `heatKernel t` for `0 < t`. -/
theorem fiberFourierCoeff_heatKernel {t : ℝ} (ht : 0 < t) (p q : ℤ) :
    fiberFourierCoeff (fun w ↦ (heatKernel t w : ℂ)) p q =
      (Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) : ℂ) := by
  let e := ellipticFiberDiffeomorphUnitTorus.symm
  let c : ℤ × ℤ → ℂ := fun pq ↦ (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) : ℂ)
  have hc : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ :=
    (summable_heatKernel_fourier_coeffs ht).congr fun pq ↦ by
      dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hterm (u : EllipticFiber) : Summable fun pq : ℤ × ℤ ↦ c pq * ellipticChar pq.1 pq.2 u :=
    Summable.of_norm_bounded hc fun pq ↦ by rw [norm_mul, norm_ellipticChar, mul_one]
  rw [fiberFourierCoeff_def, fiberIntegral_eq_integral_unitTorus]
  have hfun : (fun u : UnitAddCircle × UnitAddCircle ↦
      (heatKernel t (e u) : ℂ) * star (ellipticChar p q (e u))) =
      fun u ↦ ∑' pq : ℤ × ℤ, (c pq * ellipticChar pq.1 pq.2 (e u)) *
        star (ellipticChar p q (e u)) := by
    ext u; rw [heatKernel_complex_eq_tsum_fourier ht, ← (hterm (e u)).tsum_mul_right]
  rw [hfun]
  have hsw :
      ∫ u : UnitAddCircle × UnitAddCircle,
          ∑' pq : ℤ × ℤ, (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) =
        ∑' pq : ℤ × ℤ, ∫ u : UnitAddCircle × UnitAddCircle,
          (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    refine MeasureTheory.integral_tsum (fun pq ↦ ?_) ?_
    · exact (((continuous_const (y := c pq)).mul (continuous_ellipticChar _ _)).mul
        (continuous_ellipticChar _ _).star |>.comp e.continuous).aestronglyMeasurable
    · have hle (pq : ℤ × ℤ) :
          ∫⁻ u : UnitAddCircle × UnitAddCircle,
            ‖(c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))‖ₑ
            ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) = ENNReal.ofReal ‖c pq‖ := by
        have hconst : (fun u : UnitAddCircle × UnitAddCircle ↦
            ‖(c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))‖ₑ) =
            fun _ ↦ ENNReal.ofReal ‖c pq‖ := by
          ext u; rw [← ofReal_norm, norm_mul, norm_mul, norm_star, norm_ellipticChar,
            norm_ellipticChar, mul_one, mul_one]
        rw [hconst, lintegral_const, measure_univ, mul_one]
      simp_rw [hle, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc]
      exact ENNReal.ofReal_ne_top
  rw [hsw]
  have hterm_int (pq : ℤ × ℤ) :
      ∫ u : UnitAddCircle × UnitAddCircle,
        (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) =
      if pq = (p, q) then c (p, q) else 0 := by
    have hmul : (fun u : UnitAddCircle × UnitAddCircle ↦
        (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))) =
        fun u ↦ c pq * (ellipticChar pq.1 pq.2 (e u) * star (ellipticChar p q (e u))) := by
      ext u; ring
    rw [hmul, integral_const_mul, ← fiberIntegral_eq_integral_unitTorus
        (fun w ↦ ellipticChar pq.1 pq.2 w * star (ellipticChar p q w)),
      fiberIntegral_ellipticChar_mul_star]
    split_ifs with hpq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq; simp
    · simp
  simp_rw [hterm_int, tsum_ite_eq]; rfl

/-- Normalization of the elliptic fiber heat kernel: `∫_E k_t dA_E = 1` for all `0 < t`. -/
theorem fiberIntegral_heatKernel {t : ℝ} (ht : 0 < t) :
    fiberIntegral (heatKernel t) = 1 := by
  apply Complex.ofReal_injective
  have hfc := fiberFourierCoeff_heatKernel ht 0 0
  have h00 : nuCoeff 0 0 = 0 := by simp [nuCoeff_def]
  rw [h00, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero,
    Complex.ofReal_one, fiberFourierCoeff_def] at hfc
  have heq : (fun w : EllipticFiber ↦ (heatKernel t w : ℂ) * star (ellipticChar 0 0 w)) =
      fun w ↦ (heatKernel t w : ℂ) := by ext w; simp [ellipticChar_zero]
  rw [heq, fiberIntegral_def] at hfc
  rw [fiberIntegral_def, Complex.ofReal_one, ← hfc]
  exact (integral_ofReal (𝕜 := ℂ)).symm

/-- Exponential convergence `k_t → 1` on `EllipticFiber` for `t ≥ 1`. -/
theorem exists_heatKernel_sub_one_le_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ w : EllipticFiber,
      |heatKernel t w - 1| ≤ C * Real.exp (-t / 4) := by
  let S₀ : ℝ := ∑' pq : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2)
  have hS₀_sum : Summable fun pq : ℤ × ℤ ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) := by
    simpa using summable_heatKernel_fourier_coeffs one_pos
  have hS₀_pos : 0 < S₀ :=
    hS₀_sum.tsum_pos (fun _ ↦ (Real.exp_pos _).le) (0, 0) (Real.exp_pos _)
  refine ⟨Real.exp (1 / 4) * S₀, mul_pos (Real.exp_pos _) hS₀_pos, fun {t} ht w ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  rw [heatKernel_eq_tsum_fourier htpos w]
  let term : ℤ × ℤ → ℝ := fun pq ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) * (ellipticChar pq.1 pq.2 w).re
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded (summable_heatKernel_fourier_coeffs htpos) fun pq ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_ellipticChar_le_one _ _ w)
  let unit0 : ℤ × ℤ → ℝ := fun pq ↦ if pq = (0, 0) then 1 else 0
  have hunit_sum : Summable unit0 :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun pq hpq ↦ by
      simp only [unit0, Finset.mem_singleton] at hpq ⊢
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hpq
  have hsub_eq : (∑' pq : ℤ × ℤ, term pq) - 1 = ∑' pq : ℤ × ℤ, (term pq - unit0 pq) := by
    conv_lhs => rhs; rw [(tsum_ite_eq ((0, 0) : ℤ × ℤ) (fun _ ↦ (1 : ℝ))).symm]
    exact (hterm_sum.tsum_sub hunit_sum).symm
  have hbound : Summable fun pq : ℤ × ℤ ↦
      Real.exp (-t / 4) * Real.exp (1 / 4) *
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) :=
    (hS₀_sum.mul_left (Real.exp (-t / 4) * Real.exp (1 / 4))).congr fun pq ↦ by ring
  have hle (pq : ℤ × ℤ) :
      ‖term pq - unit0 pq‖ ≤
        Real.exp (-t / 4) * Real.exp (1 / 4) *
          Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) := by
    by_cases hpq : pq = (0, 0)
    · subst hpq
      have h00 : term (0, 0) = 1 := by simp [term, ellipticChar_zero]
      simp only [unit0, h00, ↓reduceIte, sub_self, norm_zero]
      positivity
    · simp only [unit0, hpq, ↓reduceIte, sub_zero, term, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hgap := quarter_le_pi_sq_mul_norm_nuCoeff_sq hpq
      have hexp : Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) ≤
          Real.exp (-t / 4) * Real.exp (1 / 4) *
            Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (abs_re_ellipticChar_le_one _ _ w)).trans hexp
  calc |∑' pq : ℤ × ℤ, term pq - 1|
      = ‖∑' pq : ℤ × ℤ, (term pq - unit0 pq)‖ := by rw [hsub_eq, Real.norm_eq_abs]
    _ ≤ ∑' pq : ℤ × ℤ, ‖term pq - unit0 pq‖ :=
        norm_tsum_le_tsum_norm (hterm_sum.sub hunit_sum).norm
    _ ≤ ∑' pq : ℤ × ℤ, Real.exp (-t / 4) * Real.exp (1 / 4) *
          Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) :=
        Summable.tsum_le_tsum hle (hterm_sum.sub hunit_sum).norm hbound
    _ = Real.exp (1 / 4) * S₀ * Real.exp (-t / 4) := by
        rw [tsum_mul_left]; dsimp only [S₀]; ring

/-! ### 2. Joint `C^∞` Smoothness and the Heat Equation `\eqref{eq:heat-equation}` -/

private def timeBump (t₀ r : ℝ) : ℝ :=
  Real.smoothTransition ((r - t₀ / 4) / (t₀ / 4)) *
    (1 - Real.smoothTransition ((r - 2 * t₀) / t₀))

private def timeClamp (t₀ r : ℝ) : ℝ :=
  t₀ + (r - t₀) * timeBump t₀ r

private lemma contDiff_timeClamp (t₀ : ℝ) : ContDiff ℝ ∞ (timeClamp t₀) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ ↦ Real.smoothTransition ((r - t₀ / 4) / (t₀ / 4))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ ↦ 1 - Real.smoothTransition ((r - 2 * t₀) / t₀)) :=
    contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul (h1.mul h2))

private lemma timeClamp_eq_self {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr1 : t₀ / 2 ≤ r) (hr2 : r ≤ 2 * t₀) :
    timeClamp t₀ r = r := by
  have h1 : 1 ≤ (r - t₀ / 4) / (t₀ / 4) := (one_le_div (by positivity)).mpr (by linarith)
  have h2 : (r - 2 * t₀) / t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht₀.le
  simp [timeClamp, timeBump, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos h2]

private lemma timeClamp_eq_const_left {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : r ≤ t₀ / 4) :
    timeClamp t₀ r = t₀ := by
  have h1 : (r - t₀ / 4) / (t₀ / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [timeClamp, timeBump, Real.smoothTransition.zero_of_nonpos h1]

private lemma timeClamp_eq_const_right {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : 3 * t₀ ≤ r) :
    timeClamp t₀ r = t₀ := by
  have h2 : 1 ≤ (r - 2 * t₀) / t₀ := (one_le_div ht₀).mpr (by linarith)
  simp [timeClamp, timeBump, Real.smoothTransition.one_of_one_le h2]

private lemma quarter_le_timeClamp {t₀ r : ℝ} (ht₀ : 0 < t₀) :
    t₀ / 4 ≤ timeClamp t₀ r := by
  rcases le_or_gt r (t₀ / 4) with hr | hr
  · rw [timeClamp_eq_const_left ht₀ hr]; linarith
  · have hb0 : 0 ≤ timeBump t₀ r :=
      mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    have hb1 : timeBump t₀ r ≤ 1 :=
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (sub_le_self 1 (Real.smoothTransition.nonneg _))).trans
        (Real.smoothTransition.le_one _)
    dsimp only [timeClamp]
    nlinarith

private lemma exists_bound_iteratedFDeriv_timeClamp {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖iteratedFDeriv ℝ k (timeClamp t₀) r‖ ≤ M := by
  have hcont : Continuous fun r : ℝ ↦ ‖iteratedFDeriv ℝ k (timeClamp t₀) r‖ :=
    ((contDiff_timeClamp t₀).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := t₀ / 4) (b := 3 * t₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M₁ t₀, le_trans ht₀.le (le_max_right _ _), fun r ↦ ?_⟩
  by_cases hmem : r ∈ Set.Icc (t₀ / 4) (3 * t₀)
  · exact le_trans (by simpa using hM₁ r hmem) (le_max_left _ _)
  · have hev : timeClamp t₀ =ᶠ[𝓝 r] fun _ ↦ t₀ := by
      rcases lt_or_ge r (t₀ / 4) with hlt | hge
      · filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
        exact timeClamp_eq_const_left ht₀ hu.le
      · have hgt : 3 * t₀ < r := lt_of_not_ge fun hle ↦ hmem ⟨hge, hle⟩
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
        exact timeClamp_eq_const_right ht₀ hu.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const]
    by_cases hk : k = 0
    · subst hk; simp [abs_of_pos ht₀]
    · simp only [hk, ↓reduceIte, norm_zero]; exact le_trans ht₀.le (le_max_right _ _)

private lemma iteratedDeriv_exp_neg_mul (c : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (-c * x)) u = (-c) ^ k * Real.exp (-c * u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun x : ℝ ↦ Real.exp (-c * x)) =
      fun x ↦ (-c) ^ k * Real.exp (-c * x) from funext ih]
    have hd : HasDerivAt (fun x : ℝ ↦ (-c) ^ k * Real.exp (-c * x))
        ((-c) ^ k * (Real.exp (-c * u) * (-c))) u := by
      simpa [id_eq, mul_one] using (((hasDerivAt_id u).const_mul (-c)).exp).const_mul ((-c) ^ k)
    rw [hd.deriv]; ring

private lemma exists_bound_iteratedFDeriv_exp_timeClamp {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), 0 ≤ c → ∀ r : ℝ,
      ‖iteratedFDeriv ℝ k (fun s ↦ Real.exp (-c * timeClamp t₀ s)) r‖ ≤
        C * (1 + c) ^ k * Real.exp (-c * (t₀ / 4)) := by
  choose M hM0 hM using exists_bound_iteratedFDeriv_timeClamp ht₀
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), M i
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i := Finset.sum_nonneg fun i _ ↦ hM0 i
    linarith
  refine ⟨(k.factorial : ℝ) * D ^ k, by positivity, fun c hc r ↦ ?_⟩
  have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ)
    (g := fun u : ℝ ↦ Real.exp (-c * u)) (f := timeClamp t₀)
    ((contDiff_const.mul contDiff_id).exp) (contDiff_timeClamp t₀) (n := k) (by simp) r
    (C := (1 + c) ^ k * Real.exp (-c * (t₀ / 4))) (D := D) (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · simpa only [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hcomp
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_neg_mul,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hc,
      abs_of_pos (Real.exp_pos _)]
    have hpow : c ^ i ≤ (1 + c) ^ k :=
      (pow_le_pow_left₀ hc (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi)
    have hexp : Real.exp (-c * timeClamp t₀ r) ≤ Real.exp (-c * (t₀ / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith [quarter_le_timeClamp ht₀ (r := r)])
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  · have hMi : M i ≤ D := by
      have hle := Finset.single_le_sum (fun j _ ↦ hM0 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      linarith
    exact (hM i r).trans (hMi.trans (le_self_pow₀ hD1 (by omega)))

private def charPhaseCLM (p q : ℤ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I * p) • (Complex.ofRealCLM.comp Complex.reCLM) +
    (Complex.I * q) • (Complex.ofRealCLM.comp Complex.imCLM)

private lemma charPhaseCLM_apply (p q : ℤ) (z : ℂ) :
    charPhaseCLM p q z = 2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im := by
  simp [charPhaseCLM, smul_eq_mul, mul_assoc]

private lemma norm_charPhaseCLM_le (p q : ℤ) :
    ‖charPhaseCLM p q‖ ≤ 4 * Real.pi * ‖nuCoeff p q‖ := by
  have hp : |(p : ℝ)| ≤ ‖nuCoeff p q‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sq_abs, norm_nuCoeff_sq]; exact le_add_of_nonneg_right (by positivity)
  have hq : |(q : ℝ)| ≤ 2 * Real.pi * ‖nuCoeff p q‖ := by
    have hsq : (|(q : ℝ)| / (2 * Real.pi)) ^ 2 ≤ ‖nuCoeff p q‖ ^ 2 := by
      rw [div_pow, sq_abs, norm_nuCoeff_sq,
        show (q : ℝ) ^ 2 / (2 * Real.pi) ^ 2 = (q : ℝ) ^ 2 / (4 * Real.pi ^ 2) by ring]
      linarith [sq_nonneg (p : ℝ)]
    exact ((div_le_iff₀ Real.two_pi_pos).mp (le_of_sq_le_sq hsq (norm_nonneg _))).trans_eq
      (mul_comm _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [charPhaseCLM_apply]
  have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * p * z.re‖ ≤ 2 * Real.pi * |(p : ℝ)| * ‖z‖ := by
    have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z)
      (by positivity : 0 ≤ 2 * Real.pi * |(p : ℝ)|)
    simpa [Complex.norm_real, abs_of_pos Real.pi_pos, mul_assoc] using h
  have h2 : ‖Complex.I * q * z.im‖ ≤ |(q : ℝ)| * ‖z‖ := by
    simpa [Complex.norm_real, mul_assoc] using
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg (q : ℝ))
  calc ‖(2 : ℂ) * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im‖
      ≤ ‖(2 : ℂ) * Real.pi * Complex.I * p * z.re‖ + ‖Complex.I * q * z.im‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * |(p : ℝ)| * ‖z‖ + |(q : ℝ)| * ‖z‖ := add_le_add h1 h2
    _ ≤ 2 * Real.pi * ‖nuCoeff p q‖ * ‖z‖ + (2 * Real.pi * ‖nuCoeff p q‖) * ‖z‖ := by gcongr
    _ = 4 * Real.pi * ‖nuCoeff p q‖ * ‖z‖ := by ring

private def charDerivOp (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip L).comp (ContinuousLinearMap.mul ℝ ℂ)

private lemma charDerivOp_apply (L : ℂ →L[ℝ] ℂ) (w v : ℂ) :
    charDerivOp L w v = w * L v := rfl

private lemma norm_charDerivOp_le (L : ℂ →L[ℝ] ℂ) : ‖charDerivOp L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg w)) fun v ↦ ?_
  rw [charDerivOp_apply, norm_mul]
  calc ‖w‖ * ‖L v‖ ≤ ‖w‖ * (‖L‖ * ‖v‖) := by gcongr; exact L.le_opNorm v
    _ = ‖L‖ * ‖w‖ * ‖v‖ := by ring

private lemma fderiv_ellipticCharLift_eq (p q : ℤ) :
    fderiv ℝ (ellipticCharLift p q) = charDerivOp (charPhaseCLM p q) ∘ ellipticCharLift p q := by
  ext z v
  have hfn : ellipticCharLift p q = fun u ↦ Complex.exp (charPhaseCLM p q u) := by
    ext u; rw [ellipticCharLift_def, charPhaseCLM_apply]
  rw [hfn, Function.comp_apply, ((charPhaseCLM p q).hasFDerivAt.cexp).fderiv]
  simp [charDerivOp_apply, smul_eq_mul]

private lemma norm_iteratedFDeriv_ellipticCharLift_le (p q : ℤ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (ellipticCharLift p q) z‖ ≤ ‖charPhaseCLM p q‖ ^ k := by
  induction k generalizing z with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero]
    simpa [ellipticChar_ellipticProj] using (norm_ellipticChar p q (ellipticProj z)).le
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_ellipticCharLift_eq]
    have hcomp := (charDerivOp (charPhaseCLM p q)).norm_iteratedFDeriv_comp_left
      ((contDiff_ellipticCharLift p q).contDiffAt (x := z)) (n := k) (by simp)
    refine hcomp.trans ?_
    calc ‖charDerivOp (charPhaseCLM p q)‖ * ‖iteratedFDeriv ℝ k (ellipticCharLift p q) z‖
        ≤ ‖charPhaseCLM p q‖ * ‖charPhaseCLM p q‖ ^ k :=
          mul_le_mul (norm_charDerivOp_le _) (ih z) (norm_nonneg _) (norm_nonneg _)
      _ = ‖charPhaseCLM p q‖ ^ (k + 1) := by ring

private lemma norm_iteratedFDeriv_ellipticCharLift_re_le (p q : ℤ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun u ↦ (ellipticCharLift p q u).re) z‖ ≤
      (4 * Real.pi * ‖nuCoeff p q‖) ^ k := by
  have hfun : (fun u ↦ (ellipticCharLift p q u).re) = Complex.reCLM ∘ ellipticCharLift p q := rfl
  rw [hfun]
  have hcomp := Complex.reCLM.norm_iteratedFDeriv_comp_left
    ((contDiff_ellipticCharLift p q).contDiffAt (x := z)) (n := k) (by simp)
  have hre : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one fun w ↦ by
    simpa using Complex.abs_re_le_norm w
  calc ‖iteratedFDeriv ℝ k (Complex.reCLM ∘ ellipticCharLift p q) z‖
      ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ k (ellipticCharLift p q) z‖ := hcomp
    _ ≤ 1 * ‖charPhaseCLM p q‖ ^ k :=
        mul_le_mul hre (norm_iteratedFDeriv_ellipticCharLift_le p q k z)
          (norm_nonneg _) zero_le_one
    _ ≤ (4 * Real.pi * ‖nuCoeff p q‖) ^ k := by
        rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_charPhaseCLM_le p q) k

private lemma norm_iteratedFDeriv_comp_clm_le {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (hL : ∀ v : G, ‖L v‖ ≤ ‖v‖) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  calc ‖(iteratedFDeriv ℝ k f (L x)) (fun j ↦ L (m j))‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ j : Fin k, ‖L (m j)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ j : Fin k, ‖m j‖ := by gcongr with j; exact hL (m j)

private lemma pow_le_one_add_pow {r : ℝ} (hr0 : 0 ≤ r) {a m : ℕ} (ham : a ≤ m) :
    r ^ a ≤ 1 + r ^ m := by
  rcases le_or_gt r 1 with hr | hr
  · exact le_add_of_le_of_nonneg (pow_le_one₀ hr0 hr) (pow_nonneg hr0 m)
  · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hr.le ham)

private lemma one_add_sq_pow_mul_pow_le {r c : ℝ} (hr0 : 0 ≤ r) (hc0 : 0 ≤ c)
    {i k : ℕ} (hik : i ≤ k) :
    (1 + c * r ^ 2) ^ i * r ^ (k - i) ≤ 2 ^ i * (1 + c ^ i) * (1 + r ^ (2 * k)) := by
  have h1 : (1 + c * r ^ 2) ^ i ≤ 2 ^ i * (1 + c ^ i * r ^ (2 * i)) := by
    simpa [mul_pow, ← pow_mul] using
      pow_add_le_two_pow_mul zero_le_one (by positivity : 0 ≤ c * r ^ 2) i
  have h2 : (1 + c ^ i * r ^ (2 * i)) * r ^ (k - i) ≤ (1 + c ^ i) * (1 + r ^ (2 * k)) := by
    have ha := pow_le_one_add_pow hr0 (show k - i ≤ 2 * k by omega)
    have hb : r ^ (2 * i) * r ^ (k - i) ≤ 1 + r ^ (2 * k) := by
      rw [← pow_add]; exact pow_le_one_add_pow hr0 (by omega)
    calc (1 + c ^ i * r ^ (2 * i)) * r ^ (k - i)
        = r ^ (k - i) + c ^ i * (r ^ (2 * i) * r ^ (k - i)) := by ring
      _ ≤ (1 + r ^ (2 * k)) + c ^ i * (1 + r ^ (2 * k)) := by gcongr
      _ = (1 + c ^ i) * (1 + r ^ (2 * k)) := by ring
  calc (1 + c * r ^ 2) ^ i * r ^ (k - i)
      ≤ 2 ^ i * ((1 + c ^ i * r ^ (2 * i)) * r ^ (k - i)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 _)
    _ ≤ 2 ^ i * ((1 + c ^ i) * (1 + r ^ (2 * k))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Joint `C^∞` smoothness of `(t, z) ↦ heatKernelLift t z` on `(0, ∞) × ℂ`. -/
theorem contDiffOn_heatKernelLift :
    ContDiffOn ℝ ∞ (Function.uncurry heatKernelLift) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t, z⟩ ⟨ht, _⟩
  change 0 < t at ht
  let term : ℤ × ℤ → ℝ × ℂ → ℝ := fun pq x ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * timeClamp t x.1) *
      (ellipticCharLift pq.1 pq.2 x.2).re
  have ha (p q : ℤ) : ContDiff ℝ ∞ (fun x : ℝ × ℂ ↦
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * timeClamp t x.1)) :=
    (contDiff_const.mul ((contDiff_timeClamp t).comp contDiff_fst)).exp
  have hb (p q : ℤ) : ContDiff ℝ ∞ (fun x : ℝ × ℂ ↦ (ellipticCharLift p q x.2).re) :=
    Complex.reCLM.contDiff.comp ((contDiff_ellipticCharLift p q).comp contDiff_snd)
  have hterm_cd (pq : ℤ × ℤ) : ContDiff ℝ ∞ (term pq) := (ha pq.1 pq.2).mul (hb pq.1 pq.2)
  have hv_exists (k : ℕ) : ∃ v : ℤ × ℤ → ℝ, Summable v ∧
      ∀ (pq : ℤ × ℤ) (x : ℝ × ℂ), ‖iteratedFDeriv ℝ k (term pq) x‖ ≤ v pq := by
    choose Ck hCk0 hCk using fun i ↦ exists_bound_iteratedFDeriv_exp_timeClamp ht i
    let K : ℕ → ℝ := fun i ↦
      (k.choose i : ℝ) * Ck i * (4 * Real.pi) ^ (k - i) * (2 ^ i * (1 + Real.pi ^ (2 * i)))
    let M : ℝ := ∑ i ∈ Finset.range (k + 1), K i
    let v : ℤ × ℤ → ℝ := fun pq ↦
      M * (1 + ‖nuCoeff pq.1 pq.2‖ ^ (2 * k)) *
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * (t / 4))
    have hv_sum : Summable v :=
      (((summable_norm_nuCoeff_pow_mul_exp (by positivity : 0 < t / 4) 0).add
        (summable_norm_nuCoeff_pow_mul_exp (by positivity : 0 < t / 4) (2 * k))).mul_left M).congr
        fun pq ↦ by dsimp only [v]; simp only [pow_zero, one_mul]; ring
    refine ⟨v, hv_sum, fun ⟨p, q⟩ x ↦
      (norm_iteratedFDeriv_mul_le (ha p q) (hb p q) x (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_⟩
    have hfst (i : ℕ) :
        ‖iteratedFDeriv ℝ i (fun y : ℝ × ℂ ↦
            Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * timeClamp t y.1)) x‖ ≤
          Ck i * (1 + Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2) ^ i *
            Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) := by
      have ha1 := (contDiff_const (c := -Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2).mul
        (contDiff_timeClamp t)).exp
      have h1 := norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.fst ℝ ℝ ℂ)
        (fun y ↦ le_max_left ‖y.1‖ ‖y.2‖) ha1 i x
      have h2 := hCk i (Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2) (by positivity) x.1
      simp only [neg_mul] at h1 h2 ⊢; exact h1.trans h2
    have hsnd (i : ℕ) :
        ‖iteratedFDeriv ℝ (k - i) (fun y : ℝ × ℂ ↦ (ellipticCharLift p q y.2).re) x‖ ≤
          (4 * Real.pi * ‖nuCoeff p q‖) ^ (k - i) :=
      (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ ℂ)
        (fun y ↦ le_max_right ‖y.1‖ ‖y.2‖)
        (Complex.reCLM.contDiff.comp (contDiff_ellipticCharLift p q)) (k - i) x).trans
        (norm_iteratedFDeriv_ellipticCharLift_re_le p q (k - i) x.2)
    have hterm_le : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y : ℝ × ℂ ↦
              Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * timeClamp t y.1)) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun y : ℝ × ℂ ↦ (ellipticCharLift p q y.2).re) x‖ ≤
          K i * (1 + ‖nuCoeff p q‖ ^ (2 * k)) *
            Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) := fun i hi ↦ by
      have hprod := one_add_sq_pow_mul_pow_le (norm_nonneg (nuCoeff p q))
        (by positivity : 0 ≤ Real.pi ^ 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      calc (k.choose i : ℝ) * _ * _
          ≤ (k.choose i : ℝ) *
              (Ck i * (1 + Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2) ^ i *
                Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4))) *
              (4 * Real.pi * ‖nuCoeff p q‖) ^ (k - i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfst i) (Nat.cast_nonneg _))
              (hsnd i) (norm_nonneg _) (by have := hCk0 i; positivity)
        _ = (k.choose i : ℝ) * Ck i * (4 * Real.pi) ^ (k - i) *
              ((1 + Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2) ^ i * ‖nuCoeff p q‖ ^ (k - i)) *
              Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) := by rw [mul_pow]; ring
        _ ≤ (k.choose i : ℝ) * Ck i * (4 * Real.pi) ^ (k - i) *
              (2 ^ i * (1 + Real.pi ^ (2 * i)) * (1 + ‖nuCoeff p q‖ ^ (2 * k))) *
              Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hprod.trans_eq (by rw [← pow_mul]))
                (by have := hCk0 i; positivity)) (Real.exp_pos _).le
        _ = K i * (1 + ‖nuCoeff p q‖ ^ (2 * k)) *
              Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) := by dsimp only [K]; ring
    calc ∑ i ∈ Finset.range (k + 1), _
        ≤ ∑ i ∈ Finset.range (k + 1), K i * (1 + ‖nuCoeff p q‖ ^ (2 * k)) *
            Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (t / 4)) := Finset.sum_le_sum hterm_le
      _ = v (p, q) := by dsimp only [v, M]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  choose v hv_sum hv_le using hv_exists
  have hsum_cd := contDiff_tsum hterm_cd (fun k _ ↦ hv_sum k) fun k pq x _ ↦ hv_le k pq x
  have heq : Function.uncurry heatKernelLift =ᶠ[𝓝 (t, z)]
      fun x : ℝ × ℂ ↦ ∑' pq : ℤ × ℤ, term pq x := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
      (⟨⟨by linarith, by linarith⟩, trivial⟩ : (t, z) ∈ Set.Ioo (t / 2) (2 * t) ×ˢ Set.univ)]
      with x hx
    change heatKernelLift x.1 x.2 = ∑' pq : ℤ × ℤ, term pq x
    rw [heatKernelLift_eq_tsum_fourier (by linarith [hx.1.1]) x.2]
    congr 1 with pq; simp [term, timeClamp_eq_self ht hx.1.1.le hx.1.2.le]
  exact (hsum_cd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Smoothness of `heatKernelLift t : ℂ → ℝ` for fixed `0 < t`. -/
theorem contDiff_heatKernelLift {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (heatKernelLift t) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_heatKernelLift.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ ↦ ⟨ht, trivial⟩

/-- Joint `C^∞` smoothness of `(t, w) ↦ heatKernel t w` on `(0, ∞) × EllipticFiber`. -/
theorem contMDiffOn_heatKernel :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry heatKernel)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let q : ℝ × ℂ → ℝ × EllipticFiber := Prod.map id ellipticProj
  have hq_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ)
  intro ⟨t, w⟩ ⟨ht, _⟩
  induction w using Quotient.inductionOn with | h z =>
  have hloc := hq_loc (t, z)
  have hcd : ContDiffAt ℝ ∞ (Function.uncurry heatKernelLift) (t, z) :=
    contDiffOn_heatKernelLift.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry heatKernelLift ∘ hloc.localInverse) (t, ellipticProj z) := by
    have heq : hloc.localInverse (t, ellipticProj z) = (t, z) :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hcd' : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (Function.uncurry heatKernelLift)
        (hloc.localInverse (t, ellipticProj z)) := by rw [heq]; exact hcd.contMDiffAt
    exact hcd'.comp (t, ellipticProj z) hloc.contMDiffAt_localInverse
  have hev : Function.uncurry heatKernel =ᶠ[𝓝 (t, ellipticProj z)]
      Function.uncurry heatKernelLift ∘ hloc.localInverse := by
    filter_upwards [hloc.localInverse_eventuallyEq_right] with y hy
    have h1 : (hloc.localInverse y).1 = y.1 := congrArg Prod.fst hy
    have h2 : ellipticProj (hloc.localInverse y).2 = y.2 := congrArg Prod.snd hy
    change heatKernel y.1 y.2 = heatKernelLift (hloc.localInverse y).1 (hloc.localInverse y).2
    rw [← h1, ← h2, heatKernel_ellipticProj]
  exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- Smoothness of `heatKernel t : EllipticFiber → ℝ` for fixed `0 < t`. -/
theorem contMDiff_heatKernel {t : ℝ} (ht : 0 < t) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (heatKernel t) := by
  intro w
  have ht0 : t ∈ Set.Ioi (0 : ℝ) := ht
  exact (contMDiffOn_heatKernel.contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht0, trivial⟩)).comp w
    (contMDiffAt_const.prodMk contMDiffAt_id)

private lemma norm_iteratedFDeriv_fourierTerm_le (t : ℝ) (p q : ℤ) (k : ℕ) (u : ℂ) :
    ‖iteratedFDeriv ℝ k (fun v : ℂ ↦
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) *
          (ellipticCharLift p q v).re) u‖ ≤
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) *
        (4 * Real.pi * ‖nuCoeff p q‖) ^ k := by
  have hcd : ContDiffAt ℝ k (fun v : ℂ ↦ (ellipticCharLift p q v).re) u :=
    (Complex.reCLM.contDiff.comp (contDiff_ellipticCharLift p q)).contDiffAt.of_le (by simp)
  rw [show (fun v : ℂ ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) *
        (ellipticCharLift p q v).re) =
      (Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) : ℝ) •
        (fun v : ℂ ↦ (ellipticCharLift p q v).re) from rfl,
    iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_ellipticCharLift_re_le p q k u)
    (Real.exp_pos _).le

/-- The heat equation `\eqref{eq:heat-equation}`: `∂_t k_t = (k_t)_{w\bar w}` for `0 < t`. -/
theorem heat_equation_heatKernel {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    deriv (fun r ↦ heatKernel r w) t = fiberLaplacian (heatKernel t) w := by
  induction w using Quotient.inductionOn with | h z =>
  have ht2 : 0 < t / 2 := half_pos ht
  let g : ℤ × ℤ → ℝ → ℝ := fun pq r ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * r) * (ellipticCharLift pq.1 pq.2 z).re
  let g' : ℤ × ℤ → ℝ → ℝ := fun pq r ↦
    (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2) *
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * r) * (ellipticCharLift pq.1 pq.2 z).re
  let ug : ℤ × ℤ → ℝ := fun pq ↦
    Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 *
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * (t / 2))
  have hug : Summable ug :=
    ((summable_norm_nuCoeff_pow_mul_exp ht2 2).mul_left (Real.pi ^ 2)).congr fun pq ↦ by
      dsimp only [ug]; ring
  have hgd (pq : ℤ × ℤ) (r : ℝ) (_ : r ∈ Set.Ioi (t / 2)) :
      HasDerivAt (g pq) (g' pq r) r := by
    have h1 := (((hasDerivAt_id r).const_mul
      (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2)).exp).mul_const
      (ellipticCharLift pq.1 pq.2 z).re
    exact h1.congr_deriv (by dsimp only [g']; simp only [id_eq]; ring)
  have hg_le (pq : ℤ × ℤ) (r : ℝ) (hr : r ∈ Set.Ioi (t / 2)) : ‖g' pq r‖ ≤ ug pq := by
    have hre : |(ellipticCharLift pq.1 pq.2 z).re| ≤ 1 := by
      rw [← ellipticChar_ellipticProj]; exact abs_re_ellipticChar_le_one _ _ _
    have hnonpos : -Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 ≤ 0 := by
      rw [neg_mul, neg_nonpos]; positivity
    have habs : |-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2| =
        Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 := by
      rw [abs_of_nonpos hnonpos]; ring
    dsimp only [g', ug]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), habs]
    refine (mul_le_of_le_one_right (by positivity) hre).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Set.mem_Ioi.mp hr).le hnonpos))
      (by positivity)
  have hg0 : Summable fun pq : ℤ × ℤ ↦ g pq t :=
    Summable.of_norm_bounded (summable_heatKernel_fourier_coeffs ht) fun pq ↦ by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        ← ellipticChar_ellipticProj]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_ellipticChar_le_one _ _ _)
  have ht_mem : t ∈ Set.Ioi (t / 2) := Set.mem_Ioi.mpr (by linarith)
  have hdt := hasDerivAt_tsum_of_isPreconnected hug isOpen_Ioi
    (convex_Ioi (t / 2)).isPreconnected hgd hg_le ht_mem hg0 ht_mem
  have hev_t : (fun r : ℝ ↦ heatKernel r (ellipticProj z)) =ᶠ[𝓝 t]
      fun r ↦ ∑' pq : ℤ × ℤ, g pq r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_mem] with r hr
    rw [heatKernel_ellipticProj, heatKernelLift_eq_tsum_fourier (lt_trans ht2 hr) z]
  have hlhs : deriv (fun r : ℝ ↦ heatKernel r (ellipticProj z)) t = ∑' pq : ℤ × ℤ, g' pq t := by
    rw [hev_t.deriv_eq, hdt.deriv]
  let f : ℤ × ℤ → ℂ → ℝ := fun pq u ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) * (ellipticCharLift pq.1 pq.2 u).re
  have hf_cd (pq : ℤ × ℤ) : ContDiff ℝ ∞ (f pq) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_ellipticCharLift pq.1 pq.2))
  have hf1_sum : Summable fun pq : ℤ × ℤ ↦
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
        (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) :=
    ((summable_norm_nuCoeff_pow_mul_exp ht 1).mul_left (4 * Real.pi)).congr fun pq ↦ by
      simp only [pow_one]; ring
  have hf2_sum : Summable fun pq : ℤ × ℤ ↦
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
        (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) ^ 2 :=
    ((summable_norm_nuCoeff_pow_mul_exp ht 2).mul_left ((4 * Real.pi) ^ 2)).congr fun pq ↦ by
      ring
  have hf1_bd (pq : ℤ × ℤ) (u : ℂ) :
      ‖fderiv ℝ (f pq) u‖ ≤
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
          (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) := by
    rw [← norm_iteratedFDeriv_one]
    simpa only [pow_one] using norm_iteratedFDeriv_fourierTerm_le t pq.1 pq.2 1 u
  have hf0_sum : Summable fun pq : ℤ × ℤ ↦ f pq 0 :=
    Summable.of_norm_bounded (summable_heatKernel_fourier_coeffs ht) fun pq ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        ← ellipticChar_ellipticProj]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_ellipticChar_le_one _ _ _)
  have hfderiv1 : (fun u : ℂ ↦ fderiv ℝ (fun v ↦ heatKernel t (ellipticProj v)) u) =
      fun u ↦ ∑' pq : ℤ × ℤ, fderiv ℝ (f pq) u := by
    ext u v
    have hfun : (fun v : ℂ ↦ heatKernel t (ellipticProj v)) = fun v ↦ ∑' pq : ℤ × ℤ, f pq v := by
      ext y; rw [heatKernel_ellipticProj, heatKernelLift_eq_tsum_fourier ht y]
    rw [hfun, fderiv_tsum hf1_sum (fun pq ↦ (hf_cd pq).differentiable (by simp)) hf1_bd hf0_sum]
  have hbd (v₀ : ℂ) (pq : ℤ × ℤ) (u : ℂ) :
      ‖fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (f pq) y v₀) u‖ ≤
        ‖v₀‖ * (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) *
          (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) ^ 2) := by
    rw [← norm_iteratedFDeriv_one]
    have hcl := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := v₀)
      (((hf_cd pq).fderiv_right (m := 1) (by simp)).contDiffAt (x := u)) (n := 1) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at hcl
    exact hcl.trans (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_fourierTerm_le t pq.1 pq.2 2 u) (norm_nonneg v₀))
  have hfdir (v₀ : ℂ) :
      fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ heatKernel t (ellipticProj v)) u v₀) z v₀ =
        ∑' pq : ℤ × ℤ, fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (f pq) u v₀) z v₀ := by
    have hfun : (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ heatKernel t (ellipticProj v)) u v₀) =
        fun u ↦ ∑' pq : ℤ × ℤ, fderiv ℝ (f pq) u v₀ := by
      ext u; rw [congrFun hfderiv1 u]
      exact (ContinuousLinearMap.apply ℝ ℝ v₀).map_tsum
        (Summable.of_norm_bounded hf1_sum fun pq ↦ hf1_bd pq u)
    have hdiff (pq : ℤ × ℤ) : Differentiable ℝ (fun u : ℂ ↦ fderiv ℝ (f pq) u v₀) :=
      ((hf_cd pq).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero |>.clm_apply
        (differentiable_const v₀)
    have h0_sum : Summable fun pq : ℤ × ℤ ↦ fderiv ℝ (f pq) 0 v₀ :=
      Summable.of_norm_bounded (hf1_sum.mul_left ‖v₀‖) fun pq ↦
        ((fderiv ℝ (f pq) 0).le_opNorm v₀).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hf1_bd pq 0) (norm_nonneg v₀))
    rw [hfun, fderiv_tsum_apply (hf2_sum.mul_left ‖v₀‖) hdiff (hbd v₀) h0_sum z]
    exact (ContinuousLinearMap.apply ℝ ℝ v₀).map_tsum
      (Summable.of_norm_bounded (hf2_sum.mul_left ‖v₀‖) fun pq ↦ hbd v₀ pq z)
  have hsum_dir (v₀ : ℂ) :
      Summable fun pq : ℤ × ℤ ↦ fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (f pq) u v₀) z v₀ :=
    Summable.of_norm_bounded (hf2_sum.mul_left (‖v₀‖ * ‖v₀‖)) fun pq ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (hbd v₀ pq z) (norm_nonneg _)).trans_eq (by ring))
  rw [hlhs, fiberLaplacian_ellipticProj, hfdir 1, hfdir Complex.I,
    ← (hsum_dir 1).tsum_add (hsum_dir Complex.I), ← tsum_mul_left]
  congr 1 with ⟨p, q⟩
  have hchar : (4⁻¹ : ℝ) *
        (fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (f (p, q)) u 1) z 1 +
          fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (f (p, q)) u Complex.I) z Complex.I) =
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) *
        fiberLaplacian (fun u ↦ (ellipticChar p q u).re) (ellipticProj z) := by
    let φ : ℂ → ℝ := fun v ↦ (ellipticChar p q (ellipticProj v)).re
    have hc2 : ContDiff ℝ ∞ φ := by
      rw [show φ = Complex.reCLM ∘ ellipticCharLift p q from
        funext fun v ↦ by simp [φ, ellipticChar_ellipticProj]]
      exact Complex.reCLM.contDiff.comp (contDiff_ellipticCharLift p q)
    have hdir_mul (v₀ : ℂ) : (fun u : ℂ ↦ fderiv ℝ (f (p, q)) u v₀) =
        fun u ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) * fderiv ℝ φ u v₀ := by
      ext u
      rw [show f (p, q) =
          fun v ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) * φ v from
          funext fun v ↦ by simp [f, φ, ellipticChar_ellipticProj],
        ((hc2.differentiable (by simp) u).hasFDerivAt.const_mul _).fderiv]
      simp [smul_eq_mul]
    have hcd1 (v₀ : ℂ) : DifferentiableAt ℝ (fun u : ℂ ↦ fderiv ℝ φ u v₀) z :=
      ((hc2.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).clm_apply
        (differentiableAt_const v₀)
    rw [hdir_mul 1, hdir_mul Complex.I, (hcd1 1).hasFDerivAt.const_mul _ |>.fderiv,
      (hcd1 Complex.I).hasFDerivAt.const_mul _ |>.fderiv, fiberLaplacian_ellipticProj]
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hchar, fiberLaplacian_re_ellipticChar, ellipticChar_ellipticProj]; dsimp only [g']; ring

/-! ### 3. Lattice Probability Weights, Log-Gradient `\eqref{eq:heat-log-gradient-exact}`,
and Log-Hessian Lower Bound `\cref{lem:heat-fiber}` (2) -/

private def ellipticLatticeMap (mn : ℤ × ℤ) : ellipticLattice :=
  ⟨(mn.1 : ℂ) + (mn.2 : ℂ) * ((2 * Real.pi : ℝ) * Complex.I),
    (mem_ellipticLattice_iff _).mpr ⟨mn.1, mn.2, by push_cast; ring⟩⟩

private lemma ellipticLatticeMap_bijective : Function.Bijective ellipticLatticeMap := by
  refine ⟨fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hc := congrArg Subtype.val h
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [ellipticLatticeMap, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_im, Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.mul_im, zero_mul, add_zero] at hre him
    exact Prod.ext (Int.cast_injective hre) (Int.cast_injective
      (mul_right_cancel₀ Real.two_pi_pos.ne' (by simpa [mul_assoc] using him)))
  · obtain ⟨m, n, rfl⟩ := (mem_ellipticLattice_iff z).mp hz
    exact ⟨(m, n), Subtype.ext (by simp [ellipticLatticeMap, mul_assoc])⟩

private def ellipticLatticeEquiv : ℤ × ℤ ≃ ellipticLattice :=
  Equiv.ofBijective ellipticLatticeMap ellipticLatticeMap_bijective

private lemma summable_lattice_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun l : ellipticLattice ↦ ‖(l : ℂ)‖ ^ k * Real.exp (-c * ‖(l : ℂ)‖ ^ 2) := by
  rw [← ellipticLatticeEquiv.summable_iff]
  have hsum := summable_int_prod_pow_mul_exp hc (by positivity : 0 < 4 * Real.pi ^ 2 * c)
    (2 * Real.pi) Real.two_pi_pos.le k
  refine hsum.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le) fun ⟨m, n⟩ ↦ ?_
  have hnorm_sq : ‖(ellipticLatticeEquiv (m, n) : ℂ)‖ ^ 2 =
      (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 := by
    change ‖(m : ℂ) + (n : ℂ) * ((2 * Real.pi : ℝ) * Complex.I)‖ ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
  have hnorm_le : ‖(ellipticLatticeEquiv (m, n) : ℂ)‖ ≤ |(m : ℝ)| + 2 * Real.pi * |(n : ℝ)| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm_sq, mul_pow, ← sq_abs (m : ℝ), ← sq_abs (n : ℝ)]
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      (abs_nonneg (m : ℝ))) (abs_nonneg (n : ℝ))]
  have hexp : Real.exp (-c * ‖(ellipticLatticeEquiv (m, n) : ℂ)‖ ^ 2) =
      Real.exp (-c * (m : ℝ) ^ 2 - 4 * Real.pi ^ 2 * c * (n : ℝ) ^ 2) := by
    rw [hnorm_sq]; congr 1; ring
  dsimp only [Function.comp_apply]
  rw [hexp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le k)
    (Real.exp_pos _).le

private lemma exists_summable_bound_norm_sub_pow_mul_exp {t : ℝ} (ht : 0 < t)
    (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    ∃ u : ellipticLattice → ℝ, Summable u ∧
      ∀ l : ellipticLattice, ∀ z ∈ Metric.ball (0 : ℂ) R,
        ‖z - (l : ℂ)‖ ^ k * Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) ≤ u l := by
  have hs0 := summable_lattice_norm_pow_mul_exp (c := (2 * t)⁻¹) (by positivity) 0
  have hsk := summable_lattice_norm_pow_mul_exp (c := (2 * t)⁻¹) (by positivity) k
  simp only [pow_zero, one_mul] at hs0
  let C : ℝ := (2 : ℝ) ^ k * Real.exp (R ^ 2 / t)
  refine ⟨fun l ↦ C * (R ^ k + ‖(l : ℂ)‖ ^ k) * Real.exp (-(2 * t)⁻¹ * ‖(l : ℂ)‖ ^ 2),
    (((hs0.mul_left (R ^ k)).add hsk).mul_left C).congr (fun _ ↦ by ring), fun l z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
  have htri : ‖(l : ℂ)‖ ^ 2 ≤ 2 * ‖z - (l : ℂ)‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    have h1 : ‖(l : ℂ)‖ ≤ ‖z - (l : ℂ)‖ + ‖z‖ := by
      simpa [norm_sub_rev] using norm_add_le ((l : ℂ) - z) z
    nlinarith [sq_nonneg (‖z - (l : ℂ)‖ - ‖z‖), norm_nonneg (l : ℂ)]
  have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR 2
  have hexp : Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) ≤
      Real.exp (R ^ 2 / t) * Real.exp (-(2 * t)⁻¹ * ‖(l : ℂ)‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h2t : 0 < 2 * t := by positivity
    calc -‖z - (l : ℂ)‖ ^ 2 / t = (-‖z - (l : ℂ)‖ ^ 2 * 2) / (2 * t) := by ring
      _ ≤ (R ^ 2 * 2 + -‖(l : ℂ)‖ ^ 2) / (2 * t) := by gcongr; linarith
      _ = R ^ 2 / t + -(2 * t)⁻¹ * ‖(l : ℂ)‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  have hpow : ‖z - (l : ℂ)‖ ^ k ≤ (2 : ℝ) ^ k * (R ^ k + ‖(l : ℂ)‖ ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le z (l : ℂ)).trans (add_le_add hzR le_rfl)) k).trans
      (pow_add_le_two_pow_mul hR (norm_nonneg _) k)
  exact (mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)).trans_eq (by
    dsimp only [C]; ring)

/-- Arbitrary polynomial-weighted summability over `ellipticLattice` for `0 < t`. -/
theorem summable_norm_sub_pow_mul_exp {t : ℝ} (ht : 0 < t) (z : ℂ) (k : ℕ) :
    Summable fun l : ellipticLattice ↦
      ‖z - (l : ℂ)‖ ^ k * Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) := by
  obtain ⟨u, hu, hle⟩ :=
    exists_summable_bound_norm_sub_pow_mul_exp ht (‖z‖ + 1) (by positivity) k
  exact hu.of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ hle l z (by simp)

/-- Normalized lattice probability weights
`P_λ = exp(-|z - λ|² / t) / ∑_{λ'} exp(-|z - λ'|² / t)` on `ℂ × ellipticLattice`. -/
def heatProbWeight (t : ℝ) (z : ℂ) (l : ellipticLattice) : ℝ :=
  Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) /
    ∑' l' : ellipticLattice, Real.exp (-‖z - (l' : ℂ)‖ ^ 2 / t)

/-- Definitional formula for `heatProbWeight`. -/
theorem heatProbWeight_def (t : ℝ) (z : ℂ) (l : ellipticLattice) :
    heatProbWeight t z l =
      Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) /
        ∑' l' : ellipticLattice, Real.exp (-‖z - (l' : ℂ)‖ ^ 2 / t) := by
  rw [heatProbWeight]

/-- Nonnegativity of `heatProbWeight`. -/
theorem heatProbWeight_nonneg (t : ℝ) (z : ℂ) (l : ellipticLattice) :
    0 ≤ heatProbWeight t z l := by
  rw [heatProbWeight_def]
  exact div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Strict positivity of `heatProbWeight` for `0 < t`. -/
theorem heatProbWeight_pos {t : ℝ} (ht : 0 < t) (z : ℂ) (l : ellipticLattice) :
    0 < heatProbWeight t z l := by
  rw [heatProbWeight_def]
  exact div_pos (Real.exp_pos _)
    ((summable_heatKernelLift ht z).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _))

/-- Summability of `heatProbWeight t z` over `ellipticLattice` for `0 < t`. -/
theorem summable_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable (heatProbWeight t z) :=
  ((summable_heatKernelLift ht z).div_const _).congr fun l ↦ (heatProbWeight_def t z l).symm

/-- Normalization `∑' l, heatProbWeight t z l = 1` for `0 < t`. -/
@[simp]
theorem tsum_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ∑' l : ellipticLattice, heatProbWeight t z l = 1 := by
  have hS : 0 < ∑' l' : ellipticLattice, Real.exp (-‖z - (l' : ℂ)‖ ^ 2 / t) :=
    (summable_heatKernelLift ht z).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  simp_rw [heatProbWeight_def, div_eq_mul_inv, tsum_mul_right, ← div_eq_mul_inv]
  exact div_self hS.ne'

/-- Polynomial-weighted summability against `heatProbWeight` for `0 < t`. -/
theorem summable_norm_sub_pow_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) (k : ℕ) :
    Summable fun l : ellipticLattice ↦ ‖z - (l : ℂ)‖ ^ k * heatProbWeight t z l := by
  simp_rw [heatProbWeight_def, ← mul_div_assoc]
  exact (summable_norm_sub_pow_mul_exp ht z k).div_const _

/-- Upper bound `heatProbWeight t z l ≤ exp(-|z - l|² / t) / exp(-|z - l₀|² / t)` for `0 < t`. -/
theorem heatProbWeight_le_div_exp {t : ℝ} (ht : 0 < t) (z : ℂ) (l l₀ : ellipticLattice) :
    heatProbWeight t z l ≤
      Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) / Real.exp (-‖z - (l₀ : ℂ)‖ ^ 2 / t) := by
  rw [heatProbWeight_def]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    ((summable_heatKernelLift ht z).le_tsum l₀ fun _ _ ↦ (Real.exp_pos _).le)

private lemma summable_sub_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦ (z - (l : ℂ)) * (heatProbWeight t z l : ℂ) := by
  refine Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht z 1) fun l ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatProbWeight_nonneg t z l), pow_one]

private lemma summable_re_sub_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦ (z - (l : ℂ)).re * heatProbWeight t z l :=
  Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht z 1) fun l ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatProbWeight_nonneg t z l), pow_one]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (z - (l : ℂ)))
      (heatProbWeight_nonneg t z l)

private lemma summable_im_sub_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦ (z - (l : ℂ)).im * heatProbWeight t z l :=
  Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht z 1) fun l ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatProbWeight_nonneg t z l), pow_one]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (z - (l : ℂ)))
      (heatProbWeight_nonneg t z l)

private abbrev latExpTerm (t : ℝ) (l : ellipticLattice) (u : ℂ) : ℝ :=
  Real.exp (-‖u - (l : ℂ)‖ ^ 2 / t)

private def latExpDerivCLM (t : ℝ) (l : ellipticLattice) (u : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(2 / t) * latExpTerm t l u) • innerSL ℝ (u - (l : ℂ))

private lemma hasFDerivAt_latExpTerm (t : ℝ) (l : ellipticLattice) (u : ℂ) :
    HasFDerivAt (latExpTerm t l) (latExpDerivCLM t l u) u := by
  have h1 : HasFDerivAt (fun x : ℂ ↦ ‖x - (l : ℂ)‖ ^ 2) (2 • innerSL ℝ (u - (l : ℂ))) u := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id u).sub_const (l : ℂ)).norm_sq
  have h2 : HasFDerivAt (fun x : ℂ ↦ -‖x - (l : ℂ)‖ ^ 2 / t)
      ((-(2 / t)) • innerSL ℝ (u - (l : ℂ))) u := by
    rw [show (fun x : ℂ ↦ -‖x - (l : ℂ)‖ ^ 2 / t) =
        (-t⁻¹ : ℝ) • fun x : ℂ ↦ ‖x - (l : ℂ)‖ ^ 2 from by ext x; simp [smul_eq_mul]; ring]
    refine (h1.const_smul (-t⁻¹ : ℝ)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  refine h2.exp.congr_fderiv ?_
  ext v; simp [latExpDerivCLM, smul_eq_mul]; ring

private lemma norm_latExpDerivCLM_le {t : ℝ} (ht : 0 < t) (l : ellipticLattice) (u : ℂ) :
    ‖latExpDerivCLM t l u‖ ≤ (2 / t) * (‖u - (l : ℂ)‖ * latExpTerm t l u) := by
  rw [latExpDerivCLM, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (div_pos zero_lt_two ht), abs_of_pos (Real.exp_pos _), innerSL_apply_norm]
  exact le_of_eq (by ring)

private lemma hasFDerivAt_tsum_latExpTerm {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ ∑' l : ellipticLattice, latExpTerm t l u)
      (∑' l : ellipticLattice, latExpDerivCLM t l z) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_bound_norm_sub_pow_mul_exp ht R (by positivity) 1
  refine hasFDerivAt_tsum_of_isPreconnected (hu_sum.mul_left (2 / t))
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun l x _ ↦ hasFDerivAt_latExpTerm t l x) (fun l x hx ↦ ?_)
    (by simp [R] : z ∈ Metric.ball (0 : ℂ) R) (summable_heatKernelLift ht z)
    (by simp [R] : z ∈ Metric.ball (0 : ℂ) R)
  refine (norm_latExpDerivCLM_le ht l x).trans ?_
  simpa only [pow_one] using mul_le_mul_of_nonneg_left (hu_le l x hx) (by positivity)

private lemma inner_complex_one (w : ℂ) : inner ℝ w (1 : ℂ) = w.re := by
  rw [Complex.inner]; simp

private lemma inner_complex_I (w : ℂ) : inner ℝ w Complex.I = w.im := by
  rw [Complex.inner]; simp

private lemma fderiv_log_heatKernel_proj_apply {t : ℝ} (ht : 0 < t) (z v₀ : ℂ) :
    fderiv ℝ (fun u : ℂ ↦ Real.log (heatKernel t (ellipticProj u))) z v₀ =
      -(2 / t) * ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ * heatProbWeight t z l := by
  have hS_pos : 0 < ∑' l : ellipticLattice, latExpTerm t l z :=
    (summable_heatKernelLift ht z).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hfn : (fun u : ℂ ↦ heatKernel t (ellipticProj u)) =
      fun u ↦ (2 / t) * ∑' l : ellipticLattice, latExpTerm t l u := by
    ext u; rw [heatKernel_ellipticProj, heatKernelLift_def]
  have hd_hk : HasFDerivAt (fun u : ℂ ↦ Real.log (heatKernel t (ellipticProj u)))
      ((∑' l : ellipticLattice, latExpTerm t l z)⁻¹ •
        ∑' l : ellipticLattice, latExpDerivCLM t l z) z := by
    have hlog := ((hasFDerivAt_tsum_latExpTerm ht z).const_mul (2 / t)).log
      (mul_ne_zero (div_ne_zero two_ne_zero ht.ne') hS_pos.ne')
    refine (hlog.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg Real.log (congrFun hfn u))).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]
    have ht0 : t ≠ 0 := ht.ne'
    have hS0 : (∑' l : ellipticLattice, latExpTerm t l z) ≠ 0 := hS_pos.ne'
    field_simp
  have hsum_clm : Summable fun l : ellipticLattice ↦ latExpDerivCLM t l z :=
    Summable.of_norm_bounded ((summable_norm_sub_pow_mul_exp ht z 1).mul_left (2 / t)) fun l ↦ by
      simpa only [pow_one] using norm_latExpDerivCLM_le ht l z
  rw [hd_hk.fderiv, smul_apply, smul_eq_mul]
  change (∑' l : ellipticLattice, latExpTerm t l z)⁻¹ *
      ((ContinuousLinearMap.apply ℝ ℝ v₀) (∑' l : ellipticLattice, latExpDerivCLM t l z)) = _
  rw [(ContinuousLinearMap.apply ℝ ℝ v₀).map_tsum hsum_clm]
  simp only [latExpDerivCLM, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  have hswap : (∑' l : ellipticLattice,
        (-(2 / t) * latExpTerm t l z) * inner ℝ (z - (l : ℂ)) v₀) =
      -(2 / t) * ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ * latExpTerm t l z := by
    rw [← tsum_mul_left]; exact tsum_congr fun l ↦ by ring
  rw [hswap, mul_left_comm, ← tsum_mul_left]
  refine congrArg (-(2 / t) * ·) (tsum_congr fun l ↦ ?_)
  rw [heatProbWeight_def, div_eq_mul_inv]; ring

/-- Exact logarithmic gradient formula `\eqref{eq:heat-log-gradient-exact}`:
`t ∂_{\bar w} log k_t(w) = - ∑_{λ ∈ Λ} (w - λ) P_λ`. -/
theorem mul_fiberDelBar_log_heatKernel {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) (ellipticProj z) =
      -∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ) := by
  have hc1' : Summable fun l : ellipticLattice ↦
      ((z - (l : ℂ)).re : ℂ) * (heatProbWeight t z l : ℂ) := by
    simpa using Complex.ofRealCLM.summable (summable_re_sub_mul_heatProbWeight ht z)
  have hc2' : Summable fun l : ellipticLattice ↦
      Complex.I * (((z - (l : ℂ)).im : ℂ) * (heatProbWeight t z l : ℂ)) := by
    simpa [mul_assoc] using
      (Complex.ofRealCLM.summable (summable_im_sub_mul_heatProbWeight ht z)).mul_left Complex.I
  rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
    fderiv_log_heatKernel_proj_apply ht z 1, fderiv_log_heatKernel_proj_apply ht z Complex.I]
  simp_rw [inner_complex_one, inner_complex_I]
  push_cast
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpref : (t : ℂ) * ((2⁻¹ : ℂ) * (-(2 / (t : ℂ)) *
        (∑' l : ellipticLattice, ((z - (l : ℂ)).re : ℂ) * (heatProbWeight t z l : ℂ)) +
      Complex.I * (-(2 / (t : ℂ)) *
        (∑' l : ellipticLattice, ((z - (l : ℂ)).im : ℂ) * (heatProbWeight t z l : ℂ))))) =
      -(∑' l : ellipticLattice, ((z - (l : ℂ)).re : ℂ) * (heatProbWeight t z l : ℂ) +
        Complex.I *
          ∑' l : ellipticLattice, ((z - (l : ℂ)).im : ℂ) * (heatProbWeight t z l : ℂ)) := by
    field_simp; ring
  rw [hpref, ← tsum_mul_left, ← hc1'.tsum_add hc2']
  congr 2 with l
  apply Complex.ext <;> simp

private def latDirDerivCLM (t : ℝ) (l : ellipticLattice) (v₀ u : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(2 / t) * latExpTerm t l u) • innerSL ℝ v₀ +
    (-(2 / t) * inner ℝ (u - (l : ℂ)) v₀) • latExpDerivCLM t l u

private lemma norm_latDirDerivCLM_le {t : ℝ} (ht : 0 < t) (l : ellipticLattice) (v₀ u : ℂ) :
    ‖latDirDerivCLM t l v₀ u‖ ≤
      (2 / t * ‖v₀‖) * (‖u - (l : ℂ)‖ ^ 0 * latExpTerm t l u) +
        (4 / t ^ 2 * ‖v₀‖) * (‖u - (l : ℂ)‖ ^ 2 * latExpTerm t l u) := by
  have h1 : ‖(-(2 / t) * latExpTerm t l u) • innerSL ℝ v₀‖ ≤
      (2 / t * ‖v₀‖) * (‖u - (l : ℂ)‖ ^ 0 * latExpTerm t l u) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two ht),
      abs_of_pos (Real.exp_pos _), innerSL_apply_norm, pow_zero, one_mul]
    exact le_of_eq (by ring)
  have h2 : ‖(-(2 / t) * inner ℝ (u - (l : ℂ)) v₀) • latExpDerivCLM t l u‖ ≤
      (4 / t ^ 2 * ‖v₀‖) * (‖u - (l : ℂ)‖ ^ 2 * latExpTerm t l u) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two ht)]
    calc 2 / t * |inner ℝ (u - (l : ℂ)) v₀| * ‖latExpDerivCLM t l u‖
        ≤ 2 / t * (‖u - (l : ℂ)‖ * ‖v₀‖) * (2 / t * (‖u - (l : ℂ)‖ * latExpTerm t l u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
            (norm_latExpDerivCLM_le ht l u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma hasFDerivAt_tsum_latExpDeriv {t : ℝ} (ht : 0 < t) (v₀ z : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ ∑' l : ellipticLattice, latExpDerivCLM t l u v₀)
      (∑' l : ellipticLattice, latDirDerivCLM t l v₀ z) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨u₀, hu₀_sum, hu₀_le⟩ :=
    exists_summable_bound_norm_sub_pow_mul_exp ht R (by positivity) 0
  obtain ⟨u₂, hu₂_sum, hu₂_le⟩ :=
    exists_summable_bound_norm_sub_pow_mul_exp ht R (by positivity) 2
  have hbound : Summable fun l ↦ (2 / t * ‖v₀‖) * u₀ l + (4 / t ^ 2 * ‖v₀‖) * u₂ l :=
    (hu₀_sum.mul_left _).add (hu₂_sum.mul_left _)
  have hterm (l : ellipticLattice) (x : ℂ) :
      HasFDerivAt (fun y : ℂ ↦ latExpDerivCLM t l y v₀) (latDirDerivCLM t l v₀ x) x := by
    have hfun : (fun y : ℂ ↦ latExpDerivCLM t l y v₀) =
        fun y ↦ (-(2 / t) * inner ℝ (y - (l : ℂ)) v₀) * latExpTerm t l y := by
      ext y; simp [latExpDerivCLM, smul_eq_mul, innerSL_apply_apply]; ring
    have hin : HasFDerivAt (fun y : ℂ ↦ inner ℝ (y - (l : ℂ)) v₀) (innerSL ℝ v₀) x := by
      have heq : (fun y : ℂ ↦ inner ℝ (y - (l : ℂ)) v₀) =
          fun y ↦ innerSL ℝ v₀ (y - (l : ℂ)) := by
        ext y; rw [real_inner_comm, innerSL_apply_apply]
      rw [heq]
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (innerSL ℝ v₀).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (l : ℂ))
    rw [hfun]
    refine ((hin.const_mul (-(2 / t))).mul (hasFDerivAt_latExpTerm t l x)).congr_fderiv ?_
    ext w; simp [latDirDerivCLM, smul_eq_mul]; ring
  have hsum_z : Summable fun l : ellipticLattice ↦ latExpDerivCLM t l z v₀ :=
    Summable.of_norm_bounded ((summable_norm_sub_pow_mul_exp ht z 1).mul_left (2 / t * ‖v₀‖))
      fun l ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_latExpDerivCLM_le ht l z) (norm_nonneg _)).trans_eq
          (by rw [pow_one]; ring))
  refine hasFDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (fun l x _ ↦ hterm l x) (fun l x hx ↦ ?_)
    (by simp [R] : z ∈ Metric.ball (0 : ℂ) R) hsum_z (by simp [R] : z ∈ Metric.ball (0 : ℂ) R)
  exact (norm_latDirDerivCLM_le ht l v₀ x).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hu₀_le l x hx) (by positivity))
      (mul_le_mul_of_nonneg_left (hu₂_le l x hx) (by positivity)))

private lemma second_dir_log_heatKernel_proj {t : ℝ} (ht : 0 < t) (z v₀ : ℂ)
    (hv₀ : ‖v₀‖ = 1) :
    fderiv ℝ (fun u : ℂ ↦
        fderiv ℝ (fun v : ℂ ↦ Real.log (heatKernel t (ellipticProj v))) u v₀) z v₀ =
      -(2 / t) + (4 / t ^ 2) *
        (∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * heatProbWeight t z l -
          (∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ * heatProbWeight t z l) ^ 2) := by
  let S : ℂ → ℝ := fun u ↦ ∑' l : ellipticLattice, latExpTerm t l u
  let A : ℂ → ℝ := fun u ↦ ∑' l : ellipticLattice, latExpDerivCLM t l u v₀
  have hS_pos : 0 < S z :=
    (summable_heatKernelLift ht z).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hS_sum : Summable fun l : ellipticLattice ↦ latExpDerivCLM t l z :=
    Summable.of_norm_bounded ((summable_norm_sub_pow_mul_exp ht z 1).mul_left (2 / t)) fun l ↦ by
      simpa only [pow_one] using norm_latExpDerivCLM_le ht l z
  have hfun : (fun u : ℂ ↦
        fderiv ℝ (fun v : ℂ ↦ Real.log (heatKernel t (ellipticProj v))) u v₀) =
      fun u ↦ A u * (S u)⁻¹ := by
    ext u
    rw [fderiv_log_heatKernel_proj_apply ht u v₀, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun l ↦ ?_
    dsimp only [S, latExpDerivCLM, latExpTerm]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, heatProbWeight_def, div_eq_mul_inv]
    ring
  have hquot := (hasFDerivAt_tsum_latExpDeriv ht v₀ z).mul
    ((hasFDerivAt_inv hS_pos.ne').comp z (hasFDerivAt_tsum_latExpTerm ht z))
  rw [hfun]
  change (fderiv ℝ ((fun u ↦ A u) * (fun x ↦ x⁻¹) ∘ S) z) v₀ = _
  rw [hquot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have hS_val : (∑' l : ellipticLattice, latExpDerivCLM t l z) v₀ = A z :=
    (ContinuousLinearMap.apply ℝ ℝ v₀).map_tsum hS_sum
  have hA_sum : Summable fun l : ellipticLattice ↦ latDirDerivCLM t l v₀ z :=
    Summable.of_norm_bounded (((summable_norm_sub_pow_mul_exp ht z 0).mul_left (2 / t * ‖v₀‖)).add
      ((summable_norm_sub_pow_mul_exp ht z 2).mul_left (4 / t ^ 2 * ‖v₀‖)))
      (fun l ↦ norm_latDirDerivCLM_le ht l v₀ z)
  have hA_val : (∑' l : ellipticLattice, latDirDerivCLM t l v₀ z) v₀ = -(2 / t) * S z +
      (4 / t ^ 2) * ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z := by
    change (ContinuousLinearMap.apply ℝ ℝ v₀)
      (∑' l : ellipticLattice, latDirDerivCLM t l v₀ z) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ v₀).map_tsum hA_sum]
    have hterm_eq (l : ellipticLattice) : latDirDerivCLM t l v₀ z v₀ =
        -(2 / t) * latExpTerm t l z +
          (4 / t ^ 2) * (inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z) := by
      simp only [latDirDerivCLM, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, latExpDerivCLM]
      ring
    simp_rw [ContinuousLinearMap.apply_apply, hterm_eq]
    have hs0 : Summable fun l : ellipticLattice ↦ -(2 / t) * latExpTerm t l z :=
      (summable_heatKernelLift ht z).mul_left _
    have hs2 : Summable fun l : ellipticLattice ↦
        (4 / t ^ 2) * (inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z) := by
      refine Summable.of_norm_bounded
        ((summable_norm_sub_pow_mul_exp ht z 2).mul_left (4 / t ^ 2)) fun l ↦ ?_
      have hin := abs_real_inner_le_norm (z - (l : ℂ)) v₀
      rw [hv₀, mul_one] at hin
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / t ^ 2), abs_mul,
        abs_of_pos (Real.exp_pos _), abs_sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)]))
          (Real.exp_pos _).le) (by positivity)
    rw [hs0.tsum_add hs2, tsum_mul_left, tsum_mul_left]
  have hA_prob : A z / S z =
      -(2 / t) * ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ * heatProbWeight t z l := by
    simp only [A, latExpDerivCLM, smul_apply, smul_eq_mul, innerSL_apply_apply,
      heatProbWeight_def]
    rw [← tsum_div_const, ← tsum_mul_left]
    exact tsum_congr fun l ↦ by
      change (-(2 / t) * latExpTerm t l z * inner ℝ (z - (l : ℂ)) v₀) / S z = _; ring
  have hsum_prob : (∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z) /
        S z =
      ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * heatProbWeight t z l := by
    rw [← tsum_div_const]; refine tsum_congr fun l ↦ ?_; rw [heatProbWeight_def]
    dsimp only [S, latExpTerm]; ring
  rw [hS_val, hA_val]
  have hS0 : S z ≠ 0 := hS_pos.ne'
  have hsimp : A z * (A z * -(S z ^ 2)⁻¹) + (S z)⁻¹ * (-(2 / t) * S z + (4 / t ^ 2) *
        ∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z) =
      -(2 / t) + (4 / t ^ 2) *
        ((∑' l : ellipticLattice, inner ℝ (z - (l : ℂ)) v₀ ^ 2 * latExpTerm t l z) / S z) -
        (A z / S z) ^ 2 := by field_simp; ring
  change A z * (A z * -(S z ^ 2)⁻¹) + (S z)⁻¹ * _ = _
  rw [hsimp, hsum_prob, hA_prob]; ring

private lemma re_tsum_sub_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)).re =
      ∑' l : ellipticLattice, (z - (l : ℂ)).re * heatProbWeight t z l := by
  rw [Complex.re_tsum (summable_sub_mul_heatProbWeight ht z)]
  exact tsum_congr fun l ↦ by simp

private lemma im_tsum_sub_mul_heatProbWeight {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)).im =
      ∑' l : ellipticLattice, (z - (l : ℂ)).im * heatProbWeight t z l := by
  rw [Complex.im_tsum (summable_sub_mul_heatProbWeight ht z)]
  exact tsum_congr fun l ↦ by simp

/-- Exact fiber Laplacian of `log k_t` in terms of the lattice distribution `heatProbWeight`. -/
theorem fiberLaplacian_log_heatKernel {t : ℝ} (ht : 0 < t) (z : ℂ) :
    fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) (ellipticProj z) =
      -(1 / t) + (1 / t ^ 2) *
        (∑' l : ellipticLattice, ‖z - (l : ℂ)‖ ^ 2 * heatProbWeight t z l -
          ‖∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)‖ ^ 2) := by
  rw [fiberLaplacian_ellipticProj,
    second_dir_log_heatKernel_proj ht z 1 norm_one,
    second_dir_log_heatKernel_proj ht z Complex.I Complex.norm_I]
  simp_rw [inner_complex_one, inner_complex_I]
  have hs_re2 : Summable fun l : ellipticLattice ↦ (z - (l : ℂ)).re ^ 2 * heatProbWeight t z l :=
    Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht z 2) fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatProbWeight_nonneg t z l), abs_sq]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using
          Complex.abs_re_le_norm (z - (l : ℂ)))) (heatProbWeight_nonneg t z l)
  have hs_im2 : Summable fun l : ellipticLattice ↦ (z - (l : ℂ)).im ^ 2 * heatProbWeight t z l :=
    Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht z 2) fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatProbWeight_nonneg t z l), abs_sq]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using
          Complex.abs_im_le_norm (z - (l : ℂ)))) (heatProbWeight_nonneg t z l)
  have hnorm_sum :
      (∑' l : ellipticLattice, (z - (l : ℂ)).re ^ 2 * heatProbWeight t z l) +
        (∑' l : ellipticLattice, (z - (l : ℂ)).im ^ 2 * heatProbWeight t z l) =
      ∑' l : ellipticLattice, ‖z - (l : ℂ)‖ ^ 2 * heatProbWeight t z l := by
    rw [← hs_re2.tsum_add hs_im2]; refine tsum_congr fun l ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; ring
  let μ : ℂ := ∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)
  have hμ_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [← re_tsum_sub_mul_heatProbWeight ht z, ← im_tsum_sub_mul_heatProbWeight ht z]
  change (4⁻¹ : ℝ) * ((_ + _) + (_ + _)) = _
  calc (4⁻¹ : ℝ) *
        ((-(2 / t) + 4 / t ^ 2 *
            (∑' l : ellipticLattice, (z - (l : ℂ)).re ^ 2 * heatProbWeight t z l - μ.re ^ 2)) +
          (-(2 / t) + 4 / t ^ 2 *
            (∑' l : ellipticLattice, (z - (l : ℂ)).im ^ 2 * heatProbWeight t z l - μ.im ^ 2)))
      = -(1 / t) + (1 / t ^ 2) *
          (((∑' l : ellipticLattice, (z - (l : ℂ)).re ^ 2 * heatProbWeight t z l) +
              (∑' l : ellipticLattice, (z - (l : ℂ)).im ^ 2 * heatProbWeight t z l)) -
            (μ.re ^ 2 + μ.im ^ 2)) := by ring
    _ = _ := by rw [hnorm_sum, ← hμ_sq]

/-- Lower bound `\cref{lem:heat-fiber}` (2) (`\eqref{eq:log-heat}`):
`(log k_t)_{w\bar w} ≥ -1 / t` on `EllipticFiber` for `0 < t`. -/
theorem neg_inv_le_fiberLaplacian_log_heatKernel {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    -(1 / t) ≤ fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [fiberLaplacian_log_heatKernel ht z]
  let μ : ℂ := ∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)
  have hs2 := summable_norm_sub_pow_mul_heatProbWeight ht z 2
  have hs_re := (summable_re_sub_mul_heatProbWeight ht z).mul_left (2 * μ.re)
  have hs_im := (summable_im_sub_mul_heatProbWeight ht z).mul_left (2 * μ.im)
  have hs_c := (summable_heatProbWeight ht z).mul_left (‖μ‖ ^ 2)
  have hvar :
      (∑' l : ellipticLattice, ‖(z - (l : ℂ)) - μ‖ ^ 2 * heatProbWeight t z l) =
        ∑' l : ellipticLattice, ‖z - (l : ℂ)‖ ^ 2 * heatProbWeight t z l - ‖μ‖ ^ 2 := by
    have hterm (l : ellipticLattice) : ‖(z - (l : ℂ)) - μ‖ ^ 2 * heatProbWeight t z l =
        ‖z - (l : ℂ)‖ ^ 2 * heatProbWeight t z l -
          2 * μ.re * ((z - (l : ℂ)).re * heatProbWeight t z l) -
          2 * μ.im * ((z - (l : ℂ)).im * heatProbWeight t z l) +
          ‖μ‖ ^ 2 * heatProbWeight t z l := by
      have h1 : ‖(z - (l : ℂ)) - μ‖ ^ 2 =
          ‖z - (l : ℂ)‖ ^ 2 - 2 * μ.re * (z - (l : ℂ)).re -
            2 * μ.im * (z - (l : ℂ)).im + ‖μ‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      rw [h1]; ring
    simp_rw [hterm]
    rw [((hs2.sub hs_re).sub hs_im).tsum_add hs_c, (hs2.sub hs_re).tsum_sub hs_im,
      hs2.tsum_sub hs_re, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_heatProbWeight ht z, ← re_tsum_sub_mul_heatProbWeight ht z,
      ← im_tsum_sub_mul_heatProbWeight ht z]
    have hμ_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    linarith
  have hvar_nonneg :
      0 ≤ ∑' l : ellipticLattice, ‖z - (l : ℂ)‖ ^ 2 * heatProbWeight t z l - ‖μ‖ ^ 2 := by
    rw [← hvar]
    exact tsum_nonneg fun l ↦ mul_nonneg (sq_nonneg _) (heatProbWeight_nonneg t z l)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hvar_nonneg)

end Papers.arxiv_2608_21053

end
