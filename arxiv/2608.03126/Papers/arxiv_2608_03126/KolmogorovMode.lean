module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "A note on relativistic
   kinetic Schauder estimates", arXiv:2608.03126 (2026-08-04),
   https://arxiv.org/abs/2608.03126. Original paper copyright (c) 2026 Weinan Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Frequency Kolmogorov Oscillatory Integral and Mode

This module formalizes the one-frequency Kolmogorov oscillatory integral `I_N`, the normalized
integral `J = I_1`, its exact second-order ODE identity, scaling laws, uniform and Hölder bounds,
high-frequency decay, and the resulting smooth Kolmogorov solution `u_N` and forcing `s_N`.

## Main declarations

- `Papers.arxiv_2608_03126.integrableOn_pow_mul_exp_cubic`: integrability of
  `s ^ k * Real.exp (-(a * s ^ 3))` on `(0, ∞)` for `a > 0`.
- `Papers.arxiv_2608_03126.kolmogorovIntegral`,
  `Papers.arxiv_2608_03126.normalizedIntegral`: the integrals `I_N` and `J = I_1`.
- `Papers.arxiv_2608_03126.hasDerivAt_kolmogorovIntegral`,
  `Papers.arxiv_2608_03126.hasDerivAt_deriv_kolmogorovIntegral`,
  `Papers.arxiv_2608_03126.contDiff_kolmogorovIntegral`: analyticity and differentiation
  under the integral sign for `I_N`.
- `Papers.arxiv_2608_03126.kolmogorovIntegral_ode`: the exact identity
  `I_N''(η) - i N η I_N(η) = -1`.
- `Papers.arxiv_2608_03126.kolmogorovIntegral_eq_rpow_normalizedIntegral`,
  `Papers.arxiv_2608_03126.deriv_kolmogorovIntegral_eq_rpow`,
  `Papers.arxiv_2608_03126.deriv_deriv_kolmogorovIntegral_eq`: scaling relations between `I_N`
  and `J`.
- `Papers.arxiv_2608_03126.norm_normalizedIntegral_le`,
  `Papers.arxiv_2608_03126.norm_kolmogorovIntegral_le`,
  `Papers.arxiv_2608_03126.norm_deriv_normalizedIntegral_le`,
  `Papers.arxiv_2608_03126.norm_normalizedIntegral_sub_le`,
  `Papers.arxiv_2608_03126.norm_deriv_deriv_normalizedIntegral_le_div`,
  `Papers.arxiv_2608_03126.exists_pos_abs_re_deriv_deriv_normalizedIntegral_sub_ge`:
  bounds, Hölder regularity, `J''(0) = -1`, `O(1 / Y)` decay of `J''(Y)`, and nondegeneracy of
  `Re J''(Y) - Re J''(0)`.
- `Papers.arxiv_2608_03126.kolmogorovMode`, `Papers.arxiv_2608_03126.forcingMode`,
  `Papers.arxiv_2608_03126.kolmogorovMode_solves_pde`: the smooth Kolmogorov mode `u_N`,
  forcing `s_N`, partial derivatives, velocity Laplacian, and kinetic Fokker-Planck equation.

## Source correspondence

- `0803.tex` (`arXiv:2608.03126`): `eq:IN`, `eq:rel-fN`,
  the ODE identity (line 201), scaling and decay arguments in the proof of
  `thm:rel-counterexample`, and the Hölder bound on `I_N` (lines 419–426).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_03126

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Laplacian ContDiff

/-! ### Integrability of polynomial-times-cubic-exponential kernels -/

private lemma pow_le_one_add_pow {s : ℝ} (hs : 0 ≤ s) {j n : ℕ} (hjn : j ≤ n) :
    s ^ j ≤ 1 + s ^ n := by
  rcases le_or_gt s 1 with hs1 | hs1
  · exact (pow_le_one₀ hs hs1).trans (le_add_of_nonneg_right (pow_nonneg hs n))
  · exact (pow_le_pow_right₀ hs1.le hjn).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomials multiplied by a decaying cubic exponential `exp (-a * s ^ 3)` (`a > 0`) are
integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_cubic {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-(a * s ^ 3))) (Set.Ioi 0) volume := by
  let m : ℕ := k + 1
  let C : ℝ := 2 + 2 * (m.factorial : ℝ) / a ^ m
  have hC : 0 ≤ C := by positivity
  refine (integrable_inv_one_add_sq.integrableOn.const_mul C).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ ↦
      s ^ k * Real.exp (-(a * s ^ 3))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hexp1 : 1 ≤ Real.exp (a * s ^ 3) := Real.one_le_exp (by positivity)
    have hexpm := Real.pow_div_factorial_le_exp (a * s ^ 3) (by positivity) m
    have hsm : s ^ (3 * m) ≤ (m.factorial : ℝ) / a ^ m * Real.exp (a * s ^ 3) := by
      have h1 : a ^ m * s ^ (3 * m) ≤ (m.factorial : ℝ) * Real.exp (a * s ^ 3) := by
        rw [pow_mul, ← mul_pow]
        exact ((div_le_iff₀ (by positivity)).mp hexpm).trans_eq (mul_comm _ _)
      calc s ^ (3 * m) = (a ^ m * s ^ (3 * m)) / a ^ m := by field_simp [ha.ne']
        _ ≤ ((m.factorial : ℝ) * Real.exp (a * s ^ 3)) / a ^ m := by gcongr
        _ = (m.factorial : ℝ) / a ^ m * Real.exp (a * s ^ 3) := by ring
    have hpow : s ^ k * (1 + s ^ 2) ≤ C * Real.exp (a * s ^ 3) := by
      have hk1 := pow_le_one_add_pow hs.le (show k ≤ 3 * m by omega)
      have hk2 := pow_le_one_add_pow hs.le (show k + 2 ≤ 3 * m by omega)
      calc s ^ k * (1 + s ^ 2) = s ^ k + s ^ (k + 2) := by ring
        _ ≤ 2 * 1 + 2 * s ^ (3 * m) := by linarith
        _ ≤ 2 * Real.exp (a * s ^ 3) +
              2 * ((m.factorial : ℝ) / a ^ m * Real.exp (a * s ^ 3)) := by gcongr
        _ = C * Real.exp (a * s ^ 3) := by simp only [C]; ring
    have hpos1 : 0 < 1 + s ^ 2 := by positivity
    have hexp_pos : 0 < Real.exp (a * s ^ 3) := Real.exp_pos _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.le k) (Real.exp_pos _).le)]
    calc s ^ k * Real.exp (-(a * s ^ 3))
        = (s ^ k * (1 + s ^ 2)) * (Real.exp (a * s ^ 3))⁻¹ * (1 + s ^ 2)⁻¹ := by
          rw [Real.exp_neg]; field_simp [hpos1.ne', hexp_pos.ne']
      _ ≤ (C * Real.exp (a * s ^ 3)) * (Real.exp (a * s ^ 3))⁻¹ * (1 + s ^ 2)⁻¹ := by gcongr
      _ = C * (1 + s ^ 2)⁻¹ := by field_simp [hexp_pos.ne']

private lemma integrableOn_pow_mul_exp_cubic_add_linear {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-(a * s ^ 3) + b * s)) (Set.Ioi 0) volume := by
  let b₀ : ℝ := max b 0
  let R : ℝ := Real.sqrt (2 * b₀ / a)
  have hb₀ : 0 ≤ b₀ := le_max_right b 0
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ((integrableOn_pow_mul_exp_cubic (half_pos ha) k).const_mul
      (Real.exp (b₀ * R))).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ ↦
      s ^ k * Real.exp (-(a * s ^ 3) + b * s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hquad : b * s ≤ (a / 2) * s ^ 3 + b₀ * R := by
      have hbs : b * s ≤ b₀ * s := mul_le_mul_of_nonneg_right (le_max_left b 0) hs.le
      rcases le_or_gt s R with hsR | hsR
      · exact hbs.trans ((mul_le_mul_of_nonneg_left hsR hb₀).trans
          (le_add_of_nonneg_left (by positivity)))
      · have hsq : 2 * b₀ / a ≤ s ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ hR hsR.le 2)
        have hb_le : b₀ ≤ (a / 2) * s ^ 2 := by rw [div_le_iff₀ ha] at hsq; linarith
        calc b * s ≤ b₀ * s := hbs
          _ ≤ ((a / 2) * s ^ 2) * s := mul_le_mul_of_nonneg_right hb_le hs.le
          _ ≤ (a / 2) * s ^ 3 + b₀ * R := by linarith [mul_nonneg hb₀ hR]
    have hexp_le : Real.exp (-(a * s ^ 3) + b * s) ≤
        Real.exp (b₀ * R) * Real.exp (-(a / 2 * s ^ 3)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.le k) (Real.exp_pos _).le)]
    calc s ^ k * Real.exp (-(a * s ^ 3) + b * s)
        ≤ s ^ k * (Real.exp (b₀ * R) * Real.exp (-(a / 2 * s ^ 3))) := by gcongr
      _ = Real.exp (b₀ * R) * (s ^ k * Real.exp (-(a / 2 * s ^ 3))) := by ring

private lemma norm_exp_neg_I_mul (a b : ℝ) :
    ‖Complex.exp (-(Complex.I * (a : ℂ) * (b : ℂ)))‖ = 1 := by
  have hre : (-(Complex.I * (a : ℂ) * (b : ℂ))).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma hasDerivAt_exp_neg_I_mul_real (a b s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ) * (b : ℂ))))
      (Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ) * (b : ℂ))) *
        (-(Complex.I * (a : ℂ) * (b : ℂ)))) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have hlin : HasDerivAt (fun t : ℝ ↦ -(Complex.I * (a : ℂ) * (t : ℂ) * (b : ℂ)))
      (-(Complex.I * (a : ℂ) * (b : ℂ))) s := by
    simpa using ((hid.const_mul (Complex.I * (a : ℂ))).mul_const (b : ℂ)).fun_neg
  exact (Complex.hasDerivAt_exp _).comp s hlin

private lemma integrableOn_pow_mul_exp_third (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-(r ^ 3 / 3))) (Set.Ioi 0) volume := by
  simpa [div_eq_mul_inv, mul_comm] using
    integrableOn_pow_mul_exp_cubic (by norm_num : (0 : ℝ) < 1 / 3) k

/-! ### The one-frequency Kolmogorov integral and normalized integral -/

/-- The one-frequency Kolmogorov oscillatory integral `I_N(η)`. -/
def kolmogorovIntegral (N η : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η))

/-- The normalized Kolmogorov oscillatory integral `J(y) = I_1(y)`. -/
def normalizedIntegral (y : ℝ) : ℂ :=
  kolmogorovIntegral 1 y

/-- Definition of `kolmogorovIntegral`. -/
lemma kolmogorovIntegral_def (N η : ℝ) :
    kolmogorovIntegral N η = ∫ s in Set.Ioi (0 : ℝ),
      (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η)) :=
  rfl

/-- Definition of `normalizedIntegral`. -/
lemma normalizedIntegral_def (y : ℝ) :
    normalizedIntegral y = kolmogorovIntegral 1 y :=
  rfl

private lemma normalizedIntegral_eq_integral (y : ℝ) :
    normalizedIntegral y = ∫ r in Set.Ioi (0 : ℝ),
      (Real.exp (-(r ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * r * y)) := by
  simp [normalizedIntegral, kolmogorovIntegral]

private def kolmogorovDerivKernel (N : ℝ) (m : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  (-Complex.I * N * s) ^ m * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
    Complex.exp (-(Complex.I * N * s * z))

private def kolmogorovIntegralC (N : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), kolmogorovDerivKernel N 0 z s

private lemma kolmogorovIntegralC_ofReal (N η : ℝ) :
    kolmogorovIntegralC N (η : ℂ) = kolmogorovIntegral N η := by
  simp [kolmogorovIntegralC, kolmogorovDerivKernel, kolmogorovIntegral]

private lemma norm_kolmogorovDerivKernel_le {N : ℝ} (hN : 0 < N) (m : ℕ) {z : ℂ} {R : ℝ}
    (hzR : ‖z‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    ‖kolmogorovDerivKernel N m z s‖ ≤
      N ^ m * (s ^ m * Real.exp (-(N ^ 2 / 3 * s ^ 3) + N * R * s)) := by
  have hre : (-(Complex.I * (N : ℂ) * (s : ℂ) * z)).re ≤ N * R * s := by
    calc (-(Complex.I * (N : ℂ) * (s : ℂ) * z)).re
        ≤ ‖-(Complex.I * (N : ℂ) * (s : ℂ) * z)‖ := Complex.re_le_norm _
      _ = N * s * ‖z‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg hN.le, Real.norm_of_nonneg hs.le]
      _ ≤ N * s * R := by gcongr
      _ = N * R * s := by ring
  have hnorm : ‖(-Complex.I * (N : ℂ) * (s : ℂ)) ^ m‖ = N ^ m * s ^ m := by
    rw [norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hN.le,
      Real.norm_of_nonneg hs.le, mul_pow]
  calc ‖kolmogorovDerivKernel N m z s‖
      = ‖(-Complex.I * (N : ℂ) * (s : ℂ)) ^ m‖ *
          ‖(Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ)‖ *
          ‖Complex.exp (-(Complex.I * (N : ℂ) * (s : ℂ) * z))‖ := by
        simp only [kolmogorovDerivKernel, norm_mul]
    _ = N ^ m * s ^ m * Real.exp (-(N ^ 2 * s ^ 3 / 3)) *
          Real.exp (-(Complex.I * (N : ℂ) * (s : ℂ) * z)).re := by
        rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    _ ≤ N ^ m * s ^ m * Real.exp (-(N ^ 2 * s ^ 3 / 3)) * Real.exp (N * R * s) := by gcongr
    _ = N ^ m * (s ^ m * Real.exp (-(N ^ 2 / 3 * s ^ 3) + N * R * s)) := by
        rw [mul_assoc (N ^ m * s ^ m), ← Real.exp_add]
        ring_nf

private lemma continuous_kolmogorovDerivKernel (N : ℝ) (m : ℕ) (z : ℂ) :
    Continuous (kolmogorovDerivKernel N m z) := by
  change Continuous fun s : ℝ ↦
    (-Complex.I * N * s) ^ m * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * N * s * z))
  fun_prop

private lemma integrableOn_kolmogorovDerivKernel {N : ℝ} (hN : 0 < N) (m : ℕ) (z : ℂ) :
    IntegrableOn (kolmogorovDerivKernel N m z) (Set.Ioi 0) volume := by
  have ha : 0 < N ^ 2 / 3 := by positivity
  refine ((integrableOn_pow_mul_exp_cubic_add_linear ha (N * ‖z‖) m).const_mul
      (N ^ m)).mono' (continuous_kolmogorovDerivKernel N m z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_kolmogorovDerivKernel_le hN m le_rfl hs

private lemma hasDerivAt_kolmogorovDerivKernel_integral {N : ℝ} (hN : 0 < N) (m : ℕ) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ s in Set.Ioi (0 : ℝ), kolmogorovDerivKernel N m z s)
      (∫ s in Set.Ioi (0 : ℝ), kolmogorovDerivKernel N (m + 1) z₀ s) z₀ := by
  have ha : 0 < N ^ 2 / 3 := by positivity
  let bound : ℝ → ℝ :=
    fun s ↦ N ^ (m + 1) * (s ^ (m + 1) * Real.exp (-(N ^ 2 / 3 * s ^ 3) + N * (‖z₀‖ + 1) * s))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    (integrableOn_pow_mul_exp_cubic_add_linear ha (N * (‖z₀‖ + 1)) (m + 1)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun z s ↦ kolmogorovDerivKernel N m z s)
      (F' := fun z s ↦ kolmogorovDerivKernel N (m + 1) z s)
      (bound := bound) (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · filter_upwards with z
    exact (continuous_kolmogorovDerivKernel N m z).aestronglyMeasurable
  · exact integrableOn_kolmogorovDerivKernel hN m z₀
  · exact (continuous_kolmogorovDerivKernel N (m + 1) z₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) z hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : dist z z₀ < 1 := Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by rw [← dist_eq_norm]; linarith
        _ = ‖z₀‖ + 1 := add_comm _ _
    exact norm_kolmogorovDerivKernel_le hN (m + 1) hz_norm hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ z _
    have hlin : HasDerivAt (fun w : ℂ ↦ -(Complex.I * (N : ℂ) * (s : ℂ) * w))
        (-(Complex.I * (N : ℂ) * (s : ℂ))) z := by
      simpa [mul_assoc, neg_mul] using
        (hasDerivAt_id z).const_mul (-(Complex.I * (N : ℂ) * (s : ℂ)))
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(Complex.I * (N : ℂ) * (s : ℂ) * w)))
        (Complex.exp (-(Complex.I * (N : ℂ) * (s : ℂ) * z)) * (-(Complex.I * (N : ℂ) * (s : ℂ))))
        z :=
      (Complex.hasDerivAt_exp _).comp z hlin
    have hprod := hexp.const_mul
      ((-Complex.I * (N : ℂ) * (s : ℂ)) ^ m * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ))
    have hderiv_eq :
        (-Complex.I * (N : ℂ) * (s : ℂ)) ^ m * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
          (Complex.exp (-(Complex.I * (N : ℂ) * (s : ℂ) * z)) * -(Complex.I * (N : ℂ) * (s : ℂ))) =
          kolmogorovDerivKernel N (m + 1) z s := by
      simp only [kolmogorovDerivKernel, pow_add, pow_one]
      ring
    rw [hderiv_eq] at hprod
    exact hprod

/-- First derivative of `kolmogorovIntegral N` obtained by differentiating under the integral
sign. -/
theorem hasDerivAt_kolmogorovIntegral {N : ℝ} (hN : 0 < N) (η : ℝ) :
    HasDerivAt (kolmogorovIntegral N)
      (∫ s in Set.Ioi (0 : ℝ), (-Complex.I * N * s) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * N * s * η))) η := by
  have hC := (hasDerivAt_kolmogorovDerivKernel_integral hN 0 (η : ℂ)).comp_ofReal
  have hfun : (fun y : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), kolmogorovDerivKernel N 0 (y : ℂ) s) =
      kolmogorovIntegral N := by
    ext y
    exact kolmogorovIntegralC_ofReal N y
  rw [hfun] at hC
  have heq : (fun s : ℝ ↦ (-Complex.I * N * s) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * N * s * η))) =
      fun s : ℝ ↦ kolmogorovDerivKernel N 1 (η : ℂ) s := by
    ext s
    simp [kolmogorovDerivKernel]
  rw [heq]
  exact hC

/-- Formula for `deriv (kolmogorovIntegral N)` when `0 < N`. -/
theorem deriv_kolmogorovIntegral {N : ℝ} (hN : 0 < N) (η : ℝ) :
    deriv (kolmogorovIntegral N) η =
      ∫ s in Set.Ioi (0 : ℝ), (-Complex.I * N * s) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * N * s * η)) :=
  (hasDerivAt_kolmogorovIntegral hN η).deriv

/-- Second derivative of `kolmogorovIntegral N` obtained by differentiating under the integral
sign. -/
theorem hasDerivAt_deriv_kolmogorovIntegral {N : ℝ} (hN : 0 < N) (η : ℝ) :
    HasDerivAt (deriv (kolmogorovIntegral N))
      (∫ s in Set.Ioi (0 : ℝ), (-((N : ℂ) ^ 2 * s ^ 2)) *
        (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η))) η := by
  have hC := (hasDerivAt_kolmogorovDerivKernel_integral hN 1 (η : ℂ)).comp_ofReal
  have hfun : (fun y : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), kolmogorovDerivKernel N 1 (y : ℂ) s) =
      deriv (kolmogorovIntegral N) := by
    ext y
    rw [deriv_kolmogorovIntegral hN y]
    simp [kolmogorovDerivKernel]
  rw [hfun] at hC
  have heq : (fun s : ℝ ↦ (-((N : ℂ) ^ 2 * s ^ 2)) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * N * s * η))) =
      fun s : ℝ ↦ kolmogorovDerivKernel N (1 + 1) (η : ℂ) s := by
    ext s
    simp only [kolmogorovDerivKernel]
    rw [show (-Complex.I * (N : ℂ) * (s : ℂ)) ^ (1 + 1) =
        (-Complex.I) ^ 2 * (N : ℂ) ^ 2 * (s : ℂ) ^ 2 by ring, neg_sq, Complex.I_sq]
    ring
  rw [heq]
  exact hC

/-- Formula for `deriv (deriv (kolmogorovIntegral N))` when `0 < N`. -/
theorem deriv_deriv_kolmogorovIntegral {N : ℝ} (hN : 0 < N) (η : ℝ) :
    deriv (deriv (kolmogorovIntegral N)) η =
      ∫ s in Set.Ioi (0 : ℝ), (-((N : ℂ) ^ 2 * s ^ 2)) *
        (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η)) :=
  (hasDerivAt_deriv_kolmogorovIntegral hN η).deriv

/-- `kolmogorovIntegral N` is real-analytic (`ContDiff ℝ ⊤`) for `0 < N`. -/
theorem contDiff_kolmogorovIntegral {N : ℝ} (hN : 0 < N) :
    ContDiff ℝ ⊤ (kolmogorovIntegral N) := by
  have hdiff : Differentiable ℂ (kolmogorovIntegralC N) :=
    fun z ↦ (hasDerivAt_kolmogorovDerivKernel_integral hN 0 z).differentiableAt
  have hC : ContDiff ℝ ⊤ (kolmogorovIntegralC N) := hdiff.contDiff.restrict_scalars ℝ
  have hcomp : ContDiff ℝ ⊤ (fun η : ℝ ↦ kolmogorovIntegralC N (Complex.ofRealCLM η)) :=
    hC.comp Complex.ofRealCLM.contDiff
  convert hcomp using 1
  ext η
  exact (kolmogorovIntegralC_ofReal N η).symm

/-- `normalizedIntegral` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_normalizedIntegral : ContDiff ℝ ⊤ normalizedIntegral :=
  contDiff_kolmogorovIntegral zero_lt_one

/-- Exact second-order ODE identity satisfied by `kolmogorovIntegral N`:
`I_N''(η) - i N η I_N(η) = -1`. -/
theorem kolmogorovIntegral_ode {N : ℝ} (hN : 0 < N) (η : ℝ) :
    deriv (deriv (kolmogorovIntegral N)) η -
      Complex.I * (N : ℂ) * (η : ℂ) * kolmogorovIntegral N η = -1 := by
  let F : ℝ → ℂ := fun s ↦
    (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η))
  let F' : ℝ → ℂ := fun s ↦
    (-((N : ℂ) ^ 2 * s ^ 2)) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * N * s * η)) -
    (Complex.I * (N : ℂ) * (η : ℂ)) *
      ((Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η)))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' s) s := by
    intro s _
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(N ^ 2 * t ^ 3 / 3)) (-(N ^ 2 * s ^ 2)) s := by
      convert ((((hasDerivAt_pow 3 s).const_mul (N ^ 2)).div_const 3).fun_neg) using 1; ring
    have hexpR : HasDerivAt (fun t : ℝ ↦ (Real.exp (-(N ^ 2 * t ^ 3 / 3)) : ℂ))
        (((-(N ^ 2 * s ^ 2) * Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℝ) : ℂ)) s := by
      simpa [mul_comm] using hpoly.exp.ofReal_comp
    convert hexpR.mul (hasDerivAt_exp_neg_I_mul_real N η s) using 1
    simp only [F', Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring
  have hint1 : IntegrableOn (fun s : ℝ ↦ (-((N : ℂ) ^ 2 * s ^ 2)) *
      (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η)))
      (Set.Ioi 0) volume := by
    rw [show (fun s : ℝ ↦ (-((N : ℂ) ^ 2 * s ^ 2)) * (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * N * s * η))) = kolmogorovDerivKernel N 2 (η : ℂ) by
      ext s; simp only [kolmogorovDerivKernel, mul_pow, neg_sq, Complex.I_sq]; ring]
    exact integrableOn_kolmogorovDerivKernel hN 2 (η : ℂ)
  have hint2 : IntegrableOn (fun s : ℝ ↦ (Complex.I * (N : ℂ) * (η : ℂ)) *
      ((Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η))))
      (Set.Ioi 0) volume := by
    rw [show (fun s : ℝ ↦ (Complex.I * (N : ℂ) * (η : ℂ)) *
        ((Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * N * s * η)))) =
        fun s : ℝ ↦ (Complex.I * (N : ℂ) * (η : ℂ)) * kolmogorovDerivKernel N 0 (η : ℂ) s by
      ext s; simp [kolmogorovDerivKernel]]
    exact (integrableOn_kolmogorovDerivKernel hN 0 (η : ℂ)).const_mul
      (Complex.I * (N : ℂ) * (η : ℂ))
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun s : ℝ ↦ ‖F s‖) = fun s : ℝ ↦ Real.exp (-(N ^ 2 * s ^ 3 / 3)) := by
      ext s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show Complex.I * (N : ℂ) * (s : ℂ) * (η : ℂ) = Complex.I * ((N * s : ℝ) : ℂ) * (η : ℂ) by
          push_cast; ring,
        norm_exp_neg_I_mul, mul_one]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop
        (by positivity : 0 < N ^ 2)).atTop_div_const (by norm_num)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
  rw [show F 0 = 1 by simp [F], zero_sub, integral_sub hint1 hint2] at hftc
  rw [deriv_deriv_kolmogorovIntegral hN η, kolmogorovIntegral_def, ← integral_const_mul]
  exact hftc

/-! ### Scaling relations, bounds, Hölder continuity, and asymptotic decay -/

/-- Scaling identity `I_N(η) = N ^ (-2/3) * J(N ^ (1/3) * η)` for `0 < N`. -/
theorem kolmogorovIntegral_eq_rpow_normalizedIntegral {N : ℝ} (hN : 0 < N) (η : ℝ) :
    kolmogorovIntegral N η =
      ((N ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * normalizedIntegral (N ^ (1 / 3 : ℝ) * η) := by
  let b : ℝ := N ^ (2 / 3 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hN (2 / 3 : ℝ)
  have hb3 : b ^ 3 = N ^ 2 := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  have hb1 : b * N ^ (1 / 3 : ℝ) = N := by
    dsimp [b]; rw [← Real.rpow_add hN]; norm_num
  have hsub : (fun s : ℝ ↦ (Real.exp (-(N ^ 2 * s ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * N * s * η))) =
      fun s : ℝ ↦ (fun r : ℝ ↦ (Real.exp (-(r ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * (r : ℂ) * ((N ^ (1 / 3 : ℝ) * η : ℝ) : ℂ)))) (b * s) := by
    ext s
    have hpow : N ^ 2 * s ^ 3 / 3 = (b * s) ^ 3 / 3 := by rw [mul_pow, hb3]
    have hlin : (N : ℂ) * (s : ℂ) * (η : ℂ) =
        ((b * s : ℝ) : ℂ) * ((N ^ (1 / 3 : ℝ) * η : ℝ) : ℂ) := by
      exact_mod_cast show N * s * η = (b * s) * (N ^ (1 / 3 : ℝ) * η) by
        calc N * s * η = (b * N ^ (1 / 3 : ℝ)) * s * η := by rw [hb1]
          _ = (b * s) * (N ^ (1 / 3 : ℝ) * η) := by ring
    rw [hpow]; simp only [mul_assoc, hlin]
  rw [kolmogorovIntegral_def, hsub, integral_comp_mul_left_Ioi
    (fun r : ℝ ↦ (Real.exp (-(r ^ 3 / 3)) : ℂ) *
      Complex.exp (-(Complex.I * (r : ℂ) * ((N ^ (1 / 3 : ℝ) * η : ℝ) : ℂ)))) 0 hb,
    mul_zero, ← normalizedIntegral_eq_integral, Complex.real_smul, Real.rpow_neg hN.le]

/-- First-derivative scaling `I_N'(η) = N ^ (-1/3) * J'(N ^ (1/3) * η)` for `0 < N`. -/
theorem deriv_kolmogorovIntegral_eq_rpow {N : ℝ} (hN : 0 < N) (η : ℝ) :
    deriv (kolmogorovIntegral N) η =
      ((N ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * deriv normalizedIntegral (N ^ (1 / 3 : ℝ) * η) := by
  have hJ : HasDerivAt normalizedIntegral
      (deriv normalizedIntegral (N ^ (1 / 3 : ℝ) * η)) (N ^ (1 / 3 : ℝ) * η) :=
    (contDiff_normalizedIntegral.differentiable (by simp) _).hasDerivAt
  have hlin : HasDerivAt (fun y : ℝ ↦ N ^ (1 / 3 : ℝ) * y) (N ^ (1 / 3 : ℝ)) η := by
    simpa using (hasDerivAt_id η).const_mul (N ^ (1 / 3 : ℝ))
  have hmul := (hJ.scomp η hlin).const_mul ((N ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
  have hfun : (fun y : ℝ ↦ ((N ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
      (normalizedIntegral ∘ fun y : ℝ ↦ N ^ (1 / 3 : ℝ) * y) y) = kolmogorovIntegral N := by
    ext y; exact (kolmogorovIntegral_eq_rpow_normalizedIntegral hN y).symm
  rw [hfun] at hmul
  rw [hmul.deriv, Complex.real_smul]
  have hrpow : N ^ (-(2 / 3 : ℝ)) * N ^ (1 / 3 : ℝ) = N ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hN]; norm_num
  rw [← mul_assoc, ← Complex.ofReal_mul, hrpow]

/-- Second-derivative scaling `I_N''(η) = J''(N ^ (1/3) * η)` for `0 < N`. -/
theorem deriv_deriv_kolmogorovIntegral_eq {N : ℝ} (hN : 0 < N) (η : ℝ) :
    deriv (deriv (kolmogorovIntegral N)) η =
      deriv (deriv normalizedIntegral) (N ^ (1 / 3 : ℝ) * η) := by
  have hJ'' : HasDerivAt (deriv normalizedIntegral)
      (deriv (deriv normalizedIntegral) (N ^ (1 / 3 : ℝ) * η)) (N ^ (1 / 3 : ℝ) * η) := by
    rw [show normalizedIntegral = kolmogorovIntegral 1 from funext normalizedIntegral_def]
    exact (hasDerivAt_deriv_kolmogorovIntegral zero_lt_one
      (N ^ (1 / 3 : ℝ) * η)).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun y : ℝ ↦ N ^ (1 / 3 : ℝ) * y) (N ^ (1 / 3 : ℝ)) η := by
    simpa using (hasDerivAt_id η).const_mul (N ^ (1 / 3 : ℝ))
  have hmul := (hJ''.scomp η hlin).const_mul ((N ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  have hfun : (fun y : ℝ ↦ ((N ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
      (deriv normalizedIntegral ∘ fun y : ℝ ↦ N ^ (1 / 3 : ℝ) * y) y) =
      deriv (kolmogorovIntegral N) := by
    ext y; exact (deriv_kolmogorovIntegral_eq_rpow hN y).symm
  rw [hfun] at hmul
  rw [hmul.deriv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hN]
  simp

/-- Positivity of the reference integral `∫ r > 0, exp (-r ^ 3 / 3) dr`. -/
theorem integral_exp_neg_cubic_pos :
    0 < ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-(r ^ 3 / 3))) (Set.Ioi 0) volume := by
    simpa using integrableOn_pow_mul_exp_third 0
  rw [integral_pos_iff_support_of_nonneg (fun r ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun r : ℝ ↦ Real.exp (-(r ^ 3 / 3))) = Set.univ := by
    ext r
    simp [Real.exp_ne_zero]
  rw [hsupp, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioi]
  simp

/-- Uniform bound `‖J(y)‖ ≤ ∫ r > 0, exp (-r ^ 3 / 3) dr`. -/
theorem norm_normalizedIntegral_le (y : ℝ) :
    ‖normalizedIntegral y‖ ≤ ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) := by
  rw [normalizedIntegral_eq_integral]
  have hnorm : (fun r : ℝ ↦
      ‖(Real.exp (-(r ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * r * y))‖) =
      fun r : ℝ ↦ Real.exp (-(r ^ 3 / 3)) := by
    ext r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_exp_neg_I_mul, mul_one]
  calc ‖∫ r in Set.Ioi (0 : ℝ),
        (Real.exp (-(r ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * r * y))‖
      ≤ ∫ r in Set.Ioi (0 : ℝ),
          ‖(Real.exp (-(r ^ 3 / 3)) : ℂ) * Complex.exp (-(Complex.I * r * y))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) := by rw [hnorm]

/-- Uniform bound `‖I_N(η)‖ ≤ C_0 * N ^ (-2/3)` for `0 < N`. -/
theorem norm_kolmogorovIntegral_le {N : ℝ} (hN : 0 < N) (η : ℝ) :
    ‖kolmogorovIntegral N η‖ ≤
      (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))) * N ^ (-(2 / 3 : ℝ)) := by
  rw [kolmogorovIntegral_eq_rpow_normalizedIntegral hN η, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hN _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_normalizedIntegral_le _)
    (Real.rpow_pos_of_pos hN _).le

/-- Uniform bound `‖J'(y)‖ ≤ ∫ r > 0, r * exp (-r ^ 3 / 3) dr`. -/
theorem norm_deriv_normalizedIntegral_le (y : ℝ) :
    ‖deriv normalizedIntegral y‖ ≤ ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 3 / 3)) := by
  have hnorm : normalizedIntegral = kolmogorovIntegral 1 := funext normalizedIntegral_def
  rw [hnorm]
  have h1 : deriv (kolmogorovIntegral 1) y =
      ∫ r in Set.Ioi (0 : ℝ), (-Complex.I * r) * (Real.exp (-(r ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * r * y)) := by
    simpa using deriv_kolmogorovIntegral zero_lt_one y
  rw [h1]
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 3 / 3))) (Set.Ioi 0) volume := by
    simpa using integrableOn_pow_mul_exp_third 1
  calc ‖∫ r in Set.Ioi (0 : ℝ), (-Complex.I * r) * (Real.exp (-(r ^ 3 / 3)) : ℂ) *
        Complex.exp (-(Complex.I * r * y))‖
      ≤ ∫ r in Set.Ioi (0 : ℝ), ‖(-Complex.I * r) * (Real.exp (-(r ^ 3 / 3)) : ℂ) *
          Complex.exp (-(Complex.I * r * y))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 3 / 3)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_neg_I_mul, mul_one]

/-- Global `α`-Hölder continuity of `normalizedIntegral` for `α ∈ (0, 1)`. -/
theorem norm_normalizedIntegral_sub_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ y y' : ℝ,
      ‖normalizedIntegral y - normalizedIntegral y'‖ ≤ C * |y - y'| ^ α := by
  let C₀ : ℝ := ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))
  let C₁ : ℝ := ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 3 / 3))
  have hC₀ : 0 < C₀ := integral_exp_neg_cubic_pos
  have hC₁ : 0 ≤ C₁ :=
    setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
      mul_nonneg hr.le (Real.exp_pos _).le
  refine ⟨max (2 * C₀) C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun y y' ↦ ?_⟩
  rcases le_or_gt |y - y'| 1 with hle | hgt
  · have hlip : ‖normalizedIntegral y - normalizedIntegral y'‖ ≤ C₁ * |y - y'| := by
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ contDiff_normalizedIntegral.differentiable (by simp) z)
        (fun z _ ↦ norm_deriv_normalizedIntegral_le z) trivial trivial
    have hrpow : |y - y'| ≤ |y - y'| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg (y - y')) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα₀.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle hα₁.le
    calc ‖normalizedIntegral y - normalizedIntegral y'‖ ≤ C₁ * |y - y'| := hlip
      _ ≤ C₁ * |y - y'| ^ α := mul_le_mul_of_nonneg_left hrpow hC₁
      _ ≤ max (2 * C₀) C₁ * |y - y'| ^ α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) α)
  · have hbdd : ‖normalizedIntegral y - normalizedIntegral y'‖ ≤ 2 * C₀ :=
      (norm_sub_le _ _).trans <| by
        linarith [norm_normalizedIntegral_le y, norm_normalizedIntegral_le y']
    calc ‖normalizedIntegral y - normalizedIntegral y'‖ ≤ 2 * C₀ * 1 := by linarith
      _ ≤ 2 * C₀ * |y - y'| ^ α :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hα₀.le) (by positivity)
      _ ≤ max (2 * C₀) C₁ * |y - y'| ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) α)

/-- `J''(0) = -1`. -/
@[simp]
theorem deriv_deriv_normalizedIntegral_zero :
    deriv (deriv normalizedIntegral) 0 = -1 := by
  rw [show normalizedIntegral = kolmogorovIntegral 1 from funext normalizedIntegral_def]
  simpa using kolmogorovIntegral_ode zero_lt_one 0

/-- Integration-by-parts decay `‖J''(Y)‖ ≤ C / Y` for `Y > 0`. -/
theorem norm_deriv_deriv_normalizedIntegral_le_div :
    ∃ C > 0, ∀ Y : ℝ, 0 < Y → ‖deriv (deriv normalizedIntegral) Y‖ ≤ C / Y := by
  let C₂ : ℝ := ∫ r in Set.Ioi (0 : ℝ), (2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3))
  have hintC₂ : IntegrableOn (fun r : ℝ ↦ (2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3)))
      (Set.Ioi 0) volume := by
    rw [show (fun r : ℝ ↦ (2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3))) =
        fun r : ℝ ↦ 2 * (r * Real.exp (-(r ^ 3 / 3))) + r ^ 4 * Real.exp (-(r ^ 3 / 3)) by
      ext r; ring]
    exact (((by simpa using integrableOn_pow_mul_exp_third 1 :
      IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 3 / 3))) (Set.Ioi 0) volume).const_mul 2).add
      (integrableOn_pow_mul_exp_third 4))
  have hC₂_pos : 0 < C₂ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun r : ℝ ↦ (2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3))) := by
        intro r (hr : 0 < r)
        simp only [Function.mem_support, ne_eq, mul_eq_zero, (Real.exp_pos _).ne', or_false]
        positivity
      rw [Measure.restrict_apply (measurableSet_support
        (by fun_prop : Measurable fun r : ℝ ↦ (2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3)))),
        Set.inter_eq_right.mpr hsupp, Real.volume_Ioi]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    · exact hintC₂
  refine ⟨C₂, hC₂_pos, fun Y hY ↦ ?_⟩
  let g : ℝ → ℂ := fun r ↦ ((r ^ 2 * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun r ↦ (((2 * r - r ^ 4) * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)
  let h : ℝ → ℂ := fun r ↦ Complex.exp (-(Complex.I * r * Y)) / (-Complex.I * Y)
  let h' : ℝ → ℂ := fun r ↦ Complex.exp (-(Complex.I * r * Y))
  have hnh : ∀ r : ℝ, ‖h r‖ = Y⁻¹ := fun r ↦ by
    simp only [h, norm_div, norm_exp_neg_I_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hY.le, one_div]
  have hbound_g'h : ∀ r : ℝ, 0 < r →
      ‖g' r * h r‖ ≤ Y⁻¹ * ((2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3))) := by
    intro r hr
    have habs : |2 * r - r ^ 4| ≤ 2 * r + r ^ 4 := by
      rw [abs_le]
      constructor <;> linarith [pow_nonneg hr.le 4]
    rw [norm_mul, hnh r, mul_comm _ Y⁻¹]
    gcongr
    simp only [g', Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t ↦ g t * h t)
      (g' r * h r + g r * h' r) r := by
    intro r _
    have hgR : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 3 / 3)))
        ((2 * r - r ^ 4) * Real.exp (-(r ^ 3 / 3))) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have hcub : HasDerivAt (fun t : ℝ ↦ -(t ^ 3 / 3)) (-(r ^ 2)) r := by
        convert (((hasDerivAt_pow 3 r).div_const 3).neg) using 1; ring
      convert hsq.mul hcub.exp using 1; ring
    have hg : HasDerivAt g (g' r) r := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hgR
    have hh : HasDerivAt h (h' r) r := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (Y : ℂ))))
          (Complex.exp (-(Complex.I * (r : ℂ) * (Y : ℂ))) * (-(Complex.I * (Y : ℂ)))) r := by
        simpa using hasDerivAt_exp_neg_I_mul_real 1 Y r
      have hh' := hexp.div_const (-Complex.I * (Y : ℂ))
      convert hh' using 1
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
      dsimp only [h']; field_simp [hYc]
    exact hg.mul hh
  have hint_gh' : IntegrableOn (fun r ↦ g r * h' r) (Set.Ioi 0) volume := by
    refine (integrableOn_pow_mul_exp_third 2).mono'
      (by fun_prop : Continuous fun r ↦ g r * h' r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    simp only [g, h', norm_mul, Complex.norm_real, norm_exp_neg_I_mul, mul_one]
    rw [Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint_g'h : IntegrableOn (fun r ↦ g' r * h r) (Set.Ioi 0) volume := by
    refine (hintC₂.const_mul Y⁻¹).mono'
      (by fun_prop : Continuous fun r ↦ g' r * h r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact hbound_g'h r hr
  have htend : Tendsto (fun r ↦ g r * h r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ ↦ 3 / Y / r) atTop (𝓝 0))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    have hpow1 : r ^ 3 / 3 ≤ Real.exp (r ^ 3 / 3) := by
      simpa using Real.pow_div_factorial_le_exp (r ^ 3 / 3) (by positivity) 1
    have hbound : r ^ 2 * Real.exp (-(r ^ 3 / 3)) ≤ 3 / r := by
      rw [Real.exp_neg]
      calc r ^ 2 * (Real.exp (r ^ 3 / 3))⁻¹ ≤ r ^ 2 * (r ^ 3 / 3)⁻¹ := by gcongr
        _ = 3 / r := by field_simp [hr.ne']
    rw [norm_mul, hnh r]
    simp only [g, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg r)
      (Real.exp_pos _).le)]
    calc r ^ 2 * Real.exp (-(r ^ 3 / 3)) * Y⁻¹ ≤ (3 / r) * Y⁻¹ := by gcongr
      _ = 3 / Y / r := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_g'h.add hint_gh') htend
  rw [show g 0 * h 0 = 0 by simp [g], sub_zero, integral_add hint_g'h hint_gh'] at hftc
  have hibp : ∫ r in Set.Ioi (0 : ℝ), g r * h' r = - ∫ r in Set.Ioi (0 : ℝ), g' r * h r :=
    eq_neg_of_add_eq_zero_right hftc
  have hJ'' : deriv (deriv normalizedIntegral) Y = - ∫ r in Set.Ioi (0 : ℝ), g r * h' r := by
    rw [show normalizedIntegral = kolmogorovIntegral 1 from funext normalizedIntegral_def,
      deriv_deriv_kolmogorovIntegral zero_lt_one Y, ← integral_neg]
    congr 1; ext r
    simp only [g, h', Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, one_pow,
      one_mul, mul_one]; ring
  rw [hJ'', hibp, neg_neg]
  calc ‖∫ r in Set.Ioi (0 : ℝ), g' r * h r‖
      ≤ ∫ r in Set.Ioi (0 : ℝ), ‖g' r * h r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), Y⁻¹ * ((2 * r + r ^ 4) * Real.exp (-(r ^ 3 / 3))) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hintC₂.const_mul Y⁻¹) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact hbound_g'h r hr
    _ = C₂ / Y := by rw [integral_const_mul, div_eq_inv_mul]

/-- Existence of `Y > 0` where `|Re J''(Y) - Re J''(0)| ≥ 1 / 2`. -/
theorem exists_pos_abs_re_deriv_deriv_normalizedIntegral_sub_ge :
    ∃ Y : ℝ, 0 < Y ∧
      (1 / 2 : ℝ) ≤ |(deriv (deriv normalizedIntegral) Y).re -
        (deriv (deriv normalizedIntegral) 0).re| := by
  obtain ⟨C, hC, hbound⟩ := norm_deriv_deriv_normalizedIntegral_le_div
  refine ⟨2 * C, by positivity, ?_⟩
  have hY : ‖deriv (deriv normalizedIntegral) (2 * C)‖ ≤ 1 / 2 := by
    calc ‖deriv (deriv normalizedIntegral) (2 * C)‖
        ≤ C / (2 * C) := hbound (2 * C) (by positivity)
      _ = 1 / 2 := by field_simp [hC.ne']
  have hre : |(deriv (deriv normalizedIntegral) (2 * C)).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans hY
  rw [deriv_deriv_normalizedIntegral_zero]
  simp only [Complex.neg_re, Complex.one_re, sub_neg_eq_add]
  have hge : 1 / 2 ≤ (deriv (deriv normalizedIntegral) (2 * C)).re + 1 := by
    linarith [(abs_le.mp hre).1]
  exact hge.trans (le_abs_self _)

/-! ### Smooth Kolmogorov solution `u_N` and forcing `s_N` -/

/-- The smooth stationary Kolmogorov mode `u_N(x, v) = Re (exp (i N x_0) I_N(v_0))`. -/
def kolmogorovMode (N : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Complex.exp (Complex.I * N * x 0) * kolmogorovIntegral N (v 0)).re

/-- The forcing mode `s_N(x) = cos (N x_0)`. -/
def forcingMode (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cos (N * x 0)

/-- Definition of `kolmogorovMode`. -/
lemma kolmogorovMode_def (N : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    kolmogorovMode N x v = (Complex.exp (Complex.I * N * x 0) * kolmogorovIntegral N (v 0)).re :=
  rfl

/-- Definition of `forcingMode`. -/
lemma forcingMode_def (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    forcingMode N x = Real.cos (N * x 0) :=
  rfl

/-- `kolmogorovMode N` is jointly smooth (`ContDiff ℝ ⊤`) in `(x, v)` for `0 < N`. -/
theorem contDiff_kolmogorovMode {N : ℝ} (hN : 0 < N) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      kolmogorovMode N p.1 p.2) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hp1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Complex.I * (N : ℂ) * Complex.ofRealCLM (p₀ p.1)) :=
    (contDiff_const (c := Complex.I * (N : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp (p₀.contDiff.comp contDiff_fst))
  have hx : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (N : ℂ) * Complex.ofRealCLM (p₀ p.1))) :=
    ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp hp1
  have hv : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      kolmogorovIntegral N (p₀ p.2)) :=
    (contDiff_kolmogorovIntegral hN).comp (p₀.contDiff.comp contDiff_snd)
  convert Complex.reCLM.contDiff.comp (hx.mul hv) using 1
  ext p
  simp [kolmogorovMode_def, p₀, mul_assoc]

/-- `forcingMode N` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_forcingMode (N : ℝ) : ContDiff ℝ ⊤ (forcingMode N) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  convert (Real.contDiff_cos (n := ⊤)).comp ((contDiff_const (c := N)).mul p₀.contDiff) using 1
  ext x; rfl

/-- Spatial Fréchet derivative of `kolmogorovMode N · v` applied to `w`. -/
theorem fderiv_kolmogorovMode_x_apply (N : ℝ) (x v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ kolmogorovMode N y v) x w =
      (Complex.I * (N : ℂ) * Complex.exp (Complex.I * N * x 0) *
        kolmogorovIntegral N (v 0)).re * w 0 := by
  let c : ℂ := kolmogorovIntegral N (v 0)
  have hg : HasDerivAt (fun t : ℝ ↦ (Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) * c).re)
      (Complex.I * (N : ℂ) * Complex.exp (Complex.I * (N : ℂ) * (x 0 : ℂ)) * c).re (x 0) := by
    have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * (N : ℂ) * z)
        (Complex.I * (N : ℂ)) (x 0 : ℂ) := by
      simpa using (hasDerivAt_id (x 0 : ℂ)).const_mul (Complex.I * (N : ℂ))
    have hexpR := (((Complex.hasDerivAt_exp _).comp (x 0 : ℂ) hlin).mul_const c).comp_ofReal
    have hre : HasDerivAt (fun t : ℝ ↦ (Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) * c).re)
        (Complex.reCLM
          (Complex.exp (Complex.I * (N : ℂ) * (x 0 : ℂ)) * (Complex.I * (N : ℂ)) * c))
        (x 0) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x 0) hexpR
    convert hre using 1
    rw [Complex.reCLM_apply]; ring_nf
  have hcomp : HasFDerivAt (fun y ↦ kolmogorovMode N y v)
      ((Complex.I * (N : ℂ) * Complex.exp (Complex.I * (N : ℂ) * (x 0 : ℂ)) * c).re •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    have h0 := hg.comp_hasFDerivAt x
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hfun : (fun t : ℝ ↦ (Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) * c).re) ∘
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
        fun y ↦ kolmogorovMode N y v := by
      ext y; simp [kolmogorovMode_def, c, mul_assoc]
    rw [hfun] at h0; exact h0
  rw [hcomp.fderiv]; simp [c, mul_assoc, smul_eq_mul]

/-- Transport term `⟪v, ∇_x kolmogorovMode N x v⟫_ℝ`. -/
theorem inner_v_gradient_kolmogorovMode (N : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, gradient (fun y ↦ kolmogorovMode N y v) x⟫_ℝ =
      (Complex.I * (N : ℂ) * (v 0 : ℂ) * Complex.exp (Complex.I * N * x 0) *
        kolmogorovIntegral N (v 0)).re := by
  rw [inner_gradient_right, starRingEnd_apply, star_trivial, fderiv_kolmogorovMode_x_apply]
  have hre : (Complex.I * (N : ℂ) * Complex.exp (Complex.I * N * x 0) *
      kolmogorovIntegral N (v 0)).re * v 0 =
      ((v 0 : ℂ) * (Complex.I * (N : ℂ) * Complex.exp (Complex.I * N * x 0) *
        kolmogorovIntegral N (v 0))).re := by
    simp [Complex.mul_re]; ring
  rw [hre]; congr 1; ring

/-- Velocity Laplacian `Δ_v kolmogorovMode N x v` for `0 < N`. -/
theorem laplacian_kolmogorovMode_v {N : ℝ} (hN : 0 < N) (x v : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun w ↦ kolmogorovMode N x w) v =
      (Complex.exp (Complex.I * N * x 0) * deriv (deriv (kolmogorovIntegral N)) (v 0)).re := by
  let c : ℂ := Complex.exp (Complex.I * N * x 0)
  let g : ℝ → ℂ := fun t ↦ c * kolmogorovIntegral N t
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hg : ContDiff ℝ ⊤ g := contDiff_const.mul (contDiff_kolmogorovIntegral hN)
  have hF : ContDiff ℝ ⊤ (fun w ↦ g (L w)) := hg.comp L.contDiff
  have hfun : (fun w ↦ kolmogorovMode N x w) = Complex.reCLM ∘ (fun w ↦ g (L w)) := by
    ext w
    simp [kolmogorovMode_def, g, c, L]
  rw [hfun, (hF.contDiffAt.of_le le_top).laplacian_CLM_comp_left]
  simp only [Function.comp_apply, Complex.reCLM_apply]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun w ↦ g (L w)) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  have hcomp : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (fun w ↦ g (L w)) v
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      iteratedFDeriv ℝ 2 g (L v)
        ![L (EuclideanSpace.basisFun (Fin 3) ℝ i), L (EuclideanSpace.basisFun (Fin 3) ℝ i)] := by
    intro i
    have hi := L.iteratedFDeriv_comp_right hg v (i := 2) le_top
    change iteratedFDeriv ℝ 2 (g ∘ L) v _ = _
    rw [hi]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; ext j; fin_cases j <;> rfl
  simp_rw [hcomp]
  have hzero : iteratedFDeriv ℝ 2 g (L v) ![0, 0] = 0 :=
    (iteratedFDeriv ℝ 2 g (L v)).map_coord_zero (0 : Fin 2) rfl
  rw [Fin.sum_univ_three, show L (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 by simp [L],
    show L (EuclideanSpace.basisFun (Fin 3) ℝ 1) = 0 by simp [L],
    show L (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 by simp [L],
    hzero, add_zero, add_zero]
  have htwo : iteratedFDeriv ℝ 2 g (L v) ![1, 1] = iteratedDeriv 2 g (L v) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    congr 1; ext i; fin_cases i <;> rfl
  rw [htwo, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv g = fun t ↦ c * deriv (kolmogorovIntegral N) t := by
    ext t
    exact ((contDiff_kolmogorovIntegral hN).differentiable (by simp) t).hasDerivAt.const_mul
      c |>.deriv
  rw [hd1, deriv_const_mul _ (hasDerivAt_deriv_kolmogorovIntegral hN (L v)).differentiableAt]
  rfl

/-- The smooth mode `kolmogorovMode N` solves the stationary kinetic Fokker-Planck equation
`∂_t u_N + v · ∇_x u_N = Δ_v u_N + s_N(x)` for `0 < N`. -/
theorem kolmogorovMode_solves_pde {N : ℝ} (hN : 0 < N) :
    ∀ t : ℝ, ∀ x v : EuclideanSpace ℝ (Fin 3),
      deriv (fun _ : ℝ ↦ kolmogorovMode N x v) t +
        ⟪v, gradient (fun y ↦ kolmogorovMode N y v) x⟫_ℝ =
      Δ (fun w ↦ kolmogorovMode N x w) v + forcingMode N x := by
  intro t x v
  rw [deriv_const, zero_add, inner_v_gradient_kolmogorovMode,
    laplacian_kolmogorovMode_v hN, forcingMode_def]
  have hcos : Real.cos (N * x 0) = (Complex.exp (Complex.I * N * x 0)).re := by
    rw [show Complex.I * (N : ℂ) * (x 0 : ℂ) = ((N * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hcos, ← Complex.add_re]
  congr 1
  have hode' : deriv (deriv (kolmogorovIntegral N)) (v 0) + 1 =
      Complex.I * (N : ℂ) * (v 0 : ℂ) * kolmogorovIntegral N (v 0) := by
    linear_combination kolmogorovIntegral_ode hN (v 0)
  calc Complex.I * (N : ℂ) * (v 0 : ℂ) * Complex.exp (Complex.I * N * x 0) *
        kolmogorovIntegral N (v 0)
      = Complex.exp (Complex.I * N * x 0) *
          (Complex.I * (N : ℂ) * (v 0 : ℂ) * kolmogorovIntegral N (v 0)) := by ring
    _ = Complex.exp (Complex.I * N * x 0) *
          (deriv (deriv (kolmogorovIntegral N)) (v 0) + 1) := by rw [← hode']
    _ = Complex.exp (Complex.I * N * x 0) * deriv (deriv (kolmogorovIntegral N)) (v 0) +
          Complex.exp (Complex.I * N * x 0) := by ring

end Papers.arxiv_2608_03126

end
