module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.PerturbationTheory
public import Papers.arxiv_2605_20019.TransitionDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cavity-Driven Transition Amplitudes, Smooth Pulses, and Closure (§6.4)

Formalizes Subsections 6.4.3–6.4.5 of `MovingBoundRev.tex` (`864-899`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Monochromatic parametric pump** ($\chi(t) = \chi_0 \cos(\Omega t)$): closed-form first-order
  amplitude away from $\Omega = \pm \Delta_n^{\tau\sigma}$, $O(1/|\Delta - \Omega| + 1/|\Delta +
  \Omega|)$ off-resonance bound, exact on-resonance formula, and linear-in-$T$ resonant growth.
* **Smooth envelope pulse** ($\chi_{\mathrm{p}}(t) = \chi_0 \sin^2(\pi t / T) \cos(\Omega t)$):
  endpoint vanishing of value and derivative, exact closed-form resonant first-order amplitude, and
  unconditional strict positivity of the resonant transition probability.
* **Literal cavity closure condition**: characterization $\omega_c(T) = \omega_c(0) \iff
  \int_0^T \chi(t)\,dt = 0$ via $\frac{1}{2}\ln(\omega_c(T)/\omega_c(0))$, together with a witness
  showing that physically closed resonant monochromatic and active-drive protocols both yield
  strictly positive first-order transition probabilities.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory

private lemma ofReal_sin_eq (x : ℝ) : (Real.sin x : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
      (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, div_eq_div_iff (by norm_num) (mul_ne_zero two_ne_zero
    Complex.I_ne_zero), show -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) by ring,
    show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring]
  calc (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) * Complex.I *
        (2 * Complex.I)
      = 2 * (Complex.I * Complex.I) *
        (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) := by ring
    _ = -2 * (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) := by
        rw [Complex.I_mul_I]; ring
    _ = _ := by ring

private lemma ofReal_cos_eq (x : ℝ) : (Real.cos x : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring,
    show -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) by ring]

private lemma intervalIntegral_exp_I_mul {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((c * T : ℝ) : ℂ)) - 1) / (Complex.I * (c : ℂ)) := by
  have hc' : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * (c : ℂ)) * (t : ℂ)) := by
    ext t; push_cast; ring_nf
  rw [heq, integral_exp_mul_complex hc']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul, mul_assoc]

/-! ### 3. Monochromatic Parametric Pump (`MovingBoundRev.tex:864-878`) -/

private lemma monochromatic_integrand_split (χ₀ Ω Δ t : ℝ) :
    (monochromaticChi χ₀ Ω t : ℂ) * Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) =
      ((χ₀ / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (((Δ + Ω) * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (((Δ - Ω) * t : ℝ) : ℂ))) := by
  rw [monochromaticChi_apply, Complex.ofReal_mul, ofReal_cos_eq]; push_cast
  have h1 : Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Δ + Ω) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Δ - Ω) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  push_cast at h1 h2 ⊢
  calc (χ₀ : ℂ) * ((Complex.exp (Complex.I * ((Ω : ℂ) * (t : ℂ))) +
          Complex.exp (-Complex.I * ((Ω : ℂ) * (t : ℂ)))) / 2) *
        Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))
      = ((χ₀ : ℂ) / 2) * (Complex.exp (Complex.I * ((Ω : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) +
          Complex.exp (-Complex.I * ((Ω : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))) := by ring
    _ = _ := by rw [h1, h2]

private lemma intervalIntegrable_exp_I_mul (c T : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) volume 0 T :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 T

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ 2 := by
  calc ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖
      ≤ ‖Complex.exp (Complex.I * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by
      rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := by norm_num

/-- Closed-form first-order amplitude for a monochromatic pump $\chi(t) = \chi_0 \cos(\Omega t)$
away from $\Omega = \pm \Delta_n^{\tau\sigma}$ (`MovingBoundRev.tex:866-874`). -/
theorem constBgFirstOrderAmp_monochromatic (n : ℕ) (τ σ : Bool) (af ab χ₀ Ω T : ℝ) (g : ℂ)
    {Δ : ℝ} (hΔ : Δ = energyGapTwo n τ σ af ab g) (hp : Δ + Ω ≠ 0) (hm : Δ - Ω ≠ 0) :
    constBgFirstOrderAmp n τ σ af ab g (monochromaticChi χ₀ Ω) T =
      ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * (((Δ + Ω) * T : ℝ) : ℂ)) - 1) / (Complex.I * ((Δ + Ω : ℝ) : ℂ)) +
          (Complex.exp (Complex.I * (((Δ - Ω) * T : ℝ) : ℂ)) - 1) /
            (Complex.I * ((Δ - Ω : ℝ) : ℂ))) := by
  rw [constBgFirstOrderAmp_apply]
  have hint : (fun t : ℝ ↦ (monochromaticChi χ₀ Ω t : ℂ) *
      Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((χ₀ / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (((Δ + Ω) * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (((Δ - Ω) * t : ℝ) : ℂ))) := by
    ext t; rw [← hΔ, monochromatic_integrand_split]
  rw [hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_exp_I_mul (Δ + Ω) T)
      (intervalIntegrable_exp_I_mul (Δ - Ω) T),
    intervalIntegral_exp_I_mul hp T, intervalIntegral_exp_I_mul hm T]
  push_cast; ring

/-- Exact on-resonance monochromatic formula ($\Omega = \Delta_n^{\tau\sigma} \neq 0$). -/
theorem constBgFirstOrderAmp_monochromatic_resonance (n : ℕ) (τ σ : Bool) (af ab χ₀ Ω T : ℝ)
    (g : ℂ) (hΩ : Ω = energyGapTwo n τ σ af ab g) (hΩ0 : Ω ≠ 0) :
    constBgFirstOrderAmp n τ σ af ab g (monochromaticChi χ₀ Ω) T =
      ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) *
        ((T : ℂ) + (Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1) /
          (Complex.I * ((2 * Ω : ℝ) : ℂ))) := by
  rw [constBgFirstOrderAmp_apply]
  have hint : (fun t : ℝ ↦ (monochromaticChi χ₀ Ω t : ℂ) *
      Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((χ₀ / 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ)) + 1) := by
    ext t; rw [← hΩ, monochromatic_integrand_split, sub_self, zero_mul, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, two_mul]
  rw [hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_exp_I_mul (2 * Ω) T) intervalIntegrable_const,
    intervalIntegral_exp_I_mul (mul_ne_zero two_ne_zero hΩ0) T, intervalIntegral.integral_const,
    Complex.real_smul, sub_zero, mul_one]
  push_cast; ring

/-- Linear-in-`T` resonant growth bound for the monochromatic pump ($\Omega = \Delta \neq 0$). -/
theorem constBgFirstOrderAmp_monochromatic_resonance_growth (n : ℕ) (τ σ : Bool) (af ab χ₀ Ω T : ℝ)
    (g : ℂ) (hΩ : Ω = energyGapTwo n τ σ af ab g) (hΩ0 : Ω ≠ 0) :
    ‖constBgFirstOrderAmp n τ σ af ab g (monochromaticChi χ₀ Ω) T -
        ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) * (T : ℂ)‖ ≤
      |χ₀ * coeffB n τ σ af ab g| / (4 * |Ω|) := by
  rw [constBgFirstOrderAmp_monochromatic_resonance n τ σ af ab χ₀ Ω T g hΩ hΩ0]
  have hsub : ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) *
      ((T : ℂ) + (Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1) /
        (Complex.I * ((2 * Ω : ℝ) : ℂ))) -
      ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) * (T : ℂ) =
      ((χ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1) /
          (Complex.I * ((2 * Ω : ℝ) : ℂ))) := by ring
  rw [hsub, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
    show |(4 : ℝ)| = 4 by norm_num, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, show |2 * Ω| = 2 * |Ω| by rw [abs_mul, abs_of_pos two_pos]]
  calc (|χ₀ * coeffB n τ σ af ab g| / 4) *
        (‖Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1‖ / (2 * |Ω|))
      ≤ (|χ₀ * coeffB n τ σ af ab g| / 4) * (2 / (2 * |Ω|)) := by
        gcongr; exact norm_exp_I_mul_sub_one_le (2 * Ω * T)
    _ = |χ₀ * coeffB n τ σ af ab g| / (4 * |Ω|) := by field_simp [(abs_pos.mpr hΩ0).ne']

/-- Off-resonance `O(1/|Δ - Ω| + 1/|Δ + Ω|)` bound on the monochromatic pump amplitude. -/
theorem norm_constBgFirstOrderAmp_monochromatic_le (n : ℕ) (τ σ : Bool) (af ab χ₀ Ω T : ℝ)
    (g : ℂ) {Δ : ℝ} (hΔ : Δ = energyGapTwo n τ σ af ab g) (hp : Δ + Ω ≠ 0) (hm : Δ - Ω ≠ 0) :
    ‖constBgFirstOrderAmp n τ σ af ab g (monochromaticChi χ₀ Ω) T‖ ≤
      (|χ₀ * coeffB n τ σ af ab g| / 2) * (1 / |Δ - Ω| + 1 / |Δ + Ω|) := by
  rw [constBgFirstOrderAmp_monochromatic n τ σ af ab χ₀ Ω T g hΔ hp hm, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  have hbd (c : ℝ) :
      ‖(Complex.exp (Complex.I * ((c * T : ℝ) : ℂ)) - 1) / (Complex.I * (c : ℂ))‖ ≤ 2 / |c| := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr; exact norm_exp_I_mul_sub_one_le (c * T)
  calc (|χ₀ * coeffB n τ σ af ab g| / 4) * ‖_‖
      ≤ (|χ₀ * coeffB n τ σ af ab g| / 4) * (2 / |Δ + Ω| + 2 / |Δ - Ω|) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add (hbd _) (hbd _))
    _ = (|χ₀ * coeffB n τ σ af ab g| / 2) * (1 / |Δ - Ω| + 1 / |Δ + Ω|) := by ring

/-! ### 4. Smooth Envelope Pulse `(\ref{envpulse})` (`MovingBoundRev.tex:880-889`) -/

@[simp] theorem smoothPulse_zero (χ₀ Ω T : ℝ) : smoothPulse χ₀ Ω T 0 = 0 := by
  rw [smoothPulse_apply, mul_zero, zero_div, Real.sin_zero]; norm_num

@[simp] theorem smoothPulse_end (χ₀ Ω : ℝ) {T : ℝ} (hT : T ≠ 0) : smoothPulse χ₀ Ω T T = 0 := by
  rw [smoothPulse_apply, mul_div_cancel_right₀ _ hT, Real.sin_pi]; norm_num

theorem hasDerivAt_smoothPulse (χ₀ Ω T t : ℝ) :
    HasDerivAt (smoothPulse χ₀ Ω T)
      (χ₀ * (2 * Real.sin (Real.pi * t / T) * Real.cos (Real.pi * t / T) * (Real.pi / T) *
          Real.cos (Ω * t) -
        Real.sin (Real.pi * t / T) ^ 2 * (Real.sin (Ω * t) * Ω))) t := by
  have h1 := ((Real.hasDerivAt_sin (Real.pi * t / T)).comp t
    (by simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const T)).fun_pow 2
  have h2 := (Real.hasDerivAt_cos (Ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul Ω)
  have hfun : smoothPulse χ₀ Ω T =
      fun y ↦ χ₀ * ((Real.sin ∘ fun x ↦ Real.pi * x / T) y ^ 2 *
        (Real.cos ∘ HMul.hMul Ω) y) := by
    ext y; rw [smoothPulse_apply]; simp only [Function.comp_apply, mul_assoc]
  rw [hfun]
  refine ((h1.mul h2).const_mul χ₀).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

@[simp] theorem deriv_smoothPulse_zero (χ₀ Ω T : ℝ) :
    deriv (smoothPulse χ₀ Ω T) 0 = 0 := by
  rw [(hasDerivAt_smoothPulse χ₀ Ω T 0).deriv, mul_zero, zero_div, Real.sin_zero]; norm_num

@[simp] theorem deriv_smoothPulse_end (χ₀ Ω : ℝ) {T : ℝ} (hT : T ≠ 0) :
    deriv (smoothPulse χ₀ Ω T) T = 0 := by
  rw [(hasDerivAt_smoothPulse χ₀ Ω T T).deriv, mul_div_cancel_right₀ _ hT, Real.sin_pi]; norm_num

/-- Closed-form resonant first-order amplitude for the smooth envelope pulse
$\chi_{\mathrm{p}}(t) = \chi_0 \sin^2(\pi t / T) \cos(\Omega t)$ (`MovingBoundRev.tex:883`)
at $\Omega = \Delta_n^{\tau\sigma}$ when $\Omega \neq 0$ and $\Omega^2 \neq (\pi / T)^2$. -/
theorem constBgFirstOrderAmp_smoothPulse_resonance_exact (n : ℕ) (τ σ : Bool) (af ab χ₀ Ω T : ℝ)
    (g : ℂ) (hT : 0 < T) (hΩ : Ω = energyGapTwo n τ σ af ab g) (hΩ0 : Ω ≠ 0)
    (hΩpi : Ω ^ 2 ≠ (Real.pi / T) ^ 2) :
    constBgFirstOrderAmp n τ σ af ab g (smoothPulse χ₀ Ω T) T =
      ((χ₀ * coeffB n τ σ af ab g / 2 : ℝ) : ℂ) *
        (((T / 4 : ℝ) : ℂ) + ((Real.pi / T) ^ 2 : ℝ) *
          (Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1) /
          (8 * Complex.I * (Ω : ℂ) * (((Real.pi / T) ^ 2 - Ω ^ 2 : ℝ) : ℂ))) := by
  let a : ℝ := Real.pi / T
  have ha0 : a ≠ 0 := div_ne_zero Real.pi_ne_zero hT.ne'
  have hp1 : 2 * Ω + 2 * a ≠ 0 := fun h ↦ hΩpi (by rw [show Ω = -a by linarith only [h]]; ring)
  have hm1 : 2 * Ω - 2 * a ≠ 0 := fun h ↦ hΩpi (by rw [show Ω = a by linarith only [h]])
  have hexp_mul (u v t : ℝ) :
      Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) * Complex.exp (Complex.I * ((v * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((u + v) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint : (fun t : ℝ ↦ (smoothPulse χ₀ Ω T t : ℂ) *
        Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((χ₀ / 8 : ℝ) : ℂ) *
        (2 + 2 * Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((2 * a * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-2 * a * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (((2 * Ω + 2 * a) * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (((2 * Ω - 2 * a) * t : ℝ) : ℂ))) := by
    ext t; rw [← hΩ, smoothPulse_apply, show Real.pi * t / T = a * t by dsimp [a]; ring]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_sin_eq, ofReal_cos_eq]
    push_cast
    have h1a : Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) ^ 2 =
        Complex.exp (Complex.I * ((2 * a * t : ℝ) : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2a : Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ)) ^ 2 =
        Complex.exp (Complex.I * ((-2 * a * t : ℝ) : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have h3a : Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * ((a * t : ℝ) : ℂ) +
        -Complex.I * ((a * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    have h3a' : 2 * Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ)) = 2 := by
      rw [mul_assoc, h3a, mul_one]
    have hsin2 : ((Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ))) / (2 * Complex.I)) ^ 2 =
        (2 - Complex.exp (Complex.I * ((2 * a * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-2 * a * t : ℝ) : ℂ))) / 4 := by
      rw [div_pow, show (2 * Complex.I) ^ 2 = -4 by rw [mul_pow, Complex.I_sq]; norm_num,
        sub_sq, h1a, h2a, h3a']; push_cast; ring
    have h1Ω : Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2Ω : Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * ((Ω * t : ℝ) : ℂ) +
        Complex.I * ((Ω * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    have hcos_e : ((Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ))) / 2) *
          Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) =
        (1 + Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ))) / 2 := by
      rw [add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, h1Ω, h2Ω]; ring
    push_cast at hsin2 hcos_e ⊢
    rw [mul_assoc ((χ₀ : ℂ) * _), hcos_e, hsin2]
    calc (χ₀ : ℂ) * ((2 - Complex.exp (Complex.I * (2 * ↑a * ↑t)) -
            Complex.exp (Complex.I * (-2 * ↑a * ↑t))) / 4) *
          ((1 + Complex.exp (Complex.I * (2 * ↑Ω * ↑t))) / 2)
        = (χ₀ : ℂ) / 8 * (2 + 2 * Complex.exp (Complex.I * (2 * ↑Ω * ↑t)) -
            Complex.exp (Complex.I * (2 * ↑a * ↑t)) - Complex.exp (Complex.I * (-2 * ↑a * ↑t)) -
            Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * a * t : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((2 * Ω * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-2 * a * t : ℝ) : ℂ))) := by push_cast; ring
      _ = _ := by
        rw [hexp_mul (2 * Ω) (2 * a) t, hexp_mul (2 * Ω) (-2 * a) t]; push_cast; ring_nf
  rw [constBgFirstOrderAmp_apply, hint, intervalIntegral.integral_const_mul]
  have iC : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℂ)) volume 0 T := intervalIntegrable_const
  have iV := (intervalIntegrable_exp_I_mul (2 * Ω) T).const_mul 2
  have iA1 := intervalIntegrable_exp_I_mul (2 * a) T
  have iA2 := intervalIntegrable_exp_I_mul (-2 * a) T
  have iP := intervalIntegrable_exp_I_mul (2 * Ω + 2 * a) T
  have iM := intervalIntegrable_exp_I_mul (2 * Ω - 2 * a) T
  rw [intervalIntegral.integral_sub ((((iC.add iV).sub iA1).sub iA2).sub iP) iM,
    intervalIntegral.integral_sub (((iC.add iV).sub iA1).sub iA2) iP,
    intervalIntegral.integral_sub ((iC.add iV).sub iA1) iA2,
    intervalIntegral.integral_sub (iC.add iV) iA1,
    intervalIntegral.integral_add iC iV,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_I_mul (mul_ne_zero two_ne_zero hΩ0) T,
    intervalIntegral_exp_I_mul (mul_ne_zero two_ne_zero ha0) T,
    intervalIntegral_exp_I_mul (mul_ne_zero (by norm_num) ha0) T,
    intervalIntegral_exp_I_mul hp1 T, intervalIntegral_exp_I_mul hm1 T]
  have h2aT : Complex.exp (Complex.I * ((2 * a * T : ℝ) : ℂ)) = 1 := by
    rw [show 2 * a * T = 2 * Real.pi by dsimp [a]; field_simp [hT.ne']]
    push_cast; rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have hm2aT : Complex.exp (Complex.I * ((-2 * a * T : ℝ) : ℂ)) = 1 := by
    rw [show -2 * a * T = -(2 * Real.pi) by dsimp [a]; field_simp [hT.ne']]
    push_cast; rw [show Complex.I * -(2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hP_exp : Complex.exp (Complex.I * (((2 * Ω + 2 * a) * T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) := by
    rw [show (2 * Ω + 2 * a) * T = 2 * Ω * T + 2 * a * T by ring]
    push_cast at h2aT ⊢; rw [mul_add, Complex.exp_add, h2aT, mul_one]
  have hM_exp : Complex.exp (Complex.I * (((2 * Ω - 2 * a) * T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) := by
    rw [show (2 * Ω - 2 * a) * T = 2 * Ω * T + (-2 * a * T) by ring]
    push_cast at hm2aT ⊢; rw [mul_add, Complex.exp_add, hm2aT, mul_one]
  rw [h2aT, hm2aT, hP_exp, hM_exp]
  simp only [sub_self, zero_div, sub_zero, Complex.real_smul]
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ0
  have hΩa : ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hΩpi.symm : a ^ 2 - Ω ^ 2 ≠ 0)
  have hfrac : (2 : ℂ) / (Complex.I * ((2 * Ω : ℝ) : ℂ)) -
      1 / (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) -
      1 / (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ)) =
      ((a ^ 2 : ℝ) : ℂ) / (Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ)) := by
    have hp1c : (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp1)
    have hm1c : (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm1)
    have h2Ωc : (Complex.I * ((2 * Ω : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hΩ0))
    have hpa : (Ω : ℂ) + a ≠ 0 := by
      exact_mod_cast (fun h ↦ hp1 (by linarith))
    have hma : (Ω : ℂ) - a ≠ 0 := by
      exact_mod_cast (fun h ↦ hm1 (by linarith))
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hΩc) hΩa)]
    push_cast at hp1c hm1c h2Ωc ⊢
    field_simp [hΩc, hpa, hma, Complex.I_ne_zero]; ring
  set Z : ℂ := Complex.exp (Complex.I * ((2 * Ω * T : ℝ) : ℂ)) - 1
  have hsum : 2 * (Z / (Complex.I * ((2 * Ω : ℝ) : ℂ))) -
      Z / (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) -
      Z / (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ)) =
      ((a ^ 2 : ℝ) : ℂ) * Z / (Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ)) := by
    calc 2 * (Z / (Complex.I * ((2 * Ω : ℝ) : ℂ))) -
          Z / (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) -
          Z / (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ))
        = Z * (2 / (Complex.I * ((2 * Ω : ℝ) : ℂ)) -
            1 / (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) -
            1 / (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hfrac]; ring
  have hinner : ((T : ℂ) * 2 + 2 * (Z / (Complex.I * ((2 * Ω : ℝ) : ℂ))) -
      Z / (Complex.I * ((2 * Ω + 2 * a : ℝ) : ℂ)) -
      Z / (Complex.I * ((2 * Ω - 2 * a : ℝ) : ℂ))) =
      2 * (T : ℂ) + ((a ^ 2 : ℝ) : ℂ) * Z /
        (Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ)) := by
    rw [← hsum]; ring
  have h8div : ((a ^ 2 : ℝ) : ℂ) * Z /
      (8 * Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ)) =
      (((a ^ 2 : ℝ) : ℂ) * Z / (Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ))) / 8 := by
    rw [div_div, mul_comm (Complex.I * (Ω : ℂ) * ((a ^ 2 - Ω ^ 2 : ℝ) : ℂ)) 8]; ring_nf
  rw [hinner]
  change ((coeffB n τ σ af ab g / 2 : ℝ) : ℂ) * (((χ₀ / 8 : ℝ) : ℂ) * _) =
    ((χ₀ * coeffB n τ σ af ab g / 2 : ℝ) : ℂ) * (((T / 4 : ℝ) : ℂ) + _)
  rw [show ((Real.pi / T) ^ 2 : ℝ) = a ^ 2 from rfl,
    show ((Real.pi / T) ^ 2 - Ω ^ 2 : ℝ) = a ^ 2 - Ω ^ 2 from rfl, h8div]
  push_cast; ring

/-- Unconditional strict positivity of `constBgFirstOrderProb` for the smooth envelope pulse at
resonance (`MovingBoundRev.tex:880-888`), proving that smooth endpoint vanishing does not force the
transition probability to vanish. -/
theorem constBgFirstOrderProb_smoothPulse_resonance_pos (n : ℕ) (af ab χ₀ Ω T : ℝ) (g : ℂ)
    (hT : 0 < T) (hχ₀ : χ₀ ≠ 0) (hΩ : Ω = energyGapTwo n true true af ab g) :
    0 < constBgFirstOrderProb n true true af ab g (smoothPulse χ₀ Ω T) T := by
  rw [constBgFirstOrderProb_apply, constBgFirstOrderAmp_apply, norm_mul, mul_pow]
  have hB_pos : 0 < ‖((coeffB n true true af ab g / 2 : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sq_pos_of_pos (div_pos (coeffB_pos n af ab g) two_pos)
  have hI_re : Complex.re (∫ t in (0 : ℝ)..T, (smoothPulse χ₀ Ω T t : ℂ) *
        Complex.exp (Complex.I * ((energyGapTwo n true true af ab g * t : ℝ) : ℂ))) =
      χ₀ * ∫ t in (0 : ℝ)..T, Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ (smoothPulse χ₀ Ω T t : ℂ) *
        Complex.exp (Complex.I * ((energyGapTwo n true true af ab g * t : ℝ) : ℂ))) volume 0 T := by
      simp_rw [smoothPulse_apply]
      exact ((Complex.continuous_ofReal.comp ((continuous_const.mul ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const T)).pow 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))))).intervalIntegrable 0 T
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext t; rw [Complex.reCLM_apply, ← hΩ, smoothPulse_apply]
    have hre : (Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))).re = Real.cos (Ω * t) := by
      rw [show Complex.I * ((Ω * t : ℝ) : ℂ) = ((Ω * t : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]; ring
  have hpos_int : 0 < ∫ t in (0 : ℝ)..T,
      Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2)
        (Set.Icc 0 T) :=
      (((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)).pow 2).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).continuousOn
    refine intervalIntegral.integral_pos hT hcont (fun _ _ ↦ by positivity) ?_
    by_cases hc : Real.cos (Ω * (T / 2)) ≠ 0
    · refine ⟨T / 2, ⟨by linarith only [hT], by linarith only [hT]⟩, ?_⟩
      rw [show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp [hT.ne'], Real.sin_pi_div_two]
      positivity
    · push Not at hc
      let δ := min (T / 4) (Real.pi / (4 * (|Ω| + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith only [hT]) (by positivity)
      have hδ_le_T4 : δ ≤ T / 4 := min_le_left _ _
      have hδ_le_pi : δ ≤ Real.pi / (4 * (|Ω| + 1)) := min_le_right _ _
      let c := T / 2 + δ
      have hsin_nz : Real.sin (Real.pi * c / T) ≠ 0 := by
        have hhi : Real.pi * c / T < Real.pi := by
          rw [div_lt_iff₀ hT]; dsimp [c]; nlinarith only [Real.pi_pos, hT, hδ_le_T4]
        exact (Real.sin_pos_of_pos_of_lt_pi (by dsimp [c]; positivity) hhi).ne'
      have hcos_nz : Real.cos (Ω * c) ≠ 0 := by
        have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp only [h0, zero_mul, Real.cos_zero, one_ne_zero] at hc
        rw [show Ω * c = Ω * (T / 2) + Ω * δ by dsimp [c]; ring, Real.cos_add, hc, zero_mul,
          zero_sub, neg_ne_zero]
        have hsin_m : |Real.sin (Ω * (T / 2))| = 1 := by
          have h1 := Real.sin_sq_add_cos_sq (Ω * (T / 2))
          rw [hc, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h1
          rcases h1 with h | h <;> simp only [h, abs_one, abs_neg]
        have hδ_bnd : |Ω * δ| < Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hδ_pos]
          calc |Ω| * δ ≤ |Ω| * (Real.pi / (4 * (|Ω| + 1))) :=
                mul_le_mul_of_nonneg_left hδ_le_pi (abs_nonneg _)
            _ < Real.pi / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith only [Real.pi_pos, abs_nonneg Ω]
        have hsin_d : Real.sin (Ω * δ) ≠ 0 := by
          rcases lt_or_gt_of_ne (mul_ne_zero hΩ0 hδ_pos.ne') with hneg | hpos
          · have hlt : - (Ω * δ) < Real.pi := by
              linarith only [(abs_lt.mp hδ_bnd).1, Real.pi_pos]
            have hsin_neg := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) hlt
            rw [Real.sin_neg] at hsin_neg; linarith only [hsin_neg]
          · exact (Real.sin_pos_of_pos_of_lt_pi hpos
              (by linarith only [(abs_lt.mp hδ_bnd).2, Real.pi_pos])).ne'
        exact mul_ne_zero (fun h0 ↦ by simp only [h0, abs_zero, zero_ne_one] at hsin_m) hsin_d
      exact ⟨c, ⟨by dsimp [c]; linarith only [hT, hδ_pos], by dsimp [c]; linarith only [hT,
        hδ_le_T4]⟩,
        mul_pos (sq_pos_of_ne_zero hsin_nz) (sq_pos_of_ne_zero hcos_nz)⟩
  have hI_nz : ∫ t in (0 : ℝ)..T, (smoothPulse χ₀ Ω T t : ℂ) *
      Complex.exp (Complex.I * ((energyGapTwo n true true af ab g * t : ℝ) : ℂ)) ≠ 0 := by
    intro heq; have hre0 := congrArg Complex.re heq
    rw [hI_re, Complex.zero_re] at hre0; exact (mul_ne_zero hχ₀ hpos_int.ne') hre0
  exact mul_pos hB_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hI_nz))

/-! ### 5. Literal Cavity Closure Condition (`MovingBoundRev.tex:890-899`) -/

/-- **Literal Cavity Closure Condition (`MovingBoundRev.tex:893`)**: when
$\chi(t) = \dot\omega_c(t) / (2 \omega_c(t))$ with $\omega_c > 0$,
$\int_0^T \chi(t)\,dt = \frac{1}{2} \ln(\omega_c(T) / \omega_c(0))$, so
$\omega_c(T) = \omega_c(0) \iff \int_0^T \chi(t)\,dt = 0$. -/
theorem cavity_closure_iff_integral_eq_zero {ωc ωc' χ : ℝ → ℝ} {T : ℝ}
    (hω : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < ωc t ∧ HasDerivAt ωc (ωc' t) t)
    (hχ_cont : ContinuousOn χ (Set.uIcc (0 : ℝ) T))
    (hχ : ∀ t ∈ Set.uIcc (0 : ℝ) T, χ t = ωc' t / (2 * ωc t)) :
    (∫ t in (0 : ℝ)..T, χ t = (1 / 2 : ℝ) * Real.log (ωc T / ωc 0)) ∧
      (ωc T = ωc 0 ↔ ∫ t in (0 : ℝ)..T, χ t = 0) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (ωc s)) (χ t) t := fun t ht ↦ by
    obtain ⟨hpos, hd⟩ := hω t ht
    refine ((hd.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_; rw [hχ t ht]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hχ_cont.intervalIntegrable
  have h0pos : 0 < ωc 0 := (hω 0 Set.left_mem_uIcc).1
  have hTpos : 0 < ωc T := (hω T Set.right_mem_uIcc).1
  have hlog_eq : ∫ t in (0 : ℝ)..T, χ t = (1 / 2 : ℝ) * Real.log (ωc T / ωc 0) := by
    rw [hFTC, Real.log_div hTpos.ne' h0pos.ne']; ring
  refine ⟨hlog_eq, ?_⟩
  rw [hlog_eq, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, Real.log_eq_zero]
  have hdiv_pos : 0 < ωc T / ωc 0 := div_pos hTpos h0pos
  exact ⟨fun heq ↦ Or.inr (Or.inl (by rw [heq, div_self h0pos.ne'])),
    fun h ↦ by rcases h with h | h | h <;>
      [linarith only [h, hdiv_pos]; exact (div_eq_one_iff_eq h0pos.ne').mp h; linarith only [h,
        hdiv_pos]]⟩

private lemma hasDerivAt_passiveProtocolKappa_aux (κ₀ T t : ℝ) :
    HasDerivAt (passiveProtocolKappa κ₀ T) (passiveProtocolKappaDeriv κ₀ T t) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const T
  have hfun : passiveProtocolKappa κ₀ T =
      fun y ↦ κ₀ * ((Real.sin ∘ fun s ↦ Real.pi * s / T) y ^ 2) := by
    ext y; rw [passiveProtocolKappa_apply]; rfl
  rw [hfun]
  refine (((Real.hasDerivAt_sin (Real.pi * t / T)).comp t hin).fun_pow 2 |>.const_mul
    κ₀).congr_deriv ?_
  rw [passiveProtocolKappaDeriv_apply, show 2 * Real.pi * t / T = 2 * (Real.pi * t / T) by ring,
    Real.sin_two_mul]
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma active_protocol_firstOrder_pos_aux (n : ℕ) (af ab : ℝ) (g : ℂ) {κ₀ : ℝ}
    (hκ₀ : κ₀ ≠ 0) {Δ : ℝ} (hΔ : Δ = energyGapTwo n true true af ab g) (hΔ0 : Δ ≠ 0) :
    let T := 2 * Real.pi / Δ
    0 < constBgFirstOrderProb n true true af ab g (passiveProtocolKappaDeriv κ₀ T) T := by
  intro T
  have h2piT : 2 * Real.pi / T = Δ := by dsimp [T]; field_simp [hΔ0, Real.pi_ne_zero]
  have hpiT : Real.pi / T = Δ / 2 := by dsimp [T]; field_simp [hΔ0, Real.pi_ne_zero]
  have hint : (fun t : ℝ ↦ (passiveProtocolKappaDeriv κ₀ T t : ℂ) *
        Complex.exp (Complex.I * ((energyGapTwo n true true af ab g * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((κ₀ * Δ / 4 : ℝ) : ℂ) / Complex.I *
        (Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ)) - 1) := by
    ext t
    rw [passiveProtocolKappaDeriv_apply, show 2 * Real.pi * t / T = (2 * Real.pi / T) * t by ring,
      h2piT, hpiT, ← hΔ, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_sin_eq]
    push_cast
    have hmul : Complex.exp (-Complex.I * ((Δ * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * ((Δ * t : ℝ) : ℂ) +
        Complex.I * ((Δ * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    have hsq : Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hmul hsq ⊢
    calc (κ₀ : ℂ) * ((Δ : ℂ) / 2) * ((Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) -
          Complex.exp (-Complex.I * ((Δ : ℂ) * (t : ℂ)))) / (2 * Complex.I)) *
          Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))
        = (κ₀ : ℂ) * (Δ : ℂ) / 4 / Complex.I * (Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) -
            Complex.exp (-Complex.I * ((Δ : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hsq, hmul]
  have hI1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ))) volume 0 T :=
    intervalIntegrable_exp_I_mul (2 * Δ) T
  have hamp : constBgFirstOrderAmp n true true af ab g (passiveProtocolKappaDeriv κ₀ T) T =
      Complex.I * ((Real.pi * κ₀ * coeffB n true true af ab g / 4 : ℝ) : ℂ) := by
    rw [constBgFirstOrderAmp_apply, hint, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hI1 intervalIntegrable_const,
      intervalIntegral_exp_I_mul (mul_ne_zero two_ne_zero hΔ0) T, intervalIntegral.integral_const]
    have h4pi : Complex.exp (Complex.I * ((2 * Δ * T : ℝ) : ℂ)) = 1 := by
      rw [show 2 * Δ * T = 2 * (2 * Real.pi) by dsimp [T]; field_simp [hΔ0]]
      push_cast; rw [show Complex.I * (2 * (2 * (Real.pi : ℂ))) =
        (2 : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [h4pi, sub_self, zero_div, zero_sub, Complex.real_smul, sub_zero, mul_one,
      show ((κ₀ * Δ / 4 : ℝ) : ℂ) / Complex.I * -(T : ℂ) =
        Complex.I * ((κ₀ * Δ * T / 4 : ℝ) : ℂ) by
        push_cast; rw [div_eq_mul_inv, Complex.inv_I]; ring,
      show κ₀ * Δ * T / 4 = Real.pi * κ₀ / 2 by dsimp [T]; field_simp [hΔ0]; ring]
    push_cast; ring
  rw [constBgFirstOrderProb_apply, hamp, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hκ₀)
    (coeffB_pos n af ab g).ne') (by norm_num))

/-- **Nonzero Transition for Closed Cavity Protocols (`MovingBoundRev.tex:895-899`)**:
exhibits two physically closed protocols satisfying $\int_0^T \chi(t)\,dt = 0$ (the resonant
monochromatic drive at $T = 2\pi/\Delta$ and the active drive $\chi(t) = \dot\kappa(t)$ at
$T = 2\pi/\Delta$) both yielding strictly positive first-order transition probabilities. -/
theorem closed_cavity_nonzero_transition_witness (n : ℕ) (af ab χ₀ κ₀ : ℝ) (g : ℂ)
    (hχ₀ : χ₀ ≠ 0) (hκ₀ : κ₀ ≠ 0) {Δ : ℝ} (hΔ : Δ = energyGapTwo n true true af ab g)
    (hΔ0 : Δ ≠ 0) :
    let T := 2 * Real.pi / Δ
    (∫ t in (0 : ℝ)..T, monochromaticChi χ₀ Δ t = 0 ∧
      0 < constBgFirstOrderProb n true true af ab g (monochromaticChi χ₀ Δ) T) ∧
    (∫ t in (0 : ℝ)..T, passiveProtocolKappaDeriv κ₀ T t = 0 ∧
      0 < constBgFirstOrderProb n true true af ab g (passiveProtocolKappaDeriv κ₀ T) T) := by
  intro T
  have hT_ne : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hΔ0
  have hmono_int : ∫ t in (0 : ℝ)..T, monochromaticChi χ₀ Δ t = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ (χ₀ / Δ) * Real.sin (Δ * s)) (monochromaticChi χ₀ Δ t) t :=
      fun t _ ↦ by
        have hs := (Real.hasDerivAt_sin (Δ * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul Δ)
        refine (hs.const_mul (χ₀ / Δ)).congr_deriv ?_
        rw [monochromaticChi_apply]; field_simp [hΔ0]
    have hint : IntervalIntegrable (monochromaticChi χ₀ Δ) volume 0 T := by
      rw [monochromaticChi_def]
      exact (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show Δ * T = 2 * Real.pi by dsimp [T]; field_simp [hΔ0],
      mul_zero, Real.sin_zero, Real.sin_two_pi]; norm_num
  have hmono_pos : 0 < constBgFirstOrderProb n true true af ab g (monochromaticChi χ₀ Δ) T := by
    rw [constBgFirstOrderProb_apply,
      constBgFirstOrderAmp_monochromatic_resonance n true true af ab χ₀ Δ T g hΔ hΔ0,
      show 2 * Δ * T = 2 * (2 * Real.pi) by dsimp [T]; field_simp [hΔ0]]
    have h4pi : Complex.exp (Complex.I * ((2 * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      push_cast; rw [show Complex.I * (2 * (2 * (Real.pi : ℂ))) =
        (2 : ℤ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul,
        Complex.exp_two_pi_mul_I, one_zpow]
    rw [h4pi, sub_self, zero_div, add_zero, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
    exact mul_pos (sq_pos_of_ne_zero (abs_ne_zero.mpr (div_ne_zero (mul_ne_zero hχ₀
      (coeffB_pos n af ab g).ne') (by norm_num)))) (sq_pos_of_ne_zero (abs_ne_zero.mpr hT_ne))
  have hact_int : ∫ t in (0 : ℝ)..T, passiveProtocolKappaDeriv κ₀ T t = 0 := by
    have hint : IntervalIntegrable (passiveProtocolKappaDeriv κ₀ T) volume 0 T := by
      rw [passiveProtocolKappaDeriv_def]
      exact (continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const T))).intervalIntegrable 0 T
    have hzero : passiveProtocolKappa κ₀ T 0 = 0 := by
      rw [passiveProtocolKappa_apply, mul_zero, zero_div, Real.sin_zero]; norm_num
    have hend : passiveProtocolKappa κ₀ T T = 0 := by
      rw [passiveProtocolKappa_apply, mul_div_cancel_right₀ _ hT_ne, Real.sin_pi]; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_passiveProtocolKappa_aux κ₀ T t) hint, hend, hzero, sub_self]
  exact ⟨⟨hmono_int, hmono_pos⟩,
    ⟨hact_int, active_protocol_firstOrder_pos_aux n af ab g hκ₀ hΔ hΔ0⟩⟩

end Papers.arxiv_2605_20019
