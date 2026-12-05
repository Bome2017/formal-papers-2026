module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.ImaginaryBessel

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-Argument Asymptotics of Macdonald Functions of Imaginary Order

Analytical properties of Macdonald's modified Bessel function of purely imaginary order
$K_{i\beta}(z)$ (`besselKImag β z`) used in the radial $s$-wave eigenvalue analysis of G.
Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in the
Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`, Section 3, lines 788–830):

1. **Gamma modulus identity at $1 + i\beta$** (NIST 5.4.3): exact formula
   $|\Gamma(1 + i\beta)| = \sqrt{\frac{\pi \beta}{\sinh(\pi \beta)}}$ for $\beta > 0$ and polar
   decompositions of $(z/2)^{-i\beta} \Gamma(1 + i\beta)$ in terms of
   $\vartheta_\beta = \arg \Gamma(1 + i\beta)$.
2. **Exterior radial ODE and large-$r$ decay**: the decaying exterior mode
   $r \mapsto \sqrt{r}\,K_{i\beta}(\lambda r)$ solves
   $u''(r) + \big(\frac{\beta^2 + 1/4}{r^2} - \lambda^2\big) u(r) = 0$ on $(0, \infty)$ and
   belongs together with its first two derivatives to $L^2((r_0, \infty))$ for every $r_0 > 0$.
3. **Small-argument asymptotics as $z \to 0^+$**: via the substitution $u = (z/2) e^t$ in
   Schläfli's cosine integral and integration by parts, quantitative $O(z)$ error bounds and
   $z \to 0^+$ limits for both $K_{i\beta}(z)$ and $z K_{i\beta}'(z)$, together with uniform
   $O(1)$ bounds on their $z$-derivatives on $(0, 1]$ derived from the imaginary-order modified
   Bessel differential equation.

## Main declarations

* `norm_Gamma_one_add_mul_I_sq`, `norm_Gamma_one_add_mul_I`: exact squared modulus and modulus
  of $\Gamma(1 + i\beta)$ for $\beta > 0$.
* `exterior_besselKImag_ode`, `exterior_besselKImag_decay`, `exterior_besselKImag_memLp_Ioi`,
  `deriv_exterior_besselKImag_memLp_Ioi`, `deriv_deriv_exterior_besselKImag_memLp_Ioi`:
  exterior differential equation, exponential decay bound, and $L^2((r_0, \infty))$ regularity.
* `besselKImagSmallArgRem`, `mulDerivBesselKImagSmallArgRem`: small-argument remainders
  $K_{i\beta}(z) + \sqrt{\frac{\pi}{\beta \sinh(\pi\beta)}}\sin(\beta \log(z/2) - \vartheta_\beta)$
  and $z K_{i\beta}'(z) + \sqrt{\frac{\pi\beta}{\sinh(\pi\beta)}}
  \cos(\beta \log(z/2) - \vartheta_\beta)$.
* `abs_besselKImagSmallArgRem_le`, `abs_mulDerivBesselKImagSmallArgRem_le`,
  `tendsto_besselKImag_add_asymp`, `tendsto_mul_deriv_besselKImag_add_asymp`:
  quantitative $O(z)$ bounds on $(0, 1]$ and $z \to 0^+$ convergence.
* `abs_deriv_besselKImagSmallArgRem_le`, `abs_deriv_mulDerivBesselKImagSmallArgRem_le`:
  uniform $O(1)$ bounds on the $z$-derivatives of the small-argument remainders on $(0, 1]$.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`, Section 3):
  - `\label{eq:exteriorProblem}` (line 772): `exterior_besselKImag_ode`.
  - `\label{eq:infinityMacdonald}` (line 792): `exterior_besselKImag_decay`,
    `exterior_besselKImag_memLp_Ioi`.
  - `\label{eq:originMacdonald}` (line 793): `besselKImagSmallArgRem`,
    `abs_besselKImagSmallArgRem_le`, `tendsto_besselKImag_add_asymp`.
  - Line 827 (NIST 5.4.3): `norm_Gamma_one_add_mul_I_sq`, `norm_Gamma_one_add_mul_I`.
  - `\label{eq:originMacdonaldDerivative}` (line 829): `mulDerivBesselKImagSmallArgRem`,
    `abs_mulDerivBesselKImagSmallArgRem_le`, `tendsto_mul_deriv_besselKImag_add_asymp`.

## Formalization notes

* `exterior_besselKImag_decay` establishes the exponential upper bound used for $L^2((r_0, \infty))$
  regularity, while `MacdonaldAsymptotics.lean` proves the full two-term $O(z^{-2})$ large-$z$
  expansion `\eqref{eq:infinityMacdonald}` (`exists_besselKImag_asymptotic_large`,
  `besselKImag_asymptotic_large_isBigO`).
* `abs_besselKImagSmallArgRem_le` and `abs_mulDerivBesselKImagSmallArgRem_le` establish uniform
  $O(z)$ bounds sufficient for `SlowInnerODE.lean`, while `MacdonaldAsymptotics.lean` upgrades
  both remainders to the exact $O(z^2)$ order of Eqs. `\eqref{eq:originMacdonald}` and
  `\eqref{eq:originMacdonaldDerivative}` (`abs_besselKImagSmallArgRem_le_sq`,
  `abs_mulDerivBesselKImagSmallArgRem_le_sq`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Gamma Modulus and Polar Identities at $1 + i\beta$ -/

/-- Exact squared modulus $|\Gamma(1 + i\beta)|^2 = \frac{\pi \beta}{\sinh(\pi \beta)}$ for
$\beta > 0$ (NIST 5.4.3). -/
theorem norm_Gamma_one_add_mul_I_sq {β : ℝ} (hβ : 0 < β) :
    ‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖ ^ 2 = Real.pi * β / Real.sinh (Real.pi * β) := by
  have hz : (β : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne') Complex.I_ne_zero
  have hrec : Complex.Gamma (1 + (β : ℂ) * Complex.I) =
      ((β : ℂ) * Complex.I) * Complex.Gamma ((β : ℂ) * Complex.I) := by
    rw [add_comm]
    exact Complex.Gamma_add_one _ hz
  have hnorm_z : ‖(β : ℂ) * Complex.I‖ = β := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, Complex.norm_I, mul_one]
  have hsq0 : ‖Complex.Gamma ((β : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (β * Real.sinh (Real.pi * β)) := by
    have h := Complex.norm_Gamma_mul_I_sq hβ.ne'
    rwa [abs_of_pos hβ] at h
  have hsinh : Real.sinh (Real.pi * β) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hβ)).ne'
  rw [hrec, norm_mul, hnorm_z, mul_pow, hsq0]
  field_simp [hβ.ne', hsinh]

/-- Exact modulus $|\Gamma(1 + i\beta)| = \sqrt{\frac{\pi \beta}{\sinh(\pi \beta)}}$ for
$\beta > 0$ (NIST 5.4.3). -/
theorem norm_Gamma_one_add_mul_I {β : ℝ} (hβ : 0 < β) :
    ‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖ =
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_Gamma_one_add_mul_I_sq hβ]

private lemma norm_Gamma_one_add_mul_I_div_beta {β : ℝ} (hβ : 0 < β) :
    ‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖ / β =
      Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by
  have hsinh : 0 < Real.sinh (Real.pi * β) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hβ)
  rw [norm_Gamma_one_add_mul_I hβ,
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) / β),
    Real.sqrt_inj (by positivity) (by positivity), div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [hβ.ne', hsinh.ne']

private lemma rpow_neg_mul_I_mul_Gamma_one_add {β r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (-(β : ℂ) * Complex.I) * Complex.Gamma (1 + (β : ℂ) * Complex.I) =
      (‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖ : ℂ) *
        Complex.exp (((efimovGammaPhase β - β * Real.log r : ℝ) : ℂ) * Complex.I) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrpow : (r : ℂ) ^ (-(β : ℂ) * Complex.I) =
      Complex.exp (((-(β * Real.log r) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hr0, ← Complex.ofReal_log hr.le]
    congr 1
    push_cast
    ring
  set M : ℝ := ‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖
  have hpolar : Complex.Gamma (1 + (β : ℂ) * Complex.I) =
      (M : ℂ) * Complex.exp ((efimovGammaPhase β : ℂ) * Complex.I) := by
    dsimp [M]
    rw [efimovGammaPhase_def, Complex.norm_mul_exp_arg_mul_I]
  rw [hrpow, hpolar]
  calc Complex.exp (((-(β * Real.log r) : ℝ) : ℂ) * Complex.I) *
        ((M : ℂ) * Complex.exp ((efimovGammaPhase β : ℂ) * Complex.I))
      = (M : ℂ) * (Complex.exp (((-(β * Real.log r) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((efimovGammaPhase β : ℂ) * Complex.I)) := by ring
    _ = (M : ℂ) *
          Complex.exp (((efimovGammaPhase β - β * Real.log r : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma re_rpow_neg_mul_I_mul_Gamma_one_add {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ((r : ℂ) ^ (-(β : ℂ) * Complex.I) * Complex.Gamma (1 + (β : ℂ) * Complex.I)).re =
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
        Real.cos (β * Real.log r - efimovGammaPhase β) := by
  rw [rpow_neg_mul_I_mul_Gamma_one_add hr, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    norm_Gamma_one_add_mul_I hβ]
  congr 1
  rw [← Real.cos_neg]
  congr 1
  ring

private lemma re_rpow_neg_mul_I_mul_Gamma_one_add_div {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ((r : ℂ) ^ (-(β : ℂ) * Complex.I) * Complex.Gamma (1 + (β : ℂ) * Complex.I) /
        ((β : ℂ) * Complex.I)).re =
      -Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log r - efimovGammaPhase β) := by
  rw [rpow_neg_mul_I_mul_Gamma_one_add hr]
  set θ : ℝ := efimovGammaPhase β - β * Real.log r
  set M : ℝ := ‖Complex.Gamma (1 + (β : ℂ) * Complex.I)‖
  have hdiv : ((M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ((β : ℂ) * Complex.I) =
      ((M / β : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [Complex.ofReal_div]
    calc ((M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ((β : ℂ) * Complex.I)
        = ((M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) /
            ((β : ℂ) * Complex.I * (-Complex.I)) := by
          rw [mul_div_mul_right _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
      _ = ((M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) / (β : ℂ) := by
          have hden : (β : ℂ) * Complex.I * (-Complex.I) = (β : ℂ) := by
            linear_combination -(β : ℂ) * hI
          rw [hden]
      _ = (M : ℂ) / (β : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) := by ring
  rw [hdiv, Complex.re_ofReal_mul]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)).re = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [him, show M / β = Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) from
    norm_Gamma_one_add_mul_I_div_beta hβ]
  have hsin : Real.sin θ = -Real.sin (β * Real.log r - efimovGammaPhase β) := by
    rw [← Real.sin_neg]
    congr 1
    dsimp [θ]
    ring
  rw [hsin]
  ring

/-! ### Exterior Radial ODE, Exponential Decay, and $L^2((r_0, \infty))$ Regularity -/

/-- Exterior radial eigenvalue equation (Eq. `\eqref{eq:exteriorProblem}`): for every
$\beta \in \mathbb{R}$, $\lambda > 0$, and $r > 0$, $u(r) = \sqrt{r}\,K_{i\beta}(\lambda r)$
satisfies $u''(r) + \big(\frac{\beta^2 + 1/4}{r^2} - \lambda^2\big) u(r) = 0$. -/
theorem exterior_besselKImag_ode (β : ℝ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (deriv (fun u ↦ Real.sqrt u * besselKImag β (lam * u))) r +
      ((β ^ 2 + 1 / 4) / r ^ 2 - lam ^ 2) * (Real.sqrt r * besselKImag β (lam * r)) = 0 := by
  have hode := sq_mul_deriv_deriv_sqrt_mul_besselKImag β hlam hr
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hdiv : (r ^ 2 * (deriv (deriv (fun u ↦ Real.sqrt u * besselKImag β (lam * u))) r -
        lam ^ 2 * (Real.sqrt r * besselKImag β (lam * r))) +
      (β ^ 2 + 1 / 4) * (Real.sqrt r * besselKImag β (lam * r))) / r ^ 2 = 0 := by
    rw [hode, zero_div]
  calc deriv (deriv (fun u ↦ Real.sqrt u * besselKImag β (lam * u))) r +
        ((β ^ 2 + 1 / 4) / r ^ 2 - lam ^ 2) * (Real.sqrt r * besselKImag β (lam * r))
      = (r ^ 2 * (deriv (deriv (fun u ↦ Real.sqrt u * besselKImag β (lam * u))) r -
            lam ^ 2 * (Real.sqrt r * besselKImag β (lam * r))) +
          (β ^ 2 + 1 / 4) * (Real.sqrt r * besselKImag β (lam * r))) / r ^ 2 := by
        field_simp [hr2]
        ring
    _ = 0 := hdiv

/-- Exponential decay of the exterior radial mode $r \mapsto \sqrt{r}\,K_{i\beta}(\lambda r)$
for $\lambda > 0$ and $r > 0$ (Eq. `\eqref{eq:infinityMacdonald}`). -/
theorem exterior_besselKImag_decay (β : ℝ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    |Real.sqrt r * besselKImag β (lam * r)| ≤
      Real.sqrt (Real.pi / (2 * lam)) * Real.exp (-lam * r) :=
  abs_sqrt_mul_besselKImag_mul_le β lam hlam hr

private lemma memLp_two_Ioi_of_exp_bound {f : ℝ → ℝ} {r₀ c C : ℝ}
    (hc : 0 < c) (hf_cont : ContinuousOn f (Ioi r₀))
    (hf_bound : ∀ r ∈ Ioi r₀, |f r| ≤ C * Real.exp (-c * r)) :
    MemLp f 2 (volume.restrict (Ioi r₀)) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi r₀)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq hf_meas).mpr ?_
  have hdom : IntegrableOn (fun r : ℝ ↦ C ^ 2 * Real.exp (-(2 * c) * r)) (Ioi r₀) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * c)) (by linarith) r₀).const_mul (C ^ 2)
  refine hdom.mono' (hf_meas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
  have hb := hf_bound r hr
  calc |f r| ^ 2 ≤ (C * Real.exp (-c * r)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = C ^ 2 * Real.exp (-(2 * c) * r) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- Square-integrability of $r \mapsto \sqrt{r}\,K_{i\beta}(\lambda r)$ on $(r_0, \infty)$ for
every $r_0 > 0$ and $\lambda > 0$. -/
theorem exterior_besselKImag_memLp_Ioi (β : ℝ) {lam r₀ : ℝ} (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    MemLp (fun r ↦ Real.sqrt r * besselKImag β (lam * r)) 2 (volume.restrict (Ioi r₀)) := by
  refine memLp_two_Ioi_of_exp_bound (C := Real.sqrt (Real.pi / (2 * lam))) hlam ?_ ?_
  · refine (Real.continuous_sqrt.continuousOn).mul ?_
    exact (continuousOn_besselKImag_Ioi β).comp
      (continuous_const.mul continuous_id).continuousOn
      fun r hr ↦ mul_pos hlam (lt_trans hr₀ hr)
  · intro r hr
    exact exterior_besselKImag_decay β hlam (lt_trans hr₀ hr)

private lemma abs_deriv_besselKImag_le {β y₀ y : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) :
    |deriv (besselKImag β) y| ≤
      (2 / y₀) * Real.sqrt (Real.pi / (2 * (y - y₀ / 2))) * Real.exp (-(y - y₀ / 2)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy
  have hy1 : 0 < y - y₀ / 2 := by linarith
  rw [(hasDerivAt_besselKImag β hy_pos).deriv, abs_neg]
  have hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cos (β * t)) (Ioi 0) := by
    have h := (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hy_pos).const_mul 1
    refine h.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.cosh_pos _), one_mul, one_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hdom : IntegrableOn (fun t : ℝ ↦ (2 / y₀) * Real.exp (-(y - y₀ / 2) * Real.cosh t))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy1).const_mul (2 / y₀))
      (fun t _ ↦ by simp [zero_mul, Real.cosh_zero]) measurableSet_Ioi
  calc |∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cos (β * t)|
      ≤ ∫ t in Ioi (0 : ℝ), |Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cos (β * t)| := by
        simp_rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (2 / y₀) * Real.exp (-(y - y₀ / 2) * Real.cosh t) := by
        refine setIntegral_mono_on hint.abs hdom measurableSet_Ioi fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
        have hcos : Real.exp (-y * Real.cosh t) * Real.cosh t * |Real.cos (β * t)| ≤
            Real.exp (-y * Real.cosh t) * Real.cosh t :=
          mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have hexp_cosh : Real.exp (-(y₀ / 2) * Real.cosh t) * Real.cosh t ≤ 2 / y₀ := by
          have h1 : (y₀ / 2) * Real.cosh t ≤ Real.exp ((y₀ / 2) * Real.cosh t) := by
            linarith [Real.add_one_le_exp ((y₀ / 2) * Real.cosh t)]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(y₀ / 2) * Real.cosh t)).le
          rw [← mul_assoc, ← Real.exp_add,
            show -(y₀ / 2) * Real.cosh t + y₀ / 2 * Real.cosh t = 0 by ring,
            Real.exp_zero] at h2
          exact (le_div_iff₀ hy₀).mpr (by linarith)
        have hsplit : Real.exp (-y * Real.cosh t) =
            Real.exp (-(y - y₀ / 2) * Real.cosh t) * Real.exp (-(y₀ / 2) * Real.cosh t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-y * Real.cosh t) * Real.cosh t * |Real.cos (β * t)|
            ≤ Real.exp (-y * Real.cosh t) * Real.cosh t := hcos
          _ = Real.exp (-(y - y₀ / 2) * Real.cosh t) *
                (Real.exp (-(y₀ / 2) * Real.cosh t) * Real.cosh t) := by rw [hsplit]; ring
          _ ≤ Real.exp (-(y - y₀ / 2) * Real.cosh t) * (2 / y₀) :=
              mul_le_mul_of_nonneg_left hexp_cosh (Real.exp_pos _).le
          _ = (2 / y₀) * Real.exp (-(y - y₀ / 2) * Real.cosh t) := by ring
    _ = (2 / y₀) * Real.besselK 0 (y - y₀ / 2) := by
        rw [integral_const_mul, Real.besselK_def]
        simp [zero_mul, Real.cosh_zero]
    _ ≤ (2 / y₀) * (Real.sqrt (Real.pi / (2 * (y - y₀ / 2))) * Real.exp (-(y - y₀ / 2))) :=
        mul_le_mul_of_nonneg_left (besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hy1)
          (by positivity)
    _ = (2 / y₀) * Real.sqrt (Real.pi / (2 * (y - y₀ / 2))) * Real.exp (-(y - y₀ / 2)) := by ring

/-- Square-integrability of the first derivative of $r \mapsto \sqrt{r}\,K_{i\beta}(\lambda r)$
on $(r_0, \infty)$ for every $r_0 > 0$ and $\lambda > 0$. -/
theorem deriv_exterior_besselKImag_memLp_Ioi (β : ℝ) {lam r₀ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    MemLp (deriv (fun r ↦ Real.sqrt r * besselKImag β (lam * r))) 2
      (volume.restrict (Ioi r₀)) := by
  let w : ℝ → ℝ := fun r ↦ Real.sqrt r * besselKImag β (lam * r)
  have hw_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt w ((1 / (2 * Real.sqrt r)) * besselKImag β (lam * r) +
        Real.sqrt r * (lam * deriv (besselKImag β) (lam * r))) r := by
    intro r hr
    have hcr : 0 < lam * r := mul_pos hlam hr
    have hf : HasDerivAt (fun u ↦ besselKImag β (lam * u))
        (lam * deriv (besselKImag β) (lam * r)) r := by
      have hdf := (hasDerivAt_besselKImag β hcr).differentiableAt.hasDerivAt
      exact (hdf.comp r ((hasDerivAt_id r).const_mul lam)).congr_deriv (by ring)
    exact (Real.hasDerivAt_sqrt hr.ne').mul hf
  let g : ℝ → ℝ := fun r ↦ (1 / (2 * Real.sqrt r)) * besselKImag β (lam * r) +
    Real.sqrt r * (lam * deriv (besselKImag β) (lam * r))
  have hg_eq : EqOn (deriv w) g (Ioi r₀) := fun r hr ↦ (hw_deriv r (lt_trans hr₀ hr)).deriv
  suffices hmem : MemLp g 2 (volume.restrict (Ioi r₀)) from
    MemLp.ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr ↦ (hg_eq hr).symm)) hmem
  set y₀ : ℝ := lam * r₀
  have hy₀ : 0 < y₀ := mul_pos hlam hr₀
  let C : ℝ := Real.sqrt (Real.pi / (2 * lam)) / (2 * r₀) +
    (2 * lam / y₀) * Real.sqrt (Real.pi / lam) * Real.exp (y₀ / 2)
  refine memLp_two_Ioi_of_exp_bound (c := lam / 2) (C := C) (half_pos hlam) ?_ ?_
  · have hcont_k : ContinuousOn (fun r ↦ besselKImag β (lam * r)) (Ioi r₀) :=
      (continuousOn_besselKImag_Ioi β).comp (continuous_const.mul continuous_id).continuousOn
        fun r hr ↦ mul_pos hlam (lt_trans hr₀ hr)
    have hcont_dk : ContinuousOn (fun r ↦ deriv (besselKImag β) (lam * r)) (Ioi r₀) := by
      have hcd : ContinuousOn (deriv (besselKImag β)) (Ioi 0) :=
        ((contDiffOn_besselKImag_Ioi β).deriv_of_isOpen isOpen_Ioi (m := 0)
          (by simp)).continuousOn
      exact hcd.comp (continuous_const.mul continuous_id).continuousOn
        fun r hr ↦ mul_pos hlam (lt_trans hr₀ hr)
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.mul ?_ hcont_k
      exact continuousOn_const.div (continuous_const.mul Real.continuous_sqrt).continuousOn
        fun r hr ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (lt_trans hr₀ hr)).ne'
    · exact Real.continuous_sqrt.continuousOn.mul (continuousOn_const.mul hcont_dk)
  · intro r hr
    have hr_gt : r₀ < r := hr
    have hr_pos : 0 < r := lt_trans hr₀ hr_gt
    have hy_ge : y₀ ≤ lam * r := mul_le_mul_of_nonneg_left hr_gt.le hlam.le
    have hexp_le : Real.exp (-lam * r) ≤ Real.exp (-(lam / 2) * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : |(1 / (2 * Real.sqrt r)) * besselKImag β (lam * r)| ≤
        (Real.sqrt (Real.pi / (2 * lam)) / (2 * r₀)) * Real.exp (-(lam / 2) * r) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt r))]
      have hsq_eq : 1 / (2 * Real.sqrt r) = Real.sqrt r / (2 * r) := by
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
        have hsp : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        field_simp [hsp, hr_pos.ne']
        linarith
      rw [hsq_eq, div_mul_eq_mul_div]
      have hdec := exterior_besselKImag_decay β hlam hr_pos
      calc Real.sqrt r * |besselKImag β (lam * r)| / (2 * r)
          = |Real.sqrt r * besselKImag β (lam * r)| / (2 * r) := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
        _ ≤ (Real.sqrt (Real.pi / (2 * lam)) * Real.exp (-lam * r)) / (2 * r) :=
            div_le_div_of_nonneg_right hdec (by positivity)
        _ ≤ (Real.sqrt (Real.pi / (2 * lam)) * Real.exp (-(lam / 2) * r)) / (2 * r₀) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.sqrt (Real.pi / (2 * lam)) / (2 * r₀)) * Real.exp (-(lam / 2) * r) := by ring
    have h2 : |Real.sqrt r * (lam * deriv (besselKImag β) (lam * r))| ≤
        ((2 * lam / y₀) * Real.sqrt (Real.pi / lam) * Real.exp (y₀ / 2)) *
          Real.exp (-(lam / 2) * r) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r), abs_of_pos hlam]
      have hdk := abs_deriv_besselKImag_le (β := β) hy₀ hy_ge
      have hden_ge : lam * r ≤ 2 * (lam * r - y₀ / 2) := by dsimp [y₀]; linarith
      have hsqrt_le : Real.sqrt r * Real.sqrt (Real.pi / (2 * (lam * r - y₀ / 2))) ≤
          Real.sqrt (Real.pi / lam) := by
        rw [← Real.sqrt_mul hr_pos.le]
        refine Real.sqrt_le_sqrt ?_
        have hden_pos : 0 < 2 * (lam * r - y₀ / 2) := by linarith [mul_pos hlam hr_pos]
        rw [mul_div_assoc', div_le_div_iff₀ hden_pos hlam]
        have hmul_le : Real.pi * (lam * r) ≤ Real.pi * (2 * (lam * r - y₀ / 2)) :=
          mul_le_mul_of_nonneg_left hden_ge Real.pi_pos.le
        linarith [show r * Real.pi * lam = Real.pi * (lam * r) by ring]
      have hexp2 : Real.exp (-(lam * r - y₀ / 2)) ≤
          Real.exp (y₀ / 2) * Real.exp (-(lam / 2) * r) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc Real.sqrt r * (lam * |deriv (besselKImag β) (lam * r)|)
          ≤ Real.sqrt r * (lam * ((2 / y₀) * Real.sqrt (Real.pi / (2 * (lam * r - y₀ / 2))) *
              Real.exp (-(lam * r - y₀ / 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdk hlam.le) (Real.sqrt_nonneg r)
        _ = (2 * lam / y₀) * (Real.sqrt r * Real.sqrt (Real.pi / (2 * (lam * r - y₀ / 2)))) *
              Real.exp (-(lam * r - y₀ / 2)) := by ring
        _ ≤ (2 * lam / y₀) * Real.sqrt (Real.pi / lam) *
              (Real.exp (y₀ / 2) * Real.exp (-(lam / 2) * r)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
              hexp2 (Real.exp_pos _).le (by positivity)
        _ = ((2 * lam / y₀) * Real.sqrt (Real.pi / lam) * Real.exp (y₀ / 2)) *
              Real.exp (-(lam / 2) * r) := by ring
    calc |g r| ≤ |(1 / (2 * Real.sqrt r)) * besselKImag β (lam * r)| +
            |Real.sqrt r * (lam * deriv (besselKImag β) (lam * r))| := abs_add_le _ _
      _ ≤ C * Real.exp (-(lam / 2) * r) := by dsimp [C]; linarith

/-- Square-integrability of the second derivative of $r \mapsto \sqrt{r}\,K_{i\beta}(\lambda r)$
on $(r_0, \infty)$ for every $r_0 > 0$ and $\lambda > 0$. -/
theorem deriv_deriv_exterior_besselKImag_memLp_Ioi (β : ℝ) {lam r₀ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    MemLp (deriv (deriv (fun r ↦ Real.sqrt r * besselKImag β (lam * r)))) 2
      (volume.restrict (Ioi r₀)) := by
  let w : ℝ → ℝ := fun r ↦ Real.sqrt r * besselKImag β (lam * r)
  let h : ℝ → ℝ := fun r ↦ (lam ^ 2 - (β ^ 2 + 1 / 4) / r ^ 2) * w r
  have heq : EqOn (deriv (deriv w)) h (Ioi r₀) := by
    intro r hr
    have hode := exterior_besselKImag_ode β hlam (lt_trans hr₀ hr)
    dsimp [w, h]
    linarith
  suffices hmem : MemLp h 2 (volume.restrict (Ioi r₀)) from
    MemLp.ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr ↦ (heq hr).symm)) hmem
  have hw_lp : MemLp w 2 (volume.restrict (Ioi r₀)) :=
    exterior_besselKImag_memLp_Ioi β hlam hr₀
  have hcoef_cont : ContinuousOn (fun r : ℝ ↦ lam ^ 2 - (β ^ 2 + 1 / 4) / r ^ 2) (Ioi r₀) :=
    continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
      fun r hr ↦ pow_ne_zero 2 (lt_trans hr₀ hr).ne')
  let C : ℝ := lam ^ 2 + (β ^ 2 + 1 / 4) / r₀ ^ 2
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioi r₀)), ‖h r‖ ≤ C * ‖w r‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := lt_trans hr₀ hr
    dsimp [h, C]
    simp only [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : |lam ^ 2 - (β ^ 2 + 1 / 4) / r ^ 2| ≤ lam ^ 2 + (β ^ 2 + 1 / 4) / r ^ 2 := by
      calc |lam ^ 2 - (β ^ 2 + 1 / 4) / r ^ 2|
          ≤ |lam ^ 2| + |(β ^ 2 + 1 / 4) / r ^ 2| := abs_sub _ _
        _ = lam ^ 2 + (β ^ 2 + 1 / 4) / r ^ 2 := by
            rw [abs_of_pos (sq_pos_of_pos hlam), abs_of_pos (by positivity)]
    have h2 : (β ^ 2 + 1 / 4) / r ^ 2 ≤ (β ^ 2 + 1 / 4) / r₀ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr₀)
        (pow_le_pow_left₀ hr₀.le hr.le 2)
    linarith
  exact (hw_lp.norm.const_smul C).mono'
    ((hcoef_cont.aestronglyMeasurable measurableSet_Ioi).mul hw_lp.aestronglyMeasurable) hbound

/-! ### Change-of-Variables Representation and Integration by Parts -/

private lemma image_mul_exp_Ioi_zero {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ ↦ r * Real.exp t) '' Ioi 0 = Ioi r := by
  ext u
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    nlinarith
  · intro hu
    refine ⟨Real.log (u / r), Real.log_pos ((one_lt_div hr).mpr hu), ?_⟩
    rw [Real.exp_log (div_pos (lt_trans hr hu) hr), mul_div_cancel₀ u hr.ne']

private lemma besselKImag_eq_integral_Ioi_half (β : ℝ) {z : ℝ} (hz : 0 < z) :
    besselKImag β z =
      ∫ u in Ioi (z / 2), Real.exp (-u - (z / 2) ^ 2 / u) * u⁻¹ *
        Real.cos (β * (Real.log u - Real.log (z / 2))) := by
  set r : ℝ := z / 2
  have hr : 0 < r := half_pos hz
  let φ : ℝ → ℝ := fun t ↦ r * Real.exp t
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u - r ^ 2 / u) * u⁻¹ *
    Real.cos (β * (Real.log u - Real.log r))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (r * Real.exp t) (Ioi 0) t :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul r).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun t₁ _ t₂ _ h ↦
    Real.exp_injective (mul_left_cancel₀ hr.ne' h)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [image_mul_exp_Ioi_zero hr] at hcov
  rw [besselKImag_def, hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hu_pos : 0 < r * Real.exp t := mul_pos hr hexp_pos
  have hlog : Real.log (r * Real.exp t) - Real.log r = t := by
    rw [Real.log_mul hr.ne' hexp_pos.ne', Real.log_exp]
    ring
  have hcosh : -z * Real.cosh t = -(r * Real.exp t) - r ^ 2 / (r * Real.exp t) := by
    rw [Real.cosh_eq, show z = 2 * r by dsimp [r]; ring, Real.exp_neg]
    field_simp [hr.ne', hexp_pos.ne']
    ring
  simp only [φ, g, smul_eq_mul, abs_of_pos hu_pos, hlog]
  rw [hcosh]
  field_simp [hu_pos.ne']

private lemma mul_deriv_besselKImag_eq_neg_integral_Ioi_half (β : ℝ) {z : ℝ} (hz : 0 < z) :
    z * deriv (besselKImag β) z =
      -∫ u in Ioi (z / 2), Real.exp (-u - (z / 2) ^ 2 / u) * (1 + (z / 2) ^ 2 / u ^ 2) *
        Real.cos (β * (Real.log u - Real.log (z / 2))) := by
  set r : ℝ := z / 2
  have hr : 0 < r := half_pos hz
  let φ : ℝ → ℝ := fun t ↦ r * Real.exp t
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2) *
    Real.cos (β * (Real.log u - Real.log r))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (r * Real.exp t) (Ioi 0) t :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul r).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun t₁ _ t₂ _ h ↦
    Real.exp_injective (mul_left_cancel₀ hr.ne' h)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [image_mul_exp_Ioi_zero hr] at hcov
  rw [(hasDerivAt_besselKImag β hz).deriv, mul_neg, ← integral_const_mul, hcov]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hu_pos : 0 < r * Real.exp t := mul_pos hr hexp_pos
  have hlog : Real.log (r * Real.exp t) - Real.log r = t := by
    rw [Real.log_mul hr.ne' hexp_pos.ne', Real.log_exp]
    ring
  have hcosh_arg : -z * Real.cosh t = -(r * Real.exp t) - r ^ 2 / (r * Real.exp t) := by
    rw [Real.cosh_eq, show z = 2 * r by dsimp [r]; ring, Real.exp_neg]
    field_simp [hr.ne', hexp_pos.ne']
    ring
  have hcosh_fac : z * Real.cosh t = (r * Real.exp t) * (1 + r ^ 2 / (r * Real.exp t) ^ 2) := by
    rw [Real.cosh_eq, show z = 2 * r by dsimp [r]; ring, Real.exp_neg]
    field_simp [hr.ne', hexp_pos.ne']
  simp only [φ, g, smul_eq_mul, abs_of_pos hu_pos, hlog]
  rw [hcosh_arg]
  calc z * (Real.exp (-(r * Real.exp t) - r ^ 2 / (r * Real.exp t)) * Real.cosh t *
          Real.cos (β * t))
      = Real.exp (-(r * Real.exp t) - r ^ 2 / (r * Real.exp t)) *
          (z * Real.cosh t) * Real.cos (β * t) := by ring
    _ = r * Real.exp t * (Real.exp (-(r * Real.exp t) - r ^ 2 / (r * Real.exp t)) *
          (1 + r ^ 2 / (r * Real.exp t) ^ 2) * Real.cos (β * t)) := by
        rw [hcosh_fac]; ring

private lemma besselKImag_eq_sin_integral_Ioi_half {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) :
    besselKImag β z =
      (1 / β) * ∫ u in Ioi (z / 2), Real.exp (-u - (z / 2) ^ 2 / u) *
        (1 - (z / 2) ^ 2 / u ^ 2) * Real.sin (β * (Real.log u - Real.log (z / 2))) := by
  set r : ℝ := z / 2
  have hr : 0 < r := half_pos hz
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u - r ^ 2 / u) *
    (Real.sin (β * (Real.log u - Real.log r)) / β)
  let g' : ℝ → ℝ := fun u ↦
    (-1 + r ^ 2 / u ^ 2) * Real.exp (-u - r ^ 2 / u) *
      (Real.sin (β * (Real.log u - Real.log r)) / β) +
    Real.exp (-u - r ^ 2 / u) * u⁻¹ * Real.cos (β * (Real.log u - Real.log r))
  have hderiv : ∀ u ∈ Ici r, HasDerivAt g (g' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hr hu
    have hu0 : u ≠ 0 := hu_pos.ne'
    have harg : HasDerivAt (fun v ↦ -v - r ^ 2 / v) (-1 + r ^ 2 / u ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v) (-1) u := (hasDerivAt_id u).neg
      have h2 : HasDerivAt (fun v : ℝ ↦ r ^ 2 / v) (-(r ^ 2 / u ^ 2)) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv hu0).const_mul (r ^ 2)).congr_deriv
          (by field_simp [hu0])
      exact (h1.sub h2).congr_deriv (by ring)
    have hsin : HasDerivAt (fun v ↦ Real.sin (β * (Real.log v - Real.log r)) / β)
        (u⁻¹ * Real.cos (β * (Real.log u - Real.log r))) u := by
      have hlog : HasDerivAt (fun v ↦ β * (Real.log v - Real.log r)) (β * u⁻¹) u :=
        (((Real.hasDerivAt_log hu0).sub_const _).const_mul β).congr_deriv (by ring)
      have hs := (Real.hasDerivAt_sin (β * (Real.log u - Real.log r))).comp u hlog
      exact (hs.div_const β).congr_deriv (by field_simp [hβ.ne'])
    exact (harg.exp.mul hsin).congr_deriv (by dsimp [g']; ring)
  have hint1 : IntegrableOn (fun u : ℝ ↦ (-1 + r ^ 2 / u ^ 2) * Real.exp (-u - r ^ 2 / u) *
      (Real.sin (β * (Real.log u - Real.log r)) / β)) (Ioi r) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (-1 + r ^ 2 / u ^ 2) * Real.exp (-u - r ^ 2 / u) *
        (Real.sin (β * (Real.log u - Real.log r)) / β)) (Ioi r) := by
      refine ((continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
        fun u hu ↦ pow_ne_zero 2 (lt_trans hr hu).ne')).mul ?_).mul ?_
      · exact Real.continuous_exp.comp_continuousOn
          (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
            fun u hu ↦ (lt_trans hr hu).ne'))
      · refine ContinuousOn.div_const ?_ β
        exact Real.continuous_sin.comp_continuousOn
          (continuousOn_const.mul ((Real.continuousOn_log.mono fun u hu ↦
            (lt_trans hr hu).ne').sub continuousOn_const))
    refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) r).const_mul (2 / β)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hr hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_pos hβ]
    have hfac : |-1 + r ^ 2 / u ^ 2| ≤ 2 := by
      have hdiv_le : r ^ 2 / u ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hu_pos)]
        exact pow_le_pow_left₀ hr.le hu.le 2
      rw [abs_le]
      constructor <;> linarith [div_nonneg (sq_nonneg r) (sq_nonneg u)]
    have hexp_le : Real.exp (-u - r ^ 2 / u) ≤ Real.exp (-1 * u) :=
      Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg r) hu_pos.le])
    calc |-1 + r ^ 2 / u ^ 2| * Real.exp (-u - r ^ 2 / u) *
          (|Real.sin (β * (Real.log u - Real.log r))| / β)
        ≤ 2 * Real.exp (-1 * u) * (1 / β) := by
          refine mul_le_mul (mul_le_mul hfac hexp_le (Real.exp_pos _).le zero_le_two)
            (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hβ.le) (by positivity)
            (by positivity)
      _ = (2 / β) * Real.exp (-1 * u) := by ring
  have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u - r ^ 2 / u) * u⁻¹ *
      Real.cos (β * (Real.log u - Real.log r))) (Ioi r) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-u - r ^ 2 / u) * u⁻¹ *
        Real.cos (β * (Real.log u - Real.log r))) (Ioi r) := by
      refine (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
          fun u hu ↦ (lt_trans hr hu).ne'))).mul ?_ |>.mul ?_
      · exact continuousOn_id.inv₀ fun u hu ↦ (lt_trans hr hu).ne'
      · exact Real.continuous_cos.comp_continuousOn
          (continuousOn_const.mul ((Real.continuousOn_log.mono fun u hu ↦
            (lt_trans hr hu).ne').sub continuousOn_const))
    refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) r).const_mul r⁻¹).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hr hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr hu_pos)]
    have hexp_le : Real.exp (-u - r ^ 2 / u) ≤ Real.exp (-1 * u) :=
      Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg r) hu_pos.le])
    calc Real.exp (-u - r ^ 2 / u) * u⁻¹ * |Real.cos (β * (Real.log u - Real.log r))|
        ≤ Real.exp (-1 * u) * r⁻¹ * 1 := by
          refine mul_le_mul (mul_le_mul hexp_le (inv_anti₀ hr hu.le) (by positivity)
            (Real.exp_pos _).le) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = r⁻¹ * Real.exp (-1 * u) := by ring
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ (1 / β) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (1 / β)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hβ]
    have hexp_le : Real.exp (-u - r ^ 2 / u) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg r) hu.le])
    calc Real.exp (-u - r ^ 2 / u) * (|Real.sin (β * (Real.log u - Real.log r))| / β)
        ≤ Real.exp (-u) * (1 / β) :=
          mul_le_mul hexp_le (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hβ.le)
            (by positivity) (Real.exp_pos _).le
      _ = (1 / β) * Real.exp (-u) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) htop
  have hgr : g r = 0 := by simp [g]
  rw [hgr, sub_zero, integral_add hint1 hint2] at hftc
  rw [besselKImag_eq_integral_Ioi_half β hz, ← integral_const_mul]
  have hsimp : (∫ u in Ioi r, (1 / β) * (Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2) *
      Real.sin (β * (Real.log u - Real.log r)))) =
      -(∫ u in Ioi r, (-1 + r ^ 2 / u ^ 2) * Real.exp (-u - r ^ 2 / u) *
        (Real.sin (β * (Real.log u - Real.log r)) / β)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hsimp]
  linarith

/-! ### Small-Argument Asymptotic Remainder Bounds and $z \to 0^+$ Limits -/

/-- Small-argument remainder of $K_{i\beta}(z)$ relative to its leading logarithmic oscillation
$-\sqrt{\frac{\pi}{\beta \sinh(\pi\beta)}}\sin\big(\beta \log(z/2) - \vartheta_\beta\big)$
(Eq. `\eqref{eq:originMacdonald}`). -/
def besselKImagSmallArgRem (β z : ℝ) : ℝ :=
  besselKImag β z +
    Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
      Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)

/-- Unfolding formula for `besselKImagSmallArgRem`. -/
theorem besselKImagSmallArgRem_def (β z : ℝ) :
    besselKImagSmallArgRem β z =
      besselKImag β z +
        Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
          Real.sin (β * Real.log (z / 2) - efimovGammaPhase β) := rfl

/-- Small-argument remainder of $z K_{i\beta}'(z)$ relative to its leading logarithmic oscillation
$-\sqrt{\frac{\pi \beta}{\sinh(\pi\beta)}}\cos\big(\beta \log(z/2) - \vartheta_\beta\big)$
(Eq. `\eqref{eq:originMacdonaldDerivative}`). -/
def mulDerivBesselKImagSmallArgRem (β z : ℝ) : ℝ :=
  z * deriv (besselKImag β) z +
    Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
      Real.cos (β * Real.log (z / 2) - efimovGammaPhase β)

/-- Unfolding formula for `mulDerivBesselKImagSmallArgRem`. -/
theorem mulDerivBesselKImagSmallArgRem_def (β z : ℝ) :
    mulDerivBesselKImagSmallArgRem β z =
      z * deriv (besselKImag β) z +
        Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
          Real.cos (β * Real.log (z / 2) - efimovGammaPhase β) := rfl

private lemma gamma_cos_integral_eq {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (β * (Real.log u - Real.log r))) =
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
        Real.cos (β * Real.log r - efimovGammaPhase β) := by
  let s : ℂ := 1 + (β : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s]
  let c : ℂ := (r : ℂ) ^ (-(β : ℂ) * Complex.I)
  have hint := (Complex.GammaIntegral_convergent hs).const_mul c
  have hcomm := Complex.reCLM.integral_comp_comm hint
  have heval : (c * Complex.Gamma s).re =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (β * (Real.log u - Real.log r)) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, ← integral_const_mul]
    have hre : (∫ u in Ioi (0 : ℝ), c * (↑(-u).exp * ↑u ^ (s - 1))).re =
        ∫ u in Ioi (0 : ℝ), (c * (↑(-u).exp * ↑u ^ (s - 1))).re := hcomm.symm
    rw [hre]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hs1 : s - 1 = (β : ℂ) * Complex.I := by simp [s]
    rw [hs1, Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log (mem_Ioi.mp hu).le]
    dsimp [c]
    rw [Complex.cpow_def_of_ne_zero hr0, ← Complex.ofReal_log hr.le]
    have hprod : Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) *
        (↑(-u).exp * Complex.exp (Real.log u * ((β : ℂ) * Complex.I))) =
        ((-u).exp : ℂ) * Complex.exp (((β * (Real.log u - Real.log r) : ℝ) : ℂ) * Complex.I) := by
      calc Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) *
            (↑(-u).exp * Complex.exp (Real.log u * ((β : ℂ) * Complex.I)))
          = ((-u).exp : ℂ) * (Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) *
              Complex.exp (Real.log u * ((β : ℂ) * Complex.I))) := by ring
        _ = ((-u).exp : ℂ) *
              Complex.exp (((β * (Real.log u - Real.log r) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [← heval]
  exact re_rpow_neg_mul_I_mul_Gamma_one_add hβ hr

private lemma gamma_sin_integral_eq {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (1 / β) * (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (β * (Real.log u - Real.log r))) =
      -Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log r - efimovGammaPhase β) := by
  let s : ℂ := 1 + (β : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s]
  let c : ℂ := (r : ℂ) ^ (-(β : ℂ) * Complex.I) / ((β : ℂ) * Complex.I)
  have hint := (Complex.GammaIntegral_convergent hs).const_mul c
  have hcomm := Complex.reCLM.integral_comp_comm hint
  have heval : (c * Complex.Gamma s).re =
      (1 / β) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (β * (Real.log u - Real.log r)) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, ← integral_const_mul,
      ← integral_const_mul]
    have hre : (∫ u in Ioi (0 : ℝ), c * (↑(-u).exp * ↑u ^ (s - 1))).re =
        ∫ u in Ioi (0 : ℝ), (c * (↑(-u).exp * ↑u ^ (s - 1))).re := hcomm.symm
    rw [hre]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hs1 : s - 1 = (β : ℂ) * Complex.I := by simp [s]
    rw [hs1, Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log (mem_Ioi.mp hu).le]
    dsimp [c]
    rw [Complex.cpow_def_of_ne_zero hr0, ← Complex.ofReal_log hr.le]
    set θ : ℝ := β * (Real.log u - Real.log r)
    have hprod : Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) / ((β : ℂ) * Complex.I) *
        (↑(-u).exp * Complex.exp (Real.log u * ((β : ℂ) * Complex.I))) =
        (((1 / β) * (-u).exp : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hexp_eq : Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) *
          Complex.exp (Real.log u * ((β : ℂ) * Complex.I)) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [θ]
        push_cast
        ring
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      calc Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) / ((β : ℂ) * Complex.I) *
            (↑(-u).exp * Complex.exp (Real.log u * ((β : ℂ) * Complex.I)))
          = (↑(-u).exp * (Complex.exp (Real.log r * (-(β : ℂ) * Complex.I)) *
              Complex.exp (Real.log u * ((β : ℂ) * Complex.I)))) / ((β : ℂ) * Complex.I) := by ring
        _ = (↑(-u).exp * Complex.exp ((θ : ℂ) * Complex.I)) / ((β : ℂ) * Complex.I) := by
            rw [hexp_eq]
        _ = (↑(-u).exp * Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) /
              ((β : ℂ) * Complex.I * (-Complex.I)) := by
            rw [mul_div_mul_right _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
        _ = (↑(-u).exp * Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) / (β : ℂ) := by
            have hden : (β : ℂ) * Complex.I * (-Complex.I) = (β : ℂ) := by
              linear_combination -(β : ℂ) * hI
            rw [hden]
        _ = 1 / (β : ℂ) * ↑(-u).exp * (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)) := by ring
    have him : (Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I)).re = Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hprod, Complex.re_ofReal_mul, him]
    dsimp [θ]
    ring
  rw [← heval, div_mul_eq_mul_div]
  exact re_rpow_neg_mul_I_mul_Gamma_one_add_div hβ hr

private lemma integral_diff_bound_of_mem_Ioc_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bound : ∀ u : ℝ, |φ u| ≤ 1)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Ioi r))
    (hw_diff : ∀ u ∈ Ioi r, |Real.exp (-u) - w u| ≤ Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2)) :
    |(∫ u in Ioi (0 : ℝ), Real.exp (-u) * φ u) - (∫ u in Ioi r, w u * φ u)| ≤ 4 * r := by
  have hr_lt1 : r < 1 := by linarith
  have hint_exp_all : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hint_exp0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * φ u) (Ioi 0) := by
    refine hint_exp_all.mono'
      ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        hφ_meas.aestronglyMeasurable) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hφ_bound u)
  have hint_exp_r : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * φ u) (Ioi r) :=
    hint_exp0.mono_set (Ioi_subset_Ioi hr0.le)
  have hint_exp_Ioc : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * φ u) (Ioc 0 r) :=
    hint_exp0.mono_set Ioc_subset_Ioi_self
  have hint_dom :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2)) (Ioi r) := by
    refine ((hint_exp_all.mono_set (Ioi_subset_Ioi hr0.le)).const_mul
      (r ^ 2 / r + r ^ 2 / r ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hr0 hu
    have hu_ge : r ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    gcongr
  have hint_w : IntegrableOn (fun u : ℝ ↦ w u * φ u) (Ioi r) := by
    refine ((hint_exp_all.mono_set (Ioi_subset_Ioi hr0.le)).add hint_dom).mono'
      ((hw_cont.aestronglyMeasurable measurableSet_Ioi).mul hφ_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    have hw_le : |w u| ≤ Real.exp (-u) + Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2) := by
      have h1 := abs_sub_abs_le_abs_sub (w u) (Real.exp (-u))
      rw [abs_sub_comm, abs_of_pos (Real.exp_pos _)] at h1
      linarith [hw_diff u hu]
    calc |w u| * |φ u| ≤ |w u| * 1 := mul_le_mul_of_nonneg_left (hφ_bound u) (abs_nonneg _)
      _ = |w u| := mul_one _
      _ ≤ Real.exp (-u) + Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2) := hw_le
  have hsplit : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * φ u) - (∫ u in Ioi r, w u * φ u) =
      (∫ u in Ioc 0 r, Real.exp (-u) * φ u) + ∫ u in Ioi r, (Real.exp (-u) - w u) * φ u := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr0.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_exp_Ioc hint_exp_r,
      add_sub_assoc, ← integral_sub hint_exp_r hint_w]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  have hpiece1 : |∫ u in Ioc (0 : ℝ) r, Real.exp (-u) * φ u| ≤ r := by
    have hconst : ∫ _ in Ioc (0 : ℝ) r, (1 : ℝ) = r := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hr0.le, smul_eq_mul, mul_one]
    calc |∫ u in Ioc (0 : ℝ) r, Real.exp (-u) * φ u|
        ≤ ∫ u in Ioc (0 : ℝ) r, |Real.exp (-u) * φ u| := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (0 : ℝ) r, (1 : ℝ) := by
          refine setIntegral_mono_on hint_exp_Ioc.abs
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
          calc Real.exp (-u) * |φ u|
              ≤ 1 * 1 := mul_le_mul hexp1 (hφ_bound u) (abs_nonneg _) zero_le_one
            _ = 1 := mul_one _
      _ = r := hconst
  have hint_t1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u⁻¹) (Ioi r) := by
    refine ((hint_exp_all.mono_set (Ioi_subset_Ioi hr0.le)).const_mul r⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (lt_trans hr0 hu)), mul_comm r⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr0 hu.le) (Real.exp_pos _).le
  have hint_inv_sq : IntegrableOn (fun u : ℝ ↦ u⁻¹ ^ 2) (Ioi r) := by
    have hd : ∀ u ∈ Ici r, HasDerivAt (fun v : ℝ ↦ -(v⁻¹)) (u⁻¹ ^ 2) u := fun u hu ↦
      ((hasDerivAt_inv (lt_of_lt_of_le hr0 hu).ne').neg).congr_deriv (by ring)
    have ht : Tendsto (fun v : ℝ ↦ -(v⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ ↦ sq_nonneg _) ht
  have hint_t2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u⁻¹ ^ 2) (Ioi r) := by
    refine hint_inv_sq.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hr0 hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hpiece_t2 : r ^ 2 * ∫ u in Ioi r, Real.exp (-u) * u⁻¹ ^ 2 ≤ r := by
    have hd : ∀ u ∈ Ici r, HasDerivAt (fun v : ℝ ↦ -(v⁻¹)) (u⁻¹ ^ 2) u := fun u hu ↦
      ((hasDerivAt_inv (lt_of_lt_of_le hr0 hu).ne').neg).congr_deriv (by ring)
    have ht : Tendsto (fun v : ℝ ↦ -(v⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_inv_sq ht
    simp only [zero_sub, neg_neg] at hftc
    have hle : ∫ u in Ioi r, Real.exp (-u) * u⁻¹ ^ 2 ≤ r⁻¹ := by
      rw [← hftc]
      refine setIntegral_mono_on hint_t2 hint_inv_sq measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := lt_trans hr0 hu
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    calc r ^ 2 * ∫ u in Ioi r, Real.exp (-u) * u⁻¹ ^ 2
        ≤ r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = r := by field_simp [hr0.ne']
  have hpiece_t1 : r ^ 2 * ∫ u in Ioi r, Real.exp (-u) * u⁻¹ ≤ 2 * r := by
    have hunion : Ioi r = Ioc r 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi hr_lt1.le).symm
    have hdisj : Disjoint (Ioc r 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi (hint_t1.mono_set Ioc_subset_Ioi_self)
      (hint_t1.mono_set (Ioi_subset_Ioi hr_lt1.le)), mul_add]
    have h_ioc : r ^ 2 * ∫ u in Ioc r 1, Real.exp (-u) * u⁻¹ ≤ r := by
      have hinv_int : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume r 1 :=
        intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
          rw [uIcc_of_le hr_lt1.le] at hu
          exact (lt_of_lt_of_le hr0 hu.1).ne') (by fun_prop)
      have hlog_eq : ∫ u in Ioc r 1, u⁻¹ = -Real.log r := by
        rw [← intervalIntegral.integral_of_le hr_lt1.le, integral_inv_of_pos hr0 zero_lt_one,
          one_div, Real.log_inv]
      have hle1 : ∫ u in Ioc r 1, Real.exp (-u) * u⁻¹ ≤ -Real.log r := by
        rw [← hlog_eq]
        refine setIntegral_mono_on (hint_t1.mono_set Ioc_subset_Ioi_self)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_lt1.le).mp hinv_int)
          measurableSet_Ioc fun u hu ↦ ?_
        have hu_pos : 0 < u := lt_trans hr0 hu.1
        exact mul_le_of_le_one_left (inv_nonneg.mpr hu_pos.le)
          (Real.exp_le_one_iff.mpr (by linarith))
      have hlog_bound : r * (-Real.log r) ≤ 1 := by
        have h1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
        rw [Real.log_inv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
        rw [mul_sub, mul_inv_cancel₀ hr0.ne', mul_one] at h2
        linarith
      calc r ^ 2 * ∫ u in Ioc r 1, Real.exp (-u) * u⁻¹
          ≤ r ^ 2 * (-Real.log r) := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
        _ = r * (r * (-Real.log r)) := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hlog_bound hr0.le
        _ = r := mul_one _
    have h_ioi : r ^ 2 * ∫ u in Ioi 1, Real.exp (-u) * u⁻¹ ≤ r := by
      have hle2 : ∫ u in Ioi 1, Real.exp (-u) * u⁻¹ ≤ 1 := by
        calc ∫ u in Ioi 1, Real.exp (-u) * u⁻¹
            ≤ ∫ u in Ioi 1, Real.exp (-u) := by
              refine setIntegral_mono_on (hint_t1.mono_set (Ioi_subset_Ioi hr_lt1.le))
                (hint_exp_all.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun u hu ↦ ?_
              have hu1 : 1 ≤ u := le_of_lt hu
              exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ hu1)
          _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) :=
              setIntegral_mono_set hint_exp_all (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                (ae_of_all _ (Ioi_subset_Ioi zero_le_one))
          _ = 1 := integral_exp_neg_Ioi_zero
      calc r ^ 2 * ∫ u in Ioi 1, Real.exp (-u) * u⁻¹
          ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)
        _ = r * r := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr_lt1.le hr0.le
        _ = r := mul_one _
    linarith
  have hpiece2 : |∫ u in Ioi r, (Real.exp (-u) - w u) * φ u| ≤ 3 * r := by
    have hsub_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - w u) * φ u) (Ioi r) := by
      refine (hint_exp_r.sub hint_w).congr_fun (fun u _ ↦ by dsimp; ring) measurableSet_Ioi
    calc |∫ u in Ioi r, (Real.exp (-u) - w u) * φ u|
        ≤ ∫ u in Ioi r, |(Real.exp (-u) - w u) * φ u| := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi r, Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2) := by
          refine setIntegral_mono_on hsub_int.abs hint_dom measurableSet_Ioi fun u hu ↦ ?_
          have hu_pos : 0 < u := lt_trans hr0 hu
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (hw_diff u hu) (abs_nonneg _)).trans
            (mul_le_of_le_one_right (by positivity) (hφ_bound u))
      _ = r ^ 2 * (∫ u in Ioi r, Real.exp (-u) * u⁻¹) +
            r ^ 2 * (∫ u in Ioi r, Real.exp (-u) * u⁻¹ ^ 2) := by
          have hlin : (fun u : ℝ ↦ Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2)) =
              fun u : ℝ ↦ r ^ 2 * (Real.exp (-u) * u⁻¹) + r ^ 2 * (Real.exp (-u) * u⁻¹ ^ 2) := by
            ext u; ring
          rw [hlin, integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 3 * r := by linarith
  rw [hsplit]
  calc |(∫ u in Ioc 0 r, Real.exp (-u) * φ u) + ∫ u in Ioi r, (Real.exp (-u) - w u) * φ u|
      ≤ |∫ u in Ioc 0 r, Real.exp (-u) * φ u| + |∫ u in Ioi r, (Real.exp (-u) - w u) * φ u| :=
        abs_add_le _ _
    _ ≤ r + 3 * r := add_le_add hpiece1 hpiece2
    _ = 4 * r := by ring

/-- Quantitative $O(z)$ small-argument bound on $(0, 1]$ for `mulDerivBesselKImagSmallArgRem`
(Eq. `\eqref{eq:originMacdonaldDerivative}`):
$\big|z K_{i\beta}'(z) + \sqrt{\frac{\pi\beta}{\sinh(\pi\beta)}}
\cos(\beta \log(z/2) - \vartheta_\beta)\big| \le 2 z$. -/
theorem abs_mulDerivBesselKImagSmallArgRem_le {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Ioc 0 1) :
    |mulDerivBesselKImagSmallArgRem β z| ≤ 2 * z := by
  set r : ℝ := z / 2
  have hr0 : 0 < r := half_pos hz.1
  have hr1 : r ≤ 1 / 2 := by dsimp [r]; linarith [hz.2]
  rw [mulDerivBesselKImagSmallArgRem_def, mul_deriv_besselKImag_eq_neg_integral_Ioi_half β hz.1,
    ← gamma_cos_integral_eq hβ hr0]
  have heq : -(∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2) *
        Real.cos (β * (Real.log u - Real.log r))) +
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (β * (Real.log u - Real.log r))) =
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (β * (Real.log u - Real.log r))) -
      (∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2) *
        Real.cos (β * (Real.log u - Real.log r))) := by ring
  rw [heq]
  have hbound := integral_diff_bound_of_mem_Ioc_half hr0 hr1
    (φ := fun u : ℝ ↦ Real.cos (β * (Real.log u - Real.log r)))
    (by fun_prop) (fun u ↦ Real.abs_cos_le_one _)
    (w := fun u : ℝ ↦ Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2))
    (by
      refine (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
          fun u hu ↦ (lt_trans hr0 hu).ne'))).mul ?_
      exact continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
        fun u hu ↦ pow_ne_zero 2 (lt_trans hr0 hu).ne'))
    (fun u hu ↦ by
      have hu_pos : 0 < u := lt_trans hr0 hu
      have hx_pos : 0 < r ^ 2 / u := by positivity
      have hexp_split : Real.exp (-u - r ^ 2 / u) = Real.exp (-u) * Real.exp (-(r ^ 2 / u)) := by
        rw [sub_eq_add_neg, Real.exp_add]
      have h1_sub : 0 ≤ 1 - Real.exp (-(r ^ 2 / u)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h1_sub_le : 1 - Real.exp (-(r ^ 2 / u)) ≤ r ^ 2 / u := by
        linarith [Real.add_one_le_exp (-(r ^ 2 / u))]
      have hexp_le1 : Real.exp (-(r ^ 2 / u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff_eq : Real.exp (-u) - Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2) =
          Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u))) -
            Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2) := by
        rw [hexp_split]; ring
      rw [hdiff_eq]
      calc |Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u))) -
              Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2)|
          ≤ |Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u)))| +
              |Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2)| := abs_sub _ _
        _ = Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u))) +
              Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2) := by
            rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1_sub),
              abs_of_nonneg (by positivity)]
        _ ≤ Real.exp (-u) * (r ^ 2 / u) + Real.exp (-u) * 1 * (r ^ 2 / u ^ 2) := by
            gcongr
        _ = Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2) := by ring)
  calc |(∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (β * (Real.log u - Real.log r))) -
        (∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 + r ^ 2 / u ^ 2) *
          Real.cos (β * (Real.log u - Real.log r)))|
      ≤ 4 * r := hbound
    _ = 2 * z := by dsimp [r]; ring

/-- Quantitative $O(z)$ small-argument bound on $(0, 1]$ for `besselKImagSmallArgRem`
(Eq. `\eqref{eq:originMacdonald}`):
$\big|K_{i\beta}(z) + \sqrt{\frac{\pi}{\beta \sinh(\pi\beta)}}
\sin(\beta \log(z/2) - \vartheta_\beta)\big| \le \frac{2}{\beta} z$. -/
theorem abs_besselKImagSmallArgRem_le {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Ioc 0 1) :
    |besselKImagSmallArgRem β z| ≤ (2 / β) * z := by
  set r : ℝ := z / 2
  have hr0 : 0 < r := half_pos hz.1
  have hr1 : r ≤ 1 / 2 := by dsimp [r]; linarith [hz.2]
  rw [besselKImagSmallArgRem_def, besselKImag_eq_sin_integral_Ioi_half hβ hz.1]
  have hgam := gamma_sin_integral_eq hβ hr0
  have heq : (1 / β) * (∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2) *
        Real.sin (β * (Real.log u - Real.log r))) +
      Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log r - efimovGammaPhase β) =
      (1 / β) * ((∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2) *
        Real.sin (β * (Real.log u - Real.log r))) -
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (β * (Real.log u - Real.log r)))) := by
    linarith
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / β), abs_sub_comm]
  have hbound := integral_diff_bound_of_mem_Ioc_half hr0 hr1
    (φ := fun u : ℝ ↦ Real.sin (β * (Real.log u - Real.log r)))
    (by fun_prop) (fun u ↦ Real.abs_sin_le_one _)
    (w := fun u : ℝ ↦ Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2))
    (by
      refine (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
          fun u hu ↦ (lt_trans hr0 hu).ne'))).mul ?_
      exact continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
        fun u hu ↦ pow_ne_zero 2 (lt_trans hr0 hu).ne'))
    (fun u hu ↦ by
      have hu_pos : 0 < u := lt_trans hr0 hu
      have hx_pos : 0 < r ^ 2 / u := by positivity
      have hexp_split : Real.exp (-u - r ^ 2 / u) = Real.exp (-u) * Real.exp (-(r ^ 2 / u)) := by
        rw [sub_eq_add_neg, Real.exp_add]
      have h1_sub : 0 ≤ 1 - Real.exp (-(r ^ 2 / u)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h1_sub_le : 1 - Real.exp (-(r ^ 2 / u)) ≤ r ^ 2 / u := by
        linarith [Real.add_one_le_exp (-(r ^ 2 / u))]
      have hexp_le1 : Real.exp (-(r ^ 2 / u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff_eq : Real.exp (-u) - Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2) =
          Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u))) +
            Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2) := by
        rw [hexp_split]; ring
      rw [hdiff_eq, abs_of_nonneg (by positivity)]
      calc Real.exp (-u) * (1 - Real.exp (-(r ^ 2 / u))) +
            Real.exp (-u) * Real.exp (-(r ^ 2 / u)) * (r ^ 2 / u ^ 2)
          ≤ Real.exp (-u) * (r ^ 2 / u) + Real.exp (-u) * 1 * (r ^ 2 / u ^ 2) := by
            gcongr
        _ = Real.exp (-u) * (r ^ 2 / u + r ^ 2 / u ^ 2) := by ring)
  calc (1 / β) * |(∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (β * (Real.log u - Real.log r))) -
        (∫ u in Ioi r, Real.exp (-u - r ^ 2 / u) * (1 - r ^ 2 / u ^ 2) *
          Real.sin (β * (Real.log u - Real.log r)))|
      ≤ (1 / β) * (4 * r) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 / β) * z := by dsimp [r]; ring

/-- Existential $O(z)$ small-argument bound for $K_{i\beta}(z)$ on $(0, 1]$
(Eq. `\eqref{eq:originMacdonald}`). -/
theorem exists_besselKImag_add_asymp_bound {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1,
      |besselKImag β z +
        Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
          Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)| ≤ C * z :=
  ⟨2 / β, by positivity, fun _ hz ↦ abs_besselKImagSmallArgRem_le hβ hz⟩

/-- Existential $O(z)$ small-argument bound for $z K_{i\beta}'(z)$ on $(0, 1]$
(Eq. `\eqref{eq:originMacdonaldDerivative}`). -/
theorem exists_mul_deriv_besselKImag_add_asymp_bound {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1,
      |z * deriv (besselKImag β) z +
        Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
          Real.cos (β * Real.log (z / 2) - efimovGammaPhase β)| ≤ C * z :=
  ⟨2, zero_lt_two, fun _ hz ↦ abs_mulDerivBesselKImagSmallArgRem_le hβ hz⟩

/-- Small-argument limit of $K_{i\beta}(z)$ as $z \to 0^+$ (Eq. `\eqref{eq:originMacdonald}`):
$K_{i\beta}(z) + \sqrt{\frac{\pi}{\beta \sinh(\pi\beta)}}
\sin(\beta \log(z/2) - \vartheta_\beta) \to 0$. -/
theorem tendsto_besselKImag_add_asymp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun z : ℝ ↦ besselKImag β z +
      Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun z : ℝ ↦ (2 / β) * z) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ ↦ (2 / β) * z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 / β)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
  rw [Real.norm_eq_abs]
  exact abs_besselKImagSmallArgRem_le hβ hz

/-- Small-argument limit of $z K_{i\beta}'(z)$ as $z \to 0^+$
(Eq. `\eqref{eq:originMacdonaldDerivative}`):
$z K_{i\beta}'(z) + \sqrt{\frac{\pi\beta}{\sinh(\pi\beta)}}
\cos(\beta \log(z/2) - \vartheta_\beta) \to 0$. -/
theorem tendsto_mul_deriv_besselKImag_add_asymp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun z : ℝ ↦ z * deriv (besselKImag β) z +
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
        Real.cos (β * Real.log (z / 2) - efimovGammaPhase β)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun z : ℝ ↦ (2 : ℝ) * z) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ ↦ (2 : ℝ) * z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
  rw [Real.norm_eq_abs]
  exact abs_mulDerivBesselKImagSmallArgRem_le hβ hz

/-! ### Derivatives of the Small-Argument Remainders on $(0, 1]$ -/

private lemma beta_mul_sqrt_pi_div_beta_sinh {β : ℝ} (hβ : 0 < β) :
    β * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) =
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) := by
  have hsinh : 0 < Real.sinh (Real.pi * β) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hβ)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ β * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))),
    Real.sqrt_inj (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hβ.ne', hsinh.ne']

/-- Exact derivative identity on $(0, \infty)$:
$\frac{d}{dz}\big(\mathrm{besselKImagSmallArgRem}\;\beta\;z\big) =
\frac{\mathrm{mulDerivBesselKImagSmallArgRem}\;\beta\;z}{z}$. -/
theorem hasDerivAt_besselKImagSmallArgRem {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (besselKImagSmallArgRem β) (mulDerivBesselKImagSmallArgRem β z / z) z := by
  have hz2 : z / 2 ≠ 0 := (half_pos hz).ne'
  have hk : HasDerivAt (besselKImag β) (deriv (besselKImag β) z) z :=
    (hasDerivAt_besselKImag β hz).differentiableAt.hasDerivAt
  have hlog : HasDerivAt (fun w : ℝ ↦ β * Real.log (w / 2) - efimovGammaPhase β) (β / z) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.log (w / 2)) (z⁻¹) z := by
      refine ((Real.hasDerivAt_log hz2).comp z h1).congr_deriv ?_
      field_simp [hz.ne']
    exact ((h2.const_mul β).sub_const _).congr_deriv (by ring)
  have hsin : HasDerivAt (fun w : ℝ ↦
      Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log (w / 2) - efimovGammaPhase β))
      (Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
        Real.cos (β * Real.log (z / 2) - efimovGammaPhase β) / z) z := by
    have hs :=
      ((Real.hasDerivAt_sin (β * Real.log (z / 2) - efimovGammaPhase β)).comp z hlog).const_mul
        (Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))))
    refine hs.congr_deriv ?_
    calc Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
          (Real.cos (β * Real.log (z / 2) - efimovGammaPhase β) * (β / z))
        = (β * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))) *
            Real.cos (β * Real.log (z / 2) - efimovGammaPhase β) / z := by ring
      _ = Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
            Real.cos (β * Real.log (z / 2) - efimovGammaPhase β) / z := by
          rw [beta_mul_sqrt_pi_div_beta_sinh hβ]
  refine (hk.add hsin).congr_deriv ?_
  dsimp [mulDerivBesselKImagSmallArgRem]
  field_simp [hz.ne']

/-- Uniform $O(1)$ bound on $(0, 1]$ for the derivative of `besselKImagSmallArgRem`:
$\big|\frac{d}{dz}\mathrm{besselKImagSmallArgRem}\;\beta\;z\big| \le 2$. -/
theorem abs_deriv_besselKImagSmallArgRem_le {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Ioc 0 1) :
    |deriv (besselKImagSmallArgRem β) z| ≤ 2 := by
  rw [(hasDerivAt_besselKImagSmallArgRem hβ hz.1).deriv, abs_div, abs_of_pos hz.1]
  exact (div_le_iff₀ hz.1).mpr (abs_mulDerivBesselKImagSmallArgRem_le hβ hz)

/-- Exact derivative identity on $(0, \infty)$ derived from the imaginary-order modified Bessel
ODE: $\frac{d}{dz}\big(\mathrm{mulDerivBesselKImagSmallArgRem}\;\beta\;z\big) =
z K_{i\beta}(z) - \frac{\beta^2}{z}\mathrm{besselKImagSmallArgRem}\;\beta\;z$. -/
theorem hasDerivAt_mulDerivBesselKImagSmallArgRem {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (mulDerivBesselKImagSmallArgRem β)
      (z * besselKImag β z - (β ^ 2 / z) * besselKImagSmallArgRem β z) z := by
  have hz2 : z / 2 ≠ 0 := (half_pos hz).ne'
  have hk2 : HasDerivAt (deriv (besselKImag β)) (deriv (deriv (besselKImag β)) z) z :=
    (hasDerivAt_deriv_besselKImag β hz).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun w : ℝ ↦ w * deriv (besselKImag β) w)
      (deriv (besselKImag β) z + z * deriv (deriv (besselKImag β)) z) z :=
    ((hasDerivAt_id z).mul hk2).congr_deriv (by simp)
  have hlog : HasDerivAt (fun w : ℝ ↦ β * Real.log (w / 2) - efimovGammaPhase β) (β / z) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.log (w / 2)) (z⁻¹) z := by
      refine ((Real.hasDerivAt_log hz2).comp z h1).congr_deriv ?_
      field_simp [hz.ne']
    exact ((h2.const_mul β).sub_const _).congr_deriv (by ring)
  have hcos : HasDerivAt (fun w : ℝ ↦
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
        Real.cos (β * Real.log (w / 2) - efimovGammaPhase β))
      (-(β ^ 2 / z) * (Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
        Real.sin (β * Real.log (z / 2) - efimovGammaPhase β))) z := by
    have hc :=
      ((Real.hasDerivAt_cos (β * Real.log (z / 2) - efimovGammaPhase β)).comp z hlog).const_mul
        (Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)))
    refine hc.congr_deriv ?_
    have hamp : Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) * β =
        β ^ 2 * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by
      rw [← beta_mul_sqrt_pi_div_beta_sinh hβ]
      ring
    calc Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
          (-Real.sin (β * Real.log (z / 2) - efimovGammaPhase β) * (β / z))
        = -((Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) * β) / z) *
            Real.sin (β * Real.log (z / 2) - efimovGammaPhase β) := by ring
      _ = -(β ^ 2 / z) * (Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
            Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)) := by
          rw [hamp]; ring
  have hode := sq_mul_deriv_deriv_besselKImag_add β hz
  have hode_div : deriv (besselKImag β) z + z * deriv (deriv (besselKImag β)) z =
      z * besselKImag β z - (β ^ 2 / z) * besselKImag β z := by
    have h1 : (z ^ 2 * deriv (deriv (besselKImag β)) z + z * deriv (besselKImag β) z -
        (z ^ 2 - β ^ 2) * besselKImag β z) / z = 0 := by
      rw [hode, zero_div]
    calc deriv (besselKImag β) z + z * deriv (deriv (besselKImag β)) z
        = (z ^ 2 * deriv (deriv (besselKImag β)) z + z * deriv (besselKImag β) z -
            (z ^ 2 - β ^ 2) * besselKImag β z) / z +
          (z * besselKImag β z - (β ^ 2 / z) * besselKImag β z) := by
          field_simp [hz.ne']
          ring
      _ = z * besselKImag β z - (β ^ 2 / z) * besselKImag β z := by
          rw [h1, zero_add]
  refine (hprod.add hcos).congr_deriv ?_
  rw [hode_div]
  dsimp [besselKImagSmallArgRem]
  ring

/-- Uniform $O(1)$ bound on $(0, 1]$ for the derivative of `mulDerivBesselKImagSmallArgRem`. -/
theorem abs_deriv_mulDerivBesselKImagSmallArgRem_le {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Ioc 0 1) :
    |deriv (mulDerivBesselKImagSmallArgRem β) z| ≤
      2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) + 2 * β := by
  rw [(hasDerivAt_mulDerivBesselKImagSmallArgRem hβ hz.1).deriv]
  have hrem := abs_besselKImagSmallArgRem_le hβ hz
  have hk_le : |besselKImag β z| ≤
      2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by
    have hsplit : besselKImag β z = besselKImagSmallArgRem β z -
        Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
          Real.sin (β * Real.log (z / 2) - efimovGammaPhase β) := by
      dsimp [besselKImagSmallArgRem]; ring
    rw [hsplit]
    calc |besselKImagSmallArgRem β z -
            Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
              Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)|
        ≤ |besselKImagSmallArgRem β z| +
            |Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
              Real.sin (β * Real.log (z / 2) - efimovGammaPhase β)| := abs_sub _ _
      _ ≤ (2 / β) * z + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) * 1 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          gcongr
          exact Real.abs_sin_le_one _
      _ ≤ (2 / β) * 1 + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) * 1 := by
          gcongr
          exact hz.2
      _ = 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by ring
  have hterm1 : |z * besselKImag β z| ≤
      2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := by
    rw [abs_mul, abs_of_pos hz.1]
    calc z * |besselKImag β z|
        ≤ 1 * (2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))) :=
          mul_le_mul hz.2 hk_le (abs_nonneg _) zero_le_one
      _ = 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) := one_mul _
  have hterm2 : |(β ^ 2 / z) * besselKImagSmallArgRem β z| ≤ 2 * β := by
    have hpos_coef : 0 < β ^ 2 / z := div_pos (sq_pos_of_pos hβ) hz.1
    rw [abs_mul, abs_of_pos hpos_coef]
    calc (β ^ 2 / z) * |besselKImagSmallArgRem β z|
        ≤ (β ^ 2 / z) * ((2 / β) * z) :=
          mul_le_mul_of_nonneg_left hrem hpos_coef.le
      _ = 2 * β := by field_simp [hβ.ne', hz.1.ne']
  calc |z * besselKImag β z - (β ^ 2 / z) * besselKImagSmallArgRem β z|
      ≤ |z * besselKImag β z| + |(β ^ 2 / z) * besselKImagSmallArgRem β z| := abs_sub _ _
    _ ≤ (2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))) + 2 * β :=
        add_le_add hterm1 hterm2

/-- Existential $O(1)$ bound on $(0, 1]$ for the $z$-derivative of the small-argument remainder
of $K_{i\beta}(z)$. -/
theorem exists_deriv_besselKImag_add_asymp_bound {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1,
      |deriv (fun w : ℝ ↦ besselKImag β w +
        Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) *
          Real.sin (β * Real.log (w / 2) - efimovGammaPhase β)) z| ≤ C :=
  ⟨2, zero_lt_two, fun _ hz ↦ abs_deriv_besselKImagSmallArgRem_le hβ hz⟩

/-- Existential $O(1)$ bound on $(0, 1]$ for the $z$-derivative of the small-argument remainder
of $z K_{i\beta}'(z)$. -/
theorem exists_deriv_mul_deriv_besselKImag_add_asymp_bound {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ z ∈ Ioc (0 : ℝ) 1,
      |deriv (fun w : ℝ ↦ w * deriv (besselKImag β) w +
        Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) *
          Real.cos (β * Real.log (w / 2) - efimovGammaPhase β)) z| ≤ C := by
  have hpos : 0 < 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) + 2 * β :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)
  exact ⟨2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) + 2 * β, hpos,
    fun _ hz ↦ abs_deriv_mulDerivBesselKImagSmallArgRem_le hβ hz⟩

end Papers.arxiv_2601_20762

end
