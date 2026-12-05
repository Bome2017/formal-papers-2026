module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import Papers.arxiv_2610_06631.ConcreteSolutions

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Concrete Fourier--Mittag-Leffler Line Solution for the Subdiffusive Regime

Constructs the explicit, non-zero, globally bounded Fourier--Mittag-Leffler solution
`Papers.«arxiv-2610.06631».fractionalHeatLineSol` to the time-fractional heat equation
$$D_t^\beta u(x, t) = \kappa^2 \partial_x^2 u(x, t) \qquad (x \in \mathbb{R},\; t > 0)$$
with smooth compactly supported incoming datum `Papers.«arxiv-2610.06631».bumpNegTwoNegOne`
supported
in $(-2, -1)$ (hence quiescent on $[0, \infty)$), verifying:
- initial condition and quiescence on $[0, \infty)$;
- pointwise PDE $D_t^\beta u(x, t) = \kappa^2 \partial_x^2 u(x, t)$ for $\beta \in (0, 1)$;
- uniform global bounds on $u$, $\partial_x u$, $\partial_x^2 u$, $\partial_t u$, and the
  improved $O(t^{2\beta - 1})$ vertex time-derivative bound at $x = 0$;
- local absolute continuity on $[0, T]$ for $\beta \in (0, 1)$, and $C^1([0, T])$ boundary trace
  and continuous boundary flux at $x = 0$ for $\beta \in (1/2, 1)$;
- strict positivity of the boundary Laplace transform and a concrete non-triviality witness at
  $\beta = 3 / 4 \in (1/2, 1)$.

## Main declarations

- `Papers.«arxiv-2610.06631».fractionalHeatLineSol`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_def`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_of_nonpos`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_zero`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_zero_right`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_pde`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_bounds`,
  `Papers.«arxiv-2610.06631».continuous_fractionalHeatLineSol`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_ac`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_contDiff_zero`,
  `Papers.«arxiv-2610.06631».continuousOn_deriv_fractionalHeatLineSol_zero`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_contDiffOn_zero`,
  `Papers.«arxiv-2610.06631».continuousOn_deriv_space_fractionalHeatLineSol_zero`,
  `Papers.«arxiv-2610.06631».differentiableAt_space_fractionalHeatLineSol`,
  `Papers.«arxiv-2610.06631».differentiableAt_deriv_space_fractionalHeatLineSol`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_nonneg_laplace_zero_pos`,
  `Papers.«arxiv-2610.06631».exists_fractionalHeatLineSol_zero_ne_zero`,
  `Papers.«arxiv-2610.06631».fractionalHeatLineSol_threeQuarters_witness`.

## Source correspondence

* `paper-6.tex`, Section 2--3 (`\label{ass:regularity}`,
  `\label{thm:exterior}`): non-vacuity of the standing regularity and existence assumptions in the
  strictly subdiffusive regime $\beta \in (1/2, 1)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped FourierTransform Real SchwartzMap Topology

namespace Papers.arxiv_2610_06631

/-- Fourier--Mittag-Leffler solution to the time-fractional heat equation on
$\mathbb{R} \times [0, \infty)$:
$$u(x, t) = \mathrm{Re} \int_\mathbb{R} \mathrm{e}^{2\pi\mathrm{i}\xi x}
\widehat{f_0}(\xi)\,E_\beta(-4\pi^2 \kappa^2 \xi^2 (\max t\;0)^\beta)\,\mathrm{d}\xi.$$ -/
noncomputable def fractionalHeatLineSol (β κ x t : ℝ) : ℝ :=
  Complex.re (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
    (𝓕 bumpNegTwoNegOneSchwartz ξ) *
    ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))

/-- Definitional unfolding of `fractionalHeatLineSol`. -/
lemma fractionalHeatLineSol_def (β κ x t : ℝ) :
    fractionalHeatLineSol β κ x t =
      Complex.re (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) := rfl

/-- For nonpositive times $t \le 0$ and $\beta > 0$, `fractionalHeatLineSol β κ x t` equals
`bumpNegTwoNegOne x`. -/
theorem fractionalHeatLineSol_of_nonpos {β : ℝ} (hβ : 0 < β) (κ x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fractionalHeatLineSol β κ x t = bumpNegTwoNegOne x := by
  rw [fractionalHeatLineSol_def]
  have hmax : (max t 0) ^ β = 0 := by rw [max_eq_right ht, Real.zero_rpow hβ.ne']
  have hint_eq : (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) =
      𝓕⁻ (𝓕 bumpNegTwoNegOneSchwartz) x := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hmax, mul_zero, Real.mittagLefflerOne_zero, Complex.ofReal_one, mul_one,
      smul_eq_mul]
    congr 2; push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  rw [hint_eq, FourierPair.fourierInv_fourier_eq bumpNegTwoNegOneSchwartz,
    bumpNegTwoNegOneSchwartz_apply, Complex.ofReal_re]

/-- Initial condition at $t = 0$: for $\beta > 0$,
`fractionalHeatLineSol β κ x 0 = bumpNegTwoNegOne x`. -/
@[simp, grind =] theorem fractionalHeatLineSol_zero {β : ℝ} (hβ : 0 < β) (κ x : ℝ) :
    fractionalHeatLineSol β κ x 0 = bumpNegTwoNegOne x :=
  fractionalHeatLineSol_of_nonpos hβ κ x le_rfl

/-- Quiescence on $[0, \infty)$ at $t = 0$ for $\beta > 0$. -/
theorem fractionalHeatLineSol_zero_right {β : ℝ} (hβ : 0 < β) (κ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fractionalHeatLineSol β κ x 0 = 0 := by
  rw [fractionalHeatLineSol_zero hβ]; exact bumpNegTwoNegOne_eq_zero_of_ge (by linarith)

private lemma mittagLefflerOne_neg_norm_le_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ ξ t : ℝ) :
    ‖((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)‖ ≤
      1 := by
  have harg : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β := by
    have : 0 ≤ (max t 0) ^ β := Real.rpow_nonneg (le_max_right _ _) _; positivity
  have hnn := ProbabilityTheory.mittagLefflerOne_neg_nonneg ⟨hβ0, hβ1⟩ harg
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simpa [neg_mul] using hnn)]
  simpa [neg_mul] using ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hβ0, hβ1⟩ harg

private lemma abs_cexp_two_pi_I_mul (ξ x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ξ * x)‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) =
      ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_pow_mul_fractionalHeat_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (k : ℕ) (c : ℂ) (κ x t ξ : ℝ) :
    ‖c * (ξ : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)‖ ≤
      ‖c‖ * (‖ξ‖ ^ k * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by
  simp only [norm_mul, norm_pow, abs_cexp_two_pi_I_mul, mul_one]
  rw [Complex.norm_real]
  calc ‖c‖ * ‖ξ‖ ^ k * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ *
        ‖((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)‖
      ≤ ‖c‖ * ‖ξ‖ ^ k * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ * 1 :=
        mul_le_mul_of_nonneg_left (mittagLefflerOne_neg_norm_le_one hβ0 hβ1 κ ξ t) (by positivity)
    _ = ‖c‖ * (‖ξ‖ ^ k * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by ring

private lemma norm_ml_time_deriv_integrand_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x ξ : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) : ℂ)‖ ≤
      (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * s ^ (β - 1)) *
        (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by
  have harg : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β := by
    have : 0 ≤ s ^ β := Real.rpow_nonneg hs.le _; positivity
  have hml := Real.abs_mittagLeffler_self_neg_le_inv_Gamma hβ0 hβ1 harg
  have hpow_nn : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) := by
    have : 0 ≤ s ^ (β - 1) := Real.rpow_nonneg hs.le _; positivity
  have hsign : (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
        Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) =
      -(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
        Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β))) := by
    simp only [neg_mul]
  rw [norm_mul, norm_mul, abs_cexp_two_pi_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
    hsign, abs_neg, abs_mul, abs_of_nonneg hpow_nn]
  calc ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ *
        (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
          |Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β))|)
      ≤ ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ *
          (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) * (Real.Gamma β)⁻¹) := by gcongr
    _ = (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * s ^ (β - 1)) *
          (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by rw [Real.norm_eq_abs, sq_abs]; ring

private lemma integrable_pow_mul_fractionalHeat_integrand {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (k : ℕ) (c : ℂ) (κ x t : ℝ) :
    Integrable (fun ξ : ℝ ↦ c * (ξ : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
      (𝓕 bumpNegTwoNegOneSchwartz ξ) *
      ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) :=
  (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume k).const_mul ‖c‖).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (𝓕 bumpNegTwoNegOneSchwartz).continuous.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp ((Real.contDiff_mittagLefflerOne hβ0).continuous.comp
        (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ norm_pow_mul_fractionalHeat_le hβ0 hβ1 k c κ x t ξ)

private lemma integrable_fractionalHeat_integrand {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
      (𝓕 bumpNegTwoNegOneSchwartz ξ) *
      ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) := by
  simpa using integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 0 1 κ x t

private lemma hasDerivAt_space_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fractionalHeatLineSol β κ y t)
      (Complex.re (∫ ξ : ℝ, (2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (x : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)))
      x := by
  have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      (F := fun (y : ℝ) (ξ : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))
      (F' := fun (y : ℝ) (ξ : ℝ) ↦ (2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))
      (bound := fun ξ ↦ 2 * Real.pi * (‖ξ‖ ^ 1 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖))
      (Filter.Eventually.of_forall fun y ↦
        (integrable_fractionalHeat_integrand hβ0 hβ1 κ y t).aestronglyMeasurable)
      (integrable_fractionalHeat_integrand hβ0 hβ1 κ x t)
      (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 1
        (2 * Real.pi * Complex.I) κ x t).aestronglyMeasurable
      (ae_of_all _ fun ξ y _ ↦ hnorm ▸ norm_pow_mul_fractionalHeat_le hβ0 hβ1 1
        (2 * Real.pi * Complex.I) κ y t ξ)
      (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 1).const_mul (2 * Real.pi))
      (ae_of_all _ fun ξ y _ ↦ ?_)).2
  have he : HasDerivAt (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * (z : ℂ)))
      ((2 * Real.pi * Complex.I * ξ) * Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ))) y := by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul
      (2 * Real.pi * Complex.I * (ξ : ℂ))).cexp
  refine ((he.mul_const (𝓕 bumpNegTwoNegOneSchwartz ξ)).mul_const _).congr_deriv ?_
  rw [pow_one]

private lemma hasDerivAt_deriv_space_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ fractionalHeatLineSol β κ y t))
      (Complex.re (∫ ξ : ℝ, (-4 * Real.pi ^ 2 : ℂ) * (ξ : ℂ) ^ 2 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (x : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))) x := by
  have hd1 : deriv (fun y ↦ fractionalHeatLineSol β κ y t) = fun y : ℝ ↦
      Complex.re (∫ ξ : ℝ, (2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) :=
    funext fun y ↦ (hasDerivAt_space_fractionalHeatLineSol hβ0 hβ1 κ y t).deriv
  have hnorm : ‖(-4 * Real.pi ^ 2 : ℂ)‖ = 4 * Real.pi ^ 2 := by
    rw [show (-4 * Real.pi ^ 2 : ℂ) = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hd2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      (F := fun (y : ℝ) (ξ : ℝ) ↦ (2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))
      (F' := fun (y : ℝ) (ξ : ℝ) ↦ (-4 * Real.pi ^ 2 : ℂ) * (ξ : ℂ) ^ 2 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))
      (bound := fun ξ ↦ 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖))
      (Filter.Eventually.of_forall fun y ↦
        (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 1
          (2 * Real.pi * Complex.I) κ y t).aestronglyMeasurable)
      (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 1
        (2 * Real.pi * Complex.I) κ x t)
      (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 2
        (-4 * Real.pi ^ 2 : ℂ) κ x t).aestronglyMeasurable
      (ae_of_all _ fun ξ y _ ↦ hnorm ▸ norm_pow_mul_fractionalHeat_le hβ0 hβ1 2
        (-4 * Real.pi ^ 2 : ℂ) κ y t ξ)
      (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2))
      (ae_of_all _ fun ξ y _ ↦ ?_)).2
  · rwa [hd1]
  · have he : HasDerivAt (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * (z : ℂ)))
        ((2 * Real.pi * Complex.I * ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ))) y := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul
        (2 * Real.pi * Complex.I * (ξ : ℂ))).cexp
    refine (((he.const_mul ((2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1)).mul_const
      (𝓕 bumpNegTwoNegOneSchwartz ξ)).mul_const _).congr_deriv ?_
    rw [pow_one]
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 *
      Complex.exp (2 * Real.pi * Complex.I * ξ * (y : ℂ)) * 𝓕 bumpNegTwoNegOneSchwartz ξ *
      ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) *
      Complex.I_sq

private lemma iteratedDeriv_two_space_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ fractionalHeatLineSol β κ y t) x =
      Complex.re (∫ ξ : ℝ, (-4 * Real.pi ^ 2 : ℂ) * (ξ : ℂ) ^ 2 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (x : ℂ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β
          (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_space_fractionalHeatLineSol hβ0 hβ1 κ x t).deriv

/-- Spatial differentiability of `fractionalHeatLineSol β κ · t` at every `x : ℝ`. -/
theorem differentiableAt_space_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ fractionalHeatLineSol β κ y t) x :=
  (hasDerivAt_space_fractionalHeatLineSol hβ0 hβ1 κ x t).differentiableAt

/-- Spatial differentiability of `deriv (fun y ↦ fractionalHeatLineSol β κ y t)` at `x : ℝ`. -/
theorem differentiableAt_deriv_space_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x t : ℝ) :
    DifferentiableAt ℝ (deriv (fun y ↦ fractionalHeatLineSol β κ y t)) x :=
  (hasDerivAt_deriv_space_fractionalHeatLineSol hβ0 hβ1 κ x t).differentiableAt

private lemma integrable_time_deriv_complex_fractionalHeat {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
      (𝓕 bumpNegTwoNegOneSchwartz ξ) *
      ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
        Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) : ℝ) : ℂ)) :=
  (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul
    (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * t ^ (β - 1))).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (𝓕 bumpNegTwoNegOneSchwartz).continuous.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_pow 2)).mul continuous_const).mul
          ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp
            ((continuous_const.mul
              (continuous_pow 2)).mul continuous_const)))).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ norm_ml_time_deriv_integrand_le hβ0 hβ1 κ x ξ ht)

private lemma hasDerivAt_time_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fractionalHeatLineSol β κ x)
      (Complex.re (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) : ℝ) : ℂ)))
      t := by
  let Cbound : ℝ := 4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * (t / 2) ^ (β - 1)
  refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t (half_pos ht))
      (F := fun s ξ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max s 0) ^ β) : ℝ) : ℂ))
      (F' := fun s ξ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) : ℂ))
      (bound := fun ξ ↦ Cbound * (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖))
      (Filter.Eventually.of_forall fun s ↦
        (integrable_fractionalHeat_integrand hβ0 hβ1 κ x s).aestronglyMeasurable)
      (integrable_fractionalHeat_integrand hβ0 hβ1 κ x t)
      (integrable_time_deriv_complex_fractionalHeat hβ0 hβ1 κ x ht).aestronglyMeasurable
      (ae_of_all _ fun ξ s hs ↦ ?_)
      (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul Cbound)
      (ae_of_all _ fun ξ s hs ↦ ?_)).2
  · have hs_pos : t / 2 < s := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have hs0 : 0 < s := by linarith
    have hpow : s ^ (β - 1) ≤ (t / 2) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos ht) hs_pos.le (by linarith)
    refine (norm_ml_time_deriv_integrand_le hβ0 hβ1 κ x ξ hs0).trans ?_
    have hG : 0 ≤ (Real.Gamma β)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le
    dsimp only [Cbound]; gcongr
  · have hs_pos : 0 < s := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have hev : (fun r : ℝ ↦ Real.mittagLefflerOne β
        (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max r 0) ^ β)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * r ^ β) :=
      Filter.Eventually.mono (Ioi_mem_nhds hs_pos) fun r hr ↦ by
        dsimp only; rw [max_eq_left (mem_Ioi.mp hr).le]
    have hd_r := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ0
      (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) hs_pos).congr_of_eventuallyEq hev
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd_r).const_mul
      (Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        𝓕 bumpNegTwoNegOneSchwartz ξ)).congr_deriv (by
      change (Complex.exp (2 * Real.pi * Complex.I * ξ * x) * 𝓕 bumpNegTwoNegOneSchwartz ξ) *
          ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
            Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) : ℂ) = _
      ring)

private lemma integrableOn_rpow_sub_mul_rpow_Ioo {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-α) * τ ^ (α - 1)) (Ioo 0 t) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ ((1 - α) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, sub_pos.mpr hα1⟩
  have hcomp := (((integrable_indicator_iff measurableSet_Ioo).mpr h1).comp_mul_left'
    (inv_ne_zero ht.ne')).const_mul t⁻¹
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine hcomp.congr (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  by_cases hτ : τ ∈ Ioo 0 t
  · have hmul_mem : t⁻¹ * τ ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos (inv_pos.mpr ht) hτ.1, by
        calc t⁻¹ * τ < t⁻¹ * t := mul_lt_mul_of_pos_left hτ.2 (inv_pos.mpr ht)
          _ = 1 := inv_mul_cancel₀ ht.ne'⟩
    rw [indicator_of_mem hτ, indicator_of_mem hmul_mem,
      show 1 - t⁻¹ * τ = t⁻¹ * (t - τ) by field_simp [ht.ne'],
      Real.mul_rpow (inv_pos.mpr ht).le hτ.1.le,
      Real.mul_rpow (inv_pos.mpr ht).le (sub_pos.mpr hτ.2).le, show (1 - α) - 1 = -α by ring]
    have hpow : t⁻¹ * ((t⁻¹) ^ (α - 1) * (t⁻¹) ^ (-α)) = 1 := by
      rw [← Real.rpow_add (inv_pos.mpr ht), show α - 1 + -α = (-1 : ℝ) by ring,
        Real.rpow_neg_one, inv_inv, inv_mul_cancel₀ ht.ne']
    calc t⁻¹ * ((t⁻¹) ^ (α - 1) * τ ^ (α - 1) * ((t⁻¹) ^ (-α) * (t - τ) ^ (-α)))
        = (t⁻¹ * ((t⁻¹) ^ (α - 1) * (t⁻¹) ^ (-α))) * ((t - τ) ^ (-α) * τ ^ (α - 1)) := by ring
      _ = (t - τ) ^ (-α) * τ ^ (α - 1) := by rw [hpow, one_mul]
  · have hmul_nmem : t⁻¹ * τ ∉ Ioo (0 : ℝ) 1 := fun hmem ↦ hτ
      ⟨by nlinarith [inv_pos.mpr ht, hmem.1], by
        calc τ = t * (t⁻¹ * τ) := by field_simp [ht.ne']
          _ < t * 1 := mul_lt_mul_of_pos_left hmem.2 ht
          _ = t := mul_one t⟩
    rw [indicator_of_notMem hτ, indicator_of_notMem hmul_nmem, mul_zero]

/-- Time-fractional heat equation: for $\beta \in (0, 1)$ (in particular $\beta \in (1/2, 1)$),
$\kappa, x \in \mathbb{R}$, and $t > 0$,
$$D_t^\beta (\mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;x)(t) =
\kappa^2 \partial_x^2 (\mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;\cdot\;t)(x).$$ -/
theorem fractionalHeatLineSol_pde {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (κ x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoTimeDeriv β (fractionalHeatLineSol β κ x) t =
      κ ^ 2 * iteratedDeriv 2 (fun y ↦ fractionalHeatLineSol β κ y t) x := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let G : ℝ → ℝ → ℂ := fun τ ξ ↦ (((t - τ) ^ (-β) : ℝ) : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
      ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * τ ^ (β - 1) *
        Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * τ ^ β) : ℝ) : ℂ))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) := by
    have hcont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)) := by
      refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_fst)
          fun p hp ↦ Or.inl (sub_pos.mpr hp.1.2).ne')) ?_
      refine (Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn ?_)
      have hτ1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (β - 1)) (Ioo 0 t ×ˢ univ) :=
        ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl hp.1.1.ne'
      have hτ2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ β) (Ioo 0 t ×ˢ univ) :=
        ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl hp.1.1.ne'
      exact ((continuousOn_const.mul (continuousOn_snd.pow 2)).mul hτ1).mul
        ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn
          ((continuousOn_const.mul (continuousOn_snd.pow 2)).mul hτ2))
    have hm : AEStronglyMeasurable (Function.uncurry G)
        ((volume.prod volume).restrict (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ))) :=
      hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at hm
  have hG_int : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine (((integrableOn_rpow_sub_mul_rpow_Ioo hβ0 hβ1 ht).mul_prod
      ((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2)).const_mul
      (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹)).mono' hG_meas ?_
    change ∀ᵐ p ∂((volume.restrict (Ioo 0 t)).prod volume), _
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with
      p ⟨⟨hp1, hp2⟩, _⟩
    dsimp only [Function.uncurry, G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hp2).le _)]
    calc (t - p.1) ^ (-β) * ‖_‖
        ≤ (t - p.1) ^ (-β) * ((4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * p.1 ^ (β - 1)) *
            (‖p.2‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz p.2‖)) :=
          mul_le_mul_of_nonneg_left
            (norm_ml_time_deriv_integrand_le hβ0 hβ1.le κ x p.2 hp1)
            (Real.rpow_nonneg (sub_pos.mpr hp2).le _)
      _ = (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹) *
            (((t - p.1) ^ (-β) * p.1 ^ (β - 1)) *
              (‖p.2‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz p.2‖)) := by ring
  have hre_inner : ∀ τ ∈ Ioo (0 : ℝ) t,
      (t - τ) ^ (-β) • deriv (fractionalHeatLineSol β κ x) τ = Complex.re (∫ ξ : ℝ, G τ ξ) := by
    intro τ hτ
    rw [(hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1.le κ x hτ.1).deriv]
    change (t - τ) ^ (-β) • Complex.reCLM (∫ ξ : ℝ, _) = Complex.reCLM (∫ ξ : ℝ, G τ ξ)
    rw [← Complex.reCLM.map_smul, ← integral_smul]
    congr 2
  have hre_outer : (∫ τ in Ioo (0 : ℝ) t, Complex.re (∫ ξ : ℝ, G τ ξ)) =
      Complex.re (∫ τ in Ioo (0 : ℝ) t, ∫ ξ : ℝ, G τ ξ) :=
    Complex.reCLM.integral_comp_comm hG_int.integral_prod_left
  rw [caputoTimeDeriv_eq_setIntegral hβ1, setIntegral_congr_fun measurableSet_Ioo hre_inner,
    hre_outer, integral_integral_swap hG_int]
  have hinner_eval : (∫ ξ : ℝ, ∫ τ in Ioo (0 : ℝ) t, G τ ξ) =
      ((Real.Gamma (1 - β) : ℝ) : ℂ) * ((κ : ℂ) ^ 2) *
        ∫ ξ : ℝ, (-4 * Real.pi ^ 2 : ℂ) * (ξ : ℂ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
          ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hfactor : (∫ τ in Ioo (0 : ℝ) t, G τ ξ) =
        (Complex.exp (2 * Real.pi * Complex.I * ξ * x) * 𝓕 bumpNegTwoNegOneSchwartz ξ) *
          ((∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) *
            (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) * τ ^ (β - 1) *
              Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) * τ ^ β)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      dsimp only [G]
      simp only [neg_mul]
      push_cast; ring
    rw [hfactor, integral_caputo_kernel_ml hβ0 hβ1 (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) t ht]
    simp only [neg_mul]
    push_cast; ring
  have hGamma_pull : (Real.Gamma (1 - β))⁻¹ • Complex.re (∫ ξ : ℝ, ∫ τ in Ioo (0 : ℝ) t, G τ ξ) =
      Complex.re ((Real.Gamma (1 - β) : ℂ)⁻¹ * ∫ ξ : ℝ, ∫ τ in Ioo (0 : ℝ) t, G τ ξ) := by
    rw [smul_eq_mul, Complex.mul_re, show ((Real.Gamma (1 - β) : ℝ) : ℂ)⁻¹.re =
        (Real.Gamma (1 - β))⁻¹ by rw [← Complex.ofReal_inv, Complex.ofReal_re],
      show ((Real.Gamma (1 - β) : ℝ) : ℂ)⁻¹.im = 0 by
        rw [← Complex.ofReal_inv, Complex.ofReal_im], zero_mul, sub_zero]
  have hG_ne : (Real.Gamma (1 - β) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).ne'
  rw [hGamma_pull, hinner_eval, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul,
    iteratedDeriv_two_space_fractionalHeatLineSol hβ0 hβ1.le κ x t, max_eq_left ht.le,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma norm_ml_zero_sub_inv_gamma_integrand_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          (Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) -
            (Real.Gamma β)⁻¹) : ℝ) : ℂ)‖ ≤
      (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹ * t ^ (2 * β - 1)) *
        (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by
  have hy : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β := by
    have : 0 ≤ t ^ β := Real.rpow_nonneg ht.le _; positivity
  have hshift := Real.mul_mittagLeffler_add_left hβ0 β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β))
  rw [show β + β = 2 * β by ring, neg_mul] at hshift
  have hpos := Real.mittagLeffler_neg_pos hβ0 hβ1 (by linarith : β ≤ 2 * β) hy
  have hle := Real.mittagLeffler_neg_le_inv_Gamma hβ0 hβ1 (by linarith : β ≤ 2 * β) hy
  have hdiff_abs : |Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β)) -
      (Real.Gamma β)⁻¹| ≤ (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) * (Real.Gamma (2 * β))⁻¹ := by
    rw [← hshift, abs_neg, abs_of_nonneg (mul_nonneg hy hpos.le)]
    exact mul_le_mul_of_nonneg_left hle hy
  have hpow_t : t ^ (β - 1) * t ^ β = t ^ (2 * β - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  have hsign : (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
        (Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) -
          (Real.Gamma β)⁻¹) : ℝ) =
      -(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
        (Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β)) -
          (Real.Gamma β)⁻¹)) := by
    simp only [neg_mul]
  have hpow_nn : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) := by
    have : 0 ≤ t ^ (β - 1) := Real.rpow_nonneg ht.le _; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsign, abs_neg, abs_mul,
    abs_of_nonneg hpow_nn]
  calc ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ *
        (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          |Real.mittagLeffler β β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β)) -
            (Real.Gamma β)⁻¹|)
      ≤ ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖ *
          (4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
            ((4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) * (Real.Gamma (2 * β))⁻¹)) := by gcongr
    _ = (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹ * t ^ (2 * β - 1)) *
          (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) := by
        rw [Real.norm_eq_abs, show |ξ| ^ 4 = ξ ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
        linear_combination (16 * Real.pi ^ 4 * κ ^ 4 * ξ ^ 4 * (Real.Gamma (2 * β))⁻¹ *
          ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖) * hpow_t

private lemma abs_deriv_time_fractionalHeatLineSol_zero_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    |deriv (fractionalHeatLineSol β κ 0) t| ≤
      (∫ ξ : ℝ, (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹) *
        (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)) * t ^ (2 * β - 1) := by
  rw [(hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1 κ 0 ht).deriv]
  have hzero : (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * (0 : ℝ)) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ : ℝ) : ℂ)) = 0 := by
    have hcongr : (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * (0 : ℝ)) *
          (𝓕 bumpNegTwoNegOneSchwartz ξ) *
          ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ ((κ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ : ℝ) : ℂ) *
          (((-4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) * 𝓕 bumpNegTwoNegOneSchwartz ξ) := by
      ext ξ; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; push_cast; ring
    rw [hcongr, integral_const_mul, integral_neg_four_pi_sq_mul_fourier_bump, mul_zero]
  have h2_int : Integrable (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * (0 : ℝ)) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ : ℝ) : ℂ)) := by
    refine (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul
      (4 * Real.pi ^ 2 * κ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ := by
      have : 0 ≤ t ^ (β - 1) := Real.rpow_nonneg ht.le _
      have : 0 ≤ (Real.Gamma β)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le
      positivity
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      show (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹ : ℝ) =
        -(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) * (Real.Gamma β)⁻¹) by ring,
      abs_neg, abs_of_nonneg hnn, sq_abs]
    ring_nf; exact le_rfl
  have hsub_eq : (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * (0 : ℝ)) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) : ℝ) : ℂ)) =
      ∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          (Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) -
            (Real.Gamma β)⁻¹) : ℝ) : ℂ) := by
    rw [← sub_zero (∫ ξ : ℝ, _), ← hzero,
      ← integral_sub (integrable_time_deriv_complex_fractionalHeat hβ0 hβ1 κ 0 ht) h2_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; push_cast; ring
  rw [hsub_eq]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  have hbd4 := ((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 4).const_mul
    (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹ * t ^ (2 * β - 1))
  have hc_ml : Continuous fun ξ : ℝ ↦
      ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
        (Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) -
          (Real.Gamma β)⁻¹) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : ℝ ↦
      -4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1)).mul
      (((Real.contDiff_mittagLeffler hβ0 β).continuous.comp
        ((continuous_const.mul (continuous_pow 2)).mul continuous_const)).sub continuous_const))
  have hint_diff : Integrable (fun ξ : ℝ ↦ ‖(𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ (β - 1) *
          (Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * t ^ β) -
            (Real.Gamma β)⁻¹) : ℝ) : ℂ)‖) :=
    hbd4.mono' ((𝓕 bumpNegTwoNegOneSchwartz).continuous.mul hc_ml).norm.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        simpa only [norm_norm] using norm_ml_zero_sub_inv_gamma_integrand_le hβ0 hβ1 κ ξ ht)
  refine (integral_mono hint_diff hbd4 fun ξ ↦
    norm_ml_zero_sub_inv_gamma_integrand_le hβ0 hβ1 κ ξ ht).trans_eq ?_
  rw [show (fun ξ : ℝ ↦ (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹ * t ^ (2 * β - 1)) *
        (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)) =
      fun ξ : ℝ ↦ t ^ (2 * β - 1) * ((16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹) *
        (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)) from funext fun _ ↦ by ring,
    integral_const_mul, mul_comm]

/-- Uniform pointwise bounds on `fractionalHeatLineSol` and its spatial and temporal derivatives
(including the improved $O(t^{2\beta - 1})$ vertex bound at $x = 0$). -/
theorem fractionalHeatLineSol_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (κ : ℝ) :
    ∃ M₀ M₁ M₂ M₃ M₄ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ 0 ≤ M₄ ∧
      (∀ x t : ℝ, |fractionalHeatLineSol β κ x t| ≤ M₀) ∧
      (∀ x t : ℝ, |deriv (fun y ↦ fractionalHeatLineSol β κ y t) x| ≤ M₁) ∧
      (∀ x t : ℝ, |iteratedDeriv 2 (fun y ↦ fractionalHeatLineSol β κ y t) x| ≤ M₂) ∧
      (∀ x : ℝ, ∀ t > 0, |deriv (fractionalHeatLineSol β κ x) t| ≤ M₃ * t ^ (β - 1)) ∧
      (∀ t > 0, |deriv (fractionalHeatLineSol β κ 0) t| ≤ M₄ * t ^ (2 * β - 1)) := by
  let I₀ : ℝ := ∫ ξ : ℝ, ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖
  let I₁ : ℝ := ∫ ξ : ℝ, 2 * Real.pi * (‖ξ‖ ^ 1 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)
  let I₂ : ℝ := ∫ ξ : ℝ, 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)
  let I₃ : ℝ := ∫ ξ : ℝ, (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹) *
    (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)
  let I₄ : ℝ := ∫ ξ : ℝ, (16 * Real.pi ^ 4 * κ ^ 4 * (Real.Gamma (2 * β))⁻¹) *
    (‖ξ‖ ^ 4 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)
  refine ⟨I₀, I₁, I₂, I₃, I₄, integral_nonneg fun _ ↦ norm_nonneg _,
    integral_nonneg fun _ ↦ by positivity, integral_nonneg fun _ ↦ by positivity,
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by positivity)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le)) (by positivity),
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by positivity)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le)) (by positivity),
    ?_, ?_, ?_, ?_, fun _ ht ↦ abs_deriv_time_fractionalHeatLineSol_zero_le hβ0 hβ1.le κ ht⟩
  · intro x t
    rw [fractionalHeatLineSol_def]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    refine integral_mono (integrable_fractionalHeat_integrand hβ0 hβ1.le κ x t).norm
      (𝓕 bumpNegTwoNegOneSchwartz).integrable.norm fun ξ ↦ ?_
    simpa only [one_mul, pow_zero, norm_one] using
      norm_pow_mul_fractionalHeat_le hβ0 hβ1.le 0 1 κ x t ξ
  · intro x t
    rw [(hasDerivAt_space_fractionalHeatLineSol hβ0 hβ1.le κ x t).deriv]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    exact integral_mono (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1.le 1
      (2 * Real.pi * Complex.I) κ x t).norm
      (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 1).const_mul (2 * Real.pi))
      fun ξ ↦ hnorm ▸ norm_pow_mul_fractionalHeat_le hβ0 hβ1.le 1 (2 * Real.pi * Complex.I) κ x t ξ
  · intro x t
    rw [iteratedDeriv_two_space_fractionalHeatLineSol hβ0 hβ1.le κ x t]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hnorm : ‖(-4 * Real.pi ^ 2 : ℂ)‖ = 4 * Real.pi ^ 2 := by
      rw [show (-4 * Real.pi ^ 2 : ℂ) = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact integral_mono (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1.le 2
      (-4 * Real.pi ^ 2 : ℂ) κ x t).norm
      (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2))
      fun ξ ↦ hnorm ▸ norm_pow_mul_fractionalHeat_le hβ0 hβ1.le 2 (-4 * Real.pi ^ 2 : ℂ) κ x t ξ
  · intro x t ht
    rw [(hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1.le κ x ht).deriv]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hbd_t := ((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul
      (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * t ^ (β - 1))
    refine (integral_mono (integrable_time_deriv_complex_fractionalHeat hβ0 hβ1.le κ x ht).norm
      hbd_t fun ξ ↦ norm_ml_time_deriv_integrand_le hβ0 hβ1.le κ x ξ ht).trans_eq ?_
    rw [show (fun ξ : ℝ ↦ (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * t ^ (β - 1)) *
          (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)) =
        fun ξ : ℝ ↦ t ^ (β - 1) * ((4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹) *
          (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)) from funext fun _ ↦ by ring,
      integral_const_mul, mul_comm]

/-- Joint space-time continuity of `fractionalHeatLineSol β κ` for $\beta \in (0, 1]$. -/
theorem continuous_fractionalHeatLineSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (κ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ fractionalHeatLineSol β κ p.1 p.2) := by
  refine Complex.continuous_re.comp ?_
  refine continuous_of_dominated (bound := fun ξ : ℝ ↦ ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)
    (fun p ↦ (integrable_fractionalHeat_integrand hβ0 hβ1 κ p.1 p.2).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun ξ ↦ ?_) (𝓕 bumpNegTwoNegOneSchwartz).integrable.norm ?_
  · rw [norm_mul, norm_mul, abs_cexp_two_pi_I_mul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mittagLefflerOne_neg_norm_le_one hβ0 hβ1 κ ξ p.2)
  · refine ae_of_all _ fun ξ ↦ ?_
    have hcont_ml : Continuous (fun t : ℝ ↦ Real.mittagLefflerOne β
        (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β)) :=
      (Real.contDiff_mittagLefflerOne hβ0).continuous.comp
        (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
          fun _ ↦ Or.inr hβ0.le))
    exact ((Continuous.mul (by fun_prop) continuous_const).mul
      (Complex.continuous_ofReal.comp (hcont_ml.comp continuous_snd)))

private lemma continuousOn_time_deriv_fractionalHeatLineSol_Ioi {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (κ x : ℝ) :
    ContinuousOn (deriv (fractionalHeatLineSol β κ x)) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hd_eq : deriv (fractionalHeatLineSol β κ x) =ᶠ[𝓝 t] fun s : ℝ ↦
      Complex.re (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) : ℂ)) :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1 κ x hs).deriv
  have hc_dom : ContinuousAt (fun s : ℝ ↦
      Complex.re (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ (β - 1) *
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β) : ℝ) : ℂ))) t := by
    refine Complex.continuous_re.continuousAt.comp ?_
    refine continuousAt_of_dominated (bound := fun ξ : ℝ ↦
        (4 * Real.pi ^ 2 * κ ^ 2 * (Real.Gamma β)⁻¹ * (t / 2) ^ (β - 1)) *
          (‖ξ‖ ^ 2 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖))
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
        (integrable_time_deriv_complex_fractionalHeat hβ0 hβ1 κ x hs).aestronglyMeasurable)
      ?_ (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul _) ?_
    · filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
      refine ae_of_all _ fun ξ ↦ ?_
      have hs_pos : t / 2 < s := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
      have hs0 : 0 < s := by linarith
      have hpow : s ^ (β - 1) ≤ (t / 2) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ht) hs_pos.le (by linarith)
      refine (norm_ml_time_deriv_integrand_le hβ0 hβ1 κ x ξ hs0).trans ?_
      have hG : 0 ≤ (Real.Gamma β)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ0).le
      gcongr
    · refine ae_of_all _ fun ξ ↦ ?_
      have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ (β - 1)) t :=
        Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')
      have hc2 : ContinuousAt (fun s : ℝ ↦ s ^ β) t :=
        Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')
      have hc_ml : ContinuousAt (fun s : ℝ ↦
          Real.mittagLeffler β β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * s ^ β)) t :=
        (Real.contDiff_mittagLeffler hβ0 β).continuous.continuousAt.comp
          (continuousAt_const.mul hc2)
      exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul hc1).mul hc_ml))
  exact (hc_dom.congr_of_eventuallyEq hd_eq).continuousWithinAt

/-- For every $x \in \mathbb{R}$, $\beta \in (0, 1)$, and $T > 0$,
$t \mapsto \mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;x\;t$ is absolutely continuous on
$[0, T]$. -/
theorem fractionalHeatLineSol_ac {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (κ x : ℝ) {T : ℝ}
    (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (fractionalHeatLineSol β κ x) 0 T := by
  obtain ⟨_, _, _, M₃, _, _, _, _, _, _, _, _, _, hM₃, _⟩ :=
    fractionalHeatLineSol_bounds hβ0 hβ1 κ
  have hcont : ContinuousOn (fractionalHeatLineSol β κ x) (uIcc 0 T) :=
    ((continuous_fractionalHeatLineSol hβ0 hβ1.le κ).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hderiv_fun : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T) \ (∅ : Set ℝ),
      HasDerivAt (fractionalHeatLineSol β κ x) (deriv (fractionalHeatLineSol β κ x) t) t := by
    intro t ht; rw [min_eq_left hT.le] at ht
    exact (hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1.le κ x
      ht.1.1).differentiableAt.hasDerivAt
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ M₃ * t ^ (β - 1)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)).const_mul M₃)
  have hmeas_deriv : AEStronglyMeasurable (deriv (fractionalHeatLineSol β κ x))
      (volume.restrict (Ioc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ((continuousOn_time_deriv_fractionalHeatLineSol_Ioi hβ0 hβ1.le κ x).mono
      Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
  have hint_deriv : IntervalIntegrable (deriv (fractionalHeatLineSol β κ x)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine hint_rpow.mono' hmeas_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]; exact hM₃ x t ht.1
  exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    hderiv_fun hint_deriv

/-- At $x = 0$ and for $\beta \in (1/2, 1)$,
$t \mapsto \mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;0$ is globally $C^1$ on $\mathbb{R}$. -/
theorem fractionalHeatLineSol_contDiff_zero {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1) (κ : ℝ) :
    ContDiff ℝ 1 (fractionalHeatLineSol β κ 0) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨_, _, _, _, M₄, _, _, _, _, _, _, _, _, _, hM₄⟩ :=
    fractionalHeatLineSol_bounds hβ0 hβ1 κ
  have hlim : Tendsto (deriv (fractionalHeatLineSol β κ 0)) (𝓝[>] 0) (𝓝 0) := by
    have hct : ContinuousAt (fun t : ℝ ↦ t ^ (2 * β - 1)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have ht0 := hct.tendsto
    rw [Real.zero_rpow (by linarith : 2 * β - 1 ≠ 0)] at ht0
    have h0 := (tendsto_const_nhds (x := M₄)).mul ht0
    rw [mul_zero] at h0
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      simpa only [Real.norm_eq_abs] using hM₄ t ht) (h0.mono_left nhdsWithin_le_nhds)
  refine contDiff_one_of_zero_Iic_of_tendsto_deriv
    (fun t ht ↦ by rw [fractionalHeatLineSol_of_nonpos hβ0 κ 0 ht,
      bumpNegTwoNegOne_eq_zero_of_ge (by norm_num : (-1 : ℝ) ≤ 0)])
    ((continuous_fractionalHeatLineSol hβ0 hβ1.le κ).comp
      (continuous_const.prodMk continuous_id)).continuousWithinAt
    (fun t ht ↦
      (hasDerivAt_time_fractionalHeatLineSol hβ0 hβ1.le κ 0 ht).differentiableAt.hasDerivAt)
    (continuousOn_time_deriv_fractionalHeatLineSol_Ioi hβ0 hβ1.le κ 0) hlim

/-- For $\beta \in (1/2, 1)$, the time derivative $t \mapsto \partial_t u(0, t)$ of
`fractionalHeatLineSol` at the vertex $x = 0$ is continuous on $[0, \infty)$. -/
theorem continuousOn_deriv_fractionalHeatLineSol_zero {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (κ : ℝ) :
    ContinuousOn (deriv (fractionalHeatLineSol β κ 0)) (Ici 0) :=
  (contDiff_one_iff_deriv.mp (fractionalHeatLineSol_contDiff_zero hβ hβ1 κ)).2.continuousOn

/-- At $x = 0$ and for $\beta \in (1/2, 1)$,
$t \mapsto \mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;0\;t$ belongs to $C^1([0, T])$ for
every $T \in \mathbb{R}$. -/
theorem fractionalHeatLineSol_contDiffOn_zero {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (κ T : ℝ) :
    ContDiffOn ℝ 1 (fractionalHeatLineSol β κ 0) (Icc 0 T) :=
  (fractionalHeatLineSol_contDiff_zero hβ hβ1 κ).contDiffOn

/-- The boundary spatial flux
$t \mapsto \partial_x (\mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;\cdot\;t)(0)$
is continuous on $[0, \infty)$ for $\beta \in (0, 1]$. -/
theorem continuousOn_deriv_space_fractionalHeatLineSol_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (κ : ℝ) :
    ContinuousOn (fun t ↦ deriv (fun y ↦ fractionalHeatLineSol β κ y t) 0) (Ici 0) := by
  have heq : (fun t ↦ deriv (fun y ↦ fractionalHeatLineSol β κ y t) 0) =
      fun t ↦ Complex.re (∫ ξ : ℝ, (2 * Real.pi * Complex.I) * (ξ : ℂ) ^ 1 *
        Complex.exp (2 * Real.pi * Complex.I * ξ * (0 : ℝ)) * (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ)) :=
    funext fun t ↦ (hasDerivAt_space_fractionalHeatLineSol hβ0 hβ1 κ 0 t).deriv
  rw [heq]
  refine (Complex.continuous_re.comp ?_).continuousOn
  have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  refine continuous_of_dominated
    (bound := fun ξ : ℝ ↦ 2 * Real.pi * (‖ξ‖ ^ 1 * ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖))
    (fun t ↦ (integrable_pow_mul_fractionalHeat_integrand hβ0 hβ1 1
      (2 * Real.pi * Complex.I) κ 0 t).aestronglyMeasurable.congr (ae_of_all _ fun ξ ↦ by simp))
    (fun t ↦ ae_of_all _ fun ξ ↦ hnorm ▸ norm_pow_mul_fractionalHeat_le
      hβ0 hβ1 1 (2 * Real.pi * Complex.I) κ 0 t ξ)
    (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 1).const_mul (2 * Real.pi))
    (ae_of_all _ fun ξ ↦ continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.contDiff_mittagLefflerOne hβ0).continuous.comp
        (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
          fun _ ↦ Or.inr hβ0.le)))))

private lemma integral_fourier_bump_mul_lorentzian {a : ℝ} (ha : 0 < a) :
    (∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) =
      ∫ y : ℝ, ((Real.exp (-(a * |y|)) * bumpNegTwoNegOne y : ℝ) : ℂ) := by
  let G : ℝ → ℝ → ℂ := fun ξ y ↦ (𝓕 bumpNegTwoNegOneSchwartz ξ) *
    (Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * y * Complex.I) * (Real.exp (-(a * |y|)) : ℂ))
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ((𝓕 bumpNegTwoNegOneSchwartz).integrable.norm.mul_prod
      (TauCeti.integrable_exp_neg_mul_abs ha)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, show ((2 * Real.pi * p.1 : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I =
        ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : (∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) =
      ∫ ξ : ℝ, ∫ y : ℝ, G ξ y := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha (2 * Real.pi * ξ),
      ← integral_const_mul]
  rw [h1, integral_integral_swap hG_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have h2 : (∫ ξ : ℝ, G ξ y) = (Real.exp (-(a * |y|)) : ℂ) *
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * y * Complex.I) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [G]; ring)
  have hinv : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * y * Complex.I) *
        (𝓕 bumpNegTwoNegOneSchwartz ξ)) = (bumpNegTwoNegOne y : ℂ) := by
    have h3 : 𝓕⁻ (𝓕 bumpNegTwoNegOneSchwartz) y = bumpNegTwoNegOneSchwartz y := by
      rw [FourierPair.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      bumpNegTwoNegOneSchwartz_apply] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← SchwartzMap.fourier_coe]
    congr 2; push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  rw [h2, hinv, Complex.ofReal_mul]

/-- Strict positivity of the unilateral Laplace transform at the vertex $x = 0$: for
$\beta \in (0, 1]$, $\kappa > 0$, and $s > 0$,
$$0 < \mathrm{Re}\,\mathcal{L}\{\mathrm{fractionalHeatLineSol}\;\beta\;\kappa\;0\}(s).$$ -/
theorem fractionalHeatLineSol_nonneg_laplace_zero_pos {β κ s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ) (hs : 0 < s) :
    0 < (PaleyWiener.oneSidedLaplace (fun t ↦ (fractionalHeatLineSol β κ 0 t : ℂ)) (s : ℂ)).re := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℂ := fun t ξ ↦ ((Real.exp (-s * t) : ℝ) : ℂ) *
    ((𝓕 bumpNegTwoNegOneSchwartz ξ) *
      ((Real.mittagLefflerOne β (-4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 * (max t 0) ^ β) : ℝ) : ℂ))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    have hml : Continuous (fun p : ℝ × ℝ ↦ Real.mittagLefflerOne β
        (-4 * Real.pi ^ 2 * κ ^ 2 * p.2 ^ 2 * (max p.1 0) ^ β)) :=
      (Real.contDiff_mittagLefflerOne hβ0).continuous.comp
        ((continuous_const.mul (continuous_snd.pow 2)).mul
          ((continuous_fst.max continuous_const).rpow_const fun _ ↦ Or.inr hβ0.le))
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).mul
      (((𝓕 bumpNegTwoNegOneSchwartz).continuous.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp hml))).aestronglyMeasurable
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) μ :=
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).congr_fun
      (fun _ _ ↦ by congr 1) measurableSet_Ioi
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hexp_int.mul_prod (𝓕 bumpNegTwoNegOneSchwartz).integrable.norm).mono' hF_meas
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (mittagLefflerOne_neg_norm_le_one hβ0 hβ1 κ p.2 p.1)
  have houter_re : (PaleyWiener.oneSidedLaplace
      (fun t ↦ (fractionalHeatLineSol β κ 0 t : ℂ)) (s : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fractionalHeatLineSol β κ 0 t := by
    rw [PaleyWiener.oneSidedLaplace_def]
    have hbd_int : Integrable (fun t : ℝ ↦
        Complex.exp (-(s : ℂ) * (t : ℂ)) * (fractionalHeatLineSol β κ 0 t : ℂ)) μ := by
      refine (hexp_int.const_mul (∫ ξ : ℝ, ‖𝓕 bumpNegTwoNegOneSchwartz ξ‖)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Complex.continuous_ofReal.comp
          ((continuous_fractionalHeatLineSol hβ0 hβ1 κ).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_mul, Complex.norm_exp, show (-(s : ℂ) * (t : ℂ)).re = -s * t by simp,
        Complex.norm_real, Real.norm_eq_abs, mul_comm (Real.exp (-s * t))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [fractionalHeatLineSol_def]
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
        (integral_mono (integrable_fractionalHeat_integrand hβ0 hβ1 κ 0 t).norm
          (𝓕 bumpNegTwoNegOneSchwartz).integrable.norm fun ξ ↦ ?_))
      simpa only [one_mul, pow_zero, norm_one] using
        norm_pow_mul_fractionalHeat_le hβ0 hβ1 0 1 κ 0 t ξ
    change Complex.reCLM (∫ t in Ioi 0, _) = _
    rw [← Complex.reCLM.integral_comp_comm hbd_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.reCLM_apply, show (-(s : ℂ) * (t : ℂ)) = ((-s * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_pull : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fractionalHeatLineSol β κ 0 t) =
      Complex.re (∫ t in Ioi (0 : ℝ), ∫ ξ : ℝ, F t ξ) := by
    have hpt : ∀ t : ℝ, Real.exp (-s * t) * fractionalHeatLineSol β κ 0 t =
        Complex.re (∫ ξ : ℝ, F t ξ) := fun t ↦ by
      rw [fractionalHeatLineSol_def]
      change Real.exp (-s * t) • Complex.reCLM (∫ ξ : ℝ, _) = Complex.reCLM (∫ ξ : ℝ, F t ξ)
      rw [← Complex.reCLM.map_smul, ← integral_smul]
      congr 2; ext ξ; simp [F, Complex.real_smul, mul_assoc]
    simp_rw [hpt]
    exact Complex.reCLM.integral_comp_comm hF_int.integral_prod_left
  rw [houter_re, hre_pull, integral_integral_swap hF_int]
  have hinner_t : (∫ ξ : ℝ, ∫ t in Ioi (0 : ℝ), F t ξ) =
      ∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((s ^ (β - 1) / (s ^ β + 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hcongr_t : (∫ t in Ioi (0 : ℝ), F t ξ) = (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          Real.mittagLefflerOne β (-(4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) * t ^ β) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp [F, max_eq_left ht.le, neg_mul]; ring
    rw [hcongr_t, oneSidedLaplace_mittagLefflerOne_neg hβ0 hβ1
      (by positivity : 0 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) hs]
  rw [hinner_t]
  let a : ℝ := s ^ (β / 2) / κ
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hs _) hκ
  let C : ℝ := s ^ (β - 1) / (2 * a * κ ^ 2)
  have hC_pos : 0 < C := by positivity
  have halg : ∀ ξ : ℝ, s ^ (β - 1) / (s ^ β + 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) =
      C * (2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := fun ξ ↦ by
    have ha2 : a ^ 2 = s ^ β / κ ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast (s ^ (β / 2)), ← Real.rpow_mul hs.le]; congr 1; ring_nf
    have hden1 : 0 < s ^ β + 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2 :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs β) (by positivity)
    have hden2 : 0 < a ^ 2 + (2 * Real.pi * ξ) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)
    dsimp only [C]; rw [ha2]; field_simp [hden1.ne', hden2.ne', hκ.ne', ha.ne']; ring
  have hpull_C : (∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((s ^ (β - 1) / (s ^ β + 4 * Real.pi ^ 2 * κ ^ 2 * ξ ^ 2) : ℝ) : ℂ)) =
      (C : ℂ) * ∫ ξ : ℝ, (𝓕 bumpNegTwoNegOneSchwartz ξ) *
        ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [halg ξ, Complex.ofReal_mul]; ring
  rw [hpull_C, integral_fourier_bump_mul_lorentzian ha, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_pos hC_pos ?_
  have hc_int : Continuous fun y : ℝ ↦ Real.exp (-(a * |y|)) * bumpNegTwoNegOne y :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).mul
      contDiff_bumpNegTwoNegOne.continuous
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (-3 / 2 : ℝ))
    hc_int hasCompactSupport_bumpNegTwoNegOne.mul_left
    (fun y ↦ mul_nonneg (Real.exp_pos _).le (bumpNegTwoNegOne_nonneg y)) ?_
  rw [bumpNegTwoNegOne_center, mul_one]; exact (Real.exp_pos _).ne'

/-- Non-triviality witness: for $\beta \in (0, 1]$ and $\kappa > 0$, `fractionalHeatLineSol β κ 0`
does not vanish identically on $(0, \infty)$. -/
theorem exists_fractionalHeatLineSol_zero_ne_zero {β κ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ) :
    ∃ t > 0, fractionalHeatLineSol β κ 0 t ≠ 0 := by
  by_contra hall
  push Not at hall
  have hlap0 :
      PaleyWiener.oneSidedLaplace (fun t ↦ (fractionalHeatLineSol β κ 0 t : ℂ)) (1 : ℂ) = 0 := by
    rw [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ by simp [hall t ht]
  have hpos := fractionalHeatLineSol_nonneg_laplace_zero_pos (s := 1) hβ0 hβ1 hκ one_pos
  rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by simp, hlap0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Concrete witness at $\beta = 3 / 4 \in (1 / 2, 1)$ and $\kappa = 1$: `fractionalHeatLineSol`
solves the fractional heat equation, vanishes at $t = 0$ on $[0, \infty)$, is globally bounded,
is $C^1([0, T])$ at the vertex $x = 0$, and is non-zero on $(0, \infty)$. -/
theorem fractionalHeatLineSol_threeQuarters_witness (T : ℝ) :
    (∀ x ≥ 0, fractionalHeatLineSol (3 / 4) 1 x 0 = 0) ∧
    (∀ x : ℝ, ∀ t > 0, caputoTimeDeriv (3 / 4) (fractionalHeatLineSol (3 / 4) 1 x) t =
      1 ^ 2 * iteratedDeriv 2 (fun y ↦ fractionalHeatLineSol (3 / 4) 1 y t) x) ∧
    ContDiffOn ℝ 1 (fractionalHeatLineSol (3 / 4) 1 0) (Icc 0 T) ∧
    (∃ t > 0, fractionalHeatLineSol (3 / 4) 1 0 t ≠ 0) :=
  ⟨fun _ hx ↦ fractionalHeatLineSol_zero_right (by norm_num) 1 hx,
    fun x _ ht ↦ fractionalHeatLineSol_pde (by norm_num) (by norm_num) 1 x ht,
    fractionalHeatLineSol_contDiffOn_zero (by norm_num) (by norm_num) 1 T,
    exists_fractionalHeatLineSol_zero_ne_zero (by norm_num) (by norm_num) one_pos⟩

end Papers.arxiv_2610_06631
