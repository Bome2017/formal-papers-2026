module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.SingleTimeCGF

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Single-Time Cumulant Scaling, Parity Coincidence, and Mean Currents

This module establishes the cumulant scaling laws, real-analyticity at the origin, symmetrized CGF
coincidence, even-cumulant independence from `a_t`, and non-equilibrium mean-current separation for
single-time current fluctuations in an active Ornstein–Uhlenbeck gas:

* `nthCumulant`, `scaledCgfAn`, `scaledCgfQuAn`, `scaledCgfQuQu` — `n`-th cumulant functional
  `\partial_\lambda^n \mu(0)` and dimensionless rescaled cumulant generating functions.
* `nthCumulant_cgfAnAn_eq`, `nthCumulant_cgfAnQu_eq`, `nthCumulant_cgfQuAn_eq`,
  `nthCumulant_cgfQuZero_eq`, `nthCumulant_cgfQuQu_eq` — exact scaling of all cumulants with
  `\tilde{\sigma}_t` or `\sigma_t`, and the `\sigma_t c_n(\sigma_t / a_t)` structure in the
  `(\mathrm{qu}, \mathrm{qu})` ensemble (`Main.tex` lines 114, 142, 158).
* `cgfQuQu_evenPart_eq_cgfQuZero_evenPart`, `nthCumulant_cgfQuQu_even_eq_cgfQuZero` — exact
  coincidence of the symmetrized single-time CGFs and of all even cumulants `n = 2k` between
  `(\mathrm{qu}, \mathrm{qu})` and `(\mathrm{qu}, 0)` (`Main.tex` line 142).
* `deriv_cgfAnAn_zero`, `deriv_cgfQuAn_zero`, `deriv_cgfQuZero_zero`, `deriv_cgfQuQu_zero`,
  `exists_cgfQuQu_ne_cgfQuZero_of_ne_density` — exact first cumulants across all ensembles and
  non-coincidence `\mu_{\mathrm{qu},\mathrm{qu}} \ne \mu_{\mathrm{qu},0}` whenever
  `\rho_a \ne \rho_b` (`Main.tex` line 160).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Overview" and Section "Main results" (lines 114,
  142, 158–162).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### 1. Cumulant functional and dimensionless rescaled single-time CGFs -/

/-- The `n`-th cumulant `\partial_\lambda^n \mu(\lambda)\big|_{\lambda=0}` of a one-parameter
cumulant generating function `\mu : \mathbb{R} \to \mathbb{R}`. -/
def nthCumulant (μ : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n μ 0

@[simp]
theorem nthCumulant_apply (μ : ℝ → ℝ) (n : ℕ) :
    nthCumulant μ n = iteratedDeriv n μ 0 := (rfl)

/-- Dimensionless annealed single-time CGF
`\tilde{\mu}_{\mathrm{an}}(\lambda) = (\rho_a (e^\lambda - 1) + \rho_b (e^{-\lambda} - 1)) /
\sqrt{2\pi}`. -/
def scaledCgfAn (ρa ρb lam : ℝ) : ℝ :=
  (ρa * (Real.exp lam - 1) + ρb * (Real.exp (-lam) - 1)) / √(2 * π)

@[simp]
theorem scaledCgfAn_apply (ρa ρb lam : ℝ) :
    scaledCgfAn ρa ρb lam =
      (ρa * (Real.exp lam - 1) + ρb * (Real.exp (-lam) - 1)) / √(2 * π) := (rfl)

/-- Dimensionless quenched-position, annealed-velocity single-time CGF
`\tilde{\mu}_{\mathrm{qu},\mathrm{an}}(\lambda)`. -/
def scaledCgfQuAn (ρa ρb lam : ℝ) : ℝ :=
  √2 * ∫ z in Ioi (0 : ℝ),
    (ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
      ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z))

@[simp]
theorem scaledCgfQuAn_apply (ρa ρb lam : ℝ) :
    scaledCgfQuAn ρa ρb lam =
      √2 * ∫ z in Ioi (0 : ℝ),
        (ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) := (rfl)

/-- Dimensionless quenched-position, quenched-velocity single-time CGF
`\tilde{\mu}_{\mathrm{qu},\mathrm{qu}}(x, \lambda)` at dimensionless ratio `x = \sigma_t / a_t`. -/
def scaledCgfQuQu (ρa ρb x lam : ℝ) : ℝ :=
  (1 / √2) * ∫ z : ℝ,
    (ρa * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
      ρb * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
      TauCeti.Real.erfc (x * z)

@[simp]
theorem scaledCgfQuQu_apply (ρa ρb x lam : ℝ) :
    scaledCgfQuQu ρa ρb x lam =
      (1 / √2) * ∫ z : ℝ,
        (ρa * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
          TauCeti.Real.erfc (x * z) := (rfl)

/-- Exact factorization `\mu_{\mathrm{an},\mathrm{an}}(\lambda) =
\tilde{\sigma}_t \tilde{\mu}_{\mathrm{an}}(\lambda)`. -/
theorem cgfAnAn_eq_mul_scaledCgfAn {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) :
    cgfAnAn D τ pe ρa ρb t = fun lam => annealedStd D τ pe t * scaledCgfAn ρa ρb lam := by
  ext lam
  rw [cgfAnAn_eq hD hτ pe ρa ρb ht lam, scaledCgfAn_apply]
  ring

/-- Exact cumulant scaling in the `(\mathrm{an}, \mathrm{an})` ensemble: every cumulant scales
linearly with `\tilde{\sigma}_t` (`Main.tex` line 114). -/
theorem nthCumulant_cgfAnAn_eq {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) (n : ℕ) :
    nthCumulant (cgfAnAn D τ pe ρa ρb t) n =
      annealedStd D τ pe t * nthCumulant (scaledCgfAn ρa ρb) n := by
  rw [nthCumulant_apply, nthCumulant_apply, cgfAnAn_eq_mul_scaledCgfAn hD hτ pe ρa ρb ht,
    iteratedDeriv_const_mul_field]

/-- Exact cumulant scaling in the `(\mathrm{an}, \mathrm{qu})` ensemble: every cumulant scales
linearly with `\tilde{\sigma}_t` (`Main.tex` line 114). -/
theorem nthCumulant_cgfAnQu_eq {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht : 0 < t) (n : ℕ) :
    nthCumulant (cgfAnQu D τ pe ρa ρb t) n =
      annealedStd D τ pe t * nthCumulant (scaledCgfAn ρa ρb) n := by
  have heq : cgfAnQu D τ pe ρa ρb t = cgfAnAn D τ pe ρa ρb t :=
    funext (cgfAnQu_eq_cgfAnAn hD hτ hpe ρa ρb ht)
  rw [heq, nthCumulant_cgfAnAn_eq hD hτ pe ρa ρb ht n]

/-- Exact factorization `\mu_{\mathrm{qu},\mathrm{an}}(\lambda) =
\tilde{\sigma}_t \tilde{\mu}_{\mathrm{qu},\mathrm{an}}(\lambda)`. -/
theorem cgfQuAn_eq_mul_scaledCgfQuAn {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) :
    cgfQuAn D τ pe ρa ρb t = fun lam => annealedStd D τ pe t * scaledCgfQuAn ρa ρb lam := by
  ext lam
  rw [cgfQuAn_eq hD hτ pe ρa ρb ht lam, scaledCgfQuAn_apply, mul_assoc]

/-- Exact cumulant scaling in the `(\mathrm{qu}, \mathrm{an})` ensemble: every cumulant scales
linearly with `\tilde{\sigma}_t` (`Main.tex` line 114). -/
theorem nthCumulant_cgfQuAn_eq {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) (n : ℕ) :
    nthCumulant (cgfQuAn D τ pe ρa ρb t) n =
      annealedStd D τ pe t * nthCumulant (scaledCgfQuAn ρa ρb) n := by
  rw [nthCumulant_apply, nthCumulant_apply, cgfQuAn_eq_mul_scaledCgfQuAn hD hτ pe ρa ρb ht,
    iteratedDeriv_const_mul_field]

/-- Exact factorization `\mu_{\mathrm{qu},0}(\lambda) =
\sigma_t \tilde{\mu}_{\mathrm{qu},\mathrm{an}}(\lambda)`. -/
theorem cgfQuZero_eq_mul_scaledCgfQuAn {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) :
    cgfQuZero D τ pe ρa ρb t = fun lam => quenchedStd D τ pe t * scaledCgfQuAn ρa ρb lam := by
  ext lam
  rw [cgfQuZero_eq_rescaled_cgfQuAn hD hτ pe ρa ρb ht lam,
    cgfQuAn_eq_mul_scaledCgfQuAn hD hτ pe ρa ρb ht]
  have hne := (annealedStd_pos hD hτ pe ht).ne'
  calc (quenchedStd D τ pe t / annealedStd D τ pe t) *
        (annealedStd D τ pe t * scaledCgfQuAn ρa ρb lam)
      = (quenchedStd D τ pe t * scaledCgfQuAn ρa ρb lam) *
          (annealedStd D τ pe t / annealedStd D τ pe t) := by ring
    _ = quenchedStd D τ pe t * scaledCgfQuAn ρa ρb lam := by rw [div_self hne, mul_one]

/-- Exact cumulant scaling in the `(\mathrm{qu}, 0)` ensemble: every cumulant scales linearly with
`\sigma_t` (`Main.tex` line 158). -/
theorem nthCumulant_cgfQuZero_eq {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) (n : ℕ) :
    nthCumulant (cgfQuZero D τ pe ρa ρb t) n =
      quenchedStd D τ pe t * nthCumulant (scaledCgfQuAn ρa ρb) n := by
  rw [nthCumulant_apply, nthCumulant_apply, cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe ρa ρb ht,
    iteratedDeriv_const_mul_field]

/-- Exact factorization `\mu_{\mathrm{qu},\mathrm{qu}}(\lambda) =
\sigma_t \tilde{\mu}_{\mathrm{qu},\mathrm{qu}}(\sigma_t / a_t, \lambda)`. -/
theorem cgfQuQu_eq_mul_scaledCgfQuQu {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht : 0 < t) :
    cgfQuQu D τ pe ρa ρb t = fun lam =>
      quenchedStd D τ pe t *
        scaledCgfQuQu ρa ρb (quenchedStd D τ pe t / driftCoeff D τ pe t) lam := by
  ext lam
  rw [cgfQuQu_eq hD hτ hpe ρa ρb ht lam, scaledCgfQuQu_apply]
  have hrew : ∀ z : ℝ, z * quenchedStd D τ pe t / driftCoeff D τ pe t =
      quenchedStd D τ pe t / driftCoeff D τ pe t * z := fun z => by ring
  simp_rw [hrew]
  ring

/-- Exact cumulant scaling `\langle Q_t^n \rangle_{\mathrm{qu},\mathrm{qu}}^c =
\sigma_t c_n(\sigma_t / a_t)` in the `(\mathrm{qu}, \mathrm{qu})` ensemble (`Main.tex` line 142). -/
theorem nthCumulant_cgfQuQu_eq {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht : 0 < t) (n : ℕ) :
    nthCumulant (cgfQuQu D τ pe ρa ρb t) n =
      quenchedStd D τ pe t *
        nthCumulant (scaledCgfQuQu ρa ρb (quenchedStd D τ pe t / driftCoeff D τ pe t)) n := by
  rw [nthCumulant_apply, nthCumulant_apply, cgfQuQu_eq_mul_scaledCgfQuQu hD hτ hpe ρa ρb ht,
    iteratedDeriv_const_mul_field]

/-! ### 2. Analyticity at `0`, even-cumulant independence of `a_t`, and mean currents -/

private lemma analyticAt_and_hasDerivAt_integral_log
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w p : α → ℝ} (hw_m : Measurable w) (hp_m : Measurable p)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1)
    (hint : Integrable (fun a => |w a| * p a) μ)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    AnalyticAt ℝ (fun lam : ℝ => ∫ a, w a * Real.log (1 + (Real.exp (ε * lam) - 1) * p a) ∂μ) 0 ∧
      HasDerivAt (fun lam : ℝ => ∫ a, w a * Real.log (1 + (Real.exp (ε * lam) - 1) * p a) ∂μ)
        (ε * ∫ a, w a * p a ∂μ) 0 := by
  have hε_abs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hε_abs]
  let F : ℂ → α → ℂ := fun ζ a =>
    (w a : ℂ) * Complex.log (1 + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ))
  let F' : ℂ → α → ℂ := fun ζ a =>
    (w a : ℂ) * ((ε : ℂ) * Complex.exp ((ε : ℂ) * ζ) * (p a : ℂ) *
      (1 + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ))⁻¹)
  let bnd : α → ℝ := fun a => 4 * (|w a| * p a)
  have hbnd_int : Integrable bnd μ := hint.const_mul 4
  have hball_small : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) (1 / 4) → ∀ a : α,
      ‖(Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖ ≤ 1 / 2 ∧
        ‖Complex.exp ((ε : ℂ) * ζ)‖ ≤ 3 / 2 := by
    intro ζ hζ a
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hεζ : ‖(ε : ℂ) * ζ‖ < 1 / 4 := by rwa [norm_mul, hε_norm, one_mul]
    have hexp_sub : ‖Complex.exp ((ε : ℂ) * ζ) - 1‖ ≤ 1 / 2 := by
      calc ‖Complex.exp ((ε : ℂ) * ζ) - 1‖ ≤ 2 * ‖(ε : ℂ) * ζ‖ :=
            Complex.norm_exp_sub_one_le (by linarith)
        _ ≤ 1 / 2 := by linarith
    have hp_norm : ‖(p a : ℂ)‖ = p a := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hp0 a)]
    refine ⟨?_, ?_⟩
    · rw [norm_mul, hp_norm]
      calc ‖Complex.exp ((ε : ℂ) * ζ) - 1‖ * p a ≤ (1 / 2) * 1 :=
            mul_le_mul hexp_sub (hp1 a) (hp0 a) (by norm_num)
        _ = 1 / 2 := by ring
    · have htri : ‖Complex.exp ((ε : ℂ) * ζ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((ε : ℂ) * ζ) - 1‖ := by
        simpa using norm_add_le (1 : ℂ) (Complex.exp ((ε : ℂ) * ζ) - 1)
      rw [norm_one] at htri; linarith
  have hF_meas : ∀ ζ : ℂ, AEStronglyMeasurable (F ζ) μ := fun ζ => by
    have hm_w : Measurable (fun a : α => (w a : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hw_m
    have hm_p : Measurable (fun a : α => (p a : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hp_m
    exact (hm_w.mul (Complex.measurable_log.comp
      (measurable_const.add (measurable_const.mul hm_p)))).aestronglyMeasurable
  have hF_int : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) (1 / 4) → Integrable (F ζ) μ := by
    intro ζ hζ
    refine hint.mono' (hF_meas ζ) (ae_of_all _ fun a => ?_)
    obtain ⟨hu, _⟩ := hball_small hζ a
    have hlog := Complex.norm_log_one_add_half_le_self hu
    have hp_norm : ‖(p a : ℂ)‖ = p a := by rw [Complex.norm_real, Real.norm_of_nonneg (hp0 a)]
    have hexp_le : ‖(Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖ ≤ (1 / 2) * p a := by
      rw [Metric.mem_ball, dist_zero_right] at hζ
      have hεζ : ‖(ε : ℂ) * ζ‖ < 1 / 4 := by rwa [norm_mul, hε_norm, one_mul]
      have hexp_sub := Complex.norm_exp_sub_one_le (x := (ε : ℂ) * ζ) (by linarith)
      rw [norm_mul, hp_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) (hp0 a)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |w a| * ‖Complex.log (1 + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ))‖
        ≤ |w a| * ((3 / 2) * ((1 / 2) * p a)) :=
          mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (abs_nonneg _)
      _ ≤ |w a| * p a := by nlinarith [abs_nonneg (w a), hp0 a]
  have hF'_meas : ∀ ζ : ℂ, AEStronglyMeasurable (F' ζ) μ := fun ζ => by
    have hm_w : Measurable (fun a : α => (w a : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hw_m
    have hm_p : Measurable (fun a : α => (p a : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hp_m
    exact (hm_w.mul ((measurable_const.mul hm_p).mul
      (measurable_const.add (measurable_const.mul hm_p)).inv)).aestronglyMeasurable
  have hF'_bnd : ∀ᵐ a ∂μ, ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 4), ‖F' ζ a‖ ≤ bnd a := by
    refine ae_of_all _ fun a ζ hζ => ?_
    obtain ⟨hu, hexp⟩ := hball_small hζ a
    have hden_low : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at h
      linarith
    have hp_norm : ‖(p a : ℂ)‖ = p a := by rw [Complex.norm_real, Real.norm_of_nonneg (hp0 a)]
    dsimp only [F', bnd]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      hε_norm, one_mul, hp_norm]
    have hinv_le : ‖(1 : ℂ) + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; exact hden_low
    have hnum_le : ‖Complex.exp ((ε : ℂ) * ζ)‖ * p a *
        ‖(1 : ℂ) + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖⁻¹ ≤ 3 * p a := by
      calc ‖Complex.exp ((ε : ℂ) * ζ)‖ * p a *
            ‖(1 : ℂ) + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖⁻¹
          ≤ (3 / 2 * p a) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp (hp0 a)) hinv_le
              (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (by norm_num) (hp0 a))
        _ = 3 * p a := by ring
    calc |w a| * (‖Complex.exp ((ε : ℂ) * ζ)‖ * p a *
          ‖(1 : ℂ) + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ)‖⁻¹)
        ≤ |w a| * (3 * p a) := mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)
      _ ≤ 4 * (|w a| * p a) := by nlinarith [abs_nonneg (w a), hp0 a]
  have hF_diff : ∀ᵐ a ∂μ, ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 4),
      HasDerivAt (fun z => F z a) (F' ζ a) ζ := by
    refine ae_of_all _ fun a ζ hζ => ?_
    obtain ⟨hu, _⟩ := hball_small hζ a
    have hslit : 1 + (Complex.exp ((ε : ℂ) * ζ) - 1) * (p a : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by linarith)
    have hlin : HasDerivAt (fun z : ℂ => (ε : ℂ) * z) (ε : ℂ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (ε : ℂ)
    have hexp_d : HasDerivAt
        (fun z : ℂ => 1 + (Complex.exp ((ε : ℂ) * z) - 1) * (p a : ℂ))
        ((ε : ℂ) * Complex.exp ((ε : ℂ) * ζ) * (p a : ℂ)) ζ :=
      ((((Complex.hasDerivAt_exp ((ε : ℂ) * ζ)).comp ζ hlin).sub_const 1).mul_const
        (p a : ℂ)).const_add 1 |>.congr_deriv (by ring)
    have hcomp_log :=
      (((Complex.hasDerivAt_log hslit).comp ζ hexp_d).const_mul (w a : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    exact hcomp_log.congr_deriv (by dsimp only [F']; ring)
  let G : ℂ → ℂ := fun ζ => ∫ a, F ζ a ∂μ
  have hG_hasDeriv : ∀ ζ₀ ∈ Metric.ball (0 : ℂ) (1 / 4),
      HasDerivAt G (∫ a, F' ζ₀ a ∂μ) ζ₀ := by
    intro ζ₀ hζ₀
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (IsOpen.mem_nhds Metric.isOpen_ball hζ₀)
      (Eventually.of_forall hF_meas) (hF_int hζ₀) (hF'_meas ζ₀) hF'_bnd hbnd_int hF_diff).2
  have hG_diffOn : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 / 4)) :=
    fun ζ₀ hζ₀ => (hG_hasDeriv ζ₀ hζ₀).differentiableAt.differentiableWithinAt
  have hG_anal : AnalyticAt ℂ G 0 :=
    hG_diffOn.analyticAt (Metric.ball_mem_nhds (0 : ℂ) (by norm_num))
  have hre_eq : ∀ᶠ lam : ℝ in 𝓝 0,
      (G (lam : ℂ)).re = ∫ a, w a * Real.log (1 + (Real.exp (ε * lam) - 1) * p a) ∂μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with lam hlam
    have hlam_c : (lam : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
      rw [Metric.mem_ball, dist_zero_right] at hlam ⊢
      rwa [Complex.norm_real]
    change Complex.reCLM (∫ a, F (lam : ℂ) a ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm (hF_int hlam_c)]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    have hpos : 0 < 1 + (Real.exp (ε * lam) - 1) * p a := by
      have h1 : Real.exp (-|lam|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam])
      have h2 : Real.exp (-|lam|) ≤ Real.exp (ε * lam) := by
        refine Real.exp_le_exp.mpr ?_
        have hab : |ε * lam| = |lam| := by rw [abs_mul, hε_abs, one_mul]
        linarith [neg_abs_le (ε * lam)]
      have hid : 1 + (Real.exp (ε * lam) - 1) * p a =
          (1 - p a) * 1 + p a * Real.exp (ε * lam) := by ring
      rw [hid]
      exact (Real.exp_pos (-|lam|)).trans_le (by
        calc Real.exp (-|lam|) = (1 - p a) * Real.exp (-|lam|) + p a * Real.exp (-|lam|) := by ring
          _ ≤ (1 - p a) * 1 + p a * Real.exp (ε * lam) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hp1 a)))
              (mul_le_mul_of_nonneg_left h2 (hp0 a)))
    dsimp only [F, Function.comp_def, Complex.reCLM_apply]
    have hcast : (1 : ℂ) + (Complex.exp ((ε : ℂ) * (lam : ℂ)) - 1) * (p a : ℂ) =
        ((1 + (Real.exp (ε * lam) - 1) * p a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]; push_cast; ring
    rw [hcast, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hreal_anal : AnalyticAt ℝ
      (fun lam : ℝ => ∫ a, w a * Real.log (1 + (Real.exp (ε * lam) - 1) * p a) ∂μ) 0 :=
    hG_anal.re_ofReal.congr hre_eq
  have hd0_c : HasDerivAt (fun lam : ℝ => G (lam : ℂ)) (∫ a, F' 0 a ∂μ) 0 := by
    have hc := (hG_hasDeriv 0 (Metric.mem_ball_self (by norm_num))).comp_ofReal
    simpa using hc
  have hd0_re : HasDerivAt (fun lam : ℝ => (G (lam : ℂ)).re) ((∫ a, F' 0 a ∂μ).re) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd0_c
  have hF'0_re : (∫ a, F' 0 a ∂μ).re = ε * ∫ a, w a * p a ∂μ := by
    have hF'0_int : Integrable (F' 0) μ := by
      refine hbnd_int.mono' (hF'_meas 0) ?_
      filter_upwards [hF'_bnd] with a ha using ha 0 (Metric.mem_ball_self (by norm_num))
    change Complex.reCLM (∫ a, F' 0 a ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hF'0_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only [F', Function.comp_def, Complex.reCLM_apply]
    simp only [mul_zero, Complex.exp_zero, sub_self, zero_mul, add_zero, inv_one, mul_one]
    have hcast : (w a : ℂ) * ((ε : ℂ) * (p a : ℂ)) = ((ε * (w a * p a) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hF'0_re] at hd0_re
  exact ⟨hreal_anal, hd0_re.congr_of_eventuallyEq (EventuallyEq.symm hre_eq)⟩

/-- `scaledCgfQuAn ρa ρb` is real-analytic at `0`. -/
theorem analyticAt_scaledCgfQuAn_zero (ρa ρb : ℝ) :
    AnalyticAt ℝ (scaledCgfQuAn ρa ρb) 0 := by
  have hp_m : Measurable (fun z : ℝ => TauCeti.Real.erfc z / 2) :=
    TauCeti.Real.continuous_erfc.measurable.div_const 2
  have hp0 : ∀ z : ℝ, 0 ≤ TauCeti.Real.erfc z / 2 := fun z =>
    div_nonneg (TauCeti.Real.erfc_pos z).le zero_le_two
  have hp1 : ∀ z : ℝ, TauCeti.Real.erfc z / 2 ≤ 1 := fun z => by
    linarith [TauCeti.Real.erfc_lt_two z]
  have hint_a : Integrable (fun z : ℝ => |ρa| * (TauCeti.Real.erfc z / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_erfc_Ioi.div_const 2).const_mul |ρa|
  have hint_b : Integrable (fun z : ℝ => |ρb| * (TauCeti.Real.erfc z / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_erfc_Ioi.div_const 2).const_mul |ρb|
  have ha := (analyticAt_and_hasDerivAt_integral_log (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun _ => ρa) measurable_const hp_m hp0 hp1 hint_a (ε := 1) (by norm_num)).1
  have hb := (analyticAt_and_hasDerivAt_integral_log (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun _ => ρb) measurable_const hp_m hp0 hp1 hint_b (ε := -1) (by norm_num)).1
  have hc_anal : AnalyticAt ℝ (fun _ : ℝ => (√2 : ℝ)) 0 := analyticAt_const
  refine (hc_anal.mul (ha.add hb)).congr (Eventually.of_forall fun lam => ?_)
  dsimp only [scaledCgfQuAn]
  change √2 * ((∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp (1 * lam) - 1) *
      (TauCeti.Real.erfc z / 2))) +
    ∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-1 * lam) - 1) *
      (TauCeti.Real.erfc z / 2))) = _
  congr 1
  have heq_a : (∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp (1 * lam) - 1) *
      (TauCeti.Real.erfc z / 2))) =
      ∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z _ => by
      rw [one_mul]; congr 2; ring
  have heq_b : (∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-1 * lam) - 1) *
      (TauCeti.Real.erfc z / 2))) =
      ∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z _ => by
      rw [neg_one_mul]; congr 2; ring
  rw [heq_a, heq_b, ← integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
    ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb)]

private lemma integrable_erfc_mul_erfc_neg {x : ℝ} (hx : 0 < x) :
    Integrable (fun z : ℝ => TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)) volume := by
  let dom : ℝ → ℝ := fun z => Real.exp (-x ^ 2 * z ^ 2) + Real.exp (-1 * z ^ 2)
  have hdom : Integrable dom volume :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos hx)).add (integrable_exp_neg_mul_sq one_pos)
  refine hdom.mono' ((TauCeti.Real.continuous_erfc.comp (continuous_const.mul continuous_id)).mul
    ((TauCeti.Real.continuous_erfc.comp continuous_neg).div_const 2)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hpos1 := (TauCeti.Real.erfc_pos (x * z)).le
  have hpos2 := div_nonneg (TauCeti.Real.erfc_pos (-z)).le zero_le_two
  rw [Real.norm_of_nonneg (mul_nonneg hpos1 hpos2)]
  dsimp only [dom]
  by_cases hz : 0 ≤ z
  · have h1 : TauCeti.Real.erfc (x * z) ≤ Real.exp (-x ^ 2 * z ^ 2) := by
      calc TauCeti.Real.erfc (x * z) ≤ Real.exp (-(x * z) ^ 2) :=
            erfc_le_exp_neg_sq (mul_nonneg hx.le hz)
        _ = Real.exp (-x ^ 2 * z ^ 2) := by congr 1; ring
    have h2 : TauCeti.Real.erfc (-z) / 2 ≤ 1 := by linarith [TauCeti.Real.erfc_lt_two (-z)]
    calc TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)
        ≤ Real.exp (-x ^ 2 * z ^ 2) * 1 := mul_le_mul h1 h2 hpos2 (Real.exp_pos _).le
      _ ≤ _ := by linarith [(Real.exp_pos (-1 * z ^ 2)).le]
  · have hz' : 0 ≤ -z := by linarith
    have h1 : TauCeti.Real.erfc (x * z) ≤ 2 := (TauCeti.Real.erfc_lt_two (x * z)).le
    have h2 : TauCeti.Real.erfc (-z) / 2 ≤ Real.exp (-1 * z ^ 2) / 2 := by
      have he := erfc_le_exp_neg_sq hz'
      rw [neg_sq, show -z ^ 2 = -1 * z ^ 2 by ring] at he
      linarith
    calc TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)
        ≤ 2 * (Real.exp (-1 * z ^ 2) / 2) :=
          mul_le_mul h1 h2 hpos2 zero_le_two
      _ ≤ _ := by linarith [(Real.exp_pos (-x ^ 2 * z ^ 2)).le]

/-- `scaledCgfQuQu ρa ρb x` is real-analytic at `0` for every `x > 0`. -/
theorem analyticAt_scaledCgfQuQu_zero {x : ℝ} (hx : 0 < x) (ρa ρb : ℝ) :
    AnalyticAt ℝ (scaledCgfQuQu ρa ρb x) 0 := by
  have hw_m : ∀ c : ℝ, Measurable (fun z : ℝ => c * TauCeti.Real.erfc (x * z)) := fun c =>
    measurable_const.mul
      (TauCeti.Real.continuous_erfc.measurable.comp (measurable_const.mul measurable_id))
  have hp_m : Measurable (fun z : ℝ => TauCeti.Real.erfc (-z) / 2) :=
    (TauCeti.Real.continuous_erfc.measurable.comp measurable_neg).div_const 2
  have hp0 : ∀ z : ℝ, 0 ≤ TauCeti.Real.erfc (-z) / 2 := fun z =>
    div_nonneg (TauCeti.Real.erfc_pos (-z)).le zero_le_two
  have hp1 : ∀ z : ℝ, TauCeti.Real.erfc (-z) / 2 ≤ 1 := fun z => by
    linarith [TauCeti.Real.erfc_lt_two (-z)]
  have hbase := integrable_erfc_mul_erfc_neg hx
  have hint_c : ∀ c : ℝ, Integrable (fun z : ℝ =>
      |c * TauCeti.Real.erfc (x * z)| * (TauCeti.Real.erfc (-z) / 2)) volume := fun c => by
    refine (hbase.const_mul |c|).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (TauCeti.Real.erfc_pos (x * z)).le, mul_assoc]
  have ha := (analyticAt_and_hasDerivAt_integral_log (w := fun z => ρa * TauCeti.Real.erfc (x * z))
    (hw_m ρa) hp_m hp0 hp1 (hint_c ρa) (ε := 1) (by norm_num)).1
  have hb := (analyticAt_and_hasDerivAt_integral_log (w := fun z => ρb * TauCeti.Real.erfc (x * z))
    (hw_m ρb) hp_m hp0 hp1 (hint_c ρb) (ε := -1) (by norm_num)).1
  have hc_anal : AnalyticAt ℝ (fun _ : ℝ => (1 / √2 : ℝ)) 0 := analyticAt_const
  refine (hc_anal.mul (ha.add hb)).congr (Eventually.of_forall fun lam => ?_)
  dsimp only [scaledCgfQuQu]
  change (1 / √2) * ((∫ z : ℝ, ρa * TauCeti.Real.erfc (x * z) *
      Real.log (1 + (Real.exp (1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) +
    ∫ z : ℝ, ρb * TauCeti.Real.erfc (x * z) *
      Real.log (1 + (Real.exp (-1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) = _
  congr 1
  have hia := (integrable_log_erfc_mul_erfc hx lam).const_mul ρa
  have hib := (integrable_log_erfc_mul_erfc hx (-lam)).const_mul ρb
  have hrew : ∀ (a z : ℝ),
      Real.exp a + (1 - Real.exp a) / 2 * TauCeti.Real.erfc z =
        1 + (Real.exp a - 1) * (TauCeti.Real.erfc (-z) / 2) := fun a z => by
    rw [TauCeti.Real.erfc_neg]; ring
  have heq_a : (∫ z : ℝ, ρa * TauCeti.Real.erfc (x * z) *
        Real.log (1 + (Real.exp (1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) =
      ∫ z : ℝ, ρa * (Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)) :=
    integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [one_mul, hrew lam z]; ring)
  have heq_b : (∫ z : ℝ, ρb * TauCeti.Real.erfc (x * z) *
        Real.log (1 + (Real.exp (-1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) =
      ∫ z : ℝ, ρb * (Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)) :=
    integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [neg_one_mul, hrew (-lam) z]; ring)
  rw [heq_a, heq_b, ← integral_add hia hib]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)

/-- Exact symmetrized CGF coincidence: for arbitrary densities `\rho_a, \rho_b \in \mathbb{R}`, the
even part of `\mu_{\mathrm{qu},\mathrm{qu}}` equals the even part of `\mu_{\mathrm{qu},0}`
identically in `\lambda` (`Main.tex` line 142). -/
theorem cgfQuQu_evenPart_eq_cgfQuZero_evenPart {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ρa ρb : ℝ) (ht : 0 < t) (lam : ℝ) :
    (cgfQuQu D τ pe ρa ρb t lam + cgfQuQu D τ pe ρa ρb t (-lam)) / 2 =
      (cgfQuZero D τ pe ρa ρb t lam + cgfQuZero D τ pe ρa ρb t (-lam)) / 2 := by
  have heq1 := cgfQuQu_eq_cgfQuZero_of_eq_density hD hτ hpe 1 ht lam
  have hlin_qq : ∀ c1 c2 l : ℝ,
      cgfQuQu D τ pe c1 c2 t l =
        c1 * cgfQuQu D τ pe 1 0 t l + c2 * cgfQuQu D τ pe 0 1 t l := fun c1 c2 l => by
    have hx : 0 < quenchedStd D τ pe t / driftCoeff D τ pe t :=
      div_pos (quenchedStd_pos hD hτ pe ht) (driftCoeff_pos hD hτ hpe ht)
    rw [cgfQuQu_eq hD hτ hpe c1 c2 ht l, cgfQuQu_eq hD hτ hpe 1 0 ht l,
      cgfQuQu_eq hD hτ hpe 0 1 ht l]
    have hrew : ∀ z : ℝ, z * quenchedStd D τ pe t / driftCoeff D τ pe t =
        quenchedStd D τ pe t / driftCoeff D τ pe t * z := fun z => by ring
    simp_rw [hrew]
    have hia := integrable_log_erfc_mul_erfc hx l
    have hib := integrable_log_erfc_mul_erfc hx (-l)
    simp only [one_mul, zero_mul, add_zero, zero_add]
    have hsplit : ∫ z : ℝ,
        (c1 * Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) +
          c2 * Real.log (Real.exp (-l) + (1 - Real.exp (-l)) / 2 * TauCeti.Real.erfc z)) *
          TauCeti.Real.erfc (quenchedStd D τ pe t / driftCoeff D τ pe t * z) =
        c1 * (∫ z : ℝ, Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (quenchedStd D τ pe t / driftCoeff D τ pe t * z)) +
          c2 * (∫ z : ℝ, Real.log (Real.exp (-l) + (1 - Real.exp (-l)) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (quenchedStd D τ pe t / driftCoeff D τ pe t * z)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hia.const_mul c1)
        (hib.const_mul c2)]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
    rw [hsplit]; ring
  have hlin_q0 : ∀ c1 c2 l : ℝ,
      cgfQuZero D τ pe c1 c2 t l =
        c1 * cgfQuZero D τ pe 1 0 t l + c2 * cgfQuZero D τ pe 0 1 t l := fun c1 c2 l => by
    rw [cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe c1 c2 ht,
      cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe 1 0 ht,
      cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe 0 1 ht]
    dsimp only [scaledCgfQuAn]
    simp only [one_mul, zero_mul, add_zero, zero_add]
    have hia := integrableOn_log_half_erfc_Ioi l
    have hib := integrableOn_log_half_erfc_Ioi (-l)
    have hsplit : ∫ z in Ioi (0 : ℝ),
        (c1 * Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z) +
          c2 * Real.log (1 + (Real.exp (-l) - 1) / 2 * TauCeti.Real.erfc z)) =
        c1 * (∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z)) +
          c2 * (∫ z in Ioi (0 : ℝ),
            Real.log (1 + (Real.exp (-l) - 1) / 2 * TauCeti.Real.erfc z)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hia.const_mul c1) (hib.const_mul c2)]
    rw [hsplit]; ring
  have hswap_qq : ∀ l : ℝ, cgfQuQu D τ pe 0 1 t l = cgfQuQu D τ pe 1 0 t (-l) := fun l => by
    rw [cgfQuQu_eq hD hτ hpe 0 1 ht l, cgfQuQu_eq hD hτ hpe 1 0 ht (-l)]
    simp [neg_neg]
  have hswap_q0 : ∀ l : ℝ, cgfQuZero D τ pe 0 1 t l = cgfQuZero D τ pe 1 0 t (-l) := fun l => by
    rw [cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe 0 1 ht,
      cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe 1 0 ht]
    dsimp only [scaledCgfQuAn]
    simp [neg_neg]
  rw [hlin_qq 1 1 lam, hlin_q0 1 1 lam, hswap_qq lam, hswap_q0 lam] at heq1
  rw [hlin_qq ρa ρb lam, hlin_qq ρa ρb (-lam), hlin_q0 ρa ρb lam, hlin_q0 ρa ρb (-lam),
    hswap_qq lam, hswap_qq (-lam), hswap_q0 lam, hswap_q0 (-lam), neg_neg]
  linear_combination ((ρa + ρb) / 2) * heq1

/-- Independence of all even cumulants `n = 2k` from `a_t` in the `(\mathrm{qu}, \mathrm{qu})`
ensemble (`Main.tex` line 142): every even cumulant of `cgfQuQu` coincides with that of
`cgfQuZero` and scales purely with `\sigma_t`. -/
theorem nthCumulant_cgfQuQu_even_eq_cgfQuZero {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ρa ρb : ℝ) (ht : 0 < t) (k : ℕ) :
    nthCumulant (cgfQuQu D τ pe ρa ρb t) (2 * k) =
      nthCumulant (cgfQuZero D τ pe ρa ρb t) (2 * k) := by
  have hx : 0 < quenchedStd D τ pe t / driftCoeff D τ pe t :=
    div_pos (quenchedStd_pos hD hτ pe ht) (driftCoeff_pos hD hτ hpe ht)
  have hcd_qq : ContDiffAt ℝ (2 * k) (cgfQuQu D τ pe ρa ρb t) 0 := by
    rw [cgfQuQu_eq_mul_scaledCgfQuQu hD hτ hpe ρa ρb ht]
    exact contDiffAt_const.mul (analyticAt_scaledCgfQuQu_zero hx ρa ρb).contDiffAt
  have hcd_q0 : ContDiffAt ℝ (2 * k) (cgfQuZero D τ pe ρa ρb t) 0 := by
    rw [cgfQuZero_eq_mul_scaledCgfQuAn hD hτ pe ρa ρb ht]
    exact contDiffAt_const.mul (analyticAt_scaledCgfQuAn_zero ρa ρb).contDiffAt
  have heven_iter : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ (2 * k) f 0 →
      iteratedDeriv (2 * k) (fun lam => (f lam + f (-lam)) / 2) 0 = iteratedDeriv (2 * k) f 0 := by
    intro f hf
    have hf0 : ContDiffAt ℝ (2 * k) f (-0) := by simpa using hf
    have hf_neg : ContDiffAt ℝ (2 * k) (fun lam => f (-lam)) 0 :=
      hf0.comp 0 contDiff_neg.contDiffAt
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_add hf hf_neg,
      iteratedDeriv_comp_neg (2 * k) f 0]
    simp [pow_mul]
  have hfun : (fun lam => (cgfQuQu D τ pe ρa ρb t lam + cgfQuQu D τ pe ρa ρb t (-lam)) / 2) =
      fun lam => (cgfQuZero D τ pe ρa ρb t lam + cgfQuZero D τ pe ρa ρb t (-lam)) / 2 :=
    funext (cgfQuQu_evenPart_eq_cgfQuZero_evenPart hD hτ hpe ρa ρb ht)
  rw [nthCumulant_apply, nthCumulant_apply, ← heven_iter hcd_qq, hfun, heven_iter hcd_q0]

private lemma integral_erfc_mul_erfc_neg_eq {x : ℝ} (hx : 0 < x) :
    ∫ z : ℝ, TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2) =
      √(1 + x ^ 2) / (x * √π) := by
  let B : ℝ → ℝ := fun z =>
    z * TauCeti.Real.erfc (-z) * TauCeti.Real.erfc (x * z) +
      (1 / √π) * Real.exp (-z ^ 2) * TauCeti.Real.erfc (x * z) -
      (1 / (x * √π)) * Real.exp (-x ^ 2 * z ^ 2) * TauCeti.Real.erfc (-z)
  let c : ℝ := 2 / π * (x + 1 / x)
  have hB_deriv : ∀ z : ℝ, HasDerivAt B
      (TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z) -
        c * Real.exp (-(1 + x ^ 2) * z ^ 2)) z := fun z => by
    have herfc_neg : HasDerivAt (fun w : ℝ => TauCeti.Real.erfc (-w))
        (2 / √π * Real.exp (-z ^ 2)) z := by
      have h := (TauCeti.Real.hasDerivAt_erfc (-z)).comp z (hasDerivAt_neg z)
      exact h.congr_deriv (by rw [neg_sq]; ring)
    have herfc_x : HasDerivAt (fun w : ℝ => TauCeti.Real.erfc (x * w))
        (-(2 * x / √π) * Real.exp (-x ^ 2 * z ^ 2)) z := by
      have hlin : HasDerivAt (fun w : ℝ => x * w) x z := by
        simpa using (hasDerivAt_id z).const_mul x
      have h := (TauCeti.Real.hasDerivAt_erfc (x * z)).comp z hlin
      exact h.congr_deriv (by rw [show -(x * z) ^ 2 = -x ^ 2 * z ^ 2 by ring]; ring)
    have hexp1 : HasDerivAt (fun w : ℝ => Real.exp (-w ^ 2)) (-2 * z * Real.exp (-z ^ 2)) z :=
      ((hasDerivAt_pow 2 z).fun_neg).exp.congr_deriv (by ring)
    have hexpx : HasDerivAt (fun w : ℝ => Real.exp (-x ^ 2 * w ^ 2))
        (-2 * x ^ 2 * z * Real.exp (-x ^ 2 * z ^ 2)) z := by
      have hq : HasDerivAt (fun w : ℝ => -x ^ 2 * w ^ 2) (-x ^ 2 * (2 * z)) z :=
        ((hasDerivAt_pow 2 z).const_mul (-x ^ 2)).congr_deriv (by ring)
      exact hq.exp.congr_deriv (by ring)
    have hd1 := ((hasDerivAt_id z).mul herfc_neg).mul herfc_x
    have hd2 := (hexp1.const_mul (1 / √π)).mul herfc_x
    have hd3 := (hexpx.const_mul (1 / (x * √π))).mul herfc_neg
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    have hexp_prod : Real.exp (-z ^ 2) * Real.exp (-x ^ 2 * z ^ 2) =
        Real.exp (-(1 + x ^ 2) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq_pi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
    dsimp only [c]
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    calc ((1 * TauCeti.Real.erfc (-z) + z * (2 / √π * Real.exp (-z ^ 2))) *
            TauCeti.Real.erfc (x * z) +
          z * TauCeti.Real.erfc (-z) * (-(2 * x / √π) * Real.exp (-x ^ 2 * z ^ 2))) +
        (1 / √π * (-2 * z * Real.exp (-z ^ 2)) * TauCeti.Real.erfc (x * z) +
          1 / √π * Real.exp (-z ^ 2) * (-(2 * x / √π) * Real.exp (-x ^ 2 * z ^ 2))) -
        (1 / (x * √π) * (-2 * x ^ 2 * z * Real.exp (-x ^ 2 * z ^ 2)) * TauCeti.Real.erfc (-z) +
          1 / (x * √π) * Real.exp (-x ^ 2 * z ^ 2) * (2 / √π * Real.exp (-z ^ 2)))
        = TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z) -
            (2 * x / (√π * √π) + 2 / (x * (√π * √π))) *
              (Real.exp (-z ^ 2) * Real.exp (-x ^ 2 * z ^ 2)) := by
          field_simp [hx.ne', hpi_ne]; ring
      _ = TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z) -
            2 / π * (x + 1 / x) * Real.exp (-(1 + x ^ 2) * z ^ 2) := by
          rw [hsq_pi, hexp_prod]; field_simp [hx.ne', pi_pos.ne']
  have hB_atTop : Tendsto B atTop (𝓝 0) := by
    have ht1 : Tendsto (fun z : ℝ => z * TauCeti.Real.erfc (-z) * TauCeti.Real.erfc (x * z))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun z : ℝ => (2 / x) * ((x * z) * Real.exp (-(x * z))))
          atTop (𝓝 0) := by
        have hmul : Tendsto (fun z : ℝ => x * z) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hx tendsto_id
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul (2 / x)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (1 / x)] with z hz
      have hxz1 : 1 ≤ x * z := (div_le_iff₀' hx).mp hz
      have hz0 : 0 ≤ z := le_trans (by positivity) hz
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hz0 (TauCeti.Real.erfc_pos _).le)
        (TauCeti.Real.erfc_pos _).le)]
      have he1 : TauCeti.Real.erfc (-z) ≤ 2 := (TauCeti.Real.erfc_lt_two (-z)).le
      have he2 : TauCeti.Real.erfc (x * z) ≤ Real.exp (-(x * z)) :=
        (erfc_le_exp_neg_sq (by linarith)).trans (Real.exp_le_exp.mpr (by nlinarith))
      calc z * TauCeti.Real.erfc (-z) * TauCeti.Real.erfc (x * z)
          ≤ z * 2 * Real.exp (-(x * z)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 hz0) he2
              (TauCeti.Real.erfc_pos _).le (by positivity)
        _ = 2 / x * (x * z * Real.exp (-(x * z))) := by field_simp [hx.ne']
    have ht2 : Tendsto (fun z : ℝ => (1 / √π) * Real.exp (-z ^ 2) * TauCeti.Real.erfc (x * z))
        atTop (𝓝 0) := by
      have hdom2 : Tendsto (fun z : ℝ => (2 / √π) * Real.exp (-z ^ 2)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul (2 / √π)
      refine squeeze_zero_norm' ?_ hdom2
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
      calc 1 / √π * Real.exp (-z ^ 2) * TauCeti.Real.erfc (x * z)
          ≤ 1 / √π * Real.exp (-z ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (TauCeti.Real.erfc_lt_two _).le (by positivity)
        _ = 2 / √π * Real.exp (-z ^ 2) := by ring
    have ht3 : Tendsto
        (fun z : ℝ => (1 / (x * √π)) * Real.exp (-x ^ 2 * z ^ 2) * TauCeti.Real.erfc (-z))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun z : ℝ => Real.exp (-x ^ 2 * z ^ 2)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
          (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hx)
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))).congr
          fun z => by dsimp only [Function.comp_def]; rw [neg_mul]
      have hdom3 : Tendsto (fun z : ℝ => (2 / (x * √π)) * Real.exp (-x ^ 2 * z ^ 2))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hexp0.const_mul (2 / (x * √π))
      refine squeeze_zero_norm' ?_ hdom3
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
      calc 1 / (x * √π) * Real.exp (-x ^ 2 * z ^ 2) * TauCeti.Real.erfc (-z)
          ≤ 1 / (x * √π) * Real.exp (-x ^ 2 * z ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (TauCeti.Real.erfc_lt_two _).le (by positivity)
        _ = 2 / (x * √π) * Real.exp (-x ^ 2 * z ^ 2) := by ring
    simpa [B] using (ht1.add ht2).sub ht3
  have hB_atBot : Tendsto B atBot (𝓝 0) := by
    have hcomp : Tendsto (fun u : ℝ => B (-u)) atTop (𝓝 0) := by
      have ht1 : Tendsto
          (fun u : ℝ => (-u) * TauCeti.Real.erfc u * TauCeti.Real.erfc (x * (-u))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith),
          abs_of_nonneg (TauCeti.Real.erfc_pos _).le, abs_of_nonneg (TauCeti.Real.erfc_pos _).le]
        have he1 : TauCeti.Real.erfc u ≤ Real.exp (-u) :=
          (erfc_le_exp_neg_sq (by linarith)).trans (Real.exp_le_exp.mpr (by nlinarith))
        calc u * TauCeti.Real.erfc u * TauCeti.Real.erfc (x * -u)
            ≤ u * Real.exp (-u) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left he1 (by linarith))
                (TauCeti.Real.erfc_lt_two _).le (TauCeti.Real.erfc_pos _).le (by positivity)
          _ = 2 * (u * Real.exp (-u)) := by ring
      have ht2 : Tendsto
          (fun u : ℝ => (1 / √π) * Real.exp (-(-u) ^ 2) * TauCeti.Real.erfc (x * (-u)))
          atTop (𝓝 0) := by
        have hdom2 : Tendsto (fun u : ℝ => (2 / √π) * Real.exp (-u ^ 2)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul
              (2 / √π)
        refine squeeze_zero_norm' ?_ hdom2
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
        rw [neg_sq, Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
        calc 1 / √π * Real.exp (-u ^ 2) * TauCeti.Real.erfc (x * -u)
            ≤ 1 / √π * Real.exp (-u ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left (TauCeti.Real.erfc_lt_two _).le (by positivity)
          _ = 2 / √π * Real.exp (-u ^ 2) := by ring
      have ht3 : Tendsto
          (fun u : ℝ => (1 / (x * √π)) * Real.exp (-x ^ 2 * (-u) ^ 2) * TauCeti.Real.erfc u)
          atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun u : ℝ => Real.exp (-x ^ 2 * u ^ 2)) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
            (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hx)
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))).congr
            fun u => by dsimp only [Function.comp_def]; rw [neg_mul]
        have hdom3 : Tendsto (fun u : ℝ => (2 / (x * √π)) * Real.exp (-x ^ 2 * u ^ 2))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using hexp0.const_mul (2 / (x * √π))
        refine squeeze_zero_norm' ?_ hdom3
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
        rw [neg_sq, Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
        calc 1 / (x * √π) * Real.exp (-x ^ 2 * u ^ 2) * TauCeti.Real.erfc u
            ≤ 1 / (x * √π) * Real.exp (-x ^ 2 * u ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left (TauCeti.Real.erfc_lt_two _).le (by positivity)
          _ = 2 / (x * √π) * Real.exp (-x ^ 2 * u ^ 2) := by ring
      simpa [B, neg_neg] using (ht1.add ht2).sub ht3
    simpa [Function.comp_def] using hcomp.comp tendsto_neg_atBot_atTop
  have hi_prod : Integrable (fun z : ℝ => TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z))
      volume :=
    ((integrable_erfc_mul_erfc_neg hx).mul_const 2).congr (ae_of_all _ fun z => by dsimp only; ring)
  have hi_gauss : Integrable (fun z : ℝ => c * Real.exp (-(1 + x ^ 2) * z ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 + x ^ 2)).const_mul c
  have hB'_int := integral_of_hasDerivAt_of_tendsto hB_deriv (hi_prod.sub hi_gauss)
    hB_atBot hB_atTop
  rw [sub_zero, integral_sub hi_prod hi_gauss, integral_const_mul,
    integral_gaussian (1 + x ^ 2)] at hB'_int
  have hprod_val : ∫ z : ℝ, TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z) =
      2 * √(1 + x ^ 2) / (x * √π) := by
    have h1 : ∫ z : ℝ, TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z) =
        c * √(π / (1 + x ^ 2)) := by linarith
    rw [h1]
    dsimp only [c]
    rw [Real.sqrt_div pi_pos.le]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hsq1x : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1x.le
    have hsq_pi : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have h1x_ne : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    nth_rw 1 [← hsq_pi]
    field_simp [hx.ne', hpi_ne, h1x_ne]
    rw [hsq1x]
    ring
  have hdiv : (fun z : ℝ => TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)) =
      fun z : ℝ => (TauCeti.Real.erfc (x * z) * TauCeti.Real.erfc (-z)) / 2 :=
    funext fun z => by ring
  rw [hdiv, integral_div, hprod_val]
  ring

/-- Mean current `\partial_\lambda \mu_{\mathrm{an},\mathrm{an}}(0) =
(\tilde{\sigma}_t / \sqrt{2\pi})(\rho_a - \rho_b)` in the `(\mathrm{an}, \mathrm{an})` ensemble. -/
theorem deriv_cgfAnAn_zero {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ) (ht : 0 < t) :
    deriv (cgfAnAn D τ pe ρa ρb t) 0 =
      annealedStd D τ pe t / √(2 * π) * (ρa - ρb) := by
  rw [cgfAnAn_eq_mul_scaledCgfAn hD hτ pe ρa ρb ht]
  have hd1 : HasDerivAt (fun lam : ℝ => Real.exp lam - 1) 1 0 :=
    ((Real.hasDerivAt_exp 0).sub_const 1).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun lam : ℝ => Real.exp (-lam) - 1) (-1) 0 :=
    (((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).sub_const 1).congr_deriv (by simp)
  have hd : HasDerivAt (fun lam => annealedStd D τ pe t * scaledCgfAn ρa ρb lam)
      (annealedStd D τ pe t * ((ρa * 1 + ρb * (-1)) / √(2 * π))) 0 :=
    (((hd1.const_mul ρa).add (hd2.const_mul ρb)).div_const (√(2 * π))).const_mul
      (annealedStd D τ pe t)
  rw [hd.deriv]; ring

/-- Mean current `\partial_\lambda \mu_{\mathrm{qu},\mathrm{an}}(0) =
(\tilde{\sigma}_t / \sqrt{2\pi})(\rho_a - \rho_b)` in the `(\mathrm{qu}, \mathrm{an})` ensemble. -/
theorem deriv_cgfQuAn_zero {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ) (ht : 0 < t) :
    deriv (cgfQuAn D τ pe ρa ρb t) 0 =
      annealedStd D τ pe t / √(2 * π) * (ρa - ρb) := by
  have hp_m : Measurable (fun z : ℝ => TauCeti.Real.erfc z / 2) :=
    TauCeti.Real.continuous_erfc.measurable.div_const 2
  have hp0 : ∀ z : ℝ, 0 ≤ TauCeti.Real.erfc z / 2 := fun z =>
    div_nonneg (TauCeti.Real.erfc_pos z).le zero_le_two
  have hp1 : ∀ z : ℝ, TauCeti.Real.erfc z / 2 ≤ 1 := fun z => by
    linarith [TauCeti.Real.erfc_lt_two z]
  have hint_a : Integrable (fun z : ℝ => |ρa| * (TauCeti.Real.erfc z / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_erfc_Ioi.div_const 2).const_mul |ρa|
  have hint_b : Integrable (fun z : ℝ => |ρb| * (TauCeti.Real.erfc z / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_erfc_Ioi.div_const 2).const_mul |ρb|
  have hda := (analyticAt_and_hasDerivAt_integral_log (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun _ => ρa) measurable_const hp_m hp0 hp1 hint_a (ε := 1) (by norm_num)).2
  have hdb := (analyticAt_and_hasDerivAt_integral_log (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun _ => ρb) measurable_const hp_m hp0 hp1 hint_b (ε := -1) (by norm_num)).2
  have hd_sc : HasDerivAt (scaledCgfQuAn ρa ρb) ((ρa - ρb) / √(2 * π)) 0 := by
    have hsum := (hda.fun_add hdb).const_mul √2
    have hfn : (fun lam : ℝ => √2 *
        ((∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp (1 * lam) - 1) *
            (TauCeti.Real.erfc z / 2))) +
          ∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-1 * lam) - 1) *
            (TauCeti.Real.erfc z / 2)))) = scaledCgfQuAn ρa ρb := by
      ext lam
      dsimp only [scaledCgfQuAn]
      congr 1
      have heq_a : (∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp (1 * lam) - 1) *
          (TauCeti.Real.erfc z / 2))) =
          ∫ z in Ioi (0 : ℝ), ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ => by
          rw [one_mul]; congr 2; ring
      have heq_b : (∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-1 * lam) - 1) *
          (TauCeti.Real.erfc z / 2))) =
          ∫ z in Ioi (0 : ℝ), ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ => by
          rw [neg_one_mul]; congr 2; ring
      rw [heq_a, heq_b, ← integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
        ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb)]
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    have hia : ∫ z in Ioi (0 : ℝ), ρa * (TauCeti.Real.erfc z / 2) = ρa / (2 * √π) := by
      rw [integral_const_mul, integral_div, integral_Ioi_erfc]; ring
    have hib : ∫ z in Ioi (0 : ℝ), ρb * (TauCeti.Real.erfc z / 2) = ρb / (2 * √π) := by
      rw [integral_const_mul, integral_div, integral_Ioi_erfc]; ring
    rw [hia, hib, Real.sqrt_mul two_pos.le]
    have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt two_pos.le
    have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpine : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [h2ne, hpine]
    linear_combination (ρa - ρb) * hsq2
  rw [cgfQuAn_eq_mul_scaledCgfQuAn hD hτ pe ρa ρb ht,
    (hd_sc.const_mul (annealedStd D τ pe t)).deriv]
  ring

/-- Mean current `\partial_\lambda \mu_{\mathrm{qu},0}(0) =
(\sigma_t / \sqrt{2\pi})(\rho_a - \rho_b)` in the `(\mathrm{qu}, 0)` ensemble. -/
theorem deriv_cgfQuZero_zero {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ) (ht : 0 < t) :
    deriv (cgfQuZero D τ pe ρa ρb t) 0 =
      quenchedStd D τ pe t / √(2 * π) * (ρa - ρb) := by
  have heq : cgfQuZero D τ pe ρa ρb t =
      fun lam => (quenchedStd D τ pe t / annealedStd D τ pe t) * cgfQuAn D τ pe ρa ρb t lam :=
    funext (cgfQuZero_eq_rescaled_cgfQuAn hD hτ pe ρa ρb ht)
  rw [heq, deriv_const_mul_field, deriv_cgfQuAn_zero hD hτ pe ρa ρb ht]
  have hne := (annealedStd_pos hD hτ pe ht).ne'
  calc (quenchedStd D τ pe t / annealedStd D τ pe t) *
        (annealedStd D τ pe t / √(2 * π) * (ρa - ρb))
      = (quenchedStd D τ pe t / √(2 * π) * (ρa - ρb)) *
          (annealedStd D τ pe t / annealedStd D τ pe t) := by ring
    _ = quenchedStd D τ pe t / √(2 * π) * (ρa - ρb) := by rw [div_self hne, mul_one]

/-- Mean current `\partial_\lambda \mu_{\mathrm{qu},\mathrm{qu}}(0) =
(\tilde{\sigma}_t / \sqrt{2\pi})(\rho_a - \rho_b)` in the `(\mathrm{qu}, \mathrm{qu})` ensemble. -/
theorem deriv_cgfQuQu_zero {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht : 0 < t) :
    deriv (cgfQuQu D τ pe ρa ρb t) 0 =
      annealedStd D τ pe t / √(2 * π) * (ρa - ρb) := by
  set x : ℝ := quenchedStd D τ pe t / driftCoeff D τ pe t
  have hσ := quenchedStd_pos hD hτ pe ht
  have ha_pos := driftCoeff_pos hD hτ hpe ht
  have hx : 0 < x := div_pos hσ ha_pos
  have hw_m : ∀ c : ℝ, Measurable (fun z : ℝ => c * TauCeti.Real.erfc (x * z)) := fun c =>
    measurable_const.mul
      (TauCeti.Real.continuous_erfc.measurable.comp (measurable_const.mul measurable_id))
  have hp_m : Measurable (fun z : ℝ => TauCeti.Real.erfc (-z) / 2) :=
    (TauCeti.Real.continuous_erfc.measurable.comp measurable_neg).div_const 2
  have hp0 : ∀ z : ℝ, 0 ≤ TauCeti.Real.erfc (-z) / 2 := fun z =>
    div_nonneg (TauCeti.Real.erfc_pos (-z)).le zero_le_two
  have hp1 : ∀ z : ℝ, TauCeti.Real.erfc (-z) / 2 ≤ 1 := fun z => by
    linarith [TauCeti.Real.erfc_lt_two (-z)]
  have hbase := integrable_erfc_mul_erfc_neg hx
  have hint_c : ∀ c : ℝ, Integrable (fun z : ℝ =>
      |c * TauCeti.Real.erfc (x * z)| * (TauCeti.Real.erfc (-z) / 2)) volume := fun c => by
    refine (hbase.const_mul |c|).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (TauCeti.Real.erfc_pos (x * z)).le, mul_assoc]
  have hda := (analyticAt_and_hasDerivAt_integral_log (w := fun z => ρa * TauCeti.Real.erfc (x * z))
    (hw_m ρa) hp_m hp0 hp1 (hint_c ρa) (ε := 1) (by norm_num)).2
  have hdb := (analyticAt_and_hasDerivAt_integral_log (w := fun z => ρb * TauCeti.Real.erfc (x * z))
    (hw_m ρb) hp_m hp0 hp1 (hint_c ρb) (ε := -1) (by norm_num)).2
  have hd_sc : HasDerivAt (scaledCgfQuQu ρa ρb x)
      ((1 / √2) * ((ρa - ρb) * (√(1 + x ^ 2) / (x * √π)))) 0 := by
    have hsum := (hda.fun_add hdb).const_mul (1 / √2)
    have hia := (integrable_log_erfc_mul_erfc hx)
    have hrew : ∀ (a z : ℝ),
        Real.exp a + (1 - Real.exp a) / 2 * TauCeti.Real.erfc z =
          1 + (Real.exp a - 1) * (TauCeti.Real.erfc (-z) / 2) := fun a z => by
      rw [TauCeti.Real.erfc_neg]; ring
    have hfn : (fun lam : ℝ => (1 / √2) *
        ((∫ z : ℝ, ρa * TauCeti.Real.erfc (x * z) *
            Real.log (1 + (Real.exp (1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) +
          ∫ z : ℝ, ρb * TauCeti.Real.erfc (x * z) *
            Real.log (1 + (Real.exp (-1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2)))) =
        scaledCgfQuQu ρa ρb x := by
      ext lam
      dsimp only [scaledCgfQuQu]
      congr 1
      have heq_a : (∫ z : ℝ, ρa * TauCeti.Real.erfc (x * z) *
            Real.log (1 + (Real.exp (1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) =
          ∫ z : ℝ, ρa *
            (Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
              TauCeti.Real.erfc (x * z)) :=
        integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [one_mul, hrew lam z]; ring)
      have heq_b : (∫ z : ℝ, ρb * TauCeti.Real.erfc (x * z) *
            Real.log (1 + (Real.exp (-1 * lam) - 1) * (TauCeti.Real.erfc (-z) / 2))) =
          ∫ z : ℝ, ρb *
            (Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
              TauCeti.Real.erfc (x * z)) :=
        integral_congr_ae (ae_of_all _ fun z => by
          dsimp only; rw [neg_one_mul, hrew (-lam) z]; ring)
      rw [heq_a, heq_b, ← integral_add ((hia lam).const_mul ρa) ((hia (-lam)).const_mul ρb)]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    have hval_c : ∀ c : ℝ, ∫ z : ℝ, c * TauCeti.Real.erfc (x * z) *
        (TauCeti.Real.erfc (-z) / 2) = c * (√(1 + x ^ 2) / (x * √π)) := fun c => by
      have hmul : (fun z : ℝ => c * TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)) =
          fun z : ℝ => c * (TauCeti.Real.erfc (x * z) * (TauCeti.Real.erfc (-z) / 2)) :=
        funext fun z => by ring
      rw [hmul, integral_const_mul, integral_erfc_mul_erfc_neg_eq hx]
    rw [hval_c ρa, hval_c ρb]; ring
  rw [cgfQuQu_eq_mul_scaledCgfQuQu hD hτ hpe ρa ρb ht]
  change deriv (fun lam => quenchedStd D τ pe t * scaledCgfQuQu ρa ρb x lam) 0 = _
  rw [(hd_sc.const_mul (quenchedStd D τ pe t)).deriv]
  have hrad : quenchedStd D τ pe t * (√(1 + x ^ 2) / x) = annealedStd D τ pe t := by
    have h1 : 1 + x ^ 2 = (annealedStd D τ pe t / driftCoeff D τ pe t) ^ 2 := by
      dsimp only [x]
      rw [div_pow, div_pow, annealedStd_apply, quenchedStd_apply,
        Real.sq_sqrt (annealedVar_pos hD hτ pe ht).le,
        Real.sq_sqrt (quenchedVar_pos hD hτ pe ht).le, quenchedVar_apply]
      field_simp [ha_pos.ne']
      ring
    rw [h1, Real.sqrt_sq (div_pos (annealedStd_pos hD hτ pe ht) ha_pos).le]
    dsimp only [x]
    field_simp [hσ.ne', ha_pos.ne']
  rw [Real.sqrt_mul two_pos.le]
  calc quenchedStd D τ pe t * (1 / √2 * ((ρa - ρb) * (√(1 + x ^ 2) / (x * √π))))
      = (quenchedStd D τ pe t * (√(1 + x ^ 2) / x)) / (√2 * √π) * (ρa - ρb) := by
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr pi_pos).ne', hx.ne']
    _ = annealedStd D τ pe t / (√2 * √π) * (ρa - ρb) := by rw [hrad]

/-- Non-equilibrium separation `\mu_{\mathrm{qu},\mathrm{qu}} \ne \mu_{\mathrm{qu},0}` whenever
`\rho_a \ne \rho_b` and `D, \tau, \mathrm{Pe}, t > 0` (`Main.tex` line 160). -/
theorem exists_cgfQuQu_ne_cgfQuZero_of_ne_density {D τ pe ρa ρb t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρ : ρa ≠ ρb) (ht : 0 < t) :
    ∃ lam : ℝ, cgfQuQu D τ pe ρa ρb t lam ≠ cgfQuZero D τ pe ρa ρb t lam := by
  by_contra h_eq
  push Not at h_eq
  have hfn : cgfQuQu D τ pe ρa ρb t = cgfQuZero D τ pe ρa ρb t := funext h_eq
  have hd := congr_arg (fun f => deriv f 0) hfn
  rw [deriv_cgfQuQu_zero hD hτ hpe ρa ρb ht, deriv_cgfQuZero_zero hD hτ pe ρa ρb ht] at hd
  have hne_ρ : ρa - ρb ≠ 0 := sub_ne_zero.mpr hρ
  have hdiv_eq := mul_right_cancel₀ hne_ρ hd
  have hlt : quenchedStd D τ pe t / √(2 * π) < annealedStd D τ pe t / √(2 * π) :=
    div_lt_div_of_pos_right (quenchedStd_lt_annealedStd hD hτ hpe ht)
      (Real.sqrt_pos.mpr (by positivity))
  linarith

end Papers.arxiv_2608_25916
