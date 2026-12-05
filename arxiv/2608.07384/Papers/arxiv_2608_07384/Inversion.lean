module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Goldberg, Antoine Vinciguerra, "A
   Formalization of the Laplace Transform and Its Inversion in Lean 4", arXiv:2608.07384,
   https://arxiv.org/abs/2608.07384. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2608_07384.Properties

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Bromwich-Type Inversion of the Laplace Transform

Formalizes the vertical-line Bromwich inverse Laplace transform and its real-variable proof via
Fubini's theorem, the Dirichlet sinc kernel, the Dirichlet integral
(`TauCeti.Contour.tendsto_integral_sinc_atTop`), integration by parts at infinity, and dominated
convergence from arXiv:2608.07384 (Sections 2.3 and 3.5–3.7; eqs. `eq:bromwich` and
`eq:bounded-inverse`–`eq:inverse-ibp`).

## Main definitions

- `Papers.arxiv_2608_07384.imNbFromReals`: vertical-line parameterization `γ + i r`.
- `Papers.arxiv_2608_07384.inverseLaplaceKernel`: Bromwich integrand
  `i e^{(γ + ir)t} F(γ + ir)`.
- `Papers.arxiv_2608_07384.inverseLaplaceAt`, `inverseLaplaceBounded`,
  `inverseLaplaceFunction`: full, truncated, and domain-restricted Bromwich inverse transforms.
- `Papers.arxiv_2608_07384.dirichletCutoff`, `heaviside`: normalized primitive of `Real.sinc`
  and its Heaviside step limit.

## Main results

- `Papers.arxiv_2608_07384.tendsto_inverseLaplaceBounded_atTop`: convergence of symmetric
  truncated inverse integrals to `inverseLaplaceAt`.
- `Papers.arxiv_2608_07384.fubini_inverseLaplaceBounded`,
  `integral_cexp_Icc_dirichlet`, `inverseLaplaceBounded_eq_sinc`: Fubini interchange and reduction
  to the continuous sinc kernel (`IsInverseLaplaceBounded`).
- `Papers.arxiv_2608_07384.tendsto_dirichletCutoff_mul`: Heaviside cutoff limit
  `D(R x) → H(x)` as `R → +∞`.
- `Papers.arxiv_2608_07384.inverseLaplaceBounded_eq_ibp`: integration-by-parts representation
  (`IsInverseLaplaceBounded'`).
- `Papers.arxiv_2608_07384.tendsto_inverseLaplaceBounded_self`: convergence `B_T(ℒ f)(t) → f(t)`
  for `t > 0`.
- `Papers.arxiv_2608_07384.isInverseLaplace`: Bromwich inversion theorem recovering `f` on
  `S ⊆ (0, ∞)`.
-/

public section

namespace Papers.arxiv_2608_07384

open MeasureTheory Set Filter Topology

section InverseDefinitions

/-- Parameterization `γ + r i` of the vertical Bromwich line `Re s = γ`. -/
@[expose] def imNbFromReals (gamma r : ℝ) : ℂ :=
  (gamma : ℂ) + (r : ℂ) * Complex.I

/-- Bromwich inverse Laplace kernel `i e^{(γ + ir) t} F(γ + ir)`. -/
noncomputable def inverseLaplaceKernel (F : ℂ → ℂ) (t : ℝ) (gamma r : ℝ) : ℂ :=
  Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) * F (imNbFromReals gamma r)

/-- Full Bromwich inverse Laplace integral at `t` along the vertical line `Re s = γ`. -/
noncomputable def inverseLaplaceAt (F : ℂ → ℂ) (gamma t : ℝ) : ℂ :=
  (1 / (2 * Complex.I * (Real.pi : ℂ))) * ∫ r : ℝ, inverseLaplaceKernel F t gamma r

/-- Symmetric truncated Bromwich inverse integral over `[-T, T]`. -/
noncomputable def inverseLaplaceBounded (F : ℂ → ℂ) (gamma t T : ℝ) : ℂ :=
  (1 / (2 * Complex.I * (Real.pi : ℂ))) *
    ∫ r in Icc (-T) T, inverseLaplaceKernel F t gamma r

/-- Domain-restricted Bromwich inverse Laplace function on `S ⊆ ℝ`. -/
noncomputable def inverseLaplaceFunction (F : ℂ → ℂ) (gamma : ℝ) (S : Set ℝ) : S → ℂ :=
  fun (t : S) ↦ inverseLaplaceAt F gamma t.1

/-- Pointwise additivity of `inverseLaplaceKernel`. -/
theorem inverseLaplaceKernel_add (F G : ℂ → ℂ) (t gamma r : ℝ) :
    inverseLaplaceKernel (fun s ↦ F s + G s) t gamma r =
      inverseLaplaceKernel F t gamma r + inverseLaplaceKernel G t gamma r := by
  simp [inverseLaplaceKernel, mul_add]

/-- Pointwise scalar multiplication of `inverseLaplaceKernel`. -/
theorem inverseLaplaceKernel_smul (c : ℂ) (F : ℂ → ℂ) (t gamma r : ℝ) :
    inverseLaplaceKernel (fun s ↦ c • F s) t gamma r =
      c • inverseLaplaceKernel F t gamma r := by
  simp only [inverseLaplaceKernel, smul_eq_mul]
  ring

/-- Scalar linearity of `inverseLaplaceBounded`. -/
theorem inverseLaplaceBounded_smul (c : ℂ) (F : ℂ → ℂ) (gamma t T : ℝ) :
    inverseLaplaceBounded (fun s ↦ c • F s) gamma t T =
      c • inverseLaplaceBounded F gamma t T := by
  unfold inverseLaplaceBounded
  have hfun :
      (fun r ↦ inverseLaplaceKernel (fun s ↦ c • F s) t gamma r) =
        fun r ↦ c • inverseLaplaceKernel F t gamma r := by
    funext r
    exact inverseLaplaceKernel_smul c F t gamma r
  rw [hfun, integral_smul]
  simp only [smul_eq_mul]
  ring

/-- Additivity of `inverseLaplaceBounded`. -/
theorem inverseLaplaceBounded_add {F G : ℂ → ℂ} {gamma t T : ℝ}
    (hF : IntegrableOn (inverseLaplaceKernel F t gamma) (Icc (-T) T))
    (hG : IntegrableOn (inverseLaplaceKernel G t gamma) (Icc (-T) T)) :
    inverseLaplaceBounded (fun s ↦ F s + G s) gamma t T =
      inverseLaplaceBounded F gamma t T + inverseLaplaceBounded G gamma t T := by
  unfold inverseLaplaceBounded
  have hfun :
      (fun r ↦ inverseLaplaceKernel (fun s ↦ F s + G s) t gamma r) =
        fun r ↦ inverseLaplaceKernel F t gamma r + inverseLaplaceKernel G t gamma r := by
    funext r
    exact inverseLaplaceKernel_add F G t gamma r
  rw [hfun, integral_add hF hG, mul_add]

/-- Scalar linearity of `inverseLaplaceAt`. -/
theorem inverseLaplaceAt_smul (c : ℂ) (F : ℂ → ℂ) (gamma t : ℝ) :
    inverseLaplaceAt (fun s ↦ c • F s) gamma t =
      c • inverseLaplaceAt F gamma t := by
  unfold inverseLaplaceAt
  have hfun :
      (fun r ↦ inverseLaplaceKernel (fun s ↦ c • F s) t gamma r) =
        fun r ↦ c • inverseLaplaceKernel F t gamma r := by
    funext r
    exact inverseLaplaceKernel_smul c F t gamma r
  rw [hfun, integral_smul]
  simp only [smul_eq_mul]
  ring

/-- Additivity of `inverseLaplaceAt`. -/
theorem inverseLaplaceAt_add {F G : ℂ → ℂ} {gamma t : ℝ}
    (hF : Integrable (inverseLaplaceKernel F t gamma))
    (hG : Integrable (inverseLaplaceKernel G t gamma)) :
    inverseLaplaceAt (fun s ↦ F s + G s) gamma t =
      inverseLaplaceAt F gamma t + inverseLaplaceAt G gamma t := by
  unfold inverseLaplaceAt
  have hfun :
      (fun r ↦ inverseLaplaceKernel (fun s ↦ F s + G s) t gamma r) =
        fun r ↦ inverseLaplaceKernel F t gamma r + inverseLaplaceKernel G t gamma r := by
    funext r
    exact inverseLaplaceKernel_add F G t gamma r
  rw [hfun, integral_add hF hG, mul_add]

/-- `limit_inverseLaplace_bounded_eq_full`: symmetric truncated Bromwich integrals converge to
`inverseLaplaceAt` as `T → +∞` whenever the inverse kernel is integrable on `ℝ`. -/
theorem tendsto_inverseLaplaceBounded_atTop {F : ℂ → ℂ} {gamma t : ℝ}
    (hF : Integrable (inverseLaplaceKernel F t gamma)) :
    Tendsto (fun T : ℝ ↦ inverseLaplaceBounded F gamma t T) atTop
      (𝓝 (inverseLaplaceAt F gamma t)) := by
  unfold inverseLaplaceBounded inverseLaplaceAt
  refine Filter.Tendsto.const_mul _ ?_
  have hrew : ∀ T : ℝ,
      (∫ r in Icc (-T) T, inverseLaplaceKernel F t gamma r) =
        ∫ r : ℝ, (Icc (-T) T).indicator (inverseLaplaceKernel F t gamma) r :=
    fun T ↦ (integral_indicator measurableSet_Icc).symm
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ ‖inverseLaplaceKernel F t gamma r‖) ?_ ?_ hF.norm ?_
  · exact Eventually.of_forall fun T ↦ hF.aestronglyMeasurable.indicator measurableSet_Icc
  · exact Eventually.of_forall fun T ↦ Eventually.of_forall fun r ↦
      norm_indicator_le_norm_self _ r
  · refine Eventually.of_forall fun r ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |r|] with T hT
    have hmem : r ∈ Icc (-T) T := abs_le.mp hT
    exact (indicator_of_mem hmem _).symm

end InverseDefinitions

section FubiniAndSincKernel

/-- Helper: integrability of the two-variable Bromwich–Laplace integrand on
`volume.restrict (Icc (-T) T) × volume.restrict (Ici 0)`. -/
private theorem integrable_bromwich_prod {f : ℝ → ℂ} {gamma : ℝ}
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t T : ℝ) :
    Integrable
      (Function.uncurry fun r a : ℝ ↦
        Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
          (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a))
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ici (0 : ℝ)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (-T) T)) := ⟨by simp⟩
  have hf_aem : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) := by
    have hmul : AEStronglyMeasurable
        (fun a : ℝ ↦
          f a * Complex.exp (-(gamma : ℂ) * (a : ℂ)) * Complex.exp ((gamma : ℂ) * (a : ℂ)))
        (volume.restrict (Ici (0 : ℝ))) :=
      h_int.aestronglyMeasurable.mul (by fun_prop)
    refine hmul.congr (Eventually.of_forall fun a ↦ ?_)
    calc
      f a * Complex.exp (-(gamma : ℂ) * (a : ℂ)) * Complex.exp ((gamma : ℂ) * (a : ℂ))
          = f a * (Complex.exp (-(gamma : ℂ) * (a : ℂ)) * Complex.exp ((gamma : ℂ) * (a : ℂ))) := by
            ring
      _ = f a * Complex.exp (-(gamma : ℂ) * (a : ℂ) + (gamma : ℂ) * (a : ℂ)) := by
            rw [Complex.exp_add]
      _ = f a := by simp
  have haesm : AEStronglyMeasurable
      (Function.uncurry fun r a : ℝ ↦
        Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
          (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a))
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ici (0 : ℝ)))) := by
    have hcont : Continuous (fun z : ℝ × ℝ ↦
        Complex.I * Complex.exp (imNbFromReals gamma z.1 * (t : ℂ)) *
          Complex.exp (-(imNbFromReals gamma z.1) * (z.2 : ℂ))) := by
      unfold imNbFromReals
      fun_prop
    have hprod := hcont.aestronglyMeasurable.mul
      (hf_aem.comp_snd (μ := volume.restrict (Icc (-T) T)))
    refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Function.uncurry, Pi.mul_apply]
    ring
  have hdom_a : Integrable
      (fun a : ℝ ↦ Real.exp (gamma * t) * ‖f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))‖)
      (volume.restrict (Ici (0 : ℝ))) :=
    h_int.norm.const_mul (Real.exp (gamma * t))
  have hdom : Integrable
      (fun z : ℝ × ℝ ↦ Real.exp (gamma * t) * ‖f z.2 * Complex.exp (-(gamma : ℂ) * (z.2 : ℂ))‖)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ici (0 : ℝ)))) :=
    hdom_a.comp_snd (volume.restrict (Icc (-T) T))
  refine hdom.mono' haesm (Eventually.of_forall fun z ↦ ?_)
  rcases z with ⟨r, a⟩
  simp only [Function.uncurry]
  have hexp_re1 : (imNbFromReals gamma r * (t : ℂ)).re = gamma * t := by
    simp [imNbFromReals, Complex.mul_re]
  have hexp_re2 : (-(imNbFromReals gamma r) * (a : ℂ)).re = -(gamma * a) := by
    simp [imNbFromReals, Complex.mul_re]
  have hexp_re3 : (-(gamma : ℂ) * (a : ℂ)).re = -(gamma * a) := by
    simp [Complex.mul_re]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, hexp_re1, hexp_re2, hexp_re3]
  ring_nf
  exact le_rfl

/-- `Fubini_lemma`: Fubini interchange for the truncated Bromwich inverse applied to
`realLaplaceTransform f` (`eq:fubini-result`). -/
theorem fubini_inverseLaplaceBounded {f : ℝ → ℂ} {gamma : ℝ}
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t T : ℝ) :
    inverseLaplaceBounded (realLaplaceTransform f) gamma t T =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ a in Ici (0 : ℝ), f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) *
          ∫ r in Icc (-T) T, Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ)) := by
  unfold inverseLaplaceBounded
  have hinner : ∀ r : ℝ,
      inverseLaplaceKernel (realLaplaceTransform f) t gamma r =
        ∫ a in Ici (0 : ℝ), Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
          (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a) := by
    intro r
    unfold inverseLaplaceKernel
    rw [realLaplaceTransform_eq, muReal_eq, integral_const_mul]
  simp_rw [hinner]
  rw [MeasureTheory.integral_integral_swap (integrable_bromwich_prod h_int t T)]
  have hpi :
      (1 / (2 * Complex.I * (Real.pi : ℂ))) *
        (∫ a in Ici (0 : ℝ),
          ∫ r in Icc (-T) T,
            Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
              (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a)) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ a in Ici (0 : ℝ),
          ∫ r in Icc (-T) T,
            Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
              (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a) := by
    have hpullI : ∀ a : ℝ,
        (∫ r in Icc (-T) T,
          Complex.I * Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
            (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a)) =
        Complex.I *
          ∫ r in Icc (-T) T,
            Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
              (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a) := by
      intro a
      rw [← integral_const_mul]
      congr 1
      funext r
      ring
    simp_rw [hpullI]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [Complex.I_ne_zero]
  rw [hpi]
  congr 1
  congr 1
  funext a
  rw [← integral_const_mul]
  congr 1
  funext r
  have hexp :
      Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
          Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) =
        Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [imNbFromReals]
    push_cast
    ring
  calc
    Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
        (Complex.exp (-(imNbFromReals gamma r) * (a : ℂ)) * f a)
      = f a * (Complex.exp (imNbFromReals gamma r * (t : ℂ)) *
          Complex.exp (-(imNbFromReals gamma r) * (a : ℂ))) := by ring
    _ = f a * (Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ))) := by rw [hexp]
    _ = f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ)) := by ring

/-- `integral_cexp_Icc_Dirichlet`: explicit evaluation of the oscillatory Dirichlet kernel integral
on `[-T, T]` for `T ≥ 0` (`eq:complex-dirichlet`). -/
theorem integral_cexp_Icc_dirichlet {T : ℝ} (hT : 0 ≤ T) (t a : ℝ) :
    (∫ r in Icc (-T) T, Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ))) =
      if a = t then (2 * (T : ℂ))
      else (2 * Complex.sin ((T : ℂ) * ((t - a : ℝ) : ℂ))) / ((t - a : ℝ) : ℂ) := by
  have hle : -T ≤ T := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases hat : a = t
  · subst hat
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hat, ite_false]
    have hta : t - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hat)
    have htaC : ((t - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hta
    have hc : Complex.I * ((t - a : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero htaC
    have hderiv : ∀ r ∈ uIcc (-T) T,
        HasDerivAt
          (fun x : ℝ ↦
            Complex.exp (Complex.I * (x : ℂ) * ((t - a : ℝ) : ℂ)) /
              (Complex.I * ((t - a : ℝ) : ℂ)))
          (Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ))) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * ((t - a : ℝ) : ℂ))
          (Complex.I * ((t - a : ℝ) : ℂ)) r := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * ((t - a : ℝ) : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * ((t - a : ℝ) : ℂ))
      convert h2 using 1
      field_simp [hc]
    have hint : IntervalIntegrable
        (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ))) volume (-T) T :=
      Continuous.intervalIntegrable (by fun_prop) (-T) T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.sin]
    have hexp1 :
        -((T : ℂ) * ((t - a : ℝ) : ℂ)) * Complex.I =
          Complex.I * ((-T : ℝ) : ℂ) * ((t - a : ℝ) : ℂ) := by
      push_cast
      ring
    have hexp2 :
        (T : ℂ) * ((t - a : ℝ) : ℂ) * Complex.I =
          Complex.I * (T : ℂ) * ((t - a : ℝ) : ℂ) := by
      ring
    rw [hexp1, hexp2]
    field_simp [Complex.I_ne_zero, htaC]
    rw [Complex.I_sq]
    ring

/-- Continuous `Real.sinc` form of the Dirichlet kernel integral on `[-T, T]` for `T ≥ 0`. -/
theorem integral_cexp_Icc_eq_sinc {T : ℝ} (hT : 0 ≤ T) (t a : ℝ) :
    (∫ r in Icc (-T) T, Complex.exp (Complex.I * (r : ℂ) * ((t - a : ℝ) : ℂ))) =
      ((2 * T * Real.sinc (T * (t - a)) : ℝ) : ℂ) := by
  rw [integral_cexp_Icc_dirichlet hT t a]
  by_cases hat : a = t
  · subst hat
    simp only [ite_true, sub_self, mul_zero, Real.sinc_zero, mul_one]
    push_cast
    ring
  · simp only [hat, ite_false]
    by_cases hT0 : T = 0
    · subst hT0
      simp
    · have hne : T * (t - a) ≠ 0 := mul_ne_zero hT0 (sub_ne_zero.mpr (Ne.symm hat))
      rw [Real.sinc_of_ne_zero hne]
      have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0
      have htaC : ((t - a : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hat))
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hTC, htaC]

/-- `IsInverseLaplaceBounded`: representation of the truncated Bromwich inverse applied to
`realLaplaceTransform f` as the continuous sinc convolution integral (`eq:sinc-kernel`). -/
theorem inverseLaplaceBounded_eq_sinc {f : ℝ → ℂ} {gamma : ℝ}
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    inverseLaplaceBounded (realLaplaceTransform f) gamma t T =
      ∫ a in Ioi (0 : ℝ),
        f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) *
          (((T / Real.pi) * Real.sinc (T * (t - a)) : ℝ) : ℂ) := by
  rw [fubini_inverseLaplaceBounded h_int t T]
  have hrestrict : volume.restrict (Ici (0 : ℝ)) = volume.restrict (Ioi (0 : ℝ)) :=
    (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm
  rw [hrestrict, ← integral_const_mul]
  congr 1
  funext a
  rw [integral_cexp_Icc_eq_sinc hT t a]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

end FubiniAndSincKernel

section DirichletCutoff

/-- Normalized primitive of the sinc function (`eq:dirichlet-cutoff`):
`D(x) = 1/2 + (1/π) ∫_0^x sinc(u) du`. -/
noncomputable def dirichletCutoff (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / Real.pi) * ∫ u in (0 : ℝ)..x, Real.sinc u

/-- Symmetric Heaviside step function (`eq:heaviside-limit`). -/
@[expose] noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then (1 / 2 : ℝ) else 0

/-- Derivative of `dirichletCutoff`: `D'(x) = sinc(x) / π`. -/
theorem hasDerivAt_dirichletCutoff (x : ℝ) :
    HasDerivAt dirichletCutoff (Real.sinc x / Real.pi) x := by
  have hint : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.sinc s) (Real.sinc x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.continuous_sinc.intervalIntegrable 0 x)
      (Real.continuous_sinc.stronglyMeasurableAtFilter volume (𝓝 x))
      Real.continuous_sinc.continuousAt
  have hmul : HasDerivAt dirichletCutoff ((1 / Real.pi) * Real.sinc x) x :=
    (hint.const_mul (1 / Real.pi)).const_add (1 / 2 : ℝ)
  convert hmul using 1
  ring

/-- Derivative of the rescaled Dirichlet cutoff `a ↦ D(T (a - t))`:
`(d/da) D(T(a - t)) = (T / π) sinc(T(t - a))`. -/
theorem hasDerivAt_dirichletCutoff_scaled (T t a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ dirichletCutoff (T * (x - t)))
      ((T / Real.pi) * Real.sinc (T * (t - a))) a := by
  have hlin : HasDerivAt (fun x : ℝ ↦ T * (x - t)) T a := by
    simpa using ((hasDerivAt_id a).sub_const t).const_mul T
  have hcomp := (hasDerivAt_dirichletCutoff (T * (a - t))).comp a hlin
  have hneg : T * (t - a) = -(T * (a - t)) := by ring
  simpa [Function.comp_def, hneg, Real.sinc_neg, div_mul_eq_mul_div, mul_comm, mul_div_assoc]
    using hcomp

/-- Global boundedness of `dirichletCutoff` on `ℝ`, via `Real.exists_norm_integral_sinc_le`. -/
theorem exists_abs_dirichletCutoff_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |dirichletCutoff x| ≤ M := by
  obtain ⟨M₀, hM₀, hbound⟩ := Real.exists_norm_integral_sinc_le
  refine ⟨(1 / 2 : ℝ) + (1 / Real.pi) * M₀, by positivity, fun x ↦ ?_⟩
  unfold dirichletCutoff
  calc
    |(1 / 2 : ℝ) + (1 / Real.pi) * ∫ u in (0 : ℝ)..x, Real.sinc u|
        ≤ |(1 / 2 : ℝ)| + |(1 / Real.pi) * ∫ u in (0 : ℝ)..x, Real.sinc u| := abs_add_le _ _
    _ = (1 / 2 : ℝ) + (1 / Real.pi) * ‖∫ u in (0 : ℝ)..x, Real.sinc u‖ := by
          rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos),
            Real.norm_eq_abs]
    _ ≤ (1 / 2 : ℝ) + (1 / Real.pi) * M₀ := by
          gcongr
          exact hbound x

/-- Limit of `dirichletCutoff` at `+∞` is `1`, via `TauCeti.Contour.tendsto_integral_sinc_atTop`. -/
theorem tendsto_dirichletCutoff_atTop :
    Tendsto dirichletCutoff atTop (𝓝 1) := by
  have h := (TauCeti.Contour.tendsto_integral_sinc_atTop.const_mul (1 / Real.pi)).const_add
    (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) + (1 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hval] at h
  exact h

/-- Odd symmetry of the sinc integral: `∫_0^{-x} sinc(u) du = -∫_0^x sinc(u) du`. -/
private theorem integral_sinc_neg (x : ℝ) :
    (∫ u in (0 : ℝ)..(-x), Real.sinc u) = -∫ u in (0 : ℝ)..x, Real.sinc u := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) (f := Real.sinc)
  simp only [Real.sinc_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm (-x) (0 : ℝ), ← h]

/-- Limit of `dirichletCutoff` at `-∞` is `0`. -/
theorem tendsto_dirichletCutoff_atBot :
    Tendsto dirichletCutoff atBot (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ ∫ u in (0 : ℝ)..(-x), Real.sinc u) atBot
      (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp tendsto_neg_atBot_atTop
  have hint : Tendsto (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.sinc u) atBot
      (𝓝 (-(Real.pi / 2))) := by
    have h1 := hneg.neg
    refine h1.congr fun x ↦ ?_
    rw [integral_sinc_neg, neg_neg]
  have h := (hint.const_mul (1 / Real.pi)).const_add (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) + (1 / Real.pi) * (-(Real.pi / 2)) = 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hval] at h
  exact h

/-- Heaviside limit (`eq:heaviside-limit`): `D(R x) → H(x)` as `R → +∞`. -/
theorem tendsto_dirichletCutoff_mul (x : ℝ) :
    Tendsto (fun R : ℝ ↦ dirichletCutoff (R * x)) atTop (𝓝 (heaviside x)) := by
  unfold heaviside
  by_cases hpos : 0 < x
  · simp only [hpos, ite_true]
    exact tendsto_dirichletCutoff_atTop.comp (Filter.Tendsto.atTop_mul_const hpos tendsto_id)
  · simp only [hpos, ite_false]
    by_cases hzero : x = 0
    · subst hzero
      simp only [ite_true, mul_zero]
      have h0 : dirichletCutoff 0 = (1 / 2 : ℝ) := by
        simp [dirichletCutoff]
      rw [h0]
      exact tendsto_const_nhds
    · simp only [hzero, ite_false]
      have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
      exact tendsto_dirichletCutoff_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg hneg tendsto_id)

end DirichletCutoff

section InversionProof

/-- Helper: explicit derivative of the weighted function `u(a) = f(a) e^{-γ(a - t)}`. -/
private theorem hasDerivAt_weighted {f : ℝ → ℂ} {gamma t a : ℝ}
    (hf : DifferentiableAt ℝ f a) :
    HasDerivAt (fun x : ℝ ↦ f x * Complex.exp (-(gamma : ℂ) * ((x - t : ℝ) : ℂ)))
      ((deriv f a - (gamma : ℂ) * f a) *
        Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))) a := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(gamma : ℂ) * ((x - t : ℝ) : ℂ)) (-(gamma : ℂ)) a := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x - t : ℝ) : ℂ)) 1 a := by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - t) 1 a := (hasDerivAt_id a).sub_const t
      simpa [Function.comp_def] using (Complex.ofRealCLM.hasDerivAt (x := a - t)).scomp a hsub
    simpa using h1.const_mul (-(gamma : ℂ))
  have hexp := hlin.cexp
  have hprod := hf.hasDerivAt.mul hexp
  convert hprod using 1
  ring

/-- Helper: integrability of the weighted function `u(a) = f(a) e^{-γ(a - t)}` on `(0, ∞)`. -/
private theorem integrableOn_weighted {f : ℝ → ℂ} {gamma : ℝ}
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t : ℝ) :
    IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))) (Ioi 0) := by
  have hioi : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ioi 0) :=
    h_int.mono_set Ioi_subset_Ici_self
  have hmul : IntegrableOn
      (fun a : ℝ ↦ Complex.exp ((gamma : ℂ) * (t : ℂ)) *
        (f a * Complex.exp (-(gamma : ℂ) * (a : ℂ)))) (Ioi 0) :=
    hioi.const_mul (Complex.exp ((gamma : ℂ) * (t : ℂ)))
  refine hmul.congr_fun (fun a _ ↦ ?_) measurableSet_Ioi
  calc
    Complex.exp ((gamma : ℂ) * (t : ℂ)) * (f a * Complex.exp (-(gamma : ℂ) * (a : ℂ)))
        = f a * (Complex.exp ((gamma : ℂ) * (t : ℂ)) * Complex.exp (-(gamma : ℂ) * (a : ℂ))) := by
          ring
    _ = f a * Complex.exp ((gamma : ℂ) * (t : ℂ) + -(gamma : ℂ) * (a : ℂ)) := by
          rw [Complex.exp_add]
    _ = f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ)) := by
          congr 2
          push_cast
          ring

/-- Helper: integrability of `u'(a)` on `(0, ∞)` when `f(a) e^{-γa}` and `f'(a) e^{-γa}` are
integrable on `[0, ∞)`. -/
private theorem integrableOn_deriv_weighted {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t : ℝ) :
    IntegrableOn
      (deriv fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))) (Ioi 0) := by
  have h1 := integrableOn_weighted h_diff_int t
  have h2 : IntegrableOn
      (fun a : ℝ ↦ (gamma : ℂ) * (f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))))
      (Ioi 0) :=
    (integrableOn_weighted h_int t).const_mul (gamma : ℂ)
  refine (h1.sub h2).congr_fun (fun a ha ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [(hasDerivAt_weighted (h_diff a ha.le)).deriv]
  ring

/-- Decay at `+∞` of the weighted function `u(a) = f(a) e^{-γ(a - t)}` from integrability of
`u` and `u'` on `(0, ∞)`. -/
theorem tendsto_weighted_zero_atTop {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t : ℝ) :
    Tendsto (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))) atTop (𝓝 0) := by
  refine MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun a ha ↦ (hasDerivAt_weighted (h_diff a ha.le)).differentiableAt.hasDerivAt)
    (integrableOn_deriv_weighted h_diff h_int h_diff_int t)
    (integrableOn_weighted h_int t)

/-- `IsInverseLaplaceBounded'`: integration-by-parts representation of the truncated Bromwich
inverse (`eq:inverse-ibp`). -/
theorem inverseLaplaceBounded_eq_ibp {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    inverseLaplaceBounded (realLaplaceTransform f) gamma t T =
      -f 0 * Complex.exp ((gamma : ℂ) * (t : ℂ)) * (dirichletCutoff (-T * t) : ℂ)
        - ∫ a in Ioi (0 : ℝ),
            deriv (fun x : ℝ ↦ f x * Complex.exp (-(gamma : ℂ) * ((x - t : ℝ) : ℂ))) a *
              (dirichletCutoff (T * (a - t)) : ℂ) := by
  rw [inverseLaplaceBounded_eq_sinc h_int t hT]
  let u : ℝ → ℂ := fun a ↦ f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))
  let v : ℝ → ℂ := fun a ↦ (dirichletCutoff (T * (a - t)) : ℂ)
  let v' : ℝ → ℂ := fun a ↦ (((T / Real.pi) * Real.sinc (T * (t - a)) : ℝ) : ℂ)
  have hv_deriv : ∀ a : ℝ, HasDerivAt v (v' a) a := fun a ↦ by
    simpa [v, v', Function.comp_def, Complex.real_smul] using
      (Complex.ofRealCLM.hasDerivAt (x := dirichletCutoff (T * (a - t)))).scomp a
        (hasDerivAt_dirichletCutoff_scaled T t a)
  have hu_deriv : ∀ a ∈ Ici (0 : ℝ), HasDerivAt u (deriv u a) a :=
    fun a ha ↦ (hasDerivAt_weighted (h_diff a ha)).differentiableAt.hasDerivAt
  have huv_deriv : ∀ a ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ u x * v x)
      (deriv u a * v a + u a * v' a) a :=
    fun a ha ↦ (hu_deriv a ha).mul (hv_deriv a)
  obtain ⟨M, hM, hD_bound⟩ := exists_abs_dirichletCutoff_le
  have hu_int : IntegrableOn u (Ioi 0) := integrableOn_weighted h_int t
  have hu'_int : IntegrableOn (deriv u) (Ioi 0) :=
    integrableOn_deriv_weighted h_diff h_int h_diff_int t
  have hu'_v_int : IntegrableOn (fun a ↦ deriv u a * v a) (Ioi 0) := by
    have hv_cont : Continuous v := by
      have hDc : Continuous dirichletCutoff :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_dirichletCutoff x).continuousAt
      exact Complex.continuous_ofReal.comp (hDc.comp (by fun_prop))
    refine (hu'_int.norm.const_mul M).mono'
      (hu'_int.aestronglyMeasurable.mul hv_cont.aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD_bound (T * (a - t))) (norm_nonneg (deriv u a))
  have hu_v'_int : IntegrableOn (fun a ↦ u a * v' a) (Ioi 0) := by
    have hv'_cont : Continuous v' := by
      unfold v'
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop)))
    refine (hu_int.norm.const_mul (T / Real.pi)).mono'
      (hu_int.aestronglyMeasurable.mul hv'_cont.aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg hT Real.pi_pos.le), mul_comm]
    calc
      T / Real.pi * |Real.sinc (T * (t - a))| * ‖u a‖
          ≤ T / Real.pi * 1 * ‖u a‖ := by
            gcongr
            exact Real.abs_sinc_le_one _
      _ = T / Real.pi * ‖u a‖ := by ring
  have huv_lim : Tendsto (fun a ↦ u a * v a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hu0 : Tendsto (fun a ↦ ‖u a‖ * M) atTop (𝓝 0) := by
      have h := (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_weighted_zero_atTop h_diff h_int h_diff_int t)).mul_const M
      rw [zero_mul] at h
      exact h
    refine squeeze_zero (fun a ↦ norm_nonneg _) (fun a ↦ ?_) hu0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD_bound (T * (a - t))) (norm_nonneg (u a))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    huv_deriv (hu'_v_int.add hu_v'_int) huv_lim
  rw [integral_add hu'_v_int hu_v'_int] at hftc
  have hu0_val : u 0 = f 0 * Complex.exp ((gamma : ℂ) * (t : ℂ)) := by
    simp only [u, zero_sub, Complex.ofReal_neg]
    congr 2
    ring
  have hv0_val : v 0 = (dirichletCutoff (-T * t) : ℂ) := by
    simp only [v]
    congr 2
    ring
  rw [hu0_val, hv0_val] at hftc
  linear_combination hftc

/-- `Tendsto_Dirichlet_Integral_times_const`: the boundary term at `a = 0` vanishes as `T → +∞`
for every `t > 0`. -/
theorem tendsto_dirichletCutoff_endpoint (f : ℝ → ℂ) (gamma : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun T : ℝ ↦
        -f 0 * Complex.exp ((gamma : ℂ) * (t : ℂ)) * (dirichletCutoff (-T * t) : ℂ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ dirichletCutoff (T * (-t))) atTop (𝓝 (heaviside (-t))) :=
    tendsto_dirichletCutoff_mul (-t)
  have hH : heaviside (-t) = 0 := by
    have hlt : -t < 0 := neg_lt_zero.mpr ht
    simp [heaviside, not_lt.mpr hlt.le, hlt.ne]
  rw [hH] at h1
  have h1' : Tendsto (fun T : ℝ ↦ dirichletCutoff (-T * t)) atTop (𝓝 0) := by
    refine h1.congr fun T ↦ ?_
    congr 1
    ring
  have hC : Tendsto (fun T : ℝ ↦ (dirichletCutoff (-T * t) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1'
  simpa using hC.const_mul (-f 0 * Complex.exp ((gamma : ℂ) * (t : ℂ)))

/-- `Tendsto_Dirichlet_Integral`: dominated-convergence limit of the Dirichlet-cutoff integral
against `u'(a)` equals `-f(t)` for every `t > 0`. -/
theorem tendsto_dirichletCutoff_integral {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun T : ℝ ↦
        ∫ a in Ioi (0 : ℝ),
          deriv (fun x : ℝ ↦ f x * Complex.exp (-(gamma : ℂ) * ((x - t : ℝ) : ℂ))) a *
            (dirichletCutoff (T * (a - t)) : ℂ))
      atTop (𝓝 (-f t)) := by
  let u : ℝ → ℂ := fun a ↦ f a * Complex.exp (-(gamma : ℂ) * ((a - t : ℝ) : ℂ))
  have hu'_int : IntegrableOn (deriv u) (Ioi 0) :=
    integrableOn_deriv_weighted h_diff h_int h_diff_int t
  obtain ⟨M, hM, hD_bound⟩ := exists_abs_dirichletCutoff_le
  have hDc : Continuous dirichletCutoff :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_dirichletCutoff x).continuousAt
  have hlim_int :
      Tendsto
        (fun T : ℝ ↦ ∫ a in Ioi (0 : ℝ), deriv u a * (dirichletCutoff (T * (a - t)) : ℂ))
        atTop (𝓝 (∫ a in Ioi (0 : ℝ), (Ioi t).indicator (deriv u) a)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a ↦ M * ‖deriv u a‖) ?_ ?_ (hu'_int.norm.const_mul M) ?_
    · refine Eventually.of_forall fun T ↦ ?_
      have hcont : Continuous (fun a : ℝ ↦ (dirichletCutoff (T * (a - t)) : ℂ)) :=
        Complex.continuous_ofReal.comp (hDc.comp (by fun_prop))
      exact hu'_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun a ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD_bound (T * (a - t))) (norm_nonneg (deriv u a))
    · have hne : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), a ≠ t := by
        rw [ae_iff]
        have hsing : ({a : ℝ | ¬a ≠ t} : Set ℝ) = {t} := by
          ext a
          simp
        rw [hsing, Measure.restrict_apply (measurableSet_singleton t)]
        exact measure_mono_null inter_subset_left (measure_singleton t)
      filter_upwards [hne] with a hat
      have h1 : Tendsto (fun T : ℝ ↦ (dirichletCutoff (T * (a - t)) : ℂ)) atTop
          (𝓝 (heaviside (a - t) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_dirichletCutoff_mul (a - t))
      have h2 := h1.const_mul (deriv u a)
      have hval : deriv u a * (heaviside (a - t) : ℂ) = (Ioi t).indicator (deriv u) a := by
        by_cases hgt : t < a
        · have hpos : 0 < a - t := sub_pos.mpr hgt
          have hmem : a ∈ Ioi t := hgt
          simp [heaviside, hpos, indicator_of_mem hmem]
        · have hnotpos : ¬0 < a - t := fun h ↦ hgt (sub_pos.mp h)
          have hne0 : a - t ≠ 0 := sub_ne_zero.mpr hat
          have hnotmem : a ∉ Ioi t := hgt
          simp [heaviside, hnotpos, hne0, indicator_of_notMem hnotmem]
      rw [hval] at h2
      exact h2
  have hind_eq : (∫ a in Ioi (0 : ℝ), (Ioi t).indicator (deriv u) a) = -f t := by
    rw [setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioi (0 : ℝ) ∩ Ioi t = Ioi t := by
      ext a
      simp only [mem_inter_iff, mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans ht h, h⟩⟩
    rw [hinter]
    have hu'_int_t : IntegrableOn (deriv u) (Ioi t) :=
      hu'_int.mono_set (Ioi_subset_Ioi ht.le)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun a ha ↦ (hasDerivAt_weighted (h_diff a (le_trans ht.le ha))).differentiableAt.hasDerivAt)
      hu'_int_t
      (tendsto_weighted_zero_atTop h_diff h_int h_diff_int t)
    simpa [u] using hftc
  rw [hind_eq] at hlim_int
  exact hlim_int

/-- Pointwise convergence of the truncated Bromwich inverse `B_T(ℒ f)(t) → f(t)` as `T → +∞` for
every `t > 0`. -/
theorem tendsto_inverseLaplaceBounded_self {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T : ℝ ↦ inverseLaplaceBounded (realLaplaceTransform f) gamma t T) atTop
      (𝓝 (f t)) := by
  have h1 := tendsto_dirichletCutoff_endpoint f gamma ht
  have h2 := tendsto_dirichletCutoff_integral h_diff h_int h_diff_int ht
  have hsub : Tendsto
      (fun T : ℝ ↦
        -f 0 * Complex.exp ((gamma : ℂ) * (t : ℂ)) * (dirichletCutoff (-T * t) : ℂ)
          - ∫ a in Ioi (0 : ℝ),
              deriv (fun x : ℝ ↦ f x * Complex.exp (-(gamma : ℂ) * ((x - t : ℝ) : ℂ))) a *
                (dirichletCutoff (T * (a - t)) : ℂ))
      atTop (𝓝 (0 - (-f t))) :=
    h1.sub h2
  rw [zero_sub, neg_neg] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (inverseLaplaceBounded_eq_ibp h_diff h_int h_diff_int t hT).symm

/-- Pointwise Bromwich inversion theorem: for `t > 0`, `inverseLaplaceAt (realLaplaceTransform f)
gamma t = f t`. -/
theorem isInverseLaplace_at {f : ℝ → ℂ} {gamma : ℝ}
    (h_diff : ∀ a ∈ Ici (0 : ℝ), DifferentiableAt ℝ f a)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    {t : ℝ} (ht : 0 < t)
    (h_inv : Integrable (inverseLaplaceKernel (realLaplaceTransform f) t gamma)) :
    inverseLaplaceAt (realLaplaceTransform f) gamma t = f t :=
  tendsto_nhds_unique
    (tendsto_inverseLaplaceBounded_atTop h_inv)
    (tendsto_inverseLaplaceBounded_self h_diff h_int h_diff_int ht)

/-- `IsInverseLaplace`: Bromwich inversion theorem recovering `f` at every point of a positive
set `S ⊆ (0, ∞)` (Section 3.7 of arXiv:2608.07384). -/
theorem isInverseLaplace (f : ℝ → ℂ) (gamma : ℝ) (S : Set ℝ)
    (hS : ∀ x ∈ S, 0 < x)
    (h_diff : Differentiable ℝ f)
    (h_int : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_diff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-(gamma : ℂ) * (a : ℂ))) (Ici 0))
    (h_inv : ∀ t ∈ S, Integrable (inverseLaplaceKernel (realLaplaceTransform f) t gamma)) :
    ∀ t : S, inverseLaplaceFunction (realLaplaceTransform f) gamma S t = f t :=
  fun t ↦ isInverseLaplace_at (fun a _ ↦ h_diff a) h_int h_diff_int (hS t.1 t.2) (h_inv t.1 t.2)

/-- Non-degenerate joint-hypothesis witness for `isInverseLaplace`: `f(t) = t e^{-t}` with
abscissa `γ = 0` on `S = (0, ∞)`, whose Laplace transform is `(1 + s)^{-2}`. -/
theorem isInverseLaplace_witness_t_mul_exp_neg :
    ∀ t : Ioi (0 : ℝ),
      inverseLaplaceFunction
          (realLaplaceTransform (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-(x : ℂ)))) 0 (Ioi 0) t =
        (t.1 : ℂ) * Complex.exp (-(t.1 : ℂ)) := by
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (-(x : ℂ))
  have hdiff : Differentiable ℝ f := by
    unfold f
    fun_prop
  have hderiv : deriv f = fun x : ℝ ↦ (1 - (x : ℂ)) * Complex.exp (-(x : ℂ)) := by
    funext x
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(x : ℂ))) x := by
      have hneg : HasDerivAt (fun u : ℝ ↦ -(u : ℂ)) (-1) x := h1.neg
      simpa using hneg.cexp
    have hprod := h1.mul h2
    have heq : (1 : ℂ) * Complex.exp (-(x : ℂ)) + (x : ℂ) * -Complex.exp (-(x : ℂ)) =
        (1 - (x : ℂ)) * Complex.exp (-(x : ℂ)) := by ring
    rw [heq] at hprod
    exact hprod.deriv
  have hint_ioi : IntegrableOn f (Ioi 0) := by
    have h := integrableOn_pow_mul_cexp_Ioi 1 (s := 1) (by norm_num)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [f]
  have hint : IntegrableOn (fun a : ℝ ↦ f a * Complex.exp (-((0 : ℝ) : ℂ) * (a : ℂ))) (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    simpa [IntegrableOn] using hint_ioi
  have hdiff_int :
      IntegrableOn (fun a : ℝ ↦ deriv f a * Complex.exp (-((0 : ℝ) : ℂ) * (a : ℂ))) (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici, hderiv]
    have h0 := integrableOn_pow_mul_cexp_Ioi 0 (s := 1) (by norm_num)
    have h1 := integrableOn_pow_mul_cexp_Ioi 1 (s := 1) (by norm_num)
    refine (h0.sub h1).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
      pow_zero, one_mul, pow_one, neg_one_mul]
    ring
  have hL : ∀ r : ℝ,
      realLaplaceTransform f (imNbFromReals 0 r) = 1 / (1 + (r : ℂ) * Complex.I) ^ 2 := by
    intro r
    rw [realLaplaceTransform_eq_laplaceTransform]
    have hrew : f = fun x : ℝ ↦ Complex.exp ((-1 : ℂ) * (x : ℂ)) * ((x : ℂ) ^ 1) := by
      funext x
      simp only [f, neg_one_mul, pow_one]
      ring
    rw [hrew, laplaceTransform_exp_mul]
    have hre : 0 < (imNbFromReals 0 r - (-1 : ℂ)).re := by
      simp [imNbFromReals]
    rw [laplaceTransform_pow 1 hre]
    have hsub : imNbFromReals 0 r - (-1 : ℂ) = 1 + (r : ℂ) * Complex.I := by
      simp only [imNbFromReals, Complex.ofReal_zero, zero_add]
      ring
    rw [hsub]
    norm_num
  have hinv : ∀ t ∈ Ioi (0 : ℝ),
      Integrable (inverseLaplaceKernel (realLaplaceTransform f) t 0) := by
    intro t _
    have hrew : inverseLaplaceKernel (realLaplaceTransform f) t 0 =
        fun r : ℝ ↦ Complex.I * Complex.exp (imNbFromReals 0 r * (t : ℂ)) *
          (1 / (1 + (r : ℂ) * Complex.I) ^ 2) := by
      funext r
      unfold inverseLaplaceKernel
      rw [hL r]
    rw [hrew]
    have hne : ∀ r : ℝ, (1 : ℂ) + (r : ℂ) * Complex.I ≠ 0 := by
      intro r h
      have hre : ((1 : ℂ) + (r : ℂ) * Complex.I).re = 1 := by simp
      rw [h, Complex.zero_re] at hre
      norm_num at hre
    have hcont : Continuous
        (fun r : ℝ ↦ Complex.I * Complex.exp (imNbFromReals 0 r * (t : ℂ)) *
          (1 / (1 + (r : ℂ) * Complex.I) ^ 2)) := by
      unfold imNbFromReals
      refine Continuous.mul (by fun_prop) (continuous_const.div ?_ fun r ↦ pow_ne_zero 2 (hne r))
      fun_prop
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun r ↦ ?_)
    have hexp_re : (imNbFromReals 0 r * (t : ℂ)).re = 0 := by
      simp [imNbFromReals, Complex.mul_re]
    have hnorm_sq : ‖(1 : ℂ) + (r : ℂ) * Complex.I‖ ^ 2 = 1 + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, hexp_re, Real.exp_zero,
      one_mul, norm_div, norm_one, norm_pow, hnorm_sq, one_div]
  exact isInverseLaplace f 0 (Ioi 0) (fun _ hx ↦ hx) hdiff hint hdiff_int hinv

end InversionProof

end Papers.arxiv_2608_07384
