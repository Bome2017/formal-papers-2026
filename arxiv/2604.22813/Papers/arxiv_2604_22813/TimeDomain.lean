module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   "Cyclic fractional Gaussian noise: time and frequency domain properties", arXiv:2604.22813
   (v1), https://arxiv.org/abs/2604.22813. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22813.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cyclic Fractional Gaussian Noise: Time-Domain Properties and CAF Decomposition

This module formalizes the time-domain theory of Section 3 of Hubert Woszczek and Agnieszka
Wyłomańska, *Cyclic fractional Gaussian noise: time and frequency domain properties*
(`arXiv:2604.22813v1`).

Specifically, we construct general and unit-amplitude cyclic fractional Gaussian noise (cfGn),
prove its square-integrability, zero mean, joint Gaussianity, and reduction to deterministic
amplitude modulation when either modulation weight vanishes, derive Proposition 1 decomposing the
autocovariance function `γ_Y(n, h)` into its time-independent part `γ̇(h)` and cyclic part
`γ̃(n, h)`, establish discrete second-order cyclostationarity under commensurate modulation
frequency, and define the three closed-form cyclic autocorrelation functions `R_Y^0`, `R_Y^{2ω₀}`,
and `R_Y^{-2ω₀}` together with their exact three-term harmonic expansion of `γ_Y(n, h)`.

## Main declarations

* `Papers.arxiv_2604_22813.cfgnGeneral`, `Papers.arxiv_2604_22813.cfgn`,
  `Papers.arxiv_2604_22813.cfgnGeneral_isGaussianProcess`,
  `Papers.arxiv_2604_22813.cfgn_isGaussianProcess`: general and unit-amplitude cyclic fractional
  Gaussian noise and their joint Gaussianity.
* `Papers.arxiv_2604_22813.cfgnAcvfStat`, `Papers.arxiv_2604_22813.cfgnAcvfCyc`,
  `Papers.arxiv_2604_22813.cfgnAcvf`, `Papers.arxiv_2604_22813.cfgn_covariance_eq_acvf`,
  `Papers.arxiv_2604_22813.cfgn_isCyclostationaryPeriodNat`: stationary and cyclic ACVF
  components, exact ACVF formula for cfGn, and discrete cyclostationarity when `2ω₀ T ∈ 2πℤ`.
* `Papers.arxiv_2604_22813.cfgnCafZero`, `Papers.arxiv_2604_22813.cfgnCafPos`,
  `Papers.arxiv_2604_22813.cfgnCafNeg`, `Papers.arxiv_2604_22813.cfgnAcvf_eq_caf_sum`:
  closed-form cyclic autocorrelation functions at `0`, `2ω₀`, `-2ω₀` and the exact three-term
  complex-exponential expansion of `γ_Y(n, h)`.

## Source correspondence

* `main_2.tex` (`arXiv:2604.22813v1`):
  * Section 3, Definition 5 (`\label{eq2}`, `main_2.tex:424–430`):
    `cfgnGeneral`, `cfgn`, `memLp_cfgnGeneral`, `memLp_cfgn`, `cfgnGeneral_integral_eq_zero`,
    `cfgn_integral_eq_zero`, `cfgnGeneral_isGaussianProcess`, `cfgn_isGaussianProcess`,
    `cfgnGeneral_nat_isGaussianProcess`, `cfgn_nat_isGaussianProcess`,
    `cfgnGeneral_eq_amplitudeModulatedNat_fst`, `cfgnGeneral_eq_amplitudeModulatedNat_snd`
  * Section 3, Proposition 1 (`\label{acf}`,
    `main_2.tex:431–454`): `cfgnAcvfStat`, `cfgnAcvfCyc`, `cfgnAcvf`, `cfgn_covariance_eq_acvf`,
    `cfgn_nat_covariance_eq_acvf`, `cfgn_isCyclostationaryPeriodNat`,
    `exists_cfgn_isSecondOrderCyclostationaryNat`
  * Section 3, Proposition 2 CAF formulas and harmonic expansion (`\label{cafprop}`,
    `main_2.tex:465–500`): `cfgnCafZero`, `cfgnCafPos`, `cfgnCafNeg`, `cfgnAcvfCyc_eq_caf_sum`,
    `cfgnAcvf_eq_caf_sum`

## Formalization Notes

None in Proposition 1 or the three-term exponential expansion of Proposition 2 (degeneracies of
the cyclic-frequency set when `2ω₀ ∈ πℤ` or `(H₁, σ₁, ρ) = (H₂, σ₂, 0)` are addressed in
`FrequencyDomain.lean` and `README.md#formalization-notes`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2604_22813

/-! ### 1. Definition, Gaussianity, and Amplitude-Modulation Reduction of `cfGn` -/

section CfgnProcess

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

/-- General cyclic fractional Gaussian noise
`Y(n) = a₁ cos(ω₀ n) b_{1,H}^1(n) + a₂ sin(ω₀ n) b_{2,H}^1(n)` indexed by `n : ℤ`. -/
noncomputable def cfgnGeneral (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) (n : ℤ) (ω : Ω₁ × Ω₂) : ℝ :=
  a₁ * Real.cos (ω₀ * (n : ℝ)) *
      (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1 +
    a₂ * Real.sin (ω₀ * (n : ℝ)) *
      (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2

theorem cfgnGeneral_def :
    cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ (n : ℤ) ω ↦
        a₁ * Real.cos (ω₀ * (n : ℝ)) *
            (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1 +
          a₂ * Real.sin (ω₀ * (n : ℝ)) *
            (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2 := by
  rfl

@[simp, grind =]
theorem cfgnGeneral_apply (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) (n : ℤ) (ω : Ω₁ × Ω₂) :
    cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ n ω =
      a₁ * Real.cos (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1 +
        a₂ * Real.sin (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2 := by
  rfl

/-- Unit-amplitude cyclic fractional Gaussian noise
`Y(n) = cos(ω₀ n) b_{1,H}^1(n) + sin(ω₀ n) b_{2,H}^1(n)` (`a₁ = a₂ = 1`) indexed by `n : ℤ`. -/
noncomputable def cfgn (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) (ω : Ω₁ × Ω₂) : ℝ :=
  cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 1 ω₀ n ω

theorem cfgn_def :
    cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) ω ↦
        cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 1 ω₀ n ω := by
  rfl

@[simp, grind =]
theorem cfgn_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ)
    (ω : Ω₁ × Ω₂) :
    cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n ω =
      Real.cos (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1 +
        Real.sin (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2 := by
  simp [cfgn_def]

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  decide

/-- Every marginal of `cfgnGeneral` belongs to `L²(P₁.prod P₂)`. -/
theorem memLp_cfgnGeneral (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) (n : ℤ) :
    MemLp (cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ n)
      2 (P₁.prod P₂) := by
  have h1 := memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 n
  have h2 := memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 n
  simp only [bivariateFgnCoord_def, fin2_one_ne_zero, ↓reduceIte] at h1 h2
  have heq :
      cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ n =
        (fun ω ↦ a₁ * Real.cos (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1) +
        (fun ω ↦ a₂ * Real.sin (ω₀ * (n : ℝ)) *
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2) := by
    ext ω
    simp [cfgnGeneral_apply]
  rw [heq]
  exact (h1.const_mul (a₁ * Real.cos (ω₀ * (n : ℝ)))).add
    (h2.const_mul (a₂ * Real.sin (ω₀ * (n : ℝ))))

/-- Every marginal of `cfgn` belongs to `L²(P₁.prod P₂)`. -/
theorem memLp_cfgn (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    MemLp (cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n)
      2 (P₁.prod P₂) := by
  rw [cfgn_def]
  exact memLp_cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 1 ω₀ n

/-- General cyclic fractional Gaussian noise has zero mean at every time `n : ℤ`. -/
theorem cfgnGeneral_integral_eq_zero (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) (n : ℤ) :
    ∫ ω, cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ n ω
      ∂(P₁.prod P₂) = 0 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hm1 := memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 n
  have hm2 := memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 n
  have hi1 :=
    bivariateFgnCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 n
  have hi2 :=
    bivariateFgnCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 n
  simp only [bivariateFgnCoord_def, bivariateFgnCoord_apply, fin2_one_ne_zero,
    ↓reduceIte] at hm1 hm2 hi1 hi2
  have h1 := (hm1.integrable one_le_two).const_mul (a₁ * Real.cos (ω₀ * (n : ℝ)))
  have h2 := (hm2.integrable one_le_two).const_mul (a₂ * Real.sin (ω₀ * (n : ℝ)))
  simp only [cfgnGeneral_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hi1, hi2, mul_zero, mul_zero,
    add_zero]

/-- Unit-amplitude cyclic fractional Gaussian noise has zero mean at every time `n : ℤ`. -/
theorem cfgn_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    ∫ ω, cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n ω
      ∂(P₁.prod P₂) = 0 := by
  rw [cfgn_def]
  exact cfgnGeneral_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 1 ω₀
    n

/-- General cyclic fractional Gaussian noise is a discrete-time Gaussian process on `ℤ`. -/
theorem cfgnGeneral_isGaussianProcess (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) :
    IsGaussianProcess
      (cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀)
      (P₁.prod P₂) := by
  let L : ℤ → (ℝ × ℝ) →L[ℝ] ℝ := fun n ↦
    (a₁ * Real.cos (ω₀ * (n : ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (a₂ * Real.sin (ω₀ * (n : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq :
      cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ =
        fun n ω ↦
          L n (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω) := by
    ext n ω
    simp [cfgnGeneral_apply, L]
  rw [heq]
  exact (bivariateFgn_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁
    σ₂).comp_left L

/-- Unit-amplitude cyclic fractional Gaussian noise is a discrete-time Gaussian process on `ℤ`. -/
theorem cfgn_isGaussianProcess (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) :
    IsGaussianProcess
      (cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀)
      (P₁.prod P₂) := by
  rw [cfgn_def]
  exact cfgnGeneral_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 1 ω₀

/-- Restriction of `cfgnGeneral` to nonnegative integer times `ℕ` is a Gaussian process. -/
theorem cfgnGeneral_nat_isGaussianProcess (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ : ℝ) :
    IsGaussianProcess
      (fun n : ℕ ↦
        cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ ω₀ (n : ℤ))
      (P₁.prod P₂) :=
  (cfgnGeneral_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂
    ω₀).comp_right Nat.cast

/-- Restriction of `cfgn` to nonnegative integer times `ℕ` is a Gaussian process. -/
theorem cfgn_nat_isGaussianProcess (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) :
    IsGaussianProcess
      (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ))
      (P₁.prod P₂) :=
  (cfgn_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀).comp_right
    Nat.cast

/-- When `a₂ = 0`, `cfgnGeneral` on `ℕ` reduces to deterministic cosine amplitude modulation of the
first coordinate of bivariate fractional Gaussian noise. -/
theorem cfgnGeneral_eq_amplitudeModulatedNat_fst (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₁ ω₀ : ℝ) (n : ℕ) (ω : Ω₁ × Ω₂) :
    cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ a₁ 0 ω₀ (n : ℤ) ω =
      amplitudeModulatedNat (fun m : ℕ ↦ a₁ * Real.cos (ω₀ * (m : ℝ)))
        (bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0) n ω := by
  simp [cfgnGeneral_apply, amplitudeModulatedNat_apply]

/-- When `a₁ = 0`, `cfgnGeneral` on `ℕ` reduces to deterministic sine amplitude modulation of the
second coordinate of bivariate fractional Gaussian noise. -/
theorem cfgnGeneral_eq_amplitudeModulatedNat_snd (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ a₂ ω₀ : ℝ) (n : ℕ) (ω : Ω₁ × Ω₂) :
    cfgnGeneral hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 a₂ ω₀ (n : ℤ) ω =
      amplitudeModulatedNat (fun m : ℕ ↦ a₂ * Real.sin (ω₀ * (m : ℝ)))
        (bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1) n ω := by
  simp [cfgnGeneral_apply, amplitudeModulatedNat_apply, bivariateFgnCoord_apply]

end CfgnProcess

/-! ### 2. Autocovariance Decomposition and Cyclostationarity -/

/-- Stationary (time-`n`-independent) component `γ̇(h)` of the autocovariance function of unit-scale
cyclic fractional Gaussian noise. -/
noncomputable def cfgnAcvfStat (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) : ℝ :=
  (1 / 2) *
    ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h +
        bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
        Real.cos (ω₀ * (h : ℝ)) +
      (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h -
        bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
        Real.sin (ω₀ * (h : ℝ)))

theorem cfgnAcvfStat_def :
    cfgnAcvfStat = fun kind H₁ H₂ ρ σ₁ σ₂ ω₀ (h : ℤ) ↦
      (1 / 2) *
        ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h +
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
            Real.cos (ω₀ * (h : ℝ)) +
          (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h -
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
            Real.sin (ω₀ * (h : ℝ))) := by
  rfl

@[simp, grind =]
theorem cfgnAcvfStat_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h =
      (1 / 2) *
        ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h +
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
            Real.cos (ω₀ * (h : ℝ)) +
          (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h -
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
            Real.sin (ω₀ * (h : ℝ))) := by
  rfl

/-- Evenness `γ̇(-h) = γ̇(h)` of the stationary ACVF component `cfgnAcvfStat`. -/
theorem cfgnAcvfStat_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ (-h) = cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h := by
  have h00 := bivariateFgnCovEntry_diag_neg kind H₁ H₂ ρ σ₁ σ₂ 0 h
  have h11 := bivariateFgnCovEntry_diag_neg kind H₁ H₂ ρ σ₁ σ₂ 1 h
  have h10 := (bivariateFgnCovEntry_neg_swap kind H₁ H₂ ρ σ₁ σ₂ 0 1 h).symm
  have h01 := (bivariateFgnCovEntry_neg_swap kind H₁ H₂ ρ σ₁ σ₂ 1 0 h).symm
  rw [cfgnAcvfStat_apply, cfgnAcvfStat_apply, h00, h11, h10, h01, Int.cast_neg, mul_neg,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Cyclic (time-`n`-dependent) component `γ̃(n, h)` of the autocovariance function of
unit-amplitude cyclic fractional Gaussian noise. -/
noncomputable def cfgnAcvfCyc (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ)
    (n h : ℤ) : ℝ :=
  (1 / 2) *
    ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
        bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
        Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))) +
      (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
        bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
        Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ))))

theorem cfgnAcvfCyc_def :
    cfgnAcvfCyc = fun kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n h : ℤ) ↦
      (1 / 2) *
        ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
            Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))) +
          (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
            Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) := by
  rfl

@[simp, grind =]
theorem cfgnAcvfCyc_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfCyc kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      (1 / 2) *
        ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h) *
            Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))) +
          (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h) *
            Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) := by
  rfl

/-- Total autocovariance function `γ_Y(n, h) = γ̇(h) + γ̃(n, h)` of unit-amplitude cyclic fractional
Gaussian noise. -/
noncomputable def cfgnAcvf (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ)
    (n h : ℤ) : ℝ :=
  cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h + cfgnAcvfCyc kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h

theorem cfgnAcvf_def :
    cfgnAcvf = fun kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n h : ℤ) ↦
      cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h + cfgnAcvfCyc kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h := by
  rfl

@[simp, grind =]
theorem cfgnAcvf_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h + cfgnAcvfCyc kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h := by
  rfl

section CfgnCovariance

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

/-- Exact autocovariance formula `Cov(Y(n + h), Y(n)) = γ̇(h) + γ̃(n, h)` for unit-amplitude cyclic
fractional Gaussian noise across all `H₁, H₂ ∈ (0, 1)`, `|ρ| ≤ 1`, and `n, h : ℤ`. -/
theorem cfgn_covariance_eq_acvf (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n;
        P₁.prod P₂] =
      cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  let b₁ : ℤ → Ω₁ × Ω₂ → ℝ :=
    bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0
  let b₂ : ℤ → Ω₁ × Ω₂ → ℝ :=
    bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1
  let α : ℝ := ω₀ * ((n + h : ℤ) : ℝ)
  let β : ℝ := ω₀ * (n : ℝ)
  have hm1a : MemLp (b₁ (n + h)) 2 (P₁.prod P₂) :=
    memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 (n + h)
  have hm2a : MemLp (b₂ (n + h)) 2 (P₁.prod P₂) :=
    memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 (n + h)
  have hm1b : MemLp (b₁ n) 2 (P₁.prod P₂) :=
    memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 0 n
  have hm2b : MemLp (b₂ n) 2 (P₁.prod P₂) :=
    memLp_bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 n
  have heq_a : cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n + h) =
      Real.cos α • b₁ (n + h) + Real.sin α • b₂ (n + h) := by
    ext ω
    simp [cfgn_apply, b₁, b₂, α, bivariateFgnCoord_apply]
  have heq_b : cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n =
      Real.cos β • b₁ n + Real.sin β • b₂ n := by
    ext ω
    simp [cfgn_apply, b₁, b₂, β, bivariateFgnCoord_apply]
  rw [heq_a, heq_b,
    covariance_add_left (hm1a.const_smul _) (hm2a.const_smul _)
      ((hm1b.const_smul _).add (hm2b.const_smul _)),
    covariance_add_right (hm1a.const_smul _) (hm1b.const_smul _) (hm2b.const_smul _),
    covariance_add_right (hm2a.const_smul _) (hm1b.const_smul _) (hm2b.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right, b₁, b₂,
    bivariateFgnCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      hρ σ₁ σ₂]
  have hsub : ω₀ * (h : ℝ) = α - β := by dsimp [α, β]; push_cast; ring
  have hadd : ω₀ * (2 * (n : ℝ) + (h : ℝ)) = α + β := by dsimp [α, β]; push_cast; ring
  rw [cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply, hsub, hadd,
    Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  ring

/-- Specialization of `cfgn_covariance_eq_acvf` to nonnegative integer time `n : ℕ` and lag
`h : ℤ`. -/
theorem cfgn_nat_covariance_eq_acvf (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) (n : ℕ) (h : ℤ) :
    cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ);
        P₁.prod P₂] =
      cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h :=
  cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂
    ω₀ (n : ℤ) h

/-- Whenever `T > 0` satisfies `2 ω₀ T ∈ 2πℤ`, unit-amplitude cyclic fractional Gaussian noise on
`ℕ` is second-order cyclostationary with period `T`. -/
theorem cfgn_isCyclostationaryPeriodNat (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) {T : ℕ} (hT : 0 < T)
    (hper : ∃ k : ℤ, 2 * ω₀ * (T : ℝ) = 2 * Real.pi * (k : ℝ)) :
    IsCyclostationaryPeriodNat
      (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ))
      (P₁.prod P₂) T := by
  obtain ⟨k, hk⟩ := hper
  rw [isCyclostationaryPeriodNat_iff]
  refine ⟨hT, fun n ↦ memLp_cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ),
    fun n ↦ ?_, fun m n ↦ ?_⟩
  · rw [cfgn_integral_eq_zero, cfgn_integral_eq_zero]
  · let h : ℤ := (m : ℤ) - (n : ℤ)
    have hm_eq : (m : ℤ) = (n : ℤ) + h := by dsimp [h]; ring
    have hmT_eq : ((m + T : ℕ) : ℤ) = ((n + T : ℕ) : ℤ) + h := by omega
    rw [hm_eq, hmT_eq,
      cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁
        σ₂ ω₀ (n : ℤ) h,
      cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁
        σ₂ ω₀ ((n + T : ℕ) : ℤ) h,
      cfgnAcvf_apply, cfgnAcvf_apply, cfgnAcvfCyc_apply, cfgnAcvfCyc_apply]
    have hang : ω₀ * (2 * (((n + T : ℕ) : ℤ) : ℝ) + (h : ℝ)) =
        ω₀ * (2 * ((n : ℤ) : ℝ) + (h : ℝ)) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith [hk]
    rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Whenever some positive integer `T₀ > 0` satisfies `2 ω₀ T₀ ∈ 2πℤ`, unit-amplitude cyclic
fractional Gaussian noise on `ℕ` admits a unique minimal second-order cyclostationary period. -/
theorem exists_cfgn_isSecondOrderCyclostationaryNat (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) {T₀ : ℕ} (hT₀ : 0 < T₀)
    (hper : ∃ k : ℤ, 2 * ω₀ * (T₀ : ℝ) = 2 * Real.pi * (k : ℝ)) :
    ∃! T : ℕ, IsSecondOrderCyclostationaryNat
      (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ))
      (P₁.prod P₂) T :=
  exists_isSecondOrderCyclostationaryNat_of_period
    (cfgn_isCyclostationaryPeriodNat hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      hρ σ₁ σ₂ ω₀ hT₀ hper)

end CfgnCovariance

/-! ### 3. Closed-Form Cyclic Autocorrelation Functions (`CAFs`) and Harmonic Expansion -/

/-- Closed-form zero-frequency cyclic autocorrelation function `R_Y^0(h) = γ̇(h)` (viewed in `ℂ`) of
unit-amplitude cyclic fractional Gaussian noise. -/
noncomputable def cfgnCafZero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) : ℂ :=
  (cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h : ℂ)

theorem cfgnCafZero_def :
    cfgnCafZero = fun kind H₁ H₂ ρ σ₁ σ₂ (ω₀ : ℝ) (h : ℤ) ↦
      (cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h : ℂ) := by
  rfl

@[simp, grind =]
theorem cfgnCafZero_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h = (cfgnAcvfStat kind H₁ H₂ ρ σ₁ σ₂ ω₀ h : ℂ) := by
  rfl

/-- Closed-form positive-frequency cyclic autocorrelation function
`R_Y^{2ω₀}(h) = (e^{i ω₀ h} / 4) ((γ₁₁^1(h) - γ₂₂^1(h)) - i (γ₂₁^1(h) + γ₁₂^1(h)))` of
unit-amplitude cyclic fractional Gaussian noise. -/
noncomputable def cfgnCafPos (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) : ℂ :=
  (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) *
    (((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
          bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h : ℝ) : ℂ) -
      Complex.I *
        ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
            bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h : ℝ) : ℂ))

theorem cfgnCafPos_def :
    cfgnCafPos = fun kind H₁ H₂ ρ σ₁ σ₂ (ω₀ : ℝ) (h : ℤ) ↦
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) *
        (((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
              bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h : ℝ) : ℂ) -
          Complex.I *
            ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
                bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem cfgnCafPos_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h =
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) *
        (((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
              bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h : ℝ) : ℂ) -
          Complex.I *
            ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
                bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h : ℝ) : ℂ)) := by
  rfl

/-- Closed-form negative-frequency cyclic autocorrelation function
`R_Y^{-2ω₀}(h) = conj(R_Y^{2ω₀}(h))` of unit-amplitude cyclic fractional Gaussian noise. -/
noncomputable def cfgnCafNeg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) : ℂ :=
  starRingEnd ℂ (cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h)

theorem cfgnCafNeg_def :
    cfgnCafNeg = fun kind H₁ H₂ ρ σ₁ σ₂ (ω₀ : ℝ) (h : ℤ) ↦
      starRingEnd ℂ (cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) := by
  rfl

@[simp, grind =]
theorem cfgnCafNeg_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h = starRingEnd ℂ (cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) := by
  rfl

/-- Explicit expanded formula for `R_Y^{-2ω₀}(h)`. -/
theorem cfgnCafNeg_eq (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h =
      (Complex.exp (-Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) *
        (((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
              bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h : ℝ) : ℂ) +
          Complex.I *
            ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
                bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h : ℝ) : ℂ)) := by
  rw [cfgnCafNeg_apply, cfgnCafPos_apply]
  simp only [map_mul, map_div₀, map_ofNat, map_sub, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj, neg_mul, sub_neg_eq_add]
  congr 2
  congr 1
  simp

/-- Euler exponential expansion of the cyclic ACVF component:
`(γ̃(n, h) : ℂ) = R_Y^{2ω₀}(h) e^{i 2ω₀ n} + R_Y^{-2ω₀}(h) e^{-i 2ω₀ n}` for all `n, h : ℤ`. -/
theorem cfgnAcvfCyc_eq_caf_sum (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    (cfgnAcvfCyc kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h : ℂ) =
      cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) +
        cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h *
          Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) := by
  set A : ℝ := bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h -
    bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 h
  set B : ℝ := bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
    bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h
  set θ : ℝ := ω₀ * (2 * (n : ℝ) + (h : ℝ))
  have hexp_pos :
      Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) *
        Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hexp_neg :
      Complex.exp (-Complex.I * (ω₀ : ℂ) * (h : ℂ)) *
        Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [cfgnAcvfCyc_apply, cfgnCafPos_apply, cfgnCafNeg_eq]
  change (((1 / 2) * (A * Real.cos θ + B * Real.sin θ) : ℝ) : ℂ) =
    (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) * ((A : ℂ) - Complex.I * (B : ℂ)) *
      Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) +
    (Complex.exp (-Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) * ((A : ℂ) + Complex.I * (B : ℂ)) *
      Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ))
  have h1 :
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) * ((A : ℂ) - Complex.I * (B : ℂ)) *
        Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) =
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) *
        Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ))) *
        (((A : ℂ) - Complex.I * (B : ℂ)) / 4) := by ring
  have h2 :
      (Complex.exp (-Complex.I * (ω₀ : ℂ) * (h : ℂ)) / 4) * ((A : ℂ) + Complex.I * (B : ℂ)) *
        Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) =
      (Complex.exp (-Complex.I * (ω₀ : ℂ) * (h : ℂ)) *
        Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ))) *
        (((A : ℂ) + Complex.I * (B : ℂ)) / 4) := by ring
  rw [h1, h2, hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((B : ℂ) / 2) * Complex.sin (θ : ℂ) * hI2

/-- Three-term harmonic decomposition of the cfGn autocovariance function:
`(γ_Y(n, h) : ℂ) = R_Y^0(h) + R_Y^{2ω₀}(h) e^{i 2ω₀ n} + R_Y^{-2ω₀}(h) e^{-i 2ω₀ n}`. -/
theorem cfgnAcvf_eq_caf_sum (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h : ℂ) =
      cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h +
        cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * Complex.exp (Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) +
        cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * Complex.exp (-Complex.I * (2 * ω₀ : ℂ) * (n : ℂ)) := by
  rw [cfgnAcvf_apply, Complex.ofReal_add, cfgnCafZero_apply, cfgnAcvfCyc_eq_caf_sum]
  ring

end Papers.arxiv_2604_22813
