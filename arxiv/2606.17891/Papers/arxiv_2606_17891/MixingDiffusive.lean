module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Colocalisation Metrics in Diffusive Sublimits A and B

This module derives the Beta-distribution moment representations, closed-form colocalisation
means and variances, strict bounds and diffusivity monotonicity, optimal sensitivity curves,
and large-`κ` / extreme-`ν` asymptotics in the diffusive-front Sublimits A and B for
*A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`).

## Main declarations

- `alphaA`, `betaA`, `integral_pow_mul_sensorDensityRhoA`, `colocMass_sensorDensityRhoA`,
  `colocMean_sensorDensityRhoA`, `colocVar_sensorDensityRhoA`: Beta-law change of variables
  `r = S²` and moment evaluation in Sublimit A.
- `colocMeanA_pos`, `colocMeanA_lt_one`, `colocVarA_pos`, `colocVarA_lt_one_twelfth`,
  `colocVarA_strictMonoOn_nu`, `tendsto_colocMeanA_atTop_nu`, `tendsto_colocVarA_atTop_nu`,
  `optimalKappaA_spec`, `optimalKappaA_strictMonoOn`, `tendsto_optimalKappaA_atTop`,
  `colocMeanA_isEquivalent_atTop_kappa`, `sqrt_colocVarA_isEquivalent_atTop_kappa`: analytic
  properties and asymptotic scaling of Sublimit A colocalisation.
- `alphaB`, `betaB`, `colocMass_sensorKernelB`, `colocMean_sensorKernelB`,
  `colocVar_sensorKernelB`, `colocMeanB_eq_half_iff`, `colocMeanA_lt_colocMeanB`,
  `colocVarB_strictMonoOn_nu`, `tendsto_colocMeanB_atTop_nu`, `tendsto_colocVarB_atTop_nu`,
  `tendsto_colocMeanB_zero_nu`, `colocMeanB_isEquivalent_atTop_kappa`,
  `sqrt_colocVarB_isEquivalent_atTop_kappa`: direct Beta-measure representation, regime
  comparison `μ̄_A < μ̄_B`, and asymptotic scaling in Sublimit B.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Section 2 (`eq:eta explicit`), Section 3.2 (`eq:general mixing`, Sublimit B discussion),
    Appendix D (`eq: definition colocalisation metrics`), Appendix D.1
    (`expression mixing metrics small chi limit`, `limit A optimal`), Appendix D.2
    (`eq:sensor distribution canosa`, `canosa moments`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open MeasureTheory Set Filter Topology Asymptotics

/-! ### Sublimit A Beta-measure representation and moments -/

/-- First Beta shape parameter `α_A = 2 / ν + 1` for the signal-variable distribution in
Sublimit A. -/
def alphaA (nu : ℝ) : ℝ := 2 / nu + 1

@[simp]
theorem alphaA_apply (nu : ℝ) : alphaA nu = 2 / nu + 1 := by rfl

theorem alphaA_def : alphaA = fun nu ↦ 2 / nu + 1 := by rfl

/-- Positivity of `alphaA nu` when `0 < ν`. -/
theorem alphaA_pos {nu : ℝ} (hnu : 0 < nu) : 0 < alphaA nu := by
  rw [alphaA_apply]
  positivity

/-- Second Beta shape parameter `β_A = 2 (κ - 1) / ν + 1` for the signal-variable distribution
in Sublimit A. -/
def betaA (nu kappa : ℝ) : ℝ := 2 * (kappa - 1) / nu + 1

@[simp]
theorem betaA_apply (nu kappa : ℝ) : betaA nu kappa = 2 * (kappa - 1) / nu + 1 := by rfl

theorem betaA_def : betaA = fun nu kappa ↦ 2 * (kappa - 1) / nu + 1 := by rfl

/-- Positivity of `betaA nu kappa` when `0 < ν` and `1 < κ`. -/
theorem betaA_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) : 0 < betaA nu kappa := by
  rw [betaA_apply]
  have hkm : 0 < kappa - 1 := sub_pos.2 hkappa
  positivity

private lemma sq_image_Ioo_zero_one : (fun s : ℝ ↦ s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext r
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
  · rintro ⟨hr0, hr1⟩
    refine ⟨Real.sqrt r, ⟨Real.sqrt_pos.2 hr0, ?_⟩, Real.sq_sqrt hr0.le⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr0.le hr1

private lemma sq_injOn_Ioo_zero_one : InjOn (fun s : ℝ ↦ s ^ 2) (Ioo (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ h
  nlinarith [hs₁.1, hs₂.1]

private lemma sq_hasDerivWithinAt_Ioo (s : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * s) (Ioo 0 1) s := by
  simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt

private lemma sensorDensityRhoA_sq_smul {nu kappa s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    |2 * s| • ((s ^ 2) ^ n * sensorDensityRhoA nu kappa (s ^ 2)) =
      2 * ((s ^ (alphaA nu - 1) * (1 - s) ^ (betaA nu kappa - 1)) * s ^ (2 * n + 1)) := by
  have hs0 : 0 < s := hs.1
  rw [smul_eq_mul, abs_of_pos (by linarith), sensorDensityRhoA_apply, Real.sqrt_sq hs0.le,
    alphaA_apply, betaA_apply, add_sub_cancel_right, add_sub_cancel_right]
  have hrpow : (s ^ 2) ^ (1 / nu) = s ^ (2 / nu) := by
    rw [← Real.rpow_two s, ← Real.rpow_mul hs0.le, mul_one_div]
  rw [hrpow, ← pow_mul, pow_add, pow_one]
  ring

private lemma sensorDensityRhoA_sq_rpow {nu kappa s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    |2 * s| • ((s ^ 2) ^ n * sensorDensityRhoA nu kappa (s ^ 2)) =
      2 * (s ^ ((alphaA nu + (2 * n + 1)) - 1) * (1 - s) ^ (betaA nu kappa - 1)) := by
  rw [sensorDensityRhoA_sq_smul hs n]
  have hs0 : 0 < s := hs.1
  have hpow : s ^ (alphaA nu - 1) * s ^ (2 * n + 1) = s ^ ((alphaA nu + (2 * n + 1)) - 1) := by
    rw [← Real.rpow_natCast s (2 * n + 1), ← Real.rpow_add hs0]
    push_cast
    congr 1
    ring
  calc
    2 * ((s ^ (alphaA nu - 1) * (1 - s) ^ (betaA nu kappa - 1)) * s ^ (2 * n + 1)) =
        2 * ((s ^ (alphaA nu - 1) * s ^ (2 * n + 1)) * (1 - s) ^ (betaA nu kappa - 1)) := by
      ring
    _ = 2 * (s ^ ((alphaA nu + (2 * n + 1)) - 1) * (1 - s) ^ (betaA nu kappa - 1)) := by
      rw [hpow]

/-- Moment representation of the Sublimit A sensor density via `r = s²` and the Beta measure
`Beta(2 / ν + 1, 2 (κ - 1) / ν + 1)`. -/
theorem integral_pow_mul_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa)
    (n : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ n * sensorDensityRhoA nu kappa r =
      2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
        ∫ s, s ^ (2 * n + 1) ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) := by
  have hα : 0 < alphaA nu := alphaA_pos hnu
  have hβ : 0 < betaA nu kappa := betaA_pos hnu hkappa
  have hbeta_ne : ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) ≠ 0 :=
    (ProbabilityTheory.beta_pos hα hβ).ne'
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun s _ ↦ sq_hasDerivWithinAt_Ioo s) sq_injOn_Ioo_zero_one
    (fun r : ℝ ↦ r ^ n * sensorDensityRhoA nu kappa r)
  rw [sq_image_Ioo_zero_one] at hcov
  have hcongr :
      ∫ s in Ioo (0 : ℝ) 1, |2 * s| • ((s ^ 2) ^ n * sensorDensityRhoA nu kappa (s ^ 2)) =
        2 * ∫ s in Ioo (0 : ℝ) 1,
          (s ^ (alphaA nu - 1) * (1 - s) ^ (betaA nu kappa - 1)) * s ^ (2 * n + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ sensorDensityRhoA_sq_smul hs n
  have hbm := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ
    (fun s : ℝ ↦ s ^ (2 * n + 1))
  simp only [smul_eq_mul] at hbm
  have hint :
      ∫ s in Ioo (0 : ℝ) 1,
          (s ^ (alphaA nu - 1) * (1 - s) ^ (betaA nu kappa - 1)) * s ^ (2 * n + 1) =
        ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
          ∫ s, s ^ (2 * n + 1)
            ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) := by
    rw [hbm]
    field_simp [hbeta_ne]
  rw [hcov, hcongr, hint]
  ring

/-- Integrability of `r ^ n * sensorDensityRhoA nu kappa r` on `(0, 1)` for `0 < ν`, `1 < κ`. -/
theorem integrableOn_pow_mul_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa)
    (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * sensorDensityRhoA nu kappa r) (Ioo 0 1) := by
  have hα : 0 < alphaA nu + (2 * n + 1) := by
    have := alphaA_pos hnu
    positivity
  have hβ : 0 < betaA nu kappa := betaA_pos hnu hkappa
  have hbeta :
      IntegrableOn
        (fun s : ℝ ↦ 2 * (s ^ ((alphaA nu + (2 * n + 1)) - 1) * (1 - s) ^ (betaA nu kappa - 1)))
        (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨hα, hβ⟩).const_mul 2
  have hpull :
      IntegrableOn (fun s : ℝ ↦ |2 * s| • ((s ^ 2) ^ n * sensorDensityRhoA nu kappa (s ^ 2)))
        (Ioo 0 1) :=
    hbeta.congr_fun (fun s hs ↦ (sensorDensityRhoA_sq_rpow hs n).symm) measurableSet_Ioo
  rw [← sq_image_Ioo_zero_one]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun s _ ↦ sq_hasDerivWithinAt_Ioo s) sq_injOn_Ioo_zero_one
    (fun r : ℝ ↦ r ^ n * sensorDensityRhoA nu kappa r)).2 hpull

/-- Total sensor mass `∫₀¹ η_A(r) dr` expressed via the first moment of `Beta(α_A, β_A)`. -/
theorem colocMass_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMass (sensorDensityRhoA nu kappa) =
      2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
        ∫ s, s ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) := by
  rw [colocMass_apply]
  simpa using integral_pow_mul_sensorDensityRhoA hnu hkappa 0

/-- Positivity of total sensor mass `colocMass (sensorDensityRhoA nu kappa)` for `0 < ν`,
`1 < κ`. -/
theorem colocMass_sensorDensityRhoA_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    0 < colocMass (sensorDensityRhoA nu kappa) := by
  have hα : 0 < alphaA nu := alphaA_pos hnu
  have hβ : 0 < betaA nu kappa := betaA_pos hnu hkappa
  rw [colocMass_sensorDensityRhoA hnu hkappa, TauCeti.Probability.integral_id_betaMeasure hα hβ]
  exact mul_pos (mul_pos two_pos (ProbabilityTheory.beta_pos hα hβ))
    (div_pos hα (add_pos hα hβ))

/-- First unnormalized moment `∫₀¹ r η_A(r) dr` expressed via the third moment of
`Beta(α_A, β_A)`. -/
theorem integral_mul_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    ∫ r in Ioo (0 : ℝ) 1, r * sensorDensityRhoA nu kappa r =
      2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
        ∫ s, s ^ 3 ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) := by
  simpa using integral_pow_mul_sensorDensityRhoA hnu hkappa 1

/-- Second unnormalized moment `∫₀¹ r² η_A(r) dr` expressed via the fifth moment of
`Beta(α_A, β_A)`. -/
theorem integral_sq_mul_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ 2 * sensorDensityRhoA nu kappa r =
      2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
        ∫ s, s ^ 5 ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) := by
  simpa using integral_pow_mul_sensorDensityRhoA hnu hkappa 2

/-- Closed-form colocalisation mean `colocMean (sensorDensityRhoA nu kappa) = colocMeanA nu kappa`
for `0 < ν` and `1 < κ`. -/
theorem colocMean_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMean (sensorDensityRhoA nu kappa) = colocMeanA nu kappa := by
  have hα : 0 < alphaA nu := alphaA_pos hnu
  have hβ : 0 < betaA nu kappa := betaA_pos hnu hkappa
  have hbeta_pos : 0 < ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) :=
    ProbabilityTheory.beta_pos hα hβ
  have hm3 :
      ∫ s, s ^ 3 ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) =
        (alphaA nu / (alphaA nu + betaA nu kappa)) *
          ((alphaA nu + 1) / (alphaA nu + betaA nu kappa + 1)) *
          ((alphaA nu + 2) / (alphaA nu + betaA nu kappa + 2)) := by
    rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 3,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    push_cast
    ring
  rw [colocMean_apply, colocMass_sensorDensityRhoA hnu hkappa,
    integral_mul_sensorDensityRhoA hnu hkappa, TauCeti.Probability.integral_id_betaMeasure hα hβ,
    hm3]
  have hcancel :
      (2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
          (alphaA nu / (alphaA nu + betaA nu kappa)))⁻¹ *
          (2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
            (alphaA nu / (alphaA nu + betaA nu kappa) *
              ((alphaA nu + 1) / (alphaA nu + betaA nu kappa + 1)) *
              ((alphaA nu + 2) / (alphaA nu + betaA nu kappa + 2)))) =
        (alphaA nu + 1) * (alphaA nu + 2) /
          ((alphaA nu + betaA nu kappa + 1) * (alphaA nu + betaA nu kappa + 2)) := by
    have hsum : 0 < alphaA nu + betaA nu kappa := add_pos hα hβ
    field_simp [hbeta_pos.ne', hα.ne', hsum.ne']
  rw [hcancel, colocMeanA_apply, alphaA_apply, betaA_apply]
  have h1 : 0 < 2 * kappa + 3 * nu := by linarith
  have h2 : 0 < 2 * kappa + 4 * nu := by linarith
  have h5 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 1 := by positivity
  have h6 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 2 := by positivity
  field_simp [hnu.ne', h1.ne', h2.ne', h5.ne', h6.ne']
  ring

/-- Closed-form colocalisation variance `colocVar (sensorDensityRhoA nu kappa) = colocVarA nu
kappa` for `0 < ν` and `1 < κ`. -/
theorem colocVar_sensorDensityRhoA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocVar (sensorDensityRhoA nu kappa) = colocVarA nu kappa := by
  have hα : 0 < alphaA nu := alphaA_pos hnu
  have hβ : 0 < betaA nu kappa := betaA_pos hnu hkappa
  have hbeta_pos : 0 < ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) :=
    ProbabilityTheory.beta_pos hα hβ
  have hI0 : IntegrableOn (fun r : ℝ ↦ sensorDensityRhoA nu kappa r) (Ioo 0 1) := by
    simpa using integrableOn_pow_mul_sensorDensityRhoA hnu hkappa 0
  have hI1 : IntegrableOn (fun r : ℝ ↦ r * sensorDensityRhoA nu kappa r) (Ioo 0 1) := by
    simpa using integrableOn_pow_mul_sensorDensityRhoA hnu hkappa 1
  have hI2 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * sensorDensityRhoA nu kappa r) (Ioo 0 1) := by
    simpa using integrableOn_pow_mul_sensorDensityRhoA hnu hkappa 2
  set M := colocMass (sensorDensityRhoA nu kappa)
  set μ := colocMean (sensorDensityRhoA nu kappa)
  have hM_pos : 0 < M := colocMass_sensorDensityRhoA_pos hnu hkappa
  have hsplit :
      ∫ r in Ioo (0 : ℝ) 1, (r - μ) ^ 2 * sensorDensityRhoA nu kappa r =
        (∫ r in Ioo (0 : ℝ) 1, r ^ 2 * sensorDensityRhoA nu kappa r) -
          2 * μ * (∫ r in Ioo (0 : ℝ) 1, r * sensorDensityRhoA nu kappa r) +
          μ ^ 2 * (∫ r in Ioo (0 : ℝ) 1, sensorDensityRhoA nu kappa r) := by
    have hcongr :
        ∫ r in Ioo (0 : ℝ) 1, (r - μ) ^ 2 * sensorDensityRhoA nu kappa r =
          ∫ r in Ioo (0 : ℝ) 1,
            (r ^ 2 * sensorDensityRhoA nu kappa r -
              2 * μ * (r * sensorDensityRhoA nu kappa r)) +
              μ ^ 2 * sensorDensityRhoA nu kappa r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      ring
    have hadd :
        ∫ r in Ioo (0 : ℝ) 1,
            (r ^ 2 * sensorDensityRhoA nu kappa r -
              2 * μ * (r * sensorDensityRhoA nu kappa r)) +
              μ ^ 2 * sensorDensityRhoA nu kappa r =
          (∫ r in Ioo (0 : ℝ) 1,
            r ^ 2 * sensorDensityRhoA nu kappa r -
              2 * μ * (r * sensorDensityRhoA nu kappa r)) +
            ∫ r in Ioo (0 : ℝ) 1, μ ^ 2 * sensorDensityRhoA nu kappa r :=
      integral_add (hI2.sub (hI1.const_mul (2 * μ))) (hI0.const_mul (μ ^ 2))
    have hsub :
        ∫ r in Ioo (0 : ℝ) 1,
            r ^ 2 * sensorDensityRhoA nu kappa r -
              2 * μ * (r * sensorDensityRhoA nu kappa r) =
          (∫ r in Ioo (0 : ℝ) 1, r ^ 2 * sensorDensityRhoA nu kappa r) -
            ∫ r in Ioo (0 : ℝ) 1, 2 * μ * (r * sensorDensityRhoA nu kappa r) :=
      integral_sub hI2 (hI1.const_mul (2 * μ))
    rw [hcongr, hadd, hsub, integral_const_mul, integral_const_mul]
  have h1_eq : ∫ r in Ioo (0 : ℝ) 1, r * sensorDensityRhoA nu kappa r = M * μ := by
    have hμ : μ = M⁻¹ * ∫ r in Ioo (0 : ℝ) 1, r * sensorDensityRhoA nu kappa r := by
      dsimp [μ, M]
      rw [colocMean_apply]
    rw [hμ, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  have h0_eq : ∫ r in Ioo (0 : ℝ) 1, sensorDensityRhoA nu kappa r = M := by
    dsimp [M]
    rw [colocMass_apply]
  have hvar_sub :
      colocVar (sensorDensityRhoA nu kappa) =
        M⁻¹ * (∫ r in Ioo (0 : ℝ) 1, r ^ 2 * sensorDensityRhoA nu kappa r) - μ ^ 2 := by
    rw [colocVar_apply]
    change M⁻¹ * ∫ r in Ioo (0 : ℝ) 1, (r - μ) ^ 2 * sensorDensityRhoA nu kappa r = _
    rw [hsplit, h1_eq, h0_eq]
    field_simp [hM_pos.ne']
    ring
  have hm5 :
      ∫ s, s ^ 5 ∂ProbabilityTheory.betaMeasure (alphaA nu) (betaA nu kappa) =
        (alphaA nu / (alphaA nu + betaA nu kappa)) *
          ((alphaA nu + 1) / (alphaA nu + betaA nu kappa + 1)) *
          ((alphaA nu + 2) / (alphaA nu + betaA nu kappa + 2)) *
          ((alphaA nu + 3) / (alphaA nu + betaA nu kappa + 3)) *
          ((alphaA nu + 4) / (alphaA nu + betaA nu kappa + 4)) := by
    rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 5,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hμ_val : μ = colocMeanA nu kappa := colocMean_sensorDensityRhoA hnu hkappa
  rw [hvar_sub, hμ_val]
  dsimp [M]
  rw [colocMass_sensorDensityRhoA hnu hkappa, integral_sq_mul_sensorDensityRhoA hnu hkappa,
    TauCeti.Probability.integral_id_betaMeasure hα hβ, hm5]
  have hcancel :
      (2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
          (alphaA nu / (alphaA nu + betaA nu kappa)))⁻¹ *
          (2 * ProbabilityTheory.beta (alphaA nu) (betaA nu kappa) *
            (alphaA nu / (alphaA nu + betaA nu kappa) *
              ((alphaA nu + 1) / (alphaA nu + betaA nu kappa + 1)) *
              ((alphaA nu + 2) / (alphaA nu + betaA nu kappa + 2)) *
              ((alphaA nu + 3) / (alphaA nu + betaA nu kappa + 3)) *
              ((alphaA nu + 4) / (alphaA nu + betaA nu kappa + 4)))) =
        (alphaA nu + 1) * (alphaA nu + 2) * (alphaA nu + 3) * (alphaA nu + 4) /
          ((alphaA nu + betaA nu kappa + 1) * (alphaA nu + betaA nu kappa + 2) *
            (alphaA nu + betaA nu kappa + 3) * (alphaA nu + betaA nu kappa + 4)) := by
    have hsum : 0 < alphaA nu + betaA nu kappa := add_pos hα hβ
    field_simp [hbeta_pos.ne', hα.ne', hsum.ne']
  rw [hcancel, colocMeanA_apply, colocVarA_apply, alphaA_apply, betaA_apply]
  have hd1 : 0 < kappa + 2 * nu := by linarith
  have hd2 : 0 < kappa + 3 * nu := by linarith
  have hd3 : 0 < 2 * kappa + 3 * nu := by linarith
  have hd4 : 0 < 2 * kappa + 5 * nu := by linarith
  have hd5 : 0 < 2 * kappa + 4 * nu := by linarith
  have hab1 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 1 := by positivity
  have hab2 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 2 := by positivity
  have hab3 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 3 := by positivity
  have hab4 : 0 < 2 / nu + 1 + (2 * (kappa - 1) / nu + 1) + 4 := by positivity
  field_simp [hnu.ne', hd1.ne', hd2.ne', hd3.ne', hd4.ne', hd5.ne',
    hab1.ne', hab2.ne', hab3.ne', hab4.ne']
  ring

/-! ### Sublimit A analysis, optimal sensitivity, and asymptotics -/

/-- Positivity of `colocMeanA nu kappa` for `0 < ν` and `0 < κ`. -/
theorem colocMeanA_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 0 < kappa) :
    0 < colocMeanA nu kappa := by
  rw [colocMeanA_apply]
  positivity

/-- Upper bound `colocMeanA nu kappa < 1` for `0 < ν` and `1 < κ`. -/
theorem colocMeanA_lt_one {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMeanA nu kappa < 1 := by
  rw [colocMeanA_apply]
  have hden : 0 < (2 * kappa + 3 * nu) * (2 * kappa + 4 * nu) := by positivity
  rw [div_lt_one hden]
  have hdiff :
      (2 * kappa + 3 * nu) * (2 * kappa + 4 * nu) - 2 * (1 + nu) * (2 + 3 * nu) =
        4 * (kappa - 1) ^ 2 + 8 * (kappa - 1) + 14 * nu * (kappa - 1) + 4 * nu + 6 * nu ^ 2 := by
    ring
  have hkm : 0 < kappa - 1 := sub_pos.2 hkappa
  linarith [show 0 < 4 * (kappa - 1) ^ 2 + 8 * (kappa - 1) + 14 * nu * (kappa - 1) +
    4 * nu + 6 * nu ^ 2 by positivity]

/-- Positivity of `colocVarA nu kappa` for `0 < ν` and `1 < κ`. -/
theorem colocVarA_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    0 < colocVarA nu kappa := by
  rw [colocVarA_apply]
  have hlin : 0 < 2 * kappa + nu - 2 := by linarith
  have hquad : 0 < 7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu := by positivity
  have hden :
      0 < (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
        (2 * kappa + 5 * nu) := by
    positivity
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hnu (by linarith)) (by linarith)) hlin) hquad)
    hden

/-- Strict variance ceiling `colocVarA nu kappa < 1 / 12` for `0 < ν` and `1 < κ`. -/
theorem colocVarA_lt_one_twelfth {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocVarA nu kappa < 1 / 12 := by
  rw [colocVarA_apply, ← sub_pos]
  set t := kappa - 1
  have ht : 0 < t := sub_pos.2 hkappa
  have hden :
      0 < 12 * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
        (2 * kappa + 5 * nu)) := by
    positivity
  have hnum_eq :
      (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 * (2 * kappa + 5 * nu) -
        12 * (nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
          (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu)) =
        324 * nu ^ 5 * t + 180 * nu ^ 5 + 1587 * nu ^ 4 * t ^ 2 + 666 * nu ^ 4 * t +
          627 * nu ^ 4 + 1391 * nu ^ 3 * t ^ 3 + 3045 * nu ^ 3 * t ^ 2 + 837 * nu ^ 3 * t +
          767 * nu ^ 3 + 514 * nu ^ 2 * t ^ 4 + 2056 * nu ^ 2 * t ^ 3 + 2268 * nu ^ 2 * t ^ 2 +
          712 * nu ^ 2 * t + 418 * nu ^ 2 + 100 * nu * t ^ 5 + 500 * nu * t ^ 4 +
          1000 * nu * t ^ 3 + 808 * nu * t ^ 2 + 308 * nu * t + 100 * nu + 8 * t ^ 6 +
          48 * t ^ 5 + 120 * t ^ 4 + 160 * t ^ 3 + 120 * t ^ 2 + 48 * t + 8 := by
    dsimp [t]
    ring
  have hnum_pos :
      0 < (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
          (2 * kappa + 5 * nu) -
        12 * (nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
          (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu)) := by
    rw [hnum_eq]
    positivity
  have hdiff :
      1 / 12 - nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
          (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) /
          ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu)) =
        ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu) -
          12 * (nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
            (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu))) /
          (12 * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu))) := by
    field_simp [hden.ne']
  rw [hdiff]
  exact div_pos hnum_pos hden

private lemma hasDerivAt_colocVarA {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    ∃ num' den' : ℝ,
      HasDerivAt (fun x ↦ colocVarA x kappa)
        ((num' * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu)) -
          nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
            (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) * den') /
          ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu)) ^ 2) nu ∧
      0 < num' * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
            (2 * kappa + 5 * nu)) -
          nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
            (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) * den' := by
  let p : ℝ → ℝ := fun x ↦
    45 * x ^ 6 + (111 * kappa + 12) * x ^ 5 + (42 * kappa ^ 2 + 209 * kappa - 129) * x ^ 4 +
      (94 * kappa ^ 2 + 90 * kappa - 132) * x ^ 3 + (68 * kappa ^ 2 - 24 * kappa - 36) * x ^ 2 +
      (16 * kappa ^ 2 - 16 * kappa) * x
  let p' : ℝ → ℝ := fun x ↦
    270 * x ^ 5 + (555 * kappa + 60) * x ^ 4 + 4 * (42 * kappa ^ 2 + 209 * kappa - 129) * x ^ 3 +
      3 * (94 * kappa ^ 2 + 90 * kappa - 132) * x ^ 2 +
      2 * (68 * kappa ^ 2 - 24 * kappa - 36) * x + (16 * kappa ^ 2 - 16 * kappa)
  let q : ℝ → ℝ := fun x ↦
    540 * x ^ 6 + 1656 * kappa * x ^ 5 + 2091 * kappa ^ 2 * x ^ 4 + 1391 * kappa ^ 3 * x ^ 3 +
      514 * kappa ^ 4 * x ^ 2 + 100 * kappa ^ 5 * x + 8 * kappa ^ 6
  let q' : ℝ → ℝ := fun x ↦
    3240 * x ^ 5 + 8280 * kappa * x ^ 4 + 8364 * kappa ^ 2 * x ^ 3 + 4173 * kappa ^ 3 * x ^ 2 +
      1028 * kappa ^ 4 * x + 100 * kappa ^ 5
  have hp : HasDerivAt p (p' nu) nu := by
    have hp' := (((((((hasDerivAt_pow 6 nu).const_mul 45).add
      ((hasDerivAt_pow 5 nu).const_mul (111 * kappa + 12))).add
      ((hasDerivAt_pow 4 nu).const_mul (42 * kappa ^ 2 + 209 * kappa - 129))).add
      ((hasDerivAt_pow 3 nu).const_mul (94 * kappa ^ 2 + 90 * kappa - 132))).add
      ((hasDerivAt_pow 2 nu).const_mul (68 * kappa ^ 2 - 24 * kappa - 36))).add
      ((hasDerivAt_id nu).const_mul (16 * kappa ^ 2 - 16 * kappa)))
    refine hp'.congr_deriv ?_
    dsimp [p']
    ring
  have hq : HasDerivAt q (q' nu) nu := by
    have hq' := (((((((hasDerivAt_pow 6 nu).const_mul 540).add
      ((hasDerivAt_pow 5 nu).const_mul (1656 * kappa))).add
      ((hasDerivAt_pow 4 nu).const_mul (2091 * kappa ^ 2))).add
      ((hasDerivAt_pow 3 nu).const_mul (1391 * kappa ^ 3))).add
      ((hasDerivAt_pow 2 nu).const_mul (514 * kappa ^ 4))).add
      ((hasDerivAt_id nu).const_mul (100 * kappa ^ 5))).add (hasDerivAt_const nu (8 * kappa ^ 6))
    refine hq'.congr_deriv ?_
    dsimp [q']
    ring
  have hfun : (fun x ↦ colocVarA x kappa) = fun x ↦ p x / q x := by
    funext x
    rw [colocVarA_apply]
    dsimp [p, q]
    ring_nf
  have hq_eq : q nu =
      (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
        (2 * kappa + 5 * nu) := by
    dsimp [q]
    ring
  have hp_eq : p nu =
      nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
        (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) := by
    dsimp [p]
    ring
  have hq_pos : 0 < q nu := by
    rw [hq_eq]
    positivity
  refine ⟨p' nu, q' nu, ?_, ?_⟩
  · rw [hfun]
    convert (hp.div hq hq_pos.ne') using 2
    · rw [hq_eq, hp_eq]
    · rw [hq_eq]
  · rw [← hq_eq, ← hp_eq]
    set t := kappa - 1
    have ht : 0 < t := sub_pos.2 hkappa
    have hf1 : 0 < kappa + 2 * nu := by linarith
    have hf2 : 0 < 2 * kappa + 3 * nu := by linarith
    have hpos_id :
        p' nu * q nu - p nu * q' nu =
          (kappa + 2 * nu) * (2 * kappa + 3 * nu) *
            (2430 * nu ^ 8 * t + 1350 * nu ^ 8 + 20970 * nu ^ 7 * t ^ 2 + 5580 * nu ^ 7 * t +
              7830 * nu ^ 7 + 33114 * nu ^ 6 * t ^ 3 + 63240 * nu ^ 6 * t ^ 2 +
              11352 * nu ^ 6 * t + 16866 * nu ^ 6 + 21264 * nu ^ 5 * t ^ 4 +
              92971 * nu ^ 5 * t ^ 3 + 87846 * nu ^ 5 * t ^ 2 + 21759 * nu ^ 5 * t +
              18580 * nu ^ 5 + 6168 * nu ^ 4 * t ^ 5 + 52418 * nu ^ 4 * t ^ 4 +
              109742 * nu ^ 4 * t ^ 3 + 76614 * nu ^ 4 * t ^ 2 + 24722 * nu ^ 4 * t +
              11600 * nu ^ 4 + 672 * nu ^ 3 * t ^ 6 + 12828 * nu ^ 3 * t ^ 5 +
              50348 * nu ^ 3 * t ^ 4 + 72056 * nu ^ 3 * t ^ 3 + 45180 * nu ^ 3 * t ^ 2 +
              15476 * nu ^ 3 * t + 4160 * nu ^ 3 + 1128 * nu ^ 2 * t ^ 6 +
              9344 * nu ^ 2 * t ^ 5 + 24168 * nu ^ 2 * t ^ 4 + 28520 * nu ^ 2 * t ^ 3 +
              17072 * nu ^ 2 * t ^ 2 + 5304 * nu ^ 2 * t + 800 * nu ^ 2 + 544 * nu * t ^ 6 +
              2848 * nu * t ^ 5 + 6016 * nu * t ^ 4 + 6464 * nu * t ^ 3 + 3616 * nu * t ^ 2 +
              928 * nu * t + 64 * nu + 64 * t ^ 6 + 320 * t ^ 5 + 640 * t ^ 4 + 640 * t ^ 3 +
              320 * t ^ 2 + 64 * t) := by
      dsimp [p, p', q, q', t]
      ring
    rw [hpos_id]
    positivity

/-- For fixed `1 < κ`, `ν ↦ colocVarA nu kappa` is strictly increasing on `(0, ∞)`. -/
theorem colocVarA_strictMonoOn_nu {kappa : ℝ} (hkappa : 1 < kappa) :
    StrictMonoOn (fun nu ↦ colocVarA nu kappa) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro nu hnu
    obtain ⟨_, _, hd, _⟩ := hasDerivAt_colocVarA hnu hkappa
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro nu hnu
    obtain ⟨_, _, hd, hnum_pos⟩ := hasDerivAt_colocVarA hnu hkappa
    rw [hd.deriv]
    have hden_sq :
        0 < ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 *
          (2 * kappa + 5 * nu)) ^ 2 := by
      have : 0 < kappa + 2 * nu := by linarith [mem_Ioi.1 hnu]
      have : 0 < kappa + 3 * nu := by linarith [mem_Ioi.1 hnu]
      have : 0 < 2 * kappa + 3 * nu := by linarith [mem_Ioi.1 hnu]
      have : 0 < 2 * kappa + 5 * nu := by linarith [mem_Ioi.1 hnu]
      positivity
    exact div_pos hnum_pos hden_sq

/-- Limit `colocMeanA nu kappa → 1 / 2` as `ν → ∞`. -/
theorem tendsto_colocMeanA_atTop_nu (kappa : ℝ) :
    Tendsto (fun nu ↦ colocMeanA nu kappa) atTop (𝓝 (1 / 2)) := by
  have heq : ∀ᶠ nu : ℝ in atTop,
      colocMeanA nu kappa =
        2 * (1 / nu + 1) * (2 / nu + 3) /
          ((2 * kappa / nu + 3) * (2 * kappa / nu + 4)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    rw [colocMeanA_apply]
    field_simp [hnu.ne']
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun nu : ℝ ↦ 1 / nu + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h2 : Tendsto (fun nu : ℝ ↦ 2 / nu + 3) atTop (𝓝 (0 + 3)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h3 : Tendsto (fun nu : ℝ ↦ 2 * kappa / nu + 3) atTop (𝓝 (0 + 3)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h4 : Tendsto (fun nu : ℝ ↦ 2 * kappa / nu + 4) atTop (𝓝 (0 + 4)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hlim :
      Tendsto
        (fun nu : ℝ ↦
          2 * (1 / nu + 1) * (2 / nu + 3) /
            ((2 * kappa / nu + 3) * (2 * kappa / nu + 4)))
        atTop (𝓝 (2 * (0 + 1) * (0 + 3) / ((0 + 3) * (0 + 4)))) :=
    ((tendsto_const_nhds.mul h1).mul h2).div (h3.mul h4) (by norm_num)
  rwa [show (2 * (0 + 1) * (0 + 3) / ((0 + 3) * (0 + 4)) : ℝ) = 1 / 2 by norm_num] at hlim

/-- Limit `colocVarA nu kappa → 1 / 12` as `ν → ∞`. -/
theorem tendsto_colocVarA_atTop_nu (kappa : ℝ) :
    Tendsto (fun nu ↦ colocVarA nu kappa) atTop (𝓝 (1 / 12)) := by
  have heq : ∀ᶠ nu : ℝ in atTop,
      colocVarA nu kappa =
        (1 + 1 / nu) * (3 + 2 / nu) * (1 + (2 * kappa - 2) / nu) *
          (15 + (7 * kappa + 9) / nu + 4 * kappa / nu ^ 2) /
          ((kappa / nu + 2) ^ 2 * (kappa / nu + 3) * (2 * kappa / nu + 3) ^ 2 *
            (2 * kappa / nu + 5)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    rw [colocVarA_apply]
    field_simp [hnu.ne']
    ring
  rw [tendsto_congr' heq]
  have hsq : Tendsto (fun nu : ℝ ↦ nu ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h1 : Tendsto (fun nu : ℝ ↦ 1 + 1 / nu) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun nu : ℝ ↦ 3 + 2 / nu) atTop (𝓝 (3 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h3 : Tendsto (fun nu : ℝ ↦ 1 + (2 * kappa - 2) / nu) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h4 : Tendsto (fun nu : ℝ ↦ 15 + (7 * kappa + 9) / nu + 4 * kappa / nu ^ 2)
      atTop (𝓝 (15 + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop hsq)
  have hd1 : Tendsto (fun nu : ℝ ↦ (kappa / nu + 2) ^ 2) atTop (𝓝 ((0 + 2) ^ 2)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).pow 2
  have hd2 : Tendsto (fun nu : ℝ ↦ kappa / nu + 3) atTop (𝓝 (0 + 3)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hd3 : Tendsto (fun nu : ℝ ↦ (2 * kappa / nu + 3) ^ 2) atTop (𝓝 ((0 + 3) ^ 2)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).pow 2
  have hd4 : Tendsto (fun nu : ℝ ↦ 2 * kappa / nu + 5) atTop (𝓝 (0 + 5)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hlim :
      Tendsto
        (fun nu : ℝ ↦
          (1 + 1 / nu) * (3 + 2 / nu) * (1 + (2 * kappa - 2) / nu) *
            (15 + (7 * kappa + 9) / nu + 4 * kappa / nu ^ 2) /
            ((kappa / nu + 2) ^ 2 * (kappa / nu + 3) * (2 * kappa / nu + 3) ^ 2 *
              (2 * kappa / nu + 5)))
        atTop
        (𝓝 ((1 + 0) * (3 + 0) * (1 + 0) * (15 + 0 + 0) /
          ((0 + 2) ^ 2 * (0 + 3) * (0 + 3) ^ 2 * (0 + 5)))) :=
    (((h1.mul h2).mul h3).mul h4).div (((hd1.mul hd2).mul hd3).mul hd4) (by norm_num)
  rwa [show ((1 + 0) * (3 + 0) * (1 + 0) * (15 + 0 + 0) /
    ((0 + 2) ^ 2 * (0 + 3) * (0 + 3) ^ 2 * (0 + 5)) : ℝ) = 1 / 12 by norm_num] at hlim

/-- At `ν = 0`, the optimal Sublimit A sensitivity takes the value `√2`. -/
theorem optimalKappaA_zero : optimalKappaA 0 = Real.sqrt 2 := by
  rw [optimalKappaA_apply]
  have h8 : Real.sqrt (49 * (0 : ℝ) ^ 2 / 4 + 8 + 20 * 0) = 2 * Real.sqrt 2 := by
    have : 49 * (0 : ℝ) ^ 2 / 4 + 8 + 20 * 0 = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

/-- Strict lower bound `√2 < optimalKappaA nu` for `0 < ν`. -/
theorem sqrt_two_lt_optimalKappaA {nu : ℝ} (hnu : 0 < nu) : Real.sqrt 2 < optimalKappaA nu := by
  rw [optimalKappaA_apply]
  have hrhs : 0 ≤ 2 * Real.sqrt 2 + 7 * nu / 2 := by positivity
  have hsq :
      (2 * Real.sqrt 2 + 7 * nu / 2) ^ 2 < 49 * nu ^ 2 / 4 + 8 + 20 * nu := by
    have hcoeff : 14 * Real.sqrt 2 < 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20),
        show (14 : ℝ) * Real.sqrt 2 = Real.sqrt (14 ^ 2 * 2) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlin : 14 * Real.sqrt 2 * nu < 20 * nu := mul_lt_mul_of_pos_right hcoeff hnu
    have hexp : (2 * Real.sqrt 2 + 7 * nu / 2) ^ 2 =
        8 + 14 * Real.sqrt 2 * nu + 49 * nu ^ 2 / 4 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf
      nlinarith [hs2]
    linarith
  have hlt := (Real.lt_sqrt hrhs).2 hsq
  linarith

/-- Strict lower bound `1 < optimalKappaA nu` for `0 < ν`. -/
theorem optimalKappaA_gt_one {nu : ℝ} (hnu : 0 < nu) : 1 < optimalKappaA nu := by
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact hs.trans (sqrt_two_lt_optimalKappaA hnu)

/-- Strict upper bound `optimalKappaA nu < 10 / 7` for all `0 ≤ ν`. -/
theorem optimalKappaA_lt_ten_sevenths {nu : ℝ} (hnu : 0 ≤ nu) : optimalKappaA nu < 10 / 7 := by
  rw [optimalKappaA_apply]
  have hrhs : 0 < 20 / 7 + 7 * nu / 2 := by positivity
  have hsq : 49 * nu ^ 2 / 4 + 8 + 20 * nu < (20 / 7 + 7 * nu / 2) ^ 2 := by
    have hexp : (20 / 7 + 7 * nu / 2) ^ 2 = 400 / 49 + 20 * nu + 49 * nu ^ 2 / 4 := by ring
    linarith
  have hlt := (Real.sqrt_lt' hrhs).2 hsq
  linarith

/-- Characterization of `optimalKappaA nu` as the unique positive root of
`colocMeanA nu kappa = 1 / 2` for `0 < ν`. -/
theorem optimalKappaA_spec {nu : ℝ} (hnu : 0 < nu) :
    1 < optimalKappaA nu ∧
      colocMeanA nu (optimalKappaA nu) = 1 / 2 ∧
      ∀ kappa > 0, colocMeanA nu kappa = 1 / 2 ↔ kappa = optimalKappaA nu := by
  have hgt : 1 < optimalKappaA nu := optimalKappaA_gt_one hnu
  have hiff : ∀ kappa > 0, colocMeanA nu kappa = 1 / 2 ↔ kappa = optimalKappaA nu := by
    intro kappa hkappa
    rw [colocMeanA_apply, optimalKappaA_apply]
    have hden : 0 < (2 * kappa + 3 * nu) * (2 * kappa + 4 * nu) := by positivity
    have hcross :
        2 * (1 + nu) * (2 + 3 * nu) / ((2 * kappa + 3 * nu) * (2 * kappa + 4 * nu)) = 1 / 2 ↔
          (2 * kappa + 7 * nu / 2) ^ 2 = 49 * nu ^ 2 / 4 + 8 + 20 * nu := by
      rw [div_eq_div_iff hden.ne' two_ne_zero]
      constructor <;> intro h <;> linarith [show (2 * kappa + 7 * nu / 2) ^ 2 -
        (49 * nu ^ 2 / 4 + 8 + 20 * nu) =
          (2 * kappa + 3 * nu) * (2 * kappa + 4 * nu) - 2 * (2 * (1 + nu) * (2 + 3 * nu)) by
        ring]
    have hpos : 0 ≤ 2 * kappa + 7 * nu / 2 := by positivity
    have hrad : 0 ≤ 49 * nu ^ 2 / 4 + 8 + 20 * nu := by positivity
    have hsqrt_iff :
        (2 * kappa + 7 * nu / 2) ^ 2 = 49 * nu ^ 2 / 4 + 8 + 20 * nu ↔
          2 * kappa + 7 * nu / 2 = Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu) := by
      constructor
      · intro h
        rw [← Real.sqrt_sq hpos, h]
      · intro h
        rw [h, Real.sq_sqrt hrad]
    rw [hcross, hsqrt_iff]
    constructor <;> intro h <;> linarith
  exact ⟨hgt, (hiff _ (by linarith)).2 rfl, hiff⟩

private lemma hasDerivAt_optimalKappaA {nu : ℝ} (hnu : 0 < nu) :
    HasDerivAt optimalKappaA
      (-(7 / 4) + (1 / 2) * ((49 * nu / 2 + 20) /
        (2 * Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu)))) nu := by
  have hrad_pos : 0 < 49 * nu ^ 2 / 4 + 8 + 20 * nu := by positivity
  have hfun : optimalKappaA =
      fun x ↦ -(7 * x / 4) + (1 / 2) * Real.sqrt (49 * x ^ 2 / 4 + 8 + 20 * x) := by
    funext x
    rw [optimalKappaA_apply]
  have hrad_deriv :
      HasDerivAt (fun x ↦ 49 * x ^ 2 / 4 + 8 + 20 * x) (49 * nu / 2 + 20) nu := by
    have h := ((((hasDerivAt_pow 2 nu).const_mul (49 : ℝ)).div_const 4).add
      (hasDerivAt_const nu (8 : ℝ))).add ((hasDerivAt_id nu).const_mul 20)
    refine h.congr_deriv ?_
    ring
  have hlin_deriv : HasDerivAt (fun x : ℝ ↦ -(7 * x / 4)) (-(7 / 4)) nu := by
    have h := (((hasDerivAt_id nu).const_mul (7 : ℝ)).div_const 4).neg
    refine h.congr_deriv ?_
    ring
  rw [hfun]
  exact hlin_deriv.add ((hrad_deriv.sqrt hrad_pos.ne').const_mul (1 / 2))

/-- Strict monotonicity of the critical sensitivity curve `optimalKappaA` on `[0, ∞)`. -/
theorem optimalKappaA_strictMonoOn : StrictMonoOn optimalKappaA (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro nu _
    have hcont : Continuous optimalKappaA := by
      have hfun : optimalKappaA =
          fun x ↦ -(7 * x / 4) + (1 / 2) * Real.sqrt (49 * x ^ 2 / 4 + 8 + 20 * x) := by
        funext x
        rw [optimalKappaA_apply]
      rw [hfun]
      fun_prop
    exact hcont.continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro nu hnu
    have hnu0 : 0 < nu := mem_Ioi.1 hnu
    have hd := hasDerivAt_optimalKappaA hnu0
    rw [hd.deriv]
    have hrad_pos : 0 < 49 * nu ^ 2 / 4 + 8 + 20 * nu := by positivity
    set s := Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hrad_pos
    have hden : 0 < 4 * s := by positivity
    have hs_sq : s ^ 2 = 49 * nu ^ 2 / 4 + 8 + 20 * nu := Real.sq_sqrt hrad_pos.le
    have hsq : (7 * s) ^ 2 < (49 * nu / 2 + 20) ^ 2 := by
      have h1 : (7 * s) ^ 2 = 49 * (49 * nu ^ 2 / 4 + 8 + 20 * nu) := by
        calc
          (7 * s) ^ 2 = 49 * s ^ 2 := by ring
          _ = 49 * (49 * nu ^ 2 / 4 + 8 + 20 * nu) := by rw [hs_sq]
      nlinarith [h1]
    have hlt : 7 * s < 49 * nu / 2 + 20 := by
      have hnonneg : 0 ≤ 49 * nu / 2 + 20 := by positivity
      have hnonneg_l : 0 ≤ 7 * s := by positivity
      rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hnonneg_l]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hcomb :
        -(7 / 4) + (1 / 2) * ((49 * nu / 2 + 20) / (2 * s)) =
          ((49 * nu / 2 + 20) - 7 * s) / (4 * s) := by
      field_simp [hs_pos.ne']
      ring
    rw [hcomb]
    exact div_pos (sub_pos.2 hlt) hden

/-- Limit `optimalKappaA nu → 10 / 7` as `ν → ∞`. -/
theorem tendsto_optimalKappaA_atTop : Tendsto optimalKappaA atTop (𝓝 (10 / 7)) := by
  have heq : ∀ᶠ nu : ℝ in atTop,
      optimalKappaA nu =
        (4 / nu + 10) / (Real.sqrt (49 / 4 + 8 / nu ^ 2 + 20 / nu) + 7 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    rw [optimalKappaA_apply]
    have hrad_pos : 0 < 49 * nu ^ 2 / 4 + 8 + 20 * nu := by positivity
    set s := Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu)
    have hr_mul : s = nu * Real.sqrt (49 / 4 + 8 / nu ^ 2 + 20 / nu) := by
      have hfac : 49 * nu ^ 2 / 4 + 8 + 20 * nu =
          nu ^ 2 * (49 / 4 + 8 / nu ^ 2 + 20 / nu) := by
        field_simp [hnu.ne']
      dsimp [s]
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnu.le]
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hsum_pos : 0 < s + 7 * nu / 2 := by positivity
    have hsum_pos' : 0 < Real.sqrt (49 / 4 + 8 / nu ^ 2 + 20 / nu) + 7 / 2 := by positivity
    have hconj : (s - 7 * nu / 2) * (s + 7 * nu / 2) = 8 + 20 * nu := by
      have hsq : s ^ 2 = 49 * nu ^ 2 / 4 + 8 + 20 * nu := Real.sq_sqrt hrad_pos.le
      nlinarith [hsq]
    have hrat : -(7 * nu / 4) + (1 / 2) * s = (4 + 10 * nu) / (s + 7 * nu / 2) := by
      field_simp [hsum_pos.ne']
      linarith [hconj]
    rw [hrat, hr_mul]
    field_simp [hnu.ne', hsum_pos'.ne']
  rw [tendsto_congr' heq]
  have hsq : Tendsto (fun nu : ℝ ↦ nu ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hnum : Tendsto (fun nu : ℝ ↦ 4 / nu + 10) atTop (𝓝 (0 + 10)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hrad : Tendsto (fun nu : ℝ ↦ 49 / 4 + 8 / nu ^ 2 + 20 / nu) atTop
      (𝓝 (49 / 4 + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hden : Tendsto (fun nu : ℝ ↦ Real.sqrt (49 / 4 + 8 / nu ^ 2 + 20 / nu) + 7 / 2)
      atTop (𝓝 (Real.sqrt (49 / 4 + 0 + 0) + 7 / 2)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hrad).add tendsto_const_nhds
  have hden_val : Real.sqrt (49 / 4 + 0 + 0) + 7 / 2 = 7 := by
    have : Real.sqrt (49 / 4 + 0 + 0) = 7 / 2 := by
      have h49 : (49 / 4 + 0 + 0 : ℝ) = (7 / 2) ^ 2 := by norm_num
      rw [h49, Real.sqrt_sq (by norm_num)]
    rw [this]
    norm_num
  have hlim := hnum.div hden (by rw [hden_val]; norm_num)
  rw [hden_val] at hlim
  norm_num at hlim
  exact hlim

/-- Large-`κ` asymptotic equivalence `colocMeanA nu κ ~ (1 + ν) (2 + 3 ν) / (2 κ²)` for
`0 < ν`. -/
theorem colocMeanA_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    colocMeanA nu ~[atTop] fun kappa ↦ (1 + nu) * (2 + 3 * nu) / (2 * kappa ^ 2) := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ colocMeanA nu kappa /
    ((1 + nu) * (2 + 3 * nu) / (2 * kappa ^ 2))) atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      colocMeanA nu kappa / ((1 + nu) * (2 + 3 * nu) / (2 * kappa ^ 2)) =
        4 / ((2 + 3 * nu / kappa) * (2 + 4 * nu / kappa)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
    rw [colocMeanA_apply]
    have h1 : 0 < 1 + nu := by linarith
    have h2 : 0 < 2 + 3 * nu := by linarith
    field_simp [hkappa.ne', h1.ne', h2.ne']
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun kappa : ℝ ↦ 2 + 3 * nu / kappa) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun kappa : ℝ ↦ 2 + 4 * nu / kappa) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hlim :
      Tendsto (fun kappa : ℝ ↦ 4 / ((2 + 3 * nu / kappa) * (2 + 4 * nu / kappa)))
        atTop (𝓝 (4 / ((2 + 0) * (2 + 0)))) :=
    tendsto_const_nhds.div (h1.mul h2) (by norm_num)
  norm_num at hlim
  exact hlim

/-- Large-`κ` asymptotic equivalence
`colocVarA nu κ ~ ν (ν + 1) (3 ν + 2) (7 ν + 4) / (4 κ⁴)` for `0 < ν`. -/
theorem colocVarA_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    colocVarA nu ~[atTop]
      fun kappa ↦ nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4) := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ colocVarA nu kappa /
    (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4))) atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      colocVarA nu kappa /
          (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4)) =
        4 * (2 + (nu - 2) / kappa) * ((7 * nu + 4) + (15 * nu ^ 2 + 9 * nu) / kappa) /
          ((7 * nu + 4) * (1 + 2 * nu / kappa) ^ 2 * (1 + 3 * nu / kappa) *
            (2 + 3 * nu / kappa) ^ 2 * (2 + 5 * nu / kappa)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
    rw [colocVarA_apply]
    have hp1 : 0 < nu + 1 := by linarith
    have hp2 : 0 < 3 * nu + 2 := by linarith
    have hp3 : 0 < 7 * nu + 4 := by linarith
    field_simp [hnu.ne', hkappa.ne', hp1.ne', hp2.ne', hp3.ne']
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun kappa : ℝ ↦ 2 + (nu - 2) / kappa) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun kappa : ℝ ↦ (7 * nu + 4) + (15 * nu ^ 2 + 9 * nu) / kappa)
      atTop (𝓝 ((7 * nu + 4) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hd1 : Tendsto (fun kappa : ℝ ↦ (1 + 2 * nu / kappa) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2
  have hd2 : Tendsto (fun kappa : ℝ ↦ 1 + 3 * nu / kappa) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hd3 : Tendsto (fun kappa : ℝ ↦ (2 + 3 * nu / kappa) ^ 2) atTop (𝓝 ((2 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2
  have hd4 : Tendsto (fun kappa : ℝ ↦ 2 + 5 * nu / kappa) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hp3 : 0 < 7 * nu + 4 := by linarith
  have hden_ne : (7 * nu + 4) * (1 + 0) ^ 2 * (1 + 0) * (2 + 0) ^ 2 * (2 + 0) ≠ 0 := by
    positivity
  have hlim :
      Tendsto
        (fun kappa : ℝ ↦
          4 * (2 + (nu - 2) / kappa) * ((7 * nu + 4) + (15 * nu ^ 2 + 9 * nu) / kappa) /
            ((7 * nu + 4) * (1 + 2 * nu / kappa) ^ 2 * (1 + 3 * nu / kappa) *
              (2 + 3 * nu / kappa) ^ 2 * (2 + 5 * nu / kappa)))
        atTop
        (𝓝 (4 * (2 + 0) * ((7 * nu + 4) + 0) /
          ((7 * nu + 4) * (1 + 0) ^ 2 * (1 + 0) * (2 + 0) ^ 2 * (2 + 0)))) :=
    ((tendsto_const_nhds.mul h1).mul h2).div
      ((((tendsto_const_nhds.mul hd1).mul hd2).mul hd3).mul hd4) hden_ne
  have hval :
      4 * (2 + 0) * ((7 * nu + 4) + 0) /
          ((7 * nu + 4) * (1 + 0) ^ 2 * (1 + 0) * (2 + 0) ^ 2 * (2 + 0)) = 1 := by
    field_simp [hp3.ne']
    ring
  rw [hval] at hlim
  exact hlim

/-- Large-`κ` asymptotic equivalence for the Sublimit A standard deviation:
`√(colocVarA nu κ) ~ √(ν (ν + 1) (3 ν + 2) (7 ν + 4)) / (2 κ²)` for `0 < ν`. -/
theorem sqrt_colocVarA_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    (fun kappa ↦ Real.sqrt (colocVarA nu kappa)) ~[atTop]
      fun kappa ↦ Real.sqrt (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4)) / (2 * kappa ^ 2) := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ Real.sqrt (colocVarA nu kappa) /
    (Real.sqrt (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4)) / (2 * kappa ^ 2))) atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      Real.sqrt (colocVarA nu kappa) /
          (Real.sqrt (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4)) / (2 * kappa ^ 2)) =
        Real.sqrt (colocVarA nu kappa /
          (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with kappa hkappa
    have hvar_nonneg : 0 ≤ colocVarA nu kappa := (colocVarA_pos hnu hkappa).le
    have hden_eq :
        Real.sqrt (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4)) / (2 * kappa ^ 2) =
          Real.sqrt (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4)) := by
      have h4k : (4 : ℝ) * kappa ^ 4 = (2 * kappa ^ 2) ^ 2 := by ring
      rw [h4k, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [hden_eq, ← Real.sqrt_div hvar_nonneg]
  rw [tendsto_congr' heq]
  have hratio :
      Tendsto
        (fun kappa : ℝ ↦ colocVarA nu kappa /
          (nu * (nu + 1) * (3 * nu + 2) * (7 * nu + 4) / (4 * kappa ^ 4)))
        atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
      positivity)).1 (colocVarA_isEquivalent_atTop_kappa hnu)
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hratio

/-! ### Sublimit B Beta-measure representation and analysis -/

/-- First Beta shape parameter `α_B = 1 / ν + 1` in Sublimit B. -/
def alphaB (nu : ℝ) : ℝ := 1 / nu + 1

@[simp]
theorem alphaB_apply (nu : ℝ) : alphaB nu = 1 / nu + 1 := by rfl

theorem alphaB_def : alphaB = fun nu ↦ 1 / nu + 1 := by rfl

/-- Positivity of `alphaB nu` when `0 < ν`. -/
theorem alphaB_pos {nu : ℝ} (hnu : 0 < nu) : 0 < alphaB nu := by
  rw [alphaB_apply]
  positivity

/-- Second Beta shape parameter `β_B = (κ - 1) / ν + 1` in Sublimit B. -/
def betaB (nu kappa : ℝ) : ℝ := (kappa - 1) / nu + 1

@[simp]
theorem betaB_apply (nu kappa : ℝ) : betaB nu kappa = (kappa - 1) / nu + 1 := by rfl

theorem betaB_def : betaB = fun nu kappa ↦ (kappa - 1) / nu + 1 := by rfl

/-- Positivity of `betaB nu kappa` when `0 < ν` and `1 < κ`. -/
theorem betaB_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) : 0 < betaB nu kappa := by
  rw [betaB_apply]
  have hkm : 0 < kappa - 1 := sub_pos.2 hkappa
  positivity

private lemma sensorKernelB_eq_betaKernel (nu kappa r : ℝ) :
    sensorKernelB nu kappa r = r ^ (alphaB nu - 1) * (1 - r) ^ (betaB nu kappa - 1) := by
  rw [sensorKernelB_apply, alphaB_apply, betaB_apply, add_sub_cancel_right, add_sub_cancel_right,
    mul_comm]

/-- Total sensor mass `colocMass (sensorKernelB nu kappa) = Beta(α_B, β_B)` for `0 < ν`,
`1 < κ`. -/
theorem colocMass_sensorKernelB {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMass (sensorKernelB nu kappa) = ProbabilityTheory.beta (alphaB nu) (betaB nu kappa) := by
  have hα : 0 < alphaB nu := alphaB_pos hnu
  have hβ : 0 < betaB nu kappa := betaB_pos hnu hkappa
  have hprob :
      IsProbabilityMeasure (ProbabilityTheory.betaMeasure (alphaB nu) (betaB nu kappa)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have h1 : (∫ _, (1 : ℝ) ∂ProbabilityTheory.betaMeasure (alphaB nu) (betaB nu kappa)) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hprob.measure_univ,
      ENNReal.toReal_one]
  have hbm := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ
    (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hbm
  rw [h1] at hbm
  have hcongr :
      ∫ r in Ioo (0 : ℝ) 1, r ^ (alphaB nu - 1) * (1 - r) ^ (betaB nu kappa - 1) =
        colocMass (sensorKernelB nu kappa) := by
    rw [colocMass_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦
      (sensorKernelB_eq_betaKernel nu kappa r).symm
  rw [hcongr] at hbm
  have hbeta_ne : ProbabilityTheory.beta (alphaB nu) (betaB nu kappa) ≠ 0 :=
    (ProbabilityTheory.beta_pos hα hβ).ne'
  field_simp [hbeta_ne] at hbm
  exact hbm.symm

/-- Positivity of total sensor mass `colocMass (sensorKernelB nu kappa)` for `0 < ν`,
`1 < κ`. -/
theorem colocMass_sensorKernelB_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    0 < colocMass (sensorKernelB nu kappa) := by
  rw [colocMass_sensorKernelB hnu hkappa]
  exact ProbabilityTheory.beta_pos (alphaB_pos hnu) (betaB_pos hnu hkappa)

/-- Identification of the Sublimit B colocalisation mean with the mean of `Beta(α_B, β_B)`. -/
theorem colocMean_sensorKernelB_eq_integral {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMean (sensorKernelB nu kappa) =
      ∫ r, r ∂ProbabilityTheory.betaMeasure (alphaB nu) (betaB nu kappa) := by
  have hα : 0 < alphaB nu := alphaB_pos hnu
  have hβ : 0 < betaB nu kappa := betaB_pos hnu hkappa
  have hbm := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ id
  simp only [smul_eq_mul, id_eq] at hbm
  rw [hbm, colocMean_apply, colocMass_sensorKernelB hnu hkappa, one_div]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
    rw [sensorKernelB_eq_betaKernel, mul_comm r]

/-- Closed-form colocalisation mean `colocMean (sensorKernelB nu kappa) = colocMeanB nu kappa`
for `0 < ν`, `1 < κ`. -/
theorem colocMean_sensorKernelB {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMean (sensorKernelB nu kappa) = colocMeanB nu kappa := by
  have hα : 0 < alphaB nu := alphaB_pos hnu
  have hβ : 0 < betaB nu kappa := betaB_pos hnu hkappa
  rw [colocMean_sensorKernelB_eq_integral hnu hkappa,
    TauCeti.Probability.integral_id_betaMeasure hα hβ, colocMeanB_apply, alphaB_apply,
    betaB_apply]
  have hd : 0 < kappa + 2 * nu := by linarith
  have hsum : 0 < 1 / nu + 1 + ((kappa - 1) / nu + 1) := by positivity
  field_simp [hnu.ne', hd.ne', hsum.ne']
  ring

/-- Identification of the Sublimit B colocalisation variance with the variance of
`Beta(α_B, β_B)`. -/
theorem colocVar_sensorKernelB_eq_variance {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocVar (sensorKernelB nu kappa) =
      ProbabilityTheory.variance id
        (ProbabilityTheory.betaMeasure (alphaB nu) (betaB nu kappa)) := by
  have hα : 0 < alphaB nu := alphaB_pos hnu
  have hβ : 0 < betaB nu kappa := betaB_pos hnu hkappa
  have hvar := ProbabilityTheory.variance_eq_integral
    (X := id) (μ := ProbabilityTheory.betaMeasure (alphaB nu) (betaB nu kappa)) aemeasurable_id
  simp only [id_eq] at hvar
  rw [hvar, ← colocMean_sensorKernelB_eq_integral hnu hkappa]
  have hbm := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ
    (fun r : ℝ ↦ (r - colocMean (sensorKernelB nu kappa)) ^ 2)
  simp only [smul_eq_mul] at hbm
  rw [hbm, colocVar_apply, colocMass_sensorKernelB hnu hkappa, one_div]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
    rw [sensorKernelB_eq_betaKernel, mul_comm]

/-- Closed-form colocalisation variance `colocVar (sensorKernelB nu kappa) = colocVarB nu kappa`
for `0 < ν`, `1 < κ`. -/
theorem colocVar_sensorKernelB {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocVar (sensorKernelB nu kappa) = colocVarB nu kappa := by
  have hα : 0 < alphaB nu := alphaB_pos hnu
  have hβ : 0 < betaB nu kappa := betaB_pos hnu hkappa
  rw [colocVar_sensorKernelB_eq_variance hnu hkappa,
    TauCeti.Probability.variance_id_betaMeasure hα hβ, colocVarB_apply, alphaB_apply, betaB_apply]
  have hd1 : 0 < kappa + 2 * nu := by linarith
  have hd2 : 0 < kappa + 3 * nu := by linarith
  have hsum : 0 < 1 / nu + 1 + ((kappa - 1) / nu + 1) := by positivity
  have hsum1 : 0 < 1 / nu + 1 + ((kappa - 1) / nu + 1) + 1 := by positivity
  field_simp [hnu.ne', hd1.ne', hd2.ne', hsum.ne', hsum1.ne']
  ring

/-- Positivity of `colocMeanB nu kappa` for `0 < ν` and `0 < κ`. -/
theorem colocMeanB_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 0 < kappa) :
    0 < colocMeanB nu kappa := by
  rw [colocMeanB_apply]
  positivity

/-- Upper bound `colocMeanB nu kappa < 1` for `0 < ν` and `1 < κ`. -/
theorem colocMeanB_lt_one {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMeanB nu kappa < 1 := by
  rw [colocMeanB_apply, div_lt_one (by linarith)]
  linarith

/-- In Sublimit B, the transition threshold `μ̄_B(ν, κ) = 1 / 2` occurs at `κ = 2`
independently of `ν`. -/
theorem colocMeanB_eq_half_iff {nu kappa : ℝ} (hden : 0 < kappa + 2 * nu) :
    colocMeanB nu kappa = 1 / 2 ↔ kappa = 2 := by
  rw [colocMeanB_apply, div_eq_div_iff hden.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-- Strict ordering `μ̄_A(ν, κ) < μ̄_B(ν, κ)` between Sublimits A and B for `0 < ν` and
`1 < κ`. -/
theorem colocMeanA_lt_colocMeanB {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocMeanA nu kappa < colocMeanB nu kappa := by
  rw [colocMeanA_apply, colocMeanB_apply, ← sub_pos]
  have hd1 : 0 < kappa + 2 * nu := by linarith
  have hd2 : 0 < 2 * kappa + 3 * nu := by linarith
  have hd3 : 0 < 2 * kappa + 4 * nu := by linarith
  have hkm : 0 < kappa - 1 := sub_pos.2 hkappa
  have hid :
      (1 + nu) / (kappa + 2 * nu) -
          2 * (1 + nu) * (2 + 3 * nu) / ((2 * kappa + 3 * nu) * (2 * kappa + 4 * nu)) =
        2 * (1 + nu) * (kappa - 1) / ((kappa + 2 * nu) * (2 * kappa + 3 * nu)) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring
  rw [hid]
  positivity

/-- Positivity of `colocVarB nu kappa` for `0 < ν` and `1 < κ`. -/
theorem colocVarB_pos {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    0 < colocVarB nu kappa := by
  rw [colocVarB_apply]
  have hkm : 0 < nu + kappa - 1 := by linarith
  have hden : 0 < (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) := by positivity
  exact div_pos (mul_pos (mul_pos hnu (by linarith)) hkm) hden

/-- Strict variance ceiling `colocVarB nu kappa < 1 / 12` for `0 < ν` and `1 < κ`. -/
theorem colocVarB_lt_one_twelfth {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    colocVarB nu kappa < 1 / 12 := by
  rw [colocVarB_apply, ← sub_pos]
  set t := kappa - 1
  have ht : 0 < t := sub_pos.2 hkappa
  have hden : 0 < 12 * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) := by positivity
  have hnum_eq :
      (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) - 12 * (nu * (1 + nu) * (nu + kappa - 1)) =
        4 * nu ^ 2 * t + 4 * nu ^ 2 + 7 * nu * t ^ 2 + 2 * nu * t + 7 * nu +
          t ^ 3 + 3 * t ^ 2 + 3 * t + 1 := by
    dsimp [t]
    ring
  have hnum_pos :
      0 < (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) - 12 * (nu * (1 + nu) * (nu + kappa - 1)) := by
    rw [hnum_eq]
    positivity
  have hdiff :
      1 / 12 - nu * (1 + nu) * (nu + kappa - 1) / ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) =
        ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) - 12 * (nu * (1 + nu) * (nu + kappa - 1))) /
          (12 * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu))) := by
    field_simp [hden.ne']
  rw [hdiff]
  exact div_pos hnum_pos hden

private lemma hasDerivAt_colocVarB {nu kappa : ℝ} (hnu : 0 < nu) (hkappa : 1 < kappa) :
    ∃ num' den' : ℝ,
      HasDerivAt (fun x ↦ colocVarB x kappa)
        ((num' * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) -
          nu * (1 + nu) * (nu + kappa - 1) * den') /
          ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) ^ 2) nu ∧
      0 < num' * ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) -
          nu * (1 + nu) * (nu + kappa - 1) * den' := by
  let p : ℝ → ℝ := fun x ↦ x ^ 3 + kappa * x ^ 2 + (kappa - 1) * x
  let p' : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 2 * kappa * x + (kappa - 1)
  let q : ℝ → ℝ := fun x ↦ 12 * x ^ 3 + 16 * kappa * x ^ 2 + 7 * kappa ^ 2 * x + kappa ^ 3
  let q' : ℝ → ℝ := fun x ↦ 36 * x ^ 2 + 32 * kappa * x + 7 * kappa ^ 2
  have hp : HasDerivAt p (p' nu) nu := by
    have h := ((hasDerivAt_pow 3 nu).add ((hasDerivAt_pow 2 nu).const_mul kappa)).add
      ((hasDerivAt_id nu).const_mul (kappa - 1))
    refine h.congr_deriv ?_
    dsimp [p']
    ring
  have hq : HasDerivAt q (q' nu) nu := by
    have h := ((((hasDerivAt_pow 3 nu).const_mul 12).add
      ((hasDerivAt_pow 2 nu).const_mul (16 * kappa))).add
      ((hasDerivAt_id nu).const_mul (7 * kappa ^ 2))).add (hasDerivAt_const nu (kappa ^ 3))
    refine h.congr_deriv ?_
    dsimp [q']
    ring
  have hfun : (fun x ↦ colocVarB x kappa) = fun x ↦ p x / q x := by
    funext x
    rw [colocVarB_apply]
    dsimp [p, q]
    ring_nf
  have hq_eq : q nu = (kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) := by
    dsimp [q]
    ring
  have hp_eq : p nu = nu * (1 + nu) * (nu + kappa - 1) := by
    dsimp [p]
    ring
  have hq_pos : 0 < q nu := by
    rw [hq_eq]
    positivity
  refine ⟨p' nu, q' nu, ?_, ?_⟩
  · rw [hfun]
    convert (hp.div hq hq_pos.ne') using 2
    · rw [hq_eq, hp_eq]
    · rw [hq_eq]
  · rw [← hq_eq, ← hp_eq]
    set t := kappa - 1
    have ht : 0 < t := sub_pos.2 hkappa
    have hf1 : 0 < kappa + 2 * nu := by linarith
    have hpos_id :
        p' nu * q nu - p nu * q' nu =
          (kappa + 2 * nu) *
            (2 * nu ^ 3 * t + 2 * nu ^ 3 + 6 * nu ^ 2 * t ^ 2 + 6 * nu ^ 2 +
              2 * nu * t ^ 3 + 4 * nu * t ^ 2 + 4 * nu * t + 2 * nu +
              t ^ 3 + 2 * t ^ 2 + t) := by
      dsimp [p, p', q, q', t]
      ring
    rw [hpos_id]
    positivity

/-- For fixed `1 < κ`, `ν ↦ colocVarB nu kappa` is strictly increasing on `(0, ∞)`. -/
theorem colocVarB_strictMonoOn_nu {kappa : ℝ} (hkappa : 1 < kappa) :
    StrictMonoOn (fun nu ↦ colocVarB nu kappa) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro nu hnu
    obtain ⟨_, _, hd, _⟩ := hasDerivAt_colocVarB hnu hkappa
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro nu hnu
    obtain ⟨_, _, hd, hnum_pos⟩ := hasDerivAt_colocVarB hnu hkappa
    rw [hd.deriv]
    have hden_sq : 0 < ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) ^ 2 := by
      have : 0 < kappa + 2 * nu := by linarith [mem_Ioi.1 hnu]
      have : 0 < kappa + 3 * nu := by linarith [mem_Ioi.1 hnu]
      positivity
    exact div_pos hnum_pos hden_sq

/-- Limit `colocMeanB nu kappa → 1 / 2` as `ν → ∞`. -/
theorem tendsto_colocMeanB_atTop_nu (kappa : ℝ) :
    Tendsto (fun nu ↦ colocMeanB nu kappa) atTop (𝓝 (1 / 2)) := by
  have heq : ∀ᶠ nu : ℝ in atTop,
      colocMeanB nu kappa = (1 / nu + 1) / (kappa / nu + 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    rw [colocMeanB_apply]
    field_simp [hnu.ne']
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun nu : ℝ ↦ 1 / nu + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h2 : Tendsto (fun nu : ℝ ↦ kappa / nu + 2) atTop (𝓝 (0 + 2)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hlim :
      Tendsto (fun nu : ℝ ↦ (1 / nu + 1) / (kappa / nu + 2)) atTop (𝓝 ((0 + 1) / (0 + 2))) :=
    h1.div h2 (by norm_num)
  rwa [show ((0 + 1) / (0 + 2) : ℝ) = 1 / 2 by norm_num] at hlim

/-- Limit `colocVarB nu kappa → 1 / 12` as `ν → ∞`. -/
theorem tendsto_colocVarB_atTop_nu (kappa : ℝ) :
    Tendsto (fun nu ↦ colocVarB nu kappa) atTop (𝓝 (1 / 12)) := by
  have heq : ∀ᶠ nu : ℝ in atTop,
      colocVarB nu kappa =
        (1 / nu + 1) * (1 + (kappa - 1) / nu) /
          ((kappa / nu + 2) ^ 2 * (kappa / nu + 3)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    rw [colocVarB_apply]
    field_simp [hnu.ne']
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun nu : ℝ ↦ 1 / nu + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have h2 : Tendsto (fun nu : ℝ ↦ 1 + (kappa - 1) / nu) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hd1 : Tendsto (fun nu : ℝ ↦ (kappa / nu + 2) ^ 2) atTop (𝓝 ((0 + 2) ^ 2)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).pow 2
  have hd2 : Tendsto (fun nu : ℝ ↦ kappa / nu + 3) atTop (𝓝 (0 + 3)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hlim :
      Tendsto
        (fun nu : ℝ ↦
          (1 / nu + 1) * (1 + (kappa - 1) / nu) /
            ((kappa / nu + 2) ^ 2 * (kappa / nu + 3)))
        atTop (𝓝 ((0 + 1) * (1 + 0) / ((0 + 2) ^ 2 * (0 + 3)))) :=
    (h1.mul h2).div (hd1.mul hd2) (by norm_num)
  rwa [show ((0 + 1) * (1 + 0) / ((0 + 2) ^ 2 * (0 + 3)) : ℝ) = 1 / 12 by norm_num] at hlim

/-- Small-diffusivity limit `colocMeanB nu kappa → 1 / κ` as `ν → 0⁺` for `0 < κ`. -/
theorem tendsto_colocMeanB_zero_nu {kappa : ℝ} (hkappa : 0 < kappa) :
    Tendsto (fun nu ↦ colocMeanB nu kappa) (𝓝[>] 0) (𝓝 (1 / kappa)) := by
  have hfun : (fun nu ↦ colocMeanB nu kappa) = fun nu ↦ (1 + nu) / (kappa + 2 * nu) := by
    funext nu
    rw [colocMeanB_apply]
  rw [hfun]
  have h1 : Tendsto (fun nu : ℝ ↦ 1 + nu) (𝓝 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_id
  have h2 : Tendsto (fun nu : ℝ ↦ kappa + 2 * nu) (𝓝 0) (𝓝 (kappa + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
  have hlim :
      Tendsto (fun nu : ℝ ↦ (1 + nu) / (kappa + 2 * nu)) (𝓝 0)
        (𝓝 ((1 + 0) / (kappa + 2 * 0))) :=
    h1.div h2 (by simpa using hkappa.ne')
  have hlim' := hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using hlim'

/-- Large-`κ` asymptotic equivalence `colocMeanB nu κ ~ (1 + ν) / κ` for `0 < ν`. -/
theorem colocMeanB_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    colocMeanB nu ~[atTop] fun kappa ↦ (1 + nu) / kappa := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ colocMeanB nu kappa / ((1 + nu) / kappa)) atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      colocMeanB nu kappa / ((1 + nu) / kappa) = 1 / (1 + 2 * nu / kappa) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
    rw [colocMeanB_apply]
    have h1 : 0 < 1 + nu := by linarith
    field_simp [hkappa.ne', h1.ne']
  rw [tendsto_congr' heq]
  have hlim :
      Tendsto (fun kappa : ℝ ↦ 1 / (1 + 2 * nu / kappa)) atTop (𝓝 (1 / (1 + 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
      (by norm_num : (1 + 0 : ℝ) ≠ 0)
  rwa [show (1 / (1 + 0) : ℝ) = 1 by norm_num] at hlim

/-- Large-`κ` order estimate `colocMeanB nu κ =Θ (1 / κ)` for `0 < ν`. -/
theorem colocMeanB_isTheta_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    colocMeanB nu =Θ[atTop] fun kappa ↦ 1 / kappa := by
  have hth := (colocMeanB_isEquivalent_atTop_kappa hnu).isTheta
  have hmul : (fun kappa : ℝ ↦ (1 + nu) / kappa) =Θ[atTop] fun kappa ↦ 1 / kappa := by
    have h1 : (0 : ℝ) < 1 + nu := by linarith
    have heq : (fun kappa : ℝ ↦ (1 + nu) / kappa) = fun kappa ↦ (1 + nu) * (1 / kappa) := by
      funext kappa
      ring
    rw [heq]
    exact (isTheta_const_mul_left h1.ne').2 (isTheta_refl _ _)
  exact hth.trans hmul

/-- Large-`κ` asymptotic equivalence `colocVarB nu κ ~ ν (ν + 1) / κ²` for `0 < ν`. -/
theorem colocVarB_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    colocVarB nu ~[atTop] fun kappa ↦ nu * (nu + 1) / kappa ^ 2 := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ colocVarB nu kappa / (nu * (nu + 1) / kappa ^ 2))
    atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      colocVarB nu kappa / (nu * (nu + 1) / kappa ^ 2) =
        (1 + (nu - 1) / kappa) / ((1 + 2 * nu / kappa) ^ 2 * (1 + 3 * nu / kappa)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
    rw [colocVarB_apply]
    have hp : 0 < nu + 1 := by linarith
    field_simp [hnu.ne', hkappa.ne', hp.ne']
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun kappa : ℝ ↦ 1 + (nu - 1) / kappa) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hd1 : Tendsto (fun kappa : ℝ ↦ (1 + 2 * nu / kappa) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2
  have hd2 : Tendsto (fun kappa : ℝ ↦ 1 + 3 * nu / kappa) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hlim :
      Tendsto
        (fun kappa : ℝ ↦
          (1 + (nu - 1) / kappa) / ((1 + 2 * nu / kappa) ^ 2 * (1 + 3 * nu / kappa)))
        atTop (𝓝 ((1 + 0) / ((1 + 0) ^ 2 * (1 + 0)))) :=
    h1.div (hd1.mul hd2) (by norm_num)
  rwa [show ((1 + 0) / ((1 + 0) ^ 2 * (1 + 0)) : ℝ) = 1 by norm_num] at hlim

/-- Large-`κ` asymptotic equivalence for the Sublimit B standard deviation:
`√(colocVarB nu κ) ~ √(ν (ν + 1)) / κ` for `0 < ν`. -/
theorem sqrt_colocVarB_isEquivalent_atTop_kappa {nu : ℝ} (hnu : 0 < nu) :
    (fun kappa ↦ Real.sqrt (colocVarB nu kappa)) ~[atTop]
      fun kappa ↦ Real.sqrt (nu * (nu + 1)) / kappa := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ Real.sqrt (colocVarB nu kappa) /
    (Real.sqrt (nu * (nu + 1)) / kappa)) atTop (𝓝 1)
  have heq : ∀ᶠ kappa : ℝ in atTop,
      Real.sqrt (colocVarB nu kappa) / (Real.sqrt (nu * (nu + 1)) / kappa) =
        Real.sqrt (colocVarB nu kappa / (nu * (nu + 1) / kappa ^ 2)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with kappa hkappa
    have hvar_nonneg : 0 ≤ colocVarB nu kappa := (colocVarB_pos hnu hkappa).le
    have hden_eq : Real.sqrt (nu * (nu + 1)) / kappa = Real.sqrt (nu * (nu + 1) / kappa ^ 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
    rw [hden_eq, ← Real.sqrt_div hvar_nonneg]
  rw [tendsto_congr' heq]
  have hratio :
      Tendsto (fun kappa : ℝ ↦ colocVarB nu kappa / (nu * (nu + 1) / kappa ^ 2))
        atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hkappa
      positivity)).1 (colocVarB_isEquivalent_atTop_kappa hnu)
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hratio

end Papers.arxiv_2606_17891
