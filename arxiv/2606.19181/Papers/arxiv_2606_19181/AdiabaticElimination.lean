module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Di Patti, Duccio Fanelli, Perla
   Rosi, "Noise seeded oscillators: on the role of demographic fluctuations in a
   multi-populations model", arXiv:2606.19181 (v1), https://arxiv.org/abs/2606.19181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2606_19181.JacobianAndLinearNoise

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adiabatic Elimination, Noise Amplification, and Reduced Two-Species Power Spectrum

This module formalizes Section 4 ("Noise amplification in large neuronal populations") of
Di Patti, Fanelli, and Rosi (`arXiv:2606.19181v1`) under standard Lean axioms:

1. **Dual-timescale Langevin rescaling** (`slowTimeDriftX`, `slowTimeDriftY`,
   `slowTimeDriftX_eq_rescaled`, `slowTimeDriftY_eq_rescaled`): rescaling the excitatory and
   inhibitory evolution from `τ₁ = t / V₁` to the neuronal timescale `τ = t / V` in the large-`V`
   regime (`V ≫ V₁`).
2. **Adiabatic elimination of the fast species `Z`** (`fastSpeciesStationaryMeasure`,
   `fastSpeciesStationaryMeasure_eq`, `fastSpeciesKernel_invariant`,
   `fastSpeciesGenerator_apply`, `fastSpeciesStationaryMeasure_eq_map_stdNormal`,
   `adiabaticFastSpeciesConc`, `map_adiabaticFastSpeciesConc_stdNormal`): realization of the
   fast fluctuation equation `dξ / dτ₁ = -δ_z ξ + √(2 α_z) λ^(3)` as a one-dimensional
   Ornstein–Uhlenbeck process whose stationary Gaussian law `𝒩(0, α_z / δ_z)` is the pushforward
   of the standard normal law under `η ↦ √(α_z / δ_z) η`.
3. **Effective two-species adiabatic equations and variance addition** (`adiabaticDriftX`,
   `adiabaticDriftY`, `adiabaticNoiseVariance`, `adiabaticNoiseVarianceY`,
   `adiabaticNoiseVariance_eq_sum`, `adiabaticNoiseVarianceY_eq_sum`): decomposition of the
   effective diffusion variance into intrinsic neuronal demographic variance plus the eliminated
   `Z`-fluctuation variance `(γ ϕ √(α_z / δ_z))^2`.
4. **Linearized `2 × 2` dynamics and finite-size noise amplification** (`reducedJacobian2`,
   `hasDerivAt_adiabaticDriftVec_dir_steadyState`,
   `reducedJacobian2_eq_rescaled_jacobianSteadyState`, `reducedJacobian2_ne_submatrix_of_ne`,
   `reducedJacobian2_fig4_counterexample`, `noiseAmplificationVar`, `noiseAmplificationAmp`,
   `adiabaticNoiseVariance_steadyState`, `noiseAmplificationVar_gt_baseline`): derivation of the
   `2 × 2` Jacobian in slow time `τ` from `adiabaticDriftX`/`adiabaticDriftY`, reconciliation and
   disproof of its literal `2 × 2` submatrix description against `jacobianSteadyState`, and proof
   that steady-state noise variance equals `1 + γ (α_z / δ_z) + (γ^2 / 4)(α_z / δ_z)`, strictly
   exceeding the baseline `1 + γ (α_z / δ_z)` whenever `γ ≠ 0` and `α_z, δ_z > 0`.
5. **Reduced `2 × 2` power spectrum and peak frequency** (`fourierResolvent2`,
   `det_fourierResolvent2`, `det_fourierResolvent2_ne_zero`, `fourierResolvent2Inv`,
   `mul_star_det_fourierResolvent2`, `powerSpectrum2`, `powerSpectrum2_00_eq`,
   `powerSpectrum2_11_eq`, `peakFreq2`, `peakFreq2_sq_eq`,
   `resonantTerm2_minimized_at_peakFreq2`): explicit resolvent inversion, diagonal spectral
   densities, and exact resonant-frequency minimization.
6. **Joint intended-domain non-vacuity witness** (`benchmarkParameters_joint_witness`): verification
   that all standing assumptions hold simultaneously at the benchmark parameter set.

## Source correspondence

* `main_JComplex.tex`, Section 4 (lines 275–367):
  Eqs. `\eqref{eq:langevinKM_tau1_tau2}`–`\eqref{eq:omegaPeak_onlyz}`.

## Formalization Notes

* In `main_JComplex.tex` line 346, the prose describes `J` in `τ = t / V` time as literally
  removing row 3 and column 3 of the `τ₁ = t / V₁` Jacobian `jacobianSteadyState`, omitting
  the timescale conversion factor `V / V₁`; see `reducedJacobian2_eq_rescaled_jacobianSteadyState`,
  `reducedJacobian2_ne_submatrix_of_ne`, and `reducedJacobian2_fig4_counterexample`.
-/

public section

namespace Papers.arxiv_2606_19181

open scoped ComplexConjugate Matrix NNReal

noncomputable section

/-! ### Dual-timescale Langevin drift rescaling (`τ = t / V` vs `τ₁ = t / V₁`) -/

/-- Deterministic drift of the excitatory density `ϕ_x` in the slow neuronal time `τ = t / V`. -/
def slowTimeDriftX (r γ b ϕ_x ϕ_y z : ℝ) : ℝ :=
  sigmoid b (sigmoidArgX r ϕ_y) - ϕ_x - γ * ϕ_x * z

/-- Deterministic drift of the inhibitory density `ϕ_y` in the slow neuronal time `τ = t / V`. -/
def slowTimeDriftY (r γ b ϕ_x ϕ_y z : ℝ) : ℝ :=
  sigmoid b (sigmoidArgY r ϕ_x) - ϕ_y - γ * ϕ_y * z

/-- Definitional expansion of `slowTimeDriftX`. -/
lemma slowTimeDriftX_def (r γ b ϕ_x ϕ_y z : ℝ) :
    slowTimeDriftX r γ b ϕ_x ϕ_y z =
      sigmoid b (sigmoidArgX r ϕ_y) - ϕ_x - γ * ϕ_x * z := by
  simp [slowTimeDriftX]

/-- Definitional expansion of `slowTimeDriftY`. -/
lemma slowTimeDriftY_def (r γ b ϕ_x ϕ_y z : ℝ) :
    slowTimeDriftY r γ b ϕ_x ϕ_y z =
      sigmoid b (sigmoidArgY r ϕ_x) - ϕ_y - γ * ϕ_y * z := by
  simp [slowTimeDriftY]

/-- Rescaling the `τ₁ = t / V₁` mean-field drift of species `X` by `V / V₁` yields the slow-time
drift `slowTimeDriftX` in `τ = t / V`. -/
theorem slowTimeDriftX_eq_rescaled {r γ α_z δ_z V V₁ b ϕ_x ϕ_y z : ℝ}
    (hV : V ≠ 0) (hV₁ : V₁ ≠ 0) :
    (V / V₁) * meanFieldDrift r γ α_z δ_z V V₁ b ![ϕ_x, ϕ_y, z] 0 =
      slowTimeDriftX r γ b ϕ_x ϕ_y z := by
  simp only [meanFieldDrift_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, slowTimeDriftX_def]
  field_simp [hV, hV₁]

/-- Rescaling the `τ₁ = t / V₁` mean-field drift of species `Y` by `V / V₁` yields the slow-time
drift `slowTimeDriftY` in `τ = t / V`. -/
theorem slowTimeDriftY_eq_rescaled {r γ α_z δ_z V V₁ b ϕ_x ϕ_y z : ℝ}
    (hV : V ≠ 0) (hV₁ : V₁ ≠ 0) :
    (V / V₁) * meanFieldDrift r γ α_z δ_z V V₁ b ![ϕ_x, ϕ_y, z] 1 =
      slowTimeDriftY r γ b ϕ_x ϕ_y z := by
  simp only [meanFieldDrift_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, slowTimeDriftY_def]
  field_simp [hV, hV₁]

/-! ### Adiabatic elimination of fast species `Z` via Ornstein–Uhlenbeck stationary law -/

/-- Stationary probability measure of the fast-species Ornstein–Uhlenbeck fluctuation equation
`dξ / dτ₁ = -δ_z ξ + √(2 α_z) λ^(3)`. -/
def fastSpeciesStationaryMeasure (α_z δ_z : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure δ_z 0 (Real.sqrt (2 * α_z))

/-- Definitional expansion of `fastSpeciesStationaryMeasure`. -/
lemma fastSpeciesStationaryMeasure_def (α_z δ_z : ℝ) :
    fastSpeciesStationaryMeasure α_z δ_z =
      ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure δ_z 0 (Real.sqrt (2 * α_z)) := by
  simp [fastSpeciesStationaryMeasure]

/-- For `α_z ≥ 0` and `δ_z > 0`, the fast-species Ornstein–Uhlenbeck stationary law is the centered
Gaussian distribution `𝒩(0, α_z / δ_z)`. -/
theorem fastSpeciesStationaryMeasure_eq {α_z δ_z : ℝ} (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    fastSpeciesStationaryMeasure α_z δ_z =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (α_z / δ_z)) := by
  rw [fastSpeciesStationaryMeasure_def, ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure_def]
  congr 1
  apply NNReal.coe_injective
  have hv_nonneg : 0 ≤ α_z / δ_z := div_nonneg hα hδ.le
  rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (by positivity)),
    Real.coe_toNNReal _ hv_nonneg, Real.sq_sqrt (by positivity)]
  field_simp [hδ.ne']

/-- Stationarity of `fastSpeciesStationaryMeasure α_z δ_z` under the fast-time
Ornstein–Uhlenbeck transition kernel for `δ_z > 0` and `t ≥ 0`. -/
theorem fastSpeciesKernel_invariant {α_z δ_z t : ℝ} (hδ : 0 < δ_z) (ht : 0 ≤ t) :
    (ProbabilityTheory.ornsteinUhlenbeckKernel δ_z 0 (Real.sqrt (2 * α_z)) t).Invariant
      (fastSpeciesStationaryMeasure α_z δ_z) := by
  rw [fastSpeciesStationaryMeasure_def]
  exact ProbabilityTheory.invariant_ornsteinUhlenbeckKernel hδ ht 0 (Real.sqrt (2 * α_z))

/-- Differential generator of the fast-species Ornstein–Uhlenbeck process:
`(ℒ_OU f)(x) = -δ_z x f'(x) + α_z f''(x)` for `α_z ≥ 0`. -/
theorem fastSpeciesGenerator_apply {α_z : ℝ} (hα : 0 ≤ α_z) (δ_z : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckGenerator δ_z 0 (Real.sqrt (2 * α_z)) f x =
      -δ_z * x * deriv f x + α_z * deriv (deriv f) x := by
  rw [ProbabilityTheory.ornsteinUhlenbeckGenerator_apply, Real.sq_sqrt (by positivity)]
  ring

/-- Representation `ξ = √(α_z / δ_z) η` with `η ~ 𝒩(0, 1)` of the stationary fast-species
fluctuation law for `α_z ≥ 0` and `δ_z > 0`. -/
theorem fastSpeciesStationaryMeasure_eq_map_stdNormal {α_z δ_z : ℝ} (hα : 0 ≤ α_z)
    (hδ : 0 < δ_z) :
    fastSpeciesStationaryMeasure α_z δ_z =
      (ProbabilityTheory.gaussianReal 0 1).map
        (fun η : ℝ ↦ Real.sqrt (α_z / δ_z) * η) := by
  rw [fastSpeciesStationaryMeasure_eq hα hδ,
    ProbabilityTheory.gaussianReal_map_const_mul (Real.sqrt (α_z / δ_z))]
  simp only [mul_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  have hv_nonneg : 0 ≤ α_z / δ_z := div_nonneg hα hδ.le
  rw [Real.coe_toNNReal _ hv_nonneg, NNReal.coe_mk, Real.sq_sqrt hv_nonneg]

/-- Adiabatic fast-species concentration `z = α_z / δ_z + (1 / √V₁) √(α_z / δ_z) η` driven by a
standard normal variable `η`. -/
def adiabaticFastSpeciesConc (α_z δ_z V₁ η : ℝ) : ℝ :=
  α_z / δ_z + (1 / Real.sqrt V₁) * Real.sqrt (α_z / δ_z) * η

/-- Definitional expansion of `adiabaticFastSpeciesConc`. -/
lemma adiabaticFastSpeciesConc_def (α_z δ_z V₁ η : ℝ) :
    adiabaticFastSpeciesConc α_z δ_z V₁ η =
      α_z / δ_z + (1 / Real.sqrt V₁) * Real.sqrt (α_z / δ_z) * η := by
  simp [adiabaticFastSpeciesConc]

/-- Under `η ~ 𝒩(0, 1)`, the adiabatic fast-species concentration `z` has Gaussian distribution
`𝒩(α_z / δ_z, (α_z / δ_z) / V₁)` for `α_z ≥ 0`, `δ_z > 0`, and `V₁ > 0`. -/
theorem map_adiabaticFastSpeciesConc_stdNormal {α_z δ_z V₁ : ℝ} (hα : 0 ≤ α_z) (hδ : 0 < δ_z)
    (hV₁ : 0 < V₁) :
    (ProbabilityTheory.gaussianReal 0 1).map (adiabaticFastSpeciesConc α_z δ_z V₁) =
      ProbabilityTheory.gaussianReal (α_z / δ_z) (Real.toNNReal ((α_z / δ_z) / V₁)) := by
  have hfun : adiabaticFastSpeciesConc α_z δ_z V₁ =
      fun η : ℝ ↦ α_z / δ_z + ((1 / Real.sqrt V₁) * Real.sqrt (α_z / δ_z)) * η := rfl
  rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  have hv_nonneg : 0 ≤ α_z / δ_z := div_nonneg hα hδ.le
  have htot_nonneg : 0 ≤ (α_z / δ_z) / V₁ := div_nonneg hv_nonneg hV₁.le
  rw [NNReal.coe_mk, Real.coe_toNNReal _ htot_nonneg, mul_pow, Real.sq_sqrt hv_nonneg, one_div_pow,
    Real.sq_sqrt hV₁.le]
  ring

/-! ### Effective two-species adiabatic equations and variance addition -/

/-- Effective deterministic drift of `ϕ_x` in the reduced two-species adiabatic system. -/
def adiabaticDriftX (r γ α_z δ_z b ϕ_x ϕ_y : ℝ) : ℝ :=
  sigmoid b (sigmoidArgX r ϕ_y) - ϕ_x * (1 + γ * (α_z / δ_z))

/-- Effective deterministic drift of `ϕ_y` in the reduced two-species adiabatic system. -/
def adiabaticDriftY (r γ α_z δ_z b ϕ_x ϕ_y : ℝ) : ℝ :=
  sigmoid b (sigmoidArgY r ϕ_x) - ϕ_y * (1 + γ * (α_z / δ_z))

/-- Evaluation of `slowTimeDriftX` at the quasi-steady concentration `z = α_z / δ_z`. -/
theorem adiabaticDriftX_eq_slowTimeDriftX (r γ α_z δ_z b ϕ_x ϕ_y : ℝ) :
    adiabaticDriftX r γ α_z δ_z b ϕ_x ϕ_y =
      slowTimeDriftX r γ b ϕ_x ϕ_y (α_z / δ_z) := by
  simp only [adiabaticDriftX, slowTimeDriftX_def]
  ring

/-- Evaluation of `slowTimeDriftY` at the quasi-steady concentration `z = α_z / δ_z`. -/
theorem adiabaticDriftY_eq_slowTimeDriftY (r γ α_z δ_z b ϕ_x ϕ_y : ℝ) :
    adiabaticDriftY r γ α_z δ_z b ϕ_x ϕ_y =
      slowTimeDriftY r γ b ϕ_x ϕ_y (α_z / δ_z) := by
  simp only [adiabaticDriftY, slowTimeDriftY_def]
  ring

/-- Vanishing of `adiabaticDriftX` at `(ϕ_x, ϕ_y) = (1/2, 1/2)` when
`b = steadyStateSteepness γ α_z δ_z`. -/
theorem adiabaticDriftX_steadyState (r γ α_z δ_z : ℝ) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    adiabaticDriftX r γ α_z δ_z (steadyStateSteepness γ α_z δ_z) (1 / 2) (1 / 2) = 0 := by
  simp only [adiabaticDriftX, sigmoidArgX_half, sigmoid_zero_steadyStateSteepness hden]
  ring

/-- Vanishing of `adiabaticDriftY` at `(ϕ_x, ϕ_y) = (1/2, 1/2)` when
`b = steadyStateSteepness γ α_z δ_z`. -/
theorem adiabaticDriftY_steadyState (r γ α_z δ_z : ℝ) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    adiabaticDriftY r γ α_z δ_z (steadyStateSteepness γ α_z δ_z) (1 / 2) (1 / 2) = 0 := by
  simp only [adiabaticDriftY, sigmoidArgY_half, sigmoid_zero_steadyStateSteepness hden]
  ring

/-- Effective noise variance of species `X` in the adiabatic two-species Langevin equation. -/
def adiabaticNoiseVariance (r γ α_z δ_z b ϕ_self ϕ_other : ℝ) : ℝ :=
  ϕ_self + γ * (α_z / δ_z) * ϕ_self + γ ^ 2 * (α_z / δ_z) * ϕ_self ^ 2 +
    sigmoid b (sigmoidArgX r ϕ_other)

/-- Effective noise variance of species `Y` in the adiabatic two-species Langevin equation. -/
def adiabaticNoiseVarianceY (r γ α_z δ_z b ϕ_self ϕ_other : ℝ) : ℝ :=
  ϕ_self + γ * (α_z / δ_z) * ϕ_self + γ ^ 2 * (α_z / δ_z) * ϕ_self ^ 2 +
    sigmoid b (sigmoidArgY r ϕ_other)

/-- Definitional expansion of `adiabaticNoiseVariance`. -/
lemma adiabaticNoiseVariance_def (r γ α_z δ_z b ϕ_self ϕ_other : ℝ) :
    adiabaticNoiseVariance r γ α_z δ_z b ϕ_self ϕ_other =
      ϕ_self + γ * (α_z / δ_z) * ϕ_self + γ ^ 2 * (α_z / δ_z) * ϕ_self ^ 2 +
        sigmoid b (sigmoidArgX r ϕ_other) := by
  simp [adiabaticNoiseVariance]

/-- Definitional expansion of `adiabaticNoiseVarianceY`. -/
lemma adiabaticNoiseVarianceY_def (r γ α_z δ_z b ϕ_self ϕ_other : ℝ) :
    adiabaticNoiseVarianceY r γ α_z δ_z b ϕ_self ϕ_other =
      ϕ_self + γ * (α_z / δ_z) * ϕ_self + γ ^ 2 * (α_z / δ_z) * ϕ_self ^ 2 +
        sigmoid b (sigmoidArgY r ϕ_other) := by
  simp [adiabaticNoiseVarianceY]

/-- Variance addition identity for species `X`: the effective adiabatic diffusion variance equals
the intrinsic demographic variance at `z = α_z / δ_z` plus the squared amplitude
`(γ ϕ_self √(α_z / δ_z))^2` contributed by the eliminated fast species `Z`. -/
theorem adiabaticNoiseVariance_eq_sum {r γ α_z δ_z b ϕ_self ϕ_other : ℝ}
    (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    adiabaticNoiseVariance r γ α_z δ_z b ϕ_self ϕ_other =
      (ϕ_self + γ * (α_z / δ_z) * ϕ_self + sigmoid b (sigmoidArgX r ϕ_other)) +
        (γ * ϕ_self * Real.sqrt (α_z / δ_z)) ^ 2 := by
  rw [adiabaticNoiseVariance_def, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hα hδ.le)]
  ring

/-- Variance addition identity for species `Y`. -/
theorem adiabaticNoiseVarianceY_eq_sum {r γ α_z δ_z b ϕ_self ϕ_other : ℝ}
    (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    adiabaticNoiseVarianceY r γ α_z δ_z b ϕ_self ϕ_other =
      (ϕ_self + γ * (α_z / δ_z) * ϕ_self + sigmoid b (sigmoidArgY r ϕ_other)) +
        (γ * ϕ_self * Real.sqrt (α_z / δ_z)) ^ 2 := by
  rw [adiabaticNoiseVarianceY_def, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hα hδ.le)]
  ring

/-! ### Linearized `2 × 2` system and finite-size noise amplification factor -/

/-- Reduced `2 × 2` Jacobian matrix `J` obtained by linearizing `(adiabaticDriftX, adiabaticDriftY)`
at `(1/2, 1/2)` in slow time `τ = t / V` after adiabatic elimination of `Z`. -/
def reducedJacobian2 (r γ α_z δ_z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-1 - γ * (α_z / δ_z), -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)],
      ![(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2), -1 - γ * (α_z / δ_z)]]

/-- Definitional expansion of `reducedJacobian2`. -/
lemma reducedJacobian2_def (r γ α_z δ_z : ℝ) :
    reducedJacobian2 r γ α_z δ_z =
      Matrix.of
        ![![-1 - γ * (α_z / δ_z), -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)],
          ![(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2), -1 - γ * (α_z / δ_z)]] := by
  simp [reducedJacobian2]

@[simp]
lemma reducedJacobian2_zero_zero (r γ α_z δ_z : ℝ) :
    reducedJacobian2 r γ α_z δ_z 0 0 = -1 - γ * (α_z / δ_z) := by
  simp [reducedJacobian2]

@[simp]
lemma reducedJacobian2_zero_one (r γ α_z δ_z : ℝ) :
    reducedJacobian2 r γ α_z δ_z 0 1 = -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) := by
  simp [reducedJacobian2]

@[simp]
lemma reducedJacobian2_one_zero (r γ α_z δ_z : ℝ) :
    reducedJacobian2 r γ α_z δ_z 1 0 = (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) := by
  simp [reducedJacobian2]

@[simp]
lemma reducedJacobian2_one_one (r γ α_z δ_z : ℝ) :
    reducedJacobian2 r γ α_z δ_z 1 1 = -1 - γ * (α_z / δ_z) := by
  simp [reducedJacobian2]

/-- Vector-valued effective two-species adiabatic drift in slow time `τ = t / V`. -/
def adiabaticDriftVec (r γ α_z δ_z b : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => adiabaticDriftX r γ α_z δ_z b (u 0) (u 1)
  | 1 => adiabaticDriftY r γ α_z δ_z b (u 0) (u 1)

@[simp]
lemma adiabaticDriftVec_zero (r γ α_z δ_z b : ℝ) (u : Fin 2 → ℝ) :
    adiabaticDriftVec r γ α_z δ_z b u 0 = adiabaticDriftX r γ α_z δ_z b (u 0) (u 1) := by
  simp [adiabaticDriftVec]

@[simp]
lemma adiabaticDriftVec_one (r γ α_z δ_z b : ℝ) (u : Fin 2 → ℝ) :
    adiabaticDriftVec r γ α_z δ_z b u 1 = adiabaticDriftY r γ α_z δ_z b (u 0) (u 1) := by
  simp [adiabaticDriftVec]

/-- Directional derivative of `adiabaticDriftVec` at `(1/2, 1/2)` along fluctuation vector
`ζ = (ξ_x, ξ_y)` with tuned steepness `b = steadyStateSteepness γ α_z δ_z` equals
`reducedJacobian2 *ᵥ ζ`. -/
theorem hasDerivAt_adiabaticDriftVec_dir_steadyState (r γ α_z δ_z : ℝ)
    (hb : 0 < steadyStateSteepness γ α_z δ_z) (hden : 1 + γ * (α_z / δ_z) ≠ 0)
    (ζ : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt
      (fun ε : ℝ ↦
        adiabaticDriftVec r γ α_z δ_z (steadyStateSteepness γ α_z δ_z)
          (![1 / 2, 1 / 2] + ε • ζ) i)
      ((reducedJacobian2 r γ α_z δ_z).mulVec ζ i) 0 := by
  set b := steadyStateSteepness γ α_z δ_z
  have hhalf0 : (1 / 2 : ℝ) + 0 * ζ 1 = 1 / 2 := by ring
  have hhalf0' : (1 / 2 : ℝ) + 0 * ζ 0 = 1 / 2 := by ring
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [adiabaticDriftVec_zero, adiabaticDriftX, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, reducedJacobian2_zero_zero, reducedJacobian2_zero_one]
    have hsig : HasDerivAt (fun ε : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1)))
        (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1) 0 := by
      have hy : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 1) (1 * ζ 1) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 1)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argX_half_steadyState (r := r) hb hden
      rw [← hhalf0] at hbase
      have hcomp := hbase.comp (0 : ℝ) hy
      have heq : ((fun y' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgX r y')) ∘
          fun ε ↦ 1 / 2 + ε * ζ 1) =
          fun ε ↦ sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1)) := rfl
      have hd : (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * (1 * ζ 1) =
          -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1 := by ring
      rw [heq, hd] at hcomp
      exact hcomp
    have hx : HasDerivAt (fun ε : ℝ ↦ (1 / 2 + ε * ζ 0) * (1 + γ * (α_z / δ_z)))
        (1 * ζ 0 * (1 + γ * (α_z / δ_z))) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ζ 0)).const_add (1 / 2)).mul_const (1 + γ * (α_z / δ_z))
    have htot := hsig.sub hx
    have hd : -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1 -
        1 * ζ 0 * (1 + γ * (α_z / δ_z)) =
        (-1 - γ * (α_z / δ_z)) * ζ 0 + (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * ζ 1 := by
      ring
    rw [hd] at htot
    exact htot
  · simp only [adiabaticDriftVec_one, adiabaticDriftY, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, reducedJacobian2_one_zero, reducedJacobian2_one_one]
    have hsig : HasDerivAt (fun ε : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0)))
        ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0) 0 := by
      have hx : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 0) (1 * ζ 0) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 0)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argY_half_steadyState (r := r) hb hden
      rw [← hhalf0'] at hbase
      have hcomp := hbase.comp (0 : ℝ) hx
      have heq : ((fun x' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgY r x')) ∘
          fun ε ↦ 1 / 2 + ε * ζ 0) =
          fun ε ↦ sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0)) := rfl
      have hd : ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * (1 * ζ 0) =
          (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0 := by ring
      rw [heq, hd] at hcomp
      exact hcomp
    have hy : HasDerivAt (fun ε : ℝ ↦ (1 / 2 + ε * ζ 1) * (1 + γ * (α_z / δ_z)))
        (1 * ζ 1 * (1 + γ * (α_z / δ_z))) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ζ 1)).const_add (1 / 2)).mul_const (1 + γ * (α_z / δ_z))
    have htot := hsig.sub hy
    have hd : (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0 -
        1 * ζ 1 * (1 + γ * (α_z / δ_z)) =
        (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0 + (-1 - γ * (α_z / δ_z)) * ζ 1 := by
      ring
    rw [hd] at htot
    exact htot

/-- Exact timescale reconciliation between `reducedJacobian2` (in slow time `τ = t / V`) and the
upper-left `2 × 2` block of `jacobianSteadyState` (in fast time `τ₁ = t / V₁`):
`reducedJacobian2 i j = (V / V₁) * jacobianSteadyState i.castSucc j.castSucc` for `V, V₁ ≠ 0`. -/
theorem reducedJacobian2_eq_rescaled_jacobianSteadyState (r γ α_z δ_z : ℝ) {V V₁ : ℝ}
    (hV : V ≠ 0) (hV₁ : V₁ ≠ 0) (i j : Fin 2) :
    reducedJacobian2 r γ α_z δ_z i j =
      (V / V₁) * jacobianSteadyState r γ α_z δ_z V V₁ i.castSucc j.castSucc := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
      reducedJacobian2_zero_zero, reducedJacobian2_zero_one, reducedJacobian2_one_zero,
      reducedJacobian2_one_one, jacobianSteadyState_zero_zero, jacobianSteadyState_zero_one,
      jacobianSteadyState_one_zero, jacobianSteadyState_one_one] <;>
    field_simp [hV, hV₁]

/-- Disproof of the literal submatrix claim: whenever `V ≠ V₁` (with `V ≠ 0`, `0 ≤ γ`,
`0 ≤ α_z`, `0 < δ_z`), `reducedJacobian2` differs at entry `(0, 0)` (and hence as a `2 × 2`
matrix) from removing row 3 and column 3 of `jacobianSteadyState`. -/
theorem reducedJacobian2_ne_submatrix_of_ne (r : ℝ) {γ α_z δ_z V V₁ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) (hV : V ≠ 0) (hne : V ≠ V₁) :
    reducedJacobian2 r γ α_z δ_z ≠
      (jacobianSteadyState r γ α_z δ_z V V₁).submatrix Fin.castSucc Fin.castSucc := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, reducedJacobian2_zero_zero,
    jacobianSteadyState_zero_zero] at h00
  have hpos : 0 < 1 + γ * (α_z / δ_z) := by positivity
  have hfac : -1 - γ * (α_z / δ_z) ≠ 0 := by linarith
  have hscale : (1 : ℝ) = V₁ / V := by
    apply mul_right_cancel₀ hfac
    simpa [one_mul] using h00
  have hVeq : V = V₁ := by
    calc
      V = V * 1 := (mul_one V).symm
      _ = V * (V₁ / V) := by rw [hscale]
      _ = V₁ := mul_div_cancel₀ V₁ hV
  exact hne hVeq

/-- Concrete counterexample at the adiabatic-regime parameters `(r, γ, α_z, δ_z, V, V₁) =
(50, 0.9, 0.4, 0.8, 10000, 200)`: the `(0, 0)` entry of `reducedJacobian2` is `-29 / 20`,
whereas the `(0, 0)` entry of `jacobianSteadyState` is `-29 / 1000`, so the two `2 × 2`
matrices are unequal. -/
theorem reducedJacobian2_fig4_counterexample :
    reducedJacobian2 50 0.9 0.4 0.8 0 0 = -29 / 20 ∧
      jacobianSteadyState 50 0.9 0.4 0.8 10000 200 0 0 = -29 / 1000 ∧
      reducedJacobian2 50 0.9 0.4 0.8 ≠
        (jacobianSteadyState 50 0.9 0.4 0.8 10000 200).submatrix
          Fin.castSucc Fin.castSucc := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [reducedJacobian2_zero_zero]
    norm_num
  · simp only [jacobianSteadyState_zero_zero]
    norm_num
  · exact reducedJacobian2_ne_submatrix_of_ne 50 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Amplified steady-state noise variance `1 + γ (α_z / δ_z) + (γ^2 / 4)(α_z / δ_z)` in the
large-`V` limit. -/
def noiseAmplificationVar (γ α_z δ_z : ℝ) : ℝ :=
  1 + γ * (α_z / δ_z) + (γ ^ 2 / 4) * (α_z / δ_z)

/-- Amplified steady-state noise amplitude `√(1 + γ (α_z / δ_z) + (γ^2 / 4)(α_z / δ_z))`. -/
def noiseAmplificationAmp (γ α_z δ_z : ℝ) : ℝ :=
  Real.sqrt (noiseAmplificationVar γ α_z δ_z)

/-- Definitional expansion of `noiseAmplificationVar`. -/
lemma noiseAmplificationVar_def (γ α_z δ_z : ℝ) :
    noiseAmplificationVar γ α_z δ_z =
      1 + γ * (α_z / δ_z) + (γ ^ 2 / 4) * (α_z / δ_z) := by
  simp [noiseAmplificationVar]

/-- Definitional expansion of `noiseAmplificationAmp`. -/
lemma noiseAmplificationAmp_def (γ α_z δ_z : ℝ) :
    noiseAmplificationAmp γ α_z δ_z =
      Real.sqrt (noiseAmplificationVar γ α_z δ_z) := by
  simp [noiseAmplificationAmp]

/-- Strict positivity of `noiseAmplificationVar` for nonnegative kinetic rates. -/
theorem noiseAmplificationVar_pos {γ α_z δ_z : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    0 < noiseAmplificationVar γ α_z δ_z := by
  rw [noiseAmplificationVar_def]
  have h1 : 0 ≤ γ * (α_z / δ_z) := mul_nonneg hγ (div_nonneg hα hδ.le)
  have h2 : 0 ≤ (γ ^ 2 / 4) * (α_z / δ_z) := by positivity
  linarith

/-- Squaring `noiseAmplificationAmp` recovers `noiseAmplificationVar`. -/
theorem noiseAmplificationAmp_sq {γ α_z δ_z : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    (noiseAmplificationAmp γ α_z δ_z) ^ 2 = noiseAmplificationVar γ α_z δ_z := by
  rw [noiseAmplificationAmp_def]
  exact Real.sq_sqrt (noiseAmplificationVar_pos hγ hα hδ).le

/-- Evaluation of `adiabaticNoiseVariance` at the steady state `(ϕ_x, ϕ_y) = (1/2, 1/2)` and
tuned steepness `b = steadyStateSteepness γ α_z δ_z`. -/
theorem adiabaticNoiseVariance_steadyState (r γ α_z δ_z : ℝ)
    (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    adiabaticNoiseVariance r γ α_z δ_z (steadyStateSteepness γ α_z δ_z) (1 / 2) (1 / 2) =
      noiseAmplificationVar γ α_z δ_z := by
  rw [adiabaticNoiseVariance_def, sigmoidArgX_half, sigmoid_zero_steadyStateSteepness hden,
    noiseAmplificationVar_def]
  ring

/-- Evaluation of `adiabaticNoiseVarianceY` at the steady state `(ϕ_x, ϕ_y) = (1/2, 1/2)` and
tuned steepness `b = steadyStateSteepness γ α_z δ_z`. -/
theorem adiabaticNoiseVarianceY_steadyState (r γ α_z δ_z : ℝ)
    (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    adiabaticNoiseVarianceY r γ α_z δ_z (steadyStateSteepness γ α_z δ_z) (1 / 2) (1 / 2) =
      noiseAmplificationVar γ α_z δ_z := by
  rw [adiabaticNoiseVarianceY_def, sigmoidArgY_half, sigmoid_zero_steadyStateSteepness hden,
    noiseAmplificationVar_def]
  ring

/-- Strict noise enhancement in large neuronal populations: when `γ ≠ 0`, `α_z > 0`, and
`δ_z > 0`, the effective noise variance strictly exceeds the uncoupled baseline
`1 + γ (α_z / δ_z)`. -/
theorem noiseAmplificationVar_gt_baseline {γ α_z δ_z : ℝ} (hγ : γ ≠ 0) (hα : 0 < α_z)
    (hδ : 0 < δ_z) :
    1 + γ * (α_z / δ_z) < noiseAmplificationVar γ α_z δ_z := by
  rw [noiseAmplificationVar_def]
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hterm : 0 < (γ ^ 2 / 4) * (α_z / δ_z) := by positivity
  linarith

/-! ### Reduced `2 × 2` power spectrum and peak frequency `ω_τ^*` -/

/-- Complex `2 × 2` Fourier resolvent matrix `Φ(ω) = -J - i ω I_2` of the reduced adiabatic
system. -/
def fourierResolvent2 (r γ α_z δ_z ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(reducedJacobian2 r γ α_z δ_z).map (algebraMap ℝ ℂ) -
    (Complex.I * Complex.ofReal ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional expansion of `fourierResolvent2`. -/
lemma fourierResolvent2_def (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2 r γ α_z δ_z ω =
      -(reducedJacobian2 r γ α_z δ_z).map (algebraMap ℝ ℂ) -
        (Complex.I * Complex.ofReal ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [fourierResolvent2]

@[simp]
lemma fourierResolvent2_zero_zero (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2 r γ α_z δ_z ω 0 0 =
      Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω := by
  simp only [fourierResolvent2_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply,
    reducedJacobian2_zero_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  change -Complex.ofReal (-1 - γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω = _
  rw [← Complex.ofReal_neg]
  congr 2
  ring

@[simp]
lemma fourierResolvent2_zero_one (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2 r γ α_z δ_z ω 0 1 =
      Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by
  simp only [fourierResolvent2_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply,
    reducedJacobian2_zero_one, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_zero, sub_zero]
  change -Complex.ofReal (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) = _
  rw [← Complex.ofReal_neg]
  congr 1
  ring

@[simp]
lemma fourierResolvent2_one_zero (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2 r γ α_z δ_z ω 1 0 =
      -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by
  simp only [fourierResolvent2_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply,
    reducedJacobian2_one_zero, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_zero, sub_zero]
  change -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) = _
  rfl

@[simp]
lemma fourierResolvent2_one_one (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2 r γ α_z δ_z ω 1 1 =
      Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω := by
  simp only [fourierResolvent2_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply,
    reducedJacobian2_one_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  change -Complex.ofReal (-1 - γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω = _
  rw [← Complex.ofReal_neg]
  congr 2
  ring

/-- Closed-form determinant of the `2 × 2` Fourier resolvent `Φ(ω)`. -/
theorem det_fourierResolvent2 (r γ α_z δ_z ω : ℝ) :
    (fourierResolvent2 r γ α_z δ_z ω).det =
      (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) ^ 2 +
        (Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))) ^ 2 := by
  rw [Matrix.det_fin_two, fourierResolvent2_zero_zero, fourierResolvent2_zero_one,
    fourierResolvent2_one_zero, fourierResolvent2_one_one]
  ring

/-- Real and imaginary parts of `det Φ(ω)`. -/
theorem det_fourierResolvent2_re_im (r γ α_z δ_z ω : ℝ) :
    ((fourierResolvent2 r γ α_z δ_z ω).det).re =
        (1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2 - ω ^ 2 ∧
      ((fourierResolvent2 r γ α_z δ_z ω).det).im =
        -2 * (1 + γ * (α_z / δ_z)) * ω := by
  rw [det_fourierResolvent2]
  constructor <;>
    · simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring

/-- Non-vanishing of `det Φ(ω)` for all real frequencies `ω` when `γ ≥ 0`, `α_z ≥ 0`, and
`δ_z > 0`. -/
theorem det_fourierResolvent2_ne_zero {r γ α_z δ_z ω : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z)
    (hδ : 0 < δ_z) :
    (fourierResolvent2 r γ α_z δ_z ω).det ≠ 0 := by
  intro hdet
  rcases det_fourierResolvent2_re_im r γ α_z δ_z ω with ⟨hre, him⟩
  rw [hdet, Complex.zero_re] at hre
  rw [hdet, Complex.zero_im] at him
  have ha0 : 0 < 1 + γ * (α_z / δ_z) := by
    have hprod : 0 ≤ γ * (α_z / δ_z) := mul_nonneg hγ (div_nonneg hα hδ.le)
    linarith
  have hω : ω = 0 := by
    have hmul : (-2 * (1 + γ * (α_z / δ_z))) * ω = 0 := him.symm
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact h2
  subst hω
  have ha0_sq : 0 < (1 + γ * (α_z / δ_z)) ^ 2 := sq_pos_of_pos ha0
  have hw0_sq : 0 ≤ ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2 := sq_nonneg _
  linarith

/-- Explicit inverse `Φ(ω)⁻¹` of the reduced `2 × 2` Fourier resolvent matrix. -/
def fourierResolvent2Inv (r γ α_z δ_z ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((fourierResolvent2 r γ α_z δ_z ω).det)⁻¹ •
    Matrix.of
      ![![Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω,
          -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))],
        ![Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
          Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω]]

/-- Definitional expansion of `fourierResolvent2Inv`. -/
lemma fourierResolvent2Inv_def (r γ α_z δ_z ω : ℝ) :
    fourierResolvent2Inv r γ α_z δ_z ω =
      ((fourierResolvent2 r γ α_z δ_z ω).det)⁻¹ •
        Matrix.of
          ![![Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω,
              -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))],
            ![Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
              Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω]] := by
  simp [fourierResolvent2Inv]

/-- Right inverse property `Φ(ω) * Φ(ω)⁻¹ = I₂` whenever `det Φ(ω) ≠ 0`. -/
theorem fourierResolvent2_mul_inv {r γ α_z δ_z ω : ℝ}
    (hdet : (fourierResolvent2 r γ α_z δ_z ω).det ≠ 0) :
    fourierResolvent2 r γ α_z δ_z ω * fourierResolvent2Inv r γ α_z δ_z ω = 1 := by
  rw [fourierResolvent2Inv_def, Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      fourierResolvent2_zero_zero, fourierResolvent2_zero_one, fourierResolvent2_one_zero,
      fourierResolvent2_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, smul_eq_mul]
  · have hnum :
        (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) +
          Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) =
        (fourierResolvent2 r γ α_z δ_z ω).det := by
      rw [det_fourierResolvent2]
      ring
    rw [hnum, inv_mul_cancel₀ hdet]
  · have hnum :
        (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) +
          Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) = 0 := by
      ring
    rw [hnum, mul_zero]
    simp
  · have hnum :
        -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) +
          (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) = 0 := by
      ring
    rw [hnum, mul_zero]
    simp
  · have hnum :
        -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) +
          (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) =
        (fourierResolvent2 r γ α_z δ_z ω).det := by
      rw [det_fourierResolvent2]
      ring
    rw [hnum, inv_mul_cancel₀ hdet]

/-- Left inverse property `Φ(ω)⁻¹ * Φ(ω) = I₂` whenever `det Φ(ω) ≠ 0`. -/
theorem inv_mul_fourierResolvent2 {r γ α_z δ_z ω : ℝ}
    (hdet : (fourierResolvent2 r γ α_z δ_z ω).det ≠ 0) :
    fourierResolvent2Inv r γ α_z δ_z ω * fourierResolvent2 r γ α_z δ_z ω = 1 := by
  rw [fourierResolvent2Inv_def, Matrix.smul_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      fourierResolvent2_zero_zero, fourierResolvent2_zero_one, fourierResolvent2_one_zero,
      fourierResolvent2_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, smul_eq_mul]
  · have hnum :
        (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) +
          -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) =
        (fourierResolvent2 r γ α_z δ_z ω).det := by
      rw [det_fourierResolvent2]
      ring
    rw [hnum, inv_mul_cancel₀ hdet]
  · have hnum :
        (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) +
          -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) = 0 := by
      ring
    rw [hnum, mul_zero]
    simp
  · have hnum :
        Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) +
          (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            -Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) = 0 := by
      ring
    rw [hnum, mul_zero]
    simp
  · have hnum :
        Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) *
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) +
          (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) *
            (Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) =
        (fourierResolvent2 r γ α_z δ_z ω).det := by
      rw [det_fourierResolvent2]
      ring
    rw [hnum, inv_mul_cancel₀ hdet]

/-- Reduced `2 × 2` power spectral density matrix `P^(2)(ω)` of the adiabatic neuronal system. -/
def powerSpectrum2 (r γ α_z δ_z ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.ofReal (noiseAmplificationVar γ α_z δ_z) •
    (fourierResolvent2Inv r γ α_z δ_z ω * Matrix.of ![![(1 : ℂ), 1], ![1, 1]] *
      (fourierResolvent2Inv r γ α_z δ_z ω)ᴴ)

/-- Definitional expansion of `powerSpectrum2`. -/
lemma powerSpectrum2_def (r γ α_z δ_z ω : ℝ) :
    powerSpectrum2 r γ α_z δ_z ω =
      Complex.ofReal (noiseAmplificationVar γ α_z δ_z) •
        (fourierResolvent2Inv r γ α_z δ_z ω * Matrix.of ![![(1 : ℂ), 1], ![1, 1]] *
          (fourierResolvent2Inv r γ α_z δ_z ω)ᴴ) := by
  simp [powerSpectrum2]

/-- Exact squared-modulus denominator `det(Φ₂(ω)) * star(det(Φ₂(ω)))` of the reduced two-species
power spectrum. -/
theorem mul_star_det_fourierResolvent2 (r γ α_z δ_z ω : ℝ) :
    (fourierResolvent2 r γ α_z δ_z ω).det * star ((fourierResolvent2 r γ α_z δ_z ω).det) =
      Complex.ofReal
        ((ω ^ 2 -
            ((1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 +
          4 * (1 + γ * (α_z / δ_z)) ^ 2 * ω ^ 2) := by
  rw [det_fourierResolvent2]
  have hstar :
      star ((Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) ^ 2 +
        (Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))) ^ 2) =
      (Complex.ofReal (1 + γ * (α_z / δ_z)) + Complex.I * Complex.ofReal ω) ^ 2 +
        (Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))) ^ 2 := by
    simp only [Complex.star_def, map_add, map_pow, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hstar]
  calc ((Complex.ofReal (1 + γ * (α_z / δ_z)) - Complex.I * Complex.ofReal ω) ^ 2 +
          (Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))) ^ 2) *
        ((Complex.ofReal (1 + γ * (α_z / δ_z)) + Complex.I * Complex.ofReal ω) ^ 2 +
          (Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2))) ^ 2)
    _ = ((Complex.ofReal (1 + γ * (α_z / δ_z)) ^ 2 + Complex.I ^ 2 * Complex.ofReal ω ^ 2 +
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2) -
          2 * Complex.I * Complex.ofReal (1 + γ * (α_z / δ_z)) * Complex.ofReal ω) *
        ((Complex.ofReal (1 + γ * (α_z / δ_z)) ^ 2 + Complex.I ^ 2 * Complex.ofReal ω ^ 2 +
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2) +
          2 * Complex.I * Complex.ofReal (1 + γ * (α_z / δ_z)) * Complex.ofReal ω) := by ring
    _ = (Complex.ofReal ω ^ 2 - (Complex.ofReal (1 + γ * (α_z / δ_z)) ^ 2 +
            Complex.ofReal ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 +
          4 * Complex.ofReal (1 + γ * (α_z / δ_z)) ^ 2 * Complex.ofReal ω ^ 2 := by
        have hI4 : Complex.I ^ 4 = 1 := by
          calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [Complex.I_sq]
            _ = 1 := by norm_num
        ring_nf
        simp only [Complex.I_sq, hI4]
        ring
    _ = Complex.ofReal
          ((ω ^ 2 -
              ((1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 +
            4 * (1 + γ * (α_z / δ_z)) ^ 2 * ω ^ 2) := by
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_ofNat]

/-- Closed-form diagonal power spectrum `(P^(2)(ω))_{11}` of the excitatory population `X`. -/
theorem powerSpectrum2_00_eq (r γ α_z δ_z ω : ℝ) :
    powerSpectrum2 r γ α_z δ_z ω 0 0 =
      Complex.ofReal (noiseAmplificationVar γ α_z δ_z *
        (((1 + γ * (α_z / δ_z) - (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2 + ω ^ 2) /
          ((ω ^ 2 -
            ((1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 +
            4 * (1 + γ * (α_z / δ_z)) ^ 2 * ω ^ 2))) := by
  let a0 : ℝ := 1 + γ * (α_z / δ_z)
  let w0 : ℝ := (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)
  let d : ℂ := (fourierResolvent2 r γ α_z δ_z ω).det
  have hentry :
      powerSpectrum2 r γ α_z δ_z ω 0 0 =
        Complex.ofReal (noiseAmplificationVar γ α_z δ_z) *
          (((Complex.ofReal a0 - Complex.I * Complex.ofReal ω - Complex.ofReal w0) *
              (Complex.ofReal a0 + Complex.I * Complex.ofReal ω - Complex.ofReal w0)) *
            (d * star d)⁻¹) := by
    simp only [powerSpectrum2_def, fourierResolvent2Inv_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, star_mul', map_inv₀, Complex.star_def, map_sub,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, a0, w0, d]
    ring
  have hnum :
      (Complex.ofReal a0 - Complex.I * Complex.ofReal ω - Complex.ofReal w0) *
        (Complex.ofReal a0 + Complex.I * Complex.ofReal ω - Complex.ofReal w0) =
      Complex.ofReal ((a0 - w0) ^ 2 + ω ^ 2) := by
    calc (Complex.ofReal a0 - Complex.I * Complex.ofReal ω - Complex.ofReal w0) *
          (Complex.ofReal a0 + Complex.I * Complex.ofReal ω - Complex.ofReal w0)
      _ = (Complex.ofReal a0 - Complex.ofReal w0) ^ 2 -
            Complex.I ^ 2 * Complex.ofReal ω ^ 2 := by ring
      _ = (Complex.ofReal a0 - Complex.ofReal w0) ^ 2 + Complex.ofReal ω ^ 2 := by
            rw [Complex.I_sq]
            ring
      _ = Complex.ofReal ((a0 - w0) ^ 2 + ω ^ 2) := by
            simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
  rw [hentry, hnum]
  have hden : d * star d =
      Complex.ofReal ((ω ^ 2 - (a0 ^ 2 + w0 ^ 2)) ^ 2 + 4 * a0 ^ 2 * ω ^ 2) :=
    mul_star_det_fourierResolvent2 r γ α_z δ_z ω
  rw [hden]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, a0, w0]

/-- Closed-form diagonal power spectrum `(P^(2)(ω))_{22}` of the inhibitory population `Y`. -/
theorem powerSpectrum2_11_eq (r γ α_z δ_z ω : ℝ) :
    powerSpectrum2 r γ α_z δ_z ω 1 1 =
      Complex.ofReal (noiseAmplificationVar γ α_z δ_z *
        (((1 + γ * (α_z / δ_z) + (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2 + ω ^ 2) /
          ((ω ^ 2 -
            ((1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 +
            4 * (1 + γ * (α_z / δ_z)) ^ 2 * ω ^ 2))) := by
  let a0 : ℝ := 1 + γ * (α_z / δ_z)
  let w0 : ℝ := (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)
  let d : ℂ := (fourierResolvent2 r γ α_z δ_z ω).det
  have hentry :
      powerSpectrum2 r γ α_z δ_z ω 1 1 =
        Complex.ofReal (noiseAmplificationVar γ α_z δ_z) *
          (((Complex.ofReal a0 - Complex.I * Complex.ofReal ω + Complex.ofReal w0) *
              (Complex.ofReal a0 + Complex.I * Complex.ofReal ω + Complex.ofReal w0)) *
            (d * star d)⁻¹) := by
    simp only [powerSpectrum2_def, fourierResolvent2Inv_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, star_mul', map_inv₀, Complex.star_def, map_sub,
      map_mul, Complex.conj_ofReal, Complex.conj_I, a0, w0, d]
    ring
  have hnum :
      (Complex.ofReal a0 - Complex.I * Complex.ofReal ω + Complex.ofReal w0) *
        (Complex.ofReal a0 + Complex.I * Complex.ofReal ω + Complex.ofReal w0) =
      Complex.ofReal ((a0 + w0) ^ 2 + ω ^ 2) := by
    calc (Complex.ofReal a0 - Complex.I * Complex.ofReal ω + Complex.ofReal w0) *
          (Complex.ofReal a0 + Complex.I * Complex.ofReal ω + Complex.ofReal w0)
      _ = (Complex.ofReal a0 + Complex.ofReal w0) ^ 2 -
            Complex.I ^ 2 * Complex.ofReal ω ^ 2 := by ring
      _ = (Complex.ofReal a0 + Complex.ofReal w0) ^ 2 + Complex.ofReal ω ^ 2 := by
            rw [Complex.I_sq]
            ring
      _ = Complex.ofReal ((a0 + w0) ^ 2 + ω ^ 2) := by
            simp only [Complex.ofReal_add, Complex.ofReal_pow]
  rw [hentry, hnum]
  have hden : d * star d =
      Complex.ofReal ((ω ^ 2 - (a0 ^ 2 + w0 ^ 2)) ^ 2 + 4 * a0 ^ 2 * ω ^ 2) :=
    mul_star_det_fourierResolvent2 r γ α_z δ_z ω
  rw [hden]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, a0, w0]

/-- Analytical spectral peak frequency `ω_τ^*` of the reduced two-species power spectrum. -/
def peakFreq2 (r γ α_z δ_z : ℝ) : ℝ :=
  (1 + γ * (α_z / δ_z)) * Real.sqrt (1 + (r ^ 2 / 16) * (1 - γ * (α_z / δ_z)) ^ 2)

/-- Definitional expansion of `peakFreq2`. -/
lemma peakFreq2_def (r γ α_z δ_z : ℝ) :
    peakFreq2 r γ α_z δ_z =
      (1 + γ * (α_z / δ_z)) * Real.sqrt (1 + (r ^ 2 / 16) * (1 - γ * (α_z / δ_z)) ^ 2) := by
  simp [peakFreq2]

/-- Positivity of `peakFreq2` when `γ ≥ 0`, `α_z ≥ 0`, and `δ_z > 0`. -/
theorem peakFreq2_pos {r γ α_z δ_z : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    0 < peakFreq2 r γ α_z δ_z := by
  rw [peakFreq2_def]
  have ha0 : 0 < 1 + γ * (α_z / δ_z) := by
    have hprod : 0 ≤ γ * (α_z / δ_z) := mul_nonneg hγ (div_nonneg hα hδ.le)
    linarith
  have hrad : 0 < 1 + (r ^ 2 / 16) * (1 - γ * (α_z / δ_z)) ^ 2 := by positivity
  exact mul_pos ha0 (Real.sqrt_pos.mpr hrad)

/-- Exact squared-frequency identity `(ω_τ^*)^2 = a_0^2 + w_0^2` expressing `(peakFreq2)^2` as the
sum of squares of the real and off-diagonal parts of `reducedJacobian2`. -/
theorem peakFreq2_sq_eq (r γ α_z δ_z : ℝ) :
    (peakFreq2 r γ α_z δ_z) ^ 2 =
      (1 + γ * (α_z / δ_z)) ^ 2 + ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2 := by
  rw [peakFreq2_def, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Global minimization of the leading resonant denominator term `(ω^2 - (a_0^2 + w_0^2))^2 ≥ 0`
at `ω = peakFreq2 r γ α_z δ_z`. -/
theorem resonantTerm2_minimized_at_peakFreq2 (r γ α_z δ_z ω : ℝ) :
    0 ≤ (ω ^ 2 - ((1 + γ * (α_z / δ_z)) ^ 2 +
        ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 ∧
      ((peakFreq2 r γ α_z δ_z) ^ 2 - ((1 + γ * (α_z / δ_z)) ^ 2 +
        ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) ^ 2 = 0 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [peakFreq2_sq_eq, sub_self, sq, mul_zero]

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness at the benchmark parameter set
`(r, γ, α_z, δ_z, V, V₁) = (50, 0.9, 0.4, 0.8, 200, 100)`: all standing kinetic-rate,
steepness-positivity, strict noise-amplification, and positive peak-frequency inequalities hold
simultaneously. -/
theorem benchmarkParameters_joint_witness :
    let r : ℝ := 50
    let γ : ℝ := 0.9
    let α_z : ℝ := 0.4
    let δ_z : ℝ := 0.8
    let V : ℝ := 200
    let V₁ : ℝ := 100
    0 < r ∧ 0 < γ ∧ 0 < α_z ∧ 0 < δ_z ∧ 0 < V ∧ 0 < V₁ ∧
      0 < 1 - γ * (α_z / δ_z) ∧
      0 < steadyStateSteepness γ α_z δ_z ∧
      1 + γ * (α_z / δ_z) < noiseAmplificationVar γ α_z δ_z ∧
      0 < peakFreq2 r γ α_z δ_z := by
  intro r γ α_z δ_z V V₁
  refine ⟨by norm_num [r], by norm_num [γ], by norm_num [α_z], by norm_num [δ_z],
    by norm_num [V], by norm_num [V₁], ?_, ?_, ?_, ?_⟩
  · norm_num [γ, α_z, δ_z]
  · rw [steadyStateSteepness_def]
    norm_num [γ, α_z, δ_z]
  · exact noiseAmplificationVar_gt_baseline (by norm_num [γ]) (by norm_num [α_z])
      (by norm_num [δ_z])
  · exact peakFreq2_pos (by norm_num [γ]) (by norm_num [α_z]) (by norm_num [δ_z])

end

end Papers.arxiv_2606_19181
