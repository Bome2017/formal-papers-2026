module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Georg Brachtendorf, Kai Bittner, "A
   Multirate Transient Simulation Technique for Circuits described by Integro-Differential
   Equations", arXiv:2609.25854, https://arxiv.org/abs/2609.25854. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25854.MultirateDAE
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Constant-Frequency Periodic Dirac Kernels and Fourier-Series Representation

This module formalizes Sections 4 and 5 of Hans Georg Brachtendorf and Kai Bittner,
*A Multirate Transient Simulation Technique for Circuits described by Integro-Differential
Equations* (`arXiv:2609.25854`), under standard Lean axioms.

## Main declarations

* `bivariateMeasureConv`, `periodicDirac`, `periodicDiracKernel`, `periodicDirac_sift`,
  `SatisfiesMeasureKernelEq1`, `SatisfiesMeasureKernelEq2`: Radon-measure formulation of the
  bivariate convolution with the periodic Dirac distribution `δ(\hat{t} - ω₀ τ)` on `𝕋`, the
  sift identity, and Reduction Theorems `(70)`, `(eq.5a)`, and `(60)`.
* `CStateVec`, `COpMat`, `realToComplex`, `opMatToComplex`, `opMatToComplexCLM`: complexified
  `ℂ^N` state and matrix operator carriers.
* `xHatCoeff`, `xHatCoeff_neg`, `hasSum_xHatCoeff_fourier`: the Fourier-series expansion `(eq.6)`
  in `tHat ∈ 𝕋` and conjugate symmetry `\hat{x}_{-k}(τ) = \hat{x}_k^*(τ)`.
* `fourierCoeff_constFreqConv`, `constFreqConv_hasSum_modes`: modal convolution expansion `(8a)`.
* `angFourier`, `angFourier_modulated_causal_conv`: angular-frequency Fourier transform `(eq.8)`
  sending the `k`-th modulated causal convolution to `H(ω + k ω₀) (\hat{X}_k(ω))`.
* `fourier_orthogonality_haar`, `fourier_orthogonality_volume`, `SatisfiesWeakKernelEq1`,
  `SatisfiesWeakKernelEq2`, `weakKernel_of_fourierSeries`, `bandpass_twoModeApprox_error`:
  orthogonality on `𝕋` (`2π δ_{kl}` under `volume`), Theorem 5.1 (`(80)`), and the
  `k = ± 1` bandpass truncation of Remark 5.1 (distinct from Theorem 5.1).
* `weakPeriodicDiracSum_hasSum`, `weakPeriodicDiracSum_hasSum_of_c2`,
  `c2_periodic_summable_fourierCoeff`: Theorem 5.2, weak distributional convergence of
  `∑_k (1 / (2π)) h(τ) e^{-j k ω₀ τ} e^{j k \hat{t}}` to `h(τ) δ(ω₀ τ - \hat{t})` against any
  periodic test function with summable Fourier coefficients (in particular every `C²` periodic test
  function).
* `constFreqWitness`: non-degenerate `N = 2` constant-frequency coupled witness verifying the
  periodic Dirac kernel identities, weak Fourier-series kernel compatibility `(80)`, Fourier-series
  expansion, modal convolution `(8a)`, and angular-frequency transfer identity `(eq.8)`.
* `characteristic_60_upperLimit_counterexample`, `theorem_5_2_negFreq_counterexample`: Lean
  counterexamples documenting the `(60)` upper-limit typo `\int_{-\infty}^\tau` and the signed
  `\frac{1}{ω₀}` scaling step (`|ω₀| / ω₀` for `ω₀ = -2` and division by `ω₀ = 0`) in the
  proof of Theorem 5.2.

## Source correspondence

* Section 4 preamble and Theorem 4.1 (`(70)`): `periodicDirac`, `periodicDiracKernel`,
  `SatisfiesMeasureKernelEq1`, `SatisfiesMeasureKernelEq2`,
  `satisfiesMeasureKernelEq1_periodicDirac`, `satisfiesMeasureKernelEq2_periodicDirac`.
* `(eq.5a)` and `(60)`: `bivariateMeasureConv_periodicDirac_eq_constFreqConv`,
  `bivariateMeasureConv_periodicDirac_along_characteristic`.
* `(eq.6)` and conjugate symmetry `\hat{x}_{-k}(τ) = \hat{x}_k^*(τ)`: `xHatCoeff`,
  `xHatCoeff_neg`, `hasSum_xHatCoeff_fourier`, `c2_periodic_summable_fourierCoeff`.
* `(8a)` and `(eq.8)`: `fourierCoeff_constFreqConv`, `constFreqConv_hasSum_modes`,
  `angFourier`, `angFourier_modulated_causal_conv`.
* Theorem 5.1 (`(80)`) and Remark 5.1 (bandpass truncation): `fourier_orthogonality_haar`,
  `fourier_orthogonality_volume`, `SatisfiesWeakKernelEq1`, `SatisfiesWeakKernelEq2`,
  `weakKernel_of_fourierSeries`, `bandpass_twoModeApprox_error`.
* Theorem 5.2: `weakPeriodicDiracSum_hasSum`,
  `weakPeriodicDiracSum_hasSum_of_c2`.

## Formalization notes

* In Section 4, `(60)` (line 473) writes `\int_{-\infty}^\tau h(t - \tau') \hat{x}(...) d\tau'`
  instead of `\int_{-\infty}^t` (disproved for `t ≠ τ` in
  `characteristic_60_upperLimit_counterexample`).
* In Section 5, the proof of Theorem 5.2 (lines 581–586) writes
  `\frac{1}{ω₀} δ(τ - \hat{t}/ω₀)` without `|ω₀|` or `ω₀ ≠ 0`, introducing the signed Jacobian
  factor `|ω₀| / ω₀ = -1` for `ω₀ < 0` and dividing by `ω₀ = 0`, whereas Theorem 5.2
  itself (`h(τ) δ(ω₀ τ - \hat{t})`) holds for all `ω₀ ∈ ℝ` (`weakPeriodicDiracSum_hasSum`,
  disproving the signed factor at `ω₀ = -2` while confirming `ω₀ = -2` and `ω₀ = 0` in
  `theorem_5_2_negFreq_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_25854

open MeasureTheory AddCircle Complex
open scoped Convolution ENNReal FourierTransform Topology

/-! ### Section 4: Periodic Dirac distribution and constant-frequency reduction -/

/-- The periodic Dirac probability measure `δ_a` on `Torus = ℝ ⧸ 2πℤ` centered at `a : Torus`. -/
abbrev periodicDirac (a : Torus) : Measure Torus := Measure.dirac a

/-- Constant-frequency kernel measure family `μ(τ') := δ_{((ω₀ * τ' : ℝ) : Torus)}` modeling
`\hat{h}(τ, \hat{t}) = h(τ) δ(\hat{t} - ω₀ τ)`. -/
def periodicDiracKernel (ω₀ τ : ℝ) : Measure Torus :=
  periodicDirac ((ω₀ * τ : ℝ) : Torus)

lemma periodicDiracKernel_def (ω₀ τ : ℝ) :
    periodicDiracKernel ω₀ τ = periodicDirac ((ω₀ * τ : ℝ) : Torus) := rfl

/-- Sift property of the periodic Dirac measure on `Torus`: `∫ t', g(u - t') ∂δ_a(t') = g(u - a)`
for every function `g : Torus → E`. -/
theorem periodicDirac_sift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a u : Torus) (g : Torus → E) :
    (∫ t' : Torus, g (u - t') ∂periodicDirac a) = g (u - a) :=
  integral_dirac _ a

/-- Direct sift property `∫ t', g t' ∂δ_a = g a`. -/
theorem integral_periodicDirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : Torus) (g : Torus → E) :
    (∫ t' : Torus, g t' ∂periodicDirac a) = g a :=
  integral_dirac _ a

/-- Measure-valued first kernel-compatibility identity for a kernel family
`\hat{h}(s, t') = h(s) dμ(s)(t')` on `Torus`. -/
def SatisfiesMeasureKernelEq1 {N : ℕ} (h : ℝ → OpMat N)
    (μ : ℝ → Measure Torus) (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N)
    (t τ' : ℝ) (θ : Torus) : Prop :=
  h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)) =
    ∫ t' : Torus, h (t - τ') (xHat τ' t')
      ∂Measure.map (fun s : Torus ↦ ((phase ω t : ℝ) : Torus) + θ - s) (μ (t - τ'))

lemma satisfiesMeasureKernelEq1_def {N : ℕ} (h : ℝ → OpMat N)
    (μ : ℝ → Measure Torus) (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N)
    (t τ' : ℝ) (θ : Torus) :
    SatisfiesMeasureKernelEq1 h μ ω xHat t τ' θ ↔
      h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, h (t - τ') (xHat τ' t')
          ∂Measure.map (fun s : Torus ↦ ((phase ω t : ℝ) : Torus) + θ - s) (μ (t - τ')) :=
  Iff.rfl

/-- Measure-valued second kernel-compatibility identity for `\hat{h}(τ', t') = h(τ') dμ(τ')(t')`. -/
def SatisfiesMeasureKernelEq2 {N : ℕ} (h : ℝ → OpMat N)
    (μ : ℝ → Measure Torus) (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N)
    (t τ' : ℝ) (θ : Torus) : Prop :=
  h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)) =
    ∫ t' : Torus, h τ' (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')) ∂μ τ'

lemma satisfiesMeasureKernelEq2_def {N : ℕ} (h : ℝ → OpMat N)
    (μ : ℝ → Measure Torus) (ω : ℝ → ℝ) (xHat : ℝ → Torus → StateVec N)
    (t τ' : ℝ) (θ : Torus) :
    SatisfiesMeasureKernelEq2 h μ ω xHat t τ' θ ↔
      h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)) =
        ∫ t' : Torus, h τ' (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')) ∂μ τ' :=
  Iff.rfl

/-- Bivariate convolution generalized to a `τ'`-dependent periodic measure kernel
`μ : ℝ → Measure Torus`, namely
`∫_{-∞}^τ ∫_𝕋 h(τ - τ') \hat{x}(τ', \hat{t} - t') dμ_{τ - τ'}(t') dτ'`. -/
def bivariateMeasureConv {N : ℕ} (h : ℝ → OpMat N) (μ : ℝ → Measure Torus)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) : StateVec N :=
  ∫ τ' in Set.Iic τ, ∫ t' : Torus, h (τ - τ') (xHat τ' (tHat - t')) ∂μ (τ - τ')

lemma bivariateMeasureConv_def {N : ℕ} (h : ℝ → OpMat N) (μ : ℝ → Measure Torus)
    (xHat : ℝ → Torus → StateVec N) :
    bivariateMeasureConv h μ xHat = fun τ tHat ↦
      ∫ τ' in Set.Iic τ, ∫ t' : Torus, h (τ - τ') (xHat τ' (tHat - t')) ∂μ (τ - τ') := rfl

@[simp, grind =]
lemma bivariateMeasureConv_apply {N : ℕ} (h : ℝ → OpMat N) (μ : ℝ → Measure Torus)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) :
    bivariateMeasureConv h μ xHat τ tHat =
      ∫ τ' in Set.Iic τ, ∫ t' : Torus, h (τ - τ') (xHat τ' (tHat - t')) ∂μ (τ - τ') := rfl

/-- Second measure-kernel compatibility identity for the periodic Dirac kernel:
inserting `\hat{h}(τ', t') = h(τ') δ(t' - ω₀ τ')` holds identically. -/
theorem satisfiesMeasureKernelEq2_periodicDirac {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesMeasureKernelEq2 h (periodicDiracKernel ω₀) (fun _ ↦ ω₀) xHat t τ' θ := by
  rw [satisfiesMeasureKernelEq2_def, periodicDiracKernel, integral_periodicDirac]
  simp only [phase_apply]
  have harg : ((ω₀ * t : ℝ) : Torus) + θ - ((ω₀ * τ' : ℝ) : Torus) =
      ((ω₀ * (t - τ') : ℝ) : Torus) + θ := by
    rw [add_sub_right_comm, ← AddCircle.coe_sub]; congr 2; ring
  rw [harg]

/-- First measure-kernel compatibility identity for the periodic Dirac kernel: integrating
against the shifted periodic Dirac kernel `δ(\hat{t} - ω₀(t - τ'))` at `\hat{t} = ω₀ t + θ - t'`
recovers `h(t - τ') \hat{x}(τ', ω₀ τ' + θ)`. -/
theorem satisfiesMeasureKernelEq1_periodicDirac {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesMeasureKernelEq1 h (periodicDiracKernel ω₀) (fun _ ↦ ω₀) xHat t τ' θ := by
  rw [satisfiesMeasureKernelEq1_def]
  dsimp [periodicDiracKernel, periodicDirac, phase_apply]
  rw [Measure.map_dirac' (f := fun s : Torus ↦ ((ω₀ * t : ℝ) : Torus) + θ - s)
      (measurable_const.sub measurable_id), ← periodicDirac, integral_periodicDirac]
  have harg : ((ω₀ * t : ℝ) : Torus) + θ - ((ω₀ * (t - τ') : ℝ) : Torus) =
      ((ω₀ * τ' : ℝ) : Torus) + θ := by
    rw [add_sub_right_comm, ← AddCircle.coe_sub]; congr 2; ring
  rw [harg]

/-- With `\hat{h}(τ, \hat{t}) = h(τ) δ(\hat{t} - ω₀ τ)`, the bivariate measure convolution reduces
to the constant-frequency characteristic convolution `constFreqConv`. -/
theorem bivariateMeasureConv_periodicDirac_eq_constFreqConv {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) :
    bivariateMeasureConv h (periodicDiracKernel ω₀) xHat τ tHat =
      constFreqConv h xHat ω₀ τ tHat := by
  simp only [bivariateMeasureConv_apply, constFreqConv_apply, periodicDiracKernel]
  refine setIntegral_congr_fun measurableSet_Iic fun τ' _ ↦ ?_
  rw [integral_periodicDirac]

/-- Shifted periodic-Dirac bivariate convolution representation on `[0, ∞)`. -/
theorem bivariateMeasureConv_periodicDirac_eq_Ici {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (tHat : Torus) :
    bivariateMeasureConv h (periodicDiracKernel ω₀) xHat τ tHat =
      ∫ τ' in Set.Ici (0 : ℝ), h τ' (xHat (τ - τ') (tHat - ((ω₀ * τ' : ℝ) : Torus))) := by
  rw [bivariateMeasureConv_periodicDirac_eq_constFreqConv, constFreqConv_eq_Ici]

/-- Evaluating the periodic-Dirac bivariate convolution along the characteristic `(t, ω₀ t + θ)`
with upper integral bound `t` gives `univariateConv h (x_θ) t`. -/
theorem bivariateMeasureConv_periodicDirac_along_characteristic {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    (xHat : ℝ → Torus → StateVec N) (t : ℝ) (θ : Torus) :
    bivariateMeasureConv h (periodicDiracKernel ω₀) xHat t (((ω₀ * t : ℝ) : Torus) + θ) =
      univariateConv h (xTheta (fun _ ↦ ω₀) xHat θ) t := by
  rw [bivariateMeasureConv_periodicDirac_eq_constFreqConv, constFreqConv_along_characteristic]

/-- Any solution of the corrected constant-frequency multirate integro-PDE driven by
`bivariateMeasureConv h (periodicDiracKernel ω₀)` restricts along every characteristic curve to a
solution of the univariate integro-DAE. -/
theorem isIntegroDaeSolution_along_characteristic_of_periodicDirac {N : ℕ}
    {q i : StateVec N → StateVec N} {h : ℝ → OpMat N} {ω₀ : ℝ}
    {sHat : ℝ → Torus → StateVec N} {x₀ : Torus → StateVec N}
    {s : ℝ → StateVec N} {xHat : ℝ → Torus → StateVec N} {θ : Torus}
    (hpde : IsCorrectedMultirateIntegroPde q i (fun _ ↦ ω₀)
      (bivariateMeasureConv h (periodicDiracKernel ω₀)) sHat x₀ xHat)
    (hsrc : ∀ t : ℝ, sHat t (((ω₀ * t : ℝ) : Torus) + θ) = s t) :
    IsIntegroDaeSolution q i h s (x₀ θ) (xTheta (fun _ ↦ ω₀) xHat θ) := by
  have hpde' : IsCorrectedMultirateIntegroPde q i (fun _ ↦ ω₀)
      (fun xh τ tHat ↦ constFreqConv h xh ω₀ τ tHat) sHat x₀ xHat := by
    refine ⟨fun τ u ↦ ?_, hpde.2⟩
    obtain ⟨D, ω', hD, hω, heq⟩ := hpde.1 τ u
    rw [bivariateMeasureConv_periodicDirac_eq_constFreqConv] at heq
    exact ⟨D, ω', hD, hω, heq⟩
  exact isIntegroDaeSolution_along_characteristic_of_constFreq hpde' hsrc

/-! ### Section 5: Complexified carriers, Fourier series, and angular Fourier transforms -/

/-- Complex `N`-dimensional state space `ℂ^N` equipped with the Euclidean norm. -/
abbrev CStateVec (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-- Complexified continuous linear operator space modeling `N × N` impulse-response matrices. -/
abbrev COpMat (N : ℕ) := CStateVec N →L[ℂ] CStateVec N

/-- Canonical isometric real-linear embedding `ℝ^N → ℂ^N`. -/
def realToComplex {N : ℕ} : StateVec N →L[ℝ] CStateVec N :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ
    ∘L (ContinuousLinearMap.pi fun j : Fin N ↦
      Complex.ofRealCLM ∘L (EuclideanSpace.proj j : StateVec N →L[ℝ] ℝ))

@[simp]
lemma realToComplex_apply {N : ℕ} (v : StateVec N) (j : Fin N) :
    realToComplex v j = ((v j : ℝ) : ℂ) := rfl

lemma realToComplex_apply_toLp {N : ℕ} (v : StateVec N) :
    realToComplex v = WithLp.toLp 2 (fun j ↦ ((v j : ℝ) : ℂ)) := rfl

@[simp]
lemma norm_realToComplex {N : ℕ} (v : StateVec N) : ‖realToComplex v‖ = ‖v‖ := by
  simp only [PiLp.norm_eq_of_L2, realToComplex_apply, Complex.norm_real]

/-- Real part projection `ℂ^N →L[ℝ] ℝ^N`. -/
def stateReProj {N : ℕ} : CStateVec N →L[ℝ] StateVec N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun j : Fin N ↦
      Complex.reCLM ∘L ((EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).restrictScalars ℝ))

/-- Imaginary part projection `ℂ^N →L[ℝ] ℝ^N`. -/
def stateImProj {N : ℕ} : CStateVec N →L[ℝ] StateVec N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun j : Fin N ↦
      Complex.imCLM ∘L ((EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).restrictScalars ℝ))

@[simp]
lemma stateReProj_apply {N : ℕ} (z : CStateVec N) (j : Fin N) :
    stateReProj z j = (z j).re := rfl

@[simp]
lemma stateImProj_apply {N : ℕ} (z : CStateVec N) (j : Fin N) :
    stateImProj z j = (z j).im := rfl

private lemma stateReProj_smul_complex {N : ℕ} (c : ℂ) (z : CStateVec N) :
    stateReProj (c • z) = c.re • stateReProj z - c.im • stateImProj z := by
  ext j; simp [stateReProj_apply, stateImProj_apply]

private lemma stateImProj_smul_complex {N : ℕ} (c : ℂ) (z : CStateVec N) :
    stateImProj (c • z) = c.re • stateImProj z + c.im • stateReProj z := by
  ext j; simp [stateReProj_apply, stateImProj_apply]

/-- Extension of a real continuous linear operator `A : StateVec N →L[ℝ] StateVec N` to a
complex continuous linear operator `CStateVec N →L[ℂ] CStateVec N` via `A (re z) + i A (im z)`. -/
def opMatToComplex {N : ℕ} (A : OpMat N) : COpMat N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ realToComplex (A (stateReProj z)) +
        Complex.I • realToComplex (A (stateImProj z))
      map_add' := fun x y ↦ by
        simp only [map_add]
        module
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, stateReProj_smul_complex, stateImProj_smul_complex,
          map_sub, map_add, map_smul]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, realToComplex_apply,
          smul_eq_mul]
        apply Complex.ext
        · simp
        · simp }

lemma opMatToComplex_apply {N : ℕ} (A : OpMat N) (z : CStateVec N) :
    opMatToComplex A z =
      realToComplex (A (stateReProj z)) + Complex.I • realToComplex (A (stateImProj z)) := rfl

@[simp]
lemma opMatToComplex_realToComplex {N : ℕ} (A : OpMat N) (v : StateVec N) :
    opMatToComplex A (realToComplex v) = realToComplex (A v) := by
  have hre : stateReProj (realToComplex v) = v := by ext k; simp
  have him : stateImProj (realToComplex v) = 0 := by ext k; simp
  rw [opMatToComplex_apply, hre, him, map_zero, map_zero, smul_zero, add_zero]

lemma opMatToComplex_add {N : ℕ} (A B : OpMat N) :
    opMatToComplex (A + B) = opMatToComplex A + opMatToComplex B := by
  ext z j; simp [opMatToComplex_apply]; ring

lemma opMatToComplex_smul {N : ℕ} (c : ℝ) (A : OpMat N) :
    opMatToComplex (c • A) = (c : ℂ) • opMatToComplex A := by
  ext z j; simp [opMatToComplex_apply]; ring

@[simp]
lemma opMatToComplex_zero {N : ℕ} : opMatToComplex (0 : OpMat N) = 0 := by
  ext z j; simp [opMatToComplex_apply]

lemma norm_opMatToComplex_le {N : ℕ} (A : OpMat N) : ‖opMatToComplex A‖ ≤ 2 * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hzr : ‖stateReProj z‖ ≤ ‖z‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have hre : |(z k).re| ≤ ‖z k‖ := Complex.abs_re_le_norm (z k)
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
      (by linarith [abs_nonneg (z k).re]) hre
  have hzi : ‖stateImProj z‖ ≤ ‖z‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have him : |(z k).im| ≤ ‖z k‖ := Complex.abs_im_le_norm (z k)
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
      (by linarith [abs_nonneg (z k).im]) him
  rw [opMatToComplex_apply]
  calc ‖realToComplex (A (stateReProj z)) + Complex.I • realToComplex (A (stateImProj z))‖
      ≤ ‖realToComplex (A (stateReProj z))‖ + ‖Complex.I • realToComplex (A (stateImProj z))‖ :=
        norm_add_le _ _
    _ = ‖A (stateReProj z)‖ + ‖A (stateImProj z)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, norm_realToComplex, norm_realToComplex]
    _ ≤ ‖A‖ * ‖stateReProj z‖ + ‖A‖ * ‖stateImProj z‖ :=
        add_le_add (A.le_opNorm _) (A.le_opNorm _)
    _ ≤ ‖A‖ * ‖z‖ + ‖A‖ * ‖z‖ := by gcongr
    _ = 2 * ‖A‖ * ‖z‖ := by ring

/-- Bundled continuous real-linear embedding `OpMat N →L[ℝ] COpMat N` wrapping `opMatToComplex`. -/
def opMatToComplexCLM {N : ℕ} : OpMat N →L[ℝ] COpMat N :=
  LinearMap.mkContinuous
    { toFun := opMatToComplex
      map_add' := opMatToComplex_add
      map_smul' := fun c A ↦ by
        rw [opMatToComplex_smul]
        rfl }
    2 fun A ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_opMatToComplex_le A

@[simp]
lemma opMatToComplexCLM_apply {N : ℕ} (A : OpMat N) :
    opMatToComplexCLM A = opMatToComplex A := rfl

/-- Explicit formula `_root_.fourier (T := 2 * π) k (t : Torus) = exp (I * k * t)`. -/
lemma fourier_twoPi_coe (k : ℤ) (t : ℝ) :
    _root_.fourier (T := 2 * Real.pi) k (t : Torus) = Complex.exp (Complex.I * k * t) := by
  rw [_root_.fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Fourier coefficient `\hat{x}_k(τ)` of `\hat{x}(τ, \hat{t})` with respect to the circle
variable `\hat{t} ∈ 𝕋`, normalized by `(2π)⁻¹ ∫_𝕋 e^{-j k \hat{t}} \hat{x}(τ, \hat{t}) d\hat{t}`. -/
def xHatCoeff {N : ℕ} (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (k : ℤ) : CStateVec N :=
  fourierCoeff (fun tHat : Torus ↦ realToComplex (xHat τ tHat)) k

lemma xHatCoeff_def {N : ℕ} (xHat : ℝ → Torus → StateVec N) (τ : ℝ) (k : ℤ) :
    xHatCoeff xHat τ k = fourierCoeff (fun tHat : Torus ↦ realToComplex (xHat τ tHat)) k := rfl

/-- Coordinatewise expression for `xHatCoeff`. -/
lemma xHatCoeff_coord {N : ℕ} {xHat : ℝ → Torus → StateVec N}
    (hx : ∀ τ : ℝ, Integrable (fun tHat : Torus ↦ xHat τ tHat) haarAddCircle)
    (τ : ℝ) (k : ℤ) (j : Fin N) :
    xHatCoeff xHat τ k j =
      fourierCoeff (fun tHat : Torus ↦ ((xHat τ tHat j : ℝ) : ℂ)) k := by
  let projJ : CStateVec N →L[ℂ] ℂ := EuclideanSpace.proj j
  have h1 := projJ.fourierCoeff_comp (realToComplex.integrable_comp (hx τ)) k
  simpa [projJ, xHatCoeff, realToComplex_apply] using h1.symm

/-- Conjugate symmetry of Fourier modes for real signals: `\hat{x}_{-k}(τ) = \hat{x}_k^*(τ)`. -/
theorem xHatCoeff_neg {N : ℕ} {xHat : ℝ → Torus → StateVec N}
    (hx : ∀ τ : ℝ, Integrable (fun tHat : Torus ↦ xHat τ tHat) haarAddCircle)
    (τ : ℝ) (k : ℤ) (j : Fin N) :
    xHatCoeff xHat τ (-k) j = starRingEnd ℂ (xHatCoeff xHat τ k j) := by
  rw [xHatCoeff_coord hx τ (-k) j, xHatCoeff_coord hx τ k j, fourierCoeff, fourierCoeff,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun tHat ↦ ?_)
  simp [smul_eq_mul]

/-- Pointwise Fourier-series reconstruction in `\hat{t} ∈ 𝕋` under coordinatewise summability of
the Fourier coefficients. -/
theorem hasSum_xHatCoeff_fourier {N : ℕ} {xHat : ℝ → Torus → StateVec N} {τ : ℝ}
    (hcont : Continuous (xHat τ))
    (hsum : ∀ j : Fin N, Summable fun k : ℤ ↦ xHatCoeff xHat τ k j)
    (tHat : Torus) :
    HasSum (fun k : ℤ ↦ (_root_.fourier (T := 2 * Real.pi) k tHat) • xHatCoeff xHat τ k)
      (realToComplex (xHat τ tHat)) := by
  have hx : Integrable (xHat τ) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport hcont (HasCompactSupport.of_compactSpace _)
  have hcoord : ∀ j : Fin N, HasSum
      (fun k : ℤ ↦ (_root_.fourier (T := 2 * Real.pi) k tHat) • xHatCoeff xHat τ k j)
      ((realToComplex (xHat τ tHat)) j) := fun j ↦ by
    let fj : C(Torus, ℂ) :=
      ⟨fun u ↦ ((xHat τ u j : ℝ) : ℂ), Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj j : StateVec N →L[ℝ] ℝ).continuous.comp hcont)⟩
    have hsum_fj : Summable (fourierCoeff (⇑fj)) := by
      convert hsum j using 1
      ext k
      exact (xHatCoeff_coord (fun _ ↦ hx) τ k j).symm
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fj tHat
    refine hpt.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul, fj, ContinuousMap.coe_mk]
    have hcx : xHatCoeff xHat τ k j = fourierCoeff (fun u ↦ ((xHat τ u j : ℝ) : ℂ)) k :=
      xHatCoeff_coord (fun _ ↦ hx) τ k j
    rw [hcx, mul_comm]
  have hvec : HasSum (fun k : ℤ ↦ WithLp.toLp 2 fun j : Fin N ↦
      (_root_.fourier (T := 2 * Real.pi) k tHat) • xHatCoeff xHat τ k j)
      (WithLp.toLp 2 fun j : Fin N ↦ realToComplex (xHat τ tHat) j) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ ℂ)).symm.hasSum.mpr
      (Pi.hasSum.mpr hcoord)
  exact hvec

/-- Every `C²` periodic complex function on `Torus` has summable Fourier coefficients (`O(k⁻²)`),
so its Fourier series converges pointwise and uniformly on `𝕋`. -/
theorem c2_periodic_summable_fourierCoeff (φ : Torus → ℂ)
    (hdiff : ContDiff ℝ 2 (fun t : ℝ ↦ φ (t : Torus))) :
    Summable (fourierCoeff φ) := by
  let g : ℝ → ℂ := fun t ↦ φ (t : Torus)
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp [g]; congr 1; exact AddCircle.coe_add_period (2 * Real.pi) t
  have hC : ∃ M : ℝ, ∀ k : ℤ, k ≠ 0 → ‖fourierCoeff φ k‖ ≤ M / (k : ℝ) ^ 2 := by
    let M0 : ℝ := sSup ((fun t ↦ ‖iteratedDeriv 2 g t‖) '' Set.Icc 0 (2 * Real.pi))
    have hbd : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
        ‖iteratedDeriv 2 g t‖ ≤ M0 := fun t ht ↦ by
      refine le_csSup ?_ ⟨t, ht, rfl⟩
      exact (isCompact_Icc.image
        ((hdiff.continuous_iteratedDeriv 2 le_rfl).norm)).bddAbove
    refine ⟨|M0|, fun k hk ↦ ?_⟩
    have hcoef_eq : fourierCoeff φ k =
        fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) g k :=
      TauCeti.fourierCoeff_eq_fourierCoeffOn 0 φ k
    have hit := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi)
      (k := 2) hdiff hper 0 k le_rfl
    have hnorm_it : ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos)
        (iteratedDeriv 2 g) k‖ ≤ M0 :=
      TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 Real.two_pi_pos)
        (fun x hx ↦ hbd x (Set.Ioc_subset_Icc_self (by simpa [zero_add] using hx))) k
    rw [hcoef_eq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfactor : (2 * (Real.pi : ℂ) * Complex.I * k / ((2 * Real.pi : ℝ) : ℂ)) ^ 2 =
        -((k : ℂ) ^ 2) := by
      push_cast
      field_simp [hpi]
      rw [Complex.I_sq]
    have hnorm_eq : ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) g k‖ *
        (k : ℝ) ^ 2 =
        ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) (iteratedDeriv 2 g) k‖ := by
      dsimp only [g]
      rw [hit, norm_mul, hfactor, norm_neg, norm_pow]
      simp [sq_abs, mul_comm]
    have hpos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [le_div_iff₀ hpos, hnorm_eq]
    exact hnorm_it.trans (le_abs_self M0)
  obtain ⟨M, hM⟩ := hC
  have hsum_inv : Summable (fun k : ℤ ↦ M / (k : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hint : Summable (fun k : ℤ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · exact hnat
      · simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using hnat
    simpa [div_eq_mul_inv] using hint.mul_left M
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ ↦ M / (k : ℝ) ^ 2) hsum_inv ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_
  simpa using fun h0 ↦ hk (hM k h0)

/-- Measure-preserving shear invariance `(τ', u) ↦ (τ', u - ω₀ τ')` on `ℝ × Torus`. -/
private lemma integrable_shear_prod {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → Torus → E) (ω₀ : ℝ)
    (hg : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod haarAddCircle)) :
    Integrable (fun p : ℝ × Torus ↦ g p.1 (p.2 - ((ω₀ * p.1 : ℝ) : Torus)))
      ((volume : Measure ℝ).prod haarAddCircle) := by
  let e : (ℝ × Torus) ≃ᵐ (ℝ × Torus) :=
    { toFun := fun p ↦ (p.1, p.2 - ((ω₀ * p.1 : ℝ) : Torus))
      invFun := fun p ↦ (p.1, p.2 + ((ω₀ * p.1 : ℝ) : Torus))
      left_inv := fun ⟨τ', tHat⟩ ↦ by simp
      right_inv := fun ⟨τ', tHat⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk
        (measurable_snd.sub ((AddCircle.continuous_mk' _).measurable.comp
          (continuous_const.mul continuous_fst).measurable))
      measurable_invFun := measurable_fst.prodMk
        (measurable_snd.add ((AddCircle.continuous_mk' _).measurable.comp
          (continuous_const.mul continuous_fst).measurable)) }
  have hmp : MeasurePreserving e
      ((volume : Measure ℝ).prod haarAddCircle) ((volume : Measure ℝ).prod haarAddCircle) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply e.measurable (hs.prod ht)]
    have hpre : e ⁻¹' (s ×ˢ t) =
        {p : ℝ × Torus | p.1 ∈ s ∧ p.2 - ((ω₀ * p.1 : ℝ) : Torus) ∈ t} := rfl
    rw [Measure.prod_apply (e.measurable (hs.prod ht)), hpre]
    have hsec : ∀ τ' : ℝ,
        haarAddCircle (Prod.mk τ' ⁻¹' {p : ℝ × Torus | p.1 ∈ s ∧
          p.2 - ((ω₀ * p.1 : ℝ) : Torus) ∈ t}) =
          s.indicator (fun _ ↦ haarAddCircle t) τ' := fun τ' ↦ by
      classical
      by_cases hτ : τ' ∈ s
      · rw [Set.indicator_of_mem hτ]
        have hset : Prod.mk τ' ⁻¹' {p : ℝ × Torus | p.1 ∈ s ∧
            p.2 - ((ω₀ * p.1 : ℝ) : Torus) ∈ t} =
            (fun u : Torus ↦ u - ((ω₀ * τ' : ℝ) : Torus)) ⁻¹' t := by
          ext u; simp [hτ]
        rw [hset]
        have hm : MeasurableSet ((fun u : Torus ↦ u - ((ω₀ * τ' : ℝ) : Torus)) ⁻¹' t) :=
          ht.preimage (measurable_id.sub measurable_const)
        have h1 := lintegral_indicator_const (μ := haarAddCircle) hm (1 : ℝ≥0∞)
        have h2 := lintegral_indicator_const (μ := haarAddCircle) ht (1 : ℝ≥0∞)
        rw [one_mul] at h1 h2
        have hinv := lintegral_sub_right_eq_self (t.indicator fun _ ↦ (1 : ℝ≥0∞))
          ((ω₀ * τ' : ℝ) : Torus) (μ := haarAddCircle)
        rw [← h1]
        refine (lintegral_congr fun x ↦ ?_).trans (hinv.trans h2)
        simp [Set.indicator_apply]
      · rw [Set.indicator_of_notMem hτ]
        have hset : Prod.mk τ' ⁻¹' {p : ℝ × Torus | p.1 ∈ s ∧
            p.2 - ((ω₀ * p.1 : ℝ) : Torus) ∈ t} = ∅ := by
          ext u; simp [hτ]
        simp [hset]
    simp_rw [hsec]
    rw [lintegral_indicator_const hs, mul_comm]
  exact (hmp.integrable_comp_emb (g := Function.uncurry g) e.measurableEmbedding).mpr hg

/-- Modal convolution identity at Fourier mode `k`: for causal `h` and integrable slices,
the `k`-th Fourier coefficient of `constFreqConv h xHat ω₀ τ` equals
`∫_0^∞ h(τ') e^{-j k ω₀ τ'} \hat{x}_k(τ - τ') dτ'`. -/
theorem fourierCoeff_constFreqConv {N : ℕ} {h : ℝ → OpMat N}
    {xHat : ℝ → Torus → StateVec N} (ω₀ τ : ℝ) (k : ℤ)
    (hx_int : ∀ τ' ≥ 0, Integrable (fun u : Torus ↦ xHat (τ - τ') u) haarAddCircle)
    (hh_int : Integrable (fun p : ℝ × Torus ↦
      if 0 ≤ p.1 then h p.1 (xHat (τ - p.1) p.2) else 0)
      ((volume : Measure ℝ).prod haarAddCircle)) :
    fourierCoeff (fun tHat : Torus ↦ realToComplex (constFreqConv h xHat ω₀ τ tHat)) k =
      ∫ τ' in Set.Ici (0 : ℝ),
        (Complex.exp (-Complex.I * k * ω₀ * τ')) •
          (opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k)) := by
  let g : ℝ → Torus → StateVec N :=
    fun τ' u ↦ if 0 ≤ τ' then h τ' (xHat (τ - τ') u) else 0
  have hint_g : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod haarAddCircle) :=
    hh_int
  have hint_shear : Integrable (fun p : ℝ × Torus ↦ g p.1 (p.2 - ((ω₀ * p.1 : ℝ) : Torus)))
      ((volume : Measure ℝ).prod haarAddCircle) :=
    integrable_shear_prod g ω₀ hint_g
  have hmp_swap : MeasurePreserving (Prod.swap : Torus × ℝ → ℝ × Torus)
      (haarAddCircle.prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod haarAddCircle) :=
    Measure.measurePreserving_swap
  have hint_swap : Integrable (fun p : Torus × ℝ ↦ g p.2 (p.1 - ((ω₀ * p.2 : ℝ) : Torus)))
      (haarAddCircle.prod (volume : Measure ℝ)) :=
    (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_shear
  have hint_prod : Integrable (fun p : Torus × ℝ ↦
      _root_.fourier (T := 2 * Real.pi) (-k) p.1 •
        realToComplex (g p.2 (p.1 - ((ω₀ * p.2 : ℝ) : Torus))))
      (haarAddCircle.prod (volume : Measure ℝ)) := by
    have hint_c := realToComplex.integrable_comp hint_swap
    have hbdd : Continuous (fun p : Torus × ℝ ↦
        _root_.fourier (T := 2 * Real.pi) (-k) p.1) :=
      (_root_.fourier (T := 2 * Real.pi) (-k)).continuous.comp continuous_fst
    refine hint_c.bdd_smul 1 hbdd.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [fourier_apply, Circle.norm_coe]
  have hae_τ : ∀ᵐ tHat : Torus ∂haarAddCircle,
      Integrable (fun τ' : ℝ ↦ g τ' (tHat - ((ω₀ * τ' : ℝ) : Torus))) :=
    ((integrable_prod_iff hint_swap.aestronglyMeasurable).mp hint_swap).1
  have hshift : ∀ tHat : Torus,
      constFreqConv h xHat ω₀ τ tHat =
        ∫ τ' : ℝ, g τ' (tHat - ((ω₀ * τ' : ℝ) : Torus)) := fun tHat ↦ by
    rw [constFreqConv_eq_Ici]
    have hcongr : ∫ τ' in Set.Ici (0 : ℝ),
        h τ' (xHat (τ - τ') (tHat - ((ω₀ * τ' : ℝ) : Torus))) =
        ∫ τ' in Set.Ici (0 : ℝ), g τ' (tHat - ((ω₀ * τ' : ℝ) : Torus)) :=
      setIntegral_congr_fun measurableSet_Ici fun τ' hτ' ↦ by
        simp [g, Set.mem_Ici.mp hτ']
    rw [hcongr]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ))
      (s := Set.Ici (0 : ℝ)) fun τ' hτ' ↦ by
        have hlt : ¬ (0 ≤ τ') := fun h0 ↦ hτ' h0
        simp [g, hlt]
  have hstep : (fun tHat : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) tHat •
      realToComplex (constFreqConv h xHat ω₀ τ tHat)) =ᵐ[haarAddCircle]
      fun tHat : Torus ↦ ∫ τ' : ℝ, _root_.fourier (T := 2 * Real.pi) (-k) tHat •
        realToComplex (g τ' (tHat - ((ω₀ * τ' : ℝ) : Torus))) := by
    filter_upwards [hae_τ] with tHat hτ_int
    rw [hshift tHat, ← realToComplex.integral_comp_comm hτ_int, ← integral_smul]
  rw [fourierCoeff, integral_congr_ae hstep, integral_integral_swap hint_prod]
  have h_inner : ∀ τ' : ℝ,
      (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) (-k) tHat •
          realToComplex (g τ' (tHat - ((ω₀ * τ' : ℝ) : Torus))) ∂haarAddCircle) =
        if 0 ≤ τ' then
          Complex.exp (-Complex.I * k * ω₀ * τ') •
            opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k)
        else 0 := fun τ' ↦ by
    by_cases h0 : 0 ≤ τ'
    · simp only [h0, ↓reduceIte, g]
      have htransl := integral_add_right_eq_self
        (fun u : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) u •
          realToComplex (h τ' (xHat (τ - τ') (u - ((ω₀ * τ' : ℝ) : Torus)))))
        ((ω₀ * τ' : ℝ) : Torus) (μ := haarAddCircle)
      have hrew : (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) (-k) tHat •
          realToComplex (h τ' (xHat (τ - τ') (tHat - ((ω₀ * τ' : ℝ) : Torus)))) ∂haarAddCircle) =
          ∫ u : Torus, (_root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ' : ℝ) : Torus) *
            _root_.fourier (T := 2 * Real.pi) (-k) u) •
            realToComplex (h τ' (xHat (τ - τ') u)) ∂haarAddCircle := by
        rw [← htransl]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [add_sub_cancel_right]
        simp only [_root_.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
        rw [mul_comm (AddCircle.toCircle _ : ℂ)]
      rw [hrew]
      have hexp_eq : _root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ' : ℝ) : Torus) =
          Complex.exp (-Complex.I * k * ω₀ * τ') := by
        rw [fourier_twoPi_coe]
        congr 1
        push_cast; ring
      have hint_u : Integrable (fun u : Torus ↦
          _root_.fourier (T := 2 * Real.pi) (-k) u •
            realToComplex (xHat (τ - τ') u)) haarAddCircle :=
        (realToComplex.integrable_comp (hx_int τ' h0)).fourier_smul (-k)
      have hsm : (∫ u : Torus, (_root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ' : ℝ) : Torus) *
          _root_.fourier (T := 2 * Real.pi) (-k) u) •
            realToComplex (h τ' (xHat (τ - τ') u)) ∂haarAddCircle) =
          _root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ' : ℝ) : Torus) •
            ∫ u : Torus, _root_.fourier (T := 2 * Real.pi) (-k) u •
              realToComplex (h τ' (xHat (τ - τ') u)) ∂haarAddCircle := by
        simp_rw [mul_smul]
        exact integral_smul _ _
      rw [hsm, hexp_eq]
      congr 1
      have hcomm := (opMatToComplex (h τ')).integral_comp_comm hint_u
      simp_rw [map_smul, opMatToComplex_realToComplex] at hcomm
      exact hcomm
    · simp only [h0, ↓reduceIte, g, map_zero, smul_zero, integral_zero]
  simp_rw [h_inner]
  symm
  have hcongr : ∫ τ' in Set.Ici (0 : ℝ),
      (Complex.exp (-Complex.I * k * ω₀ * τ')) •
        (opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k)) =
      ∫ τ' in Set.Ici (0 : ℝ),
        if 0 ≤ τ' then
          Complex.exp (-Complex.I * k * ω₀ * τ') •
            opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k)
        else 0 :=
    setIntegral_congr_fun measurableSet_Ici fun τ' hτ' ↦ by
      simp [Set.mem_Ici.mp hτ']
  rw [hcongr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ))
    (s := Set.Ici (0 : ℝ)) fun τ' hτ' ↦ by
      have hlt : ¬ (0 ≤ τ') := fun h0 ↦ hτ' h0
      simp [hlt]

/-- Pointwise modal series expansion for `constFreqConv h xHat ω₀ τ tHat`. -/
theorem constFreqConv_hasSum_modes {N : ℕ} {h : ℝ → OpMat N}
    {xHat : ℝ → Torus → StateVec N} (ω₀ τ : ℝ)
    (hcont : Continuous (constFreqConv h xHat ω₀ τ))
    (hx_int : ∀ τ' ≥ 0, Integrable (fun u : Torus ↦ xHat (τ - τ') u) haarAddCircle)
    (hh_int : Integrable (fun p : ℝ × Torus ↦
      if 0 ≤ p.1 then h p.1 (xHat (τ - p.1) p.2) else 0)
      ((volume : Measure ℝ).prod haarAddCircle))
    (hsum : ∀ j : Fin N, Summable fun k : ℤ ↦
      (∫ τ' in Set.Ici (0 : ℝ),
        (Complex.exp (-Complex.I * k * ω₀ * τ')) •
          (opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k))) j)
    (tHat : Torus) :
    HasSum (fun k : ℤ ↦ (_root_.fourier (T := 2 * Real.pi) k tHat) •
      (∫ τ' in Set.Ici (0 : ℝ),
        (Complex.exp (-Complex.I * k * ω₀ * τ')) •
          (opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k))))
      (realToComplex (constFreqConv h xHat ω₀ τ tHat)) := by
  let gHat : ℝ → Torus → StateVec N := fun _ u ↦ constFreqConv h xHat ω₀ τ u
  have hsum' : ∀ j : Fin N, Summable fun k : ℤ ↦ xHatCoeff gHat τ k j := fun j ↦ by
    convert hsum j using 1
    ext k
    exact congrArg (fun v : CStateVec N ↦ v j) (fourierCoeff_constFreqConv ω₀ τ k hx_int hh_int)
  have hs := hasSum_xHatCoeff_fourier (xHat := gHat) (τ := τ) hcont hsum' tHat
  refine hs.congr_fun fun k ↦ ?_
  have hfc := fourierCoeff_constFreqConv ω₀ τ k hx_int hh_int
  rw [← hfc]
  rfl

/-- Angular-frequency Fourier transform `𝓕_ω f(ω) := ∫_{-∞}^∞ e^{-i ω t} f(t) dt = 𝓕 f (ω / 2π)`
matching the engineering transfer convention `h(t) ↔ H(ω)`. -/
def angFourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ω : ℝ) : E :=
  𝓕 f (ω / (2 * Real.pi))

lemma angFourier_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ω : ℝ) : angFourier f ω = 𝓕 f (ω / (2 * Real.pi)) := rfl

/-- Explicit integral formula `angFourier f ω = ∫ t, exp (-I * ω * t) • f t` matching
engineering Laplace/Fourier notation. -/
theorem angFourier_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ω : ℝ) :
    angFourier f ω = ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t := by
  rw [angFourier, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine congrArg (fun c : ℂ ↦ c • f t) ?_
  congr 1
  push_cast
  field_simp [hpi]

/-- Frequency-shift property of the angular Fourier transform: modulating by `e^{-j k ω₀ t}` shifts
the transfer function `H(ω)` to `H(ω + k ω₀)`. -/
theorem angFourier_modulated_impulse {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ) (k : ℤ) (ω : ℝ) :
    angFourier (fun t ↦ Complex.exp (-Complex.I * k * ω₀ * t) • opMatToComplex (h t)) ω =
      angFourier (fun t ↦ opMatToComplex (h t)) (ω + k * ω₀) := by
  rw [angFourier_eq_integral, angFourier_eq_integral]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_smul, ← Complex.exp_add]
  refine congrArg (fun c : ℂ ↦ c • opMatToComplex (h t)) ?_
  congr 1
  push_cast
  ring

/-- For causal `h ∈ L¹` and `\hat{x}_k ∈ L¹`, the angular Fourier transform of the `k`-th
modulated convolution integral `∫_0^∞ h(τ') e^{-j k ω₀ τ'} \hat{x}_k(τ - τ') dτ'` equals
`H(ω + k ω₀) (\hat{X}_k(ω))`. -/
theorem angFourier_modulated_causal_conv {N : ℕ} {h : ℝ → OpMat N}
    (hc : IsCausal h) (hh : Integrable h)
    {xk : ℝ → CStateVec N} (hxk : Integrable xk)
    (ω₀ : ℝ) (k : ℤ) (ω : ℝ) :
    angFourier (fun τ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        (Complex.exp (-Complex.I * k * ω₀ * τ')) • (opMatToComplex (h τ') (xk (τ - τ')))) ω =
      (angFourier (fun t ↦ opMatToComplex (h t)) (ω + k * ω₀)) (angFourier xk ω) := by
  let hmod : ℝ → COpMat N := fun τ' ↦
    Complex.exp (-Complex.I * k * ω₀ * τ') • opMatToComplex (h τ')
  have hh_c : Integrable (fun τ' ↦ opMatToComplex (h τ')) :=
    opMatToComplexCLM.integrable_comp hh
  have hhmod_int : Integrable hmod := by
    have hcont : Continuous (fun τ' : ℝ ↦ Complex.exp (-Complex.I * k * ω₀ * τ')) := by fun_prop
    refine hh_c.norm.mono' (hcont.aestronglyMeasurable.smul hh_c.aestronglyMeasurable)
      (.of_forall fun τ' ↦ ?_)
    have hexp_norm : ‖Complex.exp (-Complex.I * (k : ℂ) * (ω₀ : ℂ) * (τ' : ℂ))‖ = 1 := by
      have harg : -Complex.I * (k : ℂ) * (ω₀ : ℂ) * (τ' : ℂ) =
          ((-(k * ω₀ * τ') : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [hmod, norm_smul, hexp_norm, one_mul, le_refl]
  have hconv_eq : (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
      Complex.exp (-Complex.I * k * ω₀ * τ') • opMatToComplex (h τ') (xk (τ - τ'))) =
      (hmod ⋆[ContinuousLinearMap.id ℂ (COpMat N), volume] xk) := by
    funext τ
    simp only [convolution_def, ContinuousLinearMap.id_apply, hmod, smul_apply]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ))
      (s := Set.Ici (0 : ℝ)) fun τ' hτ' ↦ ?_
    have hlt : τ' < 0 := lt_of_not_ge hτ'
    simp [hc τ' hlt]
  rw [hconv_eq, angFourier, Real.fourier_bilin_convolution_eq
    (ContinuousLinearMap.id ℂ (COpMat N)) hhmod_int hxk (ω / (2 * Real.pi))]
  change (angFourier hmod ω) (angFourier xk ω) = _
  rw [angFourier_modulated_impulse]

/-- Normalized Haar orthogonality on `Torus`:
`∫_𝕋 \overline{e^{j l t}} e^{j k t} dμ_Haar = δ_{kl}`. -/
theorem fourier_orthogonality_haar (k l : ℤ) :
    (∫ t : Torus, starRingEnd ℂ (_root_.fourier (T := 2 * Real.pi) l t) *
        _root_.fourier (T := 2 * Real.pi) k t ∂haarAddCircle) =
      if k = l then 1 else 0 := by
  have heq : (fun t : Torus ↦ starRingEnd ℂ (_root_.fourier (T := 2 * Real.pi) l t) *
      _root_.fourier (T := 2 * Real.pi) k t) =
      fun t : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-l) t •
        _root_.fourier (T := 2 * Real.pi) k t := by
    ext t; simp [smul_eq_mul]
  change (∫ t : Torus, starRingEnd ℂ (_root_.fourier (T := 2 * Real.pi) l t) *
      _root_.fourier (T := 2 * Real.pi) k t ∂haarAddCircle) = _
  rw [heq]
  change fourierCoeff (_root_.fourier (T := 2 * Real.pi) k) l = if k = l then 1 else 0
  rw [fourierCoeff_fourier, Pi.single_apply]
  congr 1; exact propext eq_comm

/-- Inner-product orthogonality on `Torus` with respect to Lebesgue `volume`:
`⟨e^{j k t}, e^{j l t}⟩ = 2π δ_{kl}`. -/
theorem fourier_orthogonality_volume (k l : ℤ) :
    (∫ t : Torus, starRingEnd ℂ (_root_.fourier (T := 2 * Real.pi) l t) *
        _root_.fourier (T := 2 * Real.pi) k t) =
      if k = l then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, real_smul, fourier_orthogonality_haar k l]
  split_ifs <;> simp

/-- Weak/Fourier-series version of the first kernel compatibility condition for a kernel series
`k ↦ c_k(t, τ')` on `𝕋`. -/
def SatisfiesWeakKernelEq1 {N : ℕ} (h : ℝ → OpMat N)
    (c : ℝ → ℝ → ℤ → COpMat N) (ω : ℝ → ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) : Prop :=
  HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
      (∫ t' : Torus, (_root_.fourier (T := 2 * Real.pi) k
          (((phase ω t : ℝ) : Torus) + θ - t')) •
        c (t - τ') τ' k (realToComplex (xHat τ' t'))))
    (realToComplex (h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ))))

lemma satisfiesWeakKernelEq1_def {N : ℕ} (h : ℝ → OpMat N)
    (c : ℝ → ℝ → ℤ → COpMat N) (ω : ℝ → ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesWeakKernelEq1 h c ω xHat t τ' θ ↔
      HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
          (∫ t' : Torus, (_root_.fourier (T := 2 * Real.pi) k
              (((phase ω t : ℝ) : Torus) + θ - t')) •
            c (t - τ') τ' k (realToComplex (xHat τ' t'))))
        (realToComplex (h (t - τ') (xHat τ' (((phase ω τ' : ℝ) : Torus) + θ)))) :=
  Iff.rfl

/-- Weak/Fourier-series version of the second kernel compatibility condition for a kernel series
`k ↦ c_k(τ')` on `𝕋`. -/
def SatisfiesWeakKernelEq2 {N : ℕ} (h : ℝ → OpMat N)
    (c : ℝ → ℤ → COpMat N) (ω : ℝ → ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) : Prop :=
  HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
      (∫ t' : Torus, (_root_.fourier (T := 2 * Real.pi) k t') •
        c τ' k (realToComplex (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')))))
    (realToComplex (h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ))))

lemma satisfiesWeakKernelEq2_def {N : ℕ} (h : ℝ → OpMat N)
    (c : ℝ → ℤ → COpMat N) (ω : ℝ → ℝ)
    (xHat : ℝ → Torus → StateVec N) (t τ' : ℝ) (θ : Torus) :
    SatisfiesWeakKernelEq2 h c ω xHat t τ' θ ↔
      HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
          (∫ t' : Torus, (_root_.fourier (T := 2 * Real.pi) k t') •
            c τ' k (realToComplex (xHat (t - τ') (((phase ω t : ℝ) : Torus) + θ - t')))))
        (realToComplex (h τ' (xHat (t - τ') (((phase ω (t - τ') : ℝ) : Torus) + θ)))) :=
  Iff.rfl

/-- Weak/distributional periodic Dirac Fourier series: pairing
`(2π)⁻¹ ∑_k h(τ) e^{-j k ω₀ τ} e^{j k \hat{t}}` against any periodic test function `φ` with
summable Fourier coefficients converges unconditionally to `φ(ω₀ τ)`. -/
theorem weakPeriodicDiracSum_hasSum (φ : Torus → ℂ)
    (hsum : Summable (fourierCoeff φ)) (hcont : Continuous φ) (ω₀ τ : ℝ) :
    HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * k * ω₀ * τ) *
        (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat))
      (φ (((ω₀ * τ : ℝ) : Torus))) := by
  have hint_eq : ∀ k : ℤ,
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat) =
        fourierCoeff φ (-k) := fun k ↦ by
    rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, real_smul, ← mul_assoc]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    rw [inv_mul_cancel₀ h2pi, one_mul]
    simp [fourierCoeff, smul_eq_mul]
  have hterm : ∀ k : ℤ,
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * k * ω₀ * τ) *
          (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat) =
        _root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ : ℝ) : Torus) *
          fourierCoeff φ (-k) := fun k ↦ by
    calc ((2 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * k * ω₀ * τ) *
          (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat)
        = Complex.exp (-Complex.I * k * ω₀ * τ) *
            (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
              (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat)) := by ring
      _ = _root_.fourier (T := 2 * Real.pi) (-k) ((ω₀ * τ : ℝ) : Torus) *
            fourierCoeff φ (-k) := by
          rw [hint_eq k, fourier_twoPi_coe]
          congr 2
          push_cast; ring
  have hpt : HasSum (fun k : ℤ ↦
      _root_.fourier (T := 2 * Real.pi) k ((ω₀ * τ : ℝ) : Torus) * fourierCoeff φ k)
      (φ ((ω₀ * τ : ℝ) : Torus)) := by
    let φc : C(Torus, ℂ) := ⟨φ, hcont⟩
    have h0 := has_pointwise_sum_fourier_series_of_summable (f := φc) hsum ((ω₀ * τ : ℝ) : Torus)
    refine h0.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul, mul_comm, φc, ContinuousMap.coe_mk]
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hpt
  refine hneg.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_def, Equiv.neg_apply]
  exact hterm k

/-- Specialization of `weakPeriodicDiracSum_hasSum` to any `C²` periodic test function `φ`. -/
theorem weakPeriodicDiracSum_hasSum_of_c2 (φ : Torus → ℂ)
    (hdiff : ContDiff ℝ 2 (fun t : ℝ ↦ φ (t : Torus))) (ω₀ τ : ℝ) :
    HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * k * ω₀ * τ) *
        (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat))
      (φ (((ω₀ * τ : ℝ) : Torus))) := by
  have hcont_lift : Continuous (fun t : ℝ ↦ φ (t : Torus)) := hdiff.continuous
  have hcont : Continuous φ :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hcont_lift
  exact weakPeriodicDiracSum_hasSum φ (c2_periodic_summable_fourierCoeff φ hdiff) hcont ω₀ τ

private lemma summable_fourierCoeff_sub_left {N : ℕ}
    (f : Torus → StateVec N)
    (hsum : ∀ j : Fin N, Summable fun k : ℤ ↦
      fourierCoeff (fun t' : Torus ↦ realToComplex (f t') j) k)
    (u0 : Torus) (j : Fin N) :
    Summable (fourierCoeff fun s : Torus ↦ realToComplex (f (u0 - s)) j) := by
  have h_coeff : ∀ k : ℤ, fourierCoeff (fun s : Torus ↦ realToComplex (f (u0 - s)) j) k =
      _root_.fourier (T := 2 * Real.pi) (-k) u0 *
        fourierCoeff (fun t' : Torus ↦ realToComplex (f t') j) (-k) := fun k ↦ by
    rw [fourierCoeff, fourierCoeff]
    have hin := integral_sub_left_eq_self
      (fun t' : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) (u0 - t') •
        realToComplex (f t') j) haarAddCircle u0
    simp_rw [sub_sub_cancel] at hin
    rw [hin]
    have hrew : (fun t' : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) (u0 - t') •
        realToComplex (f t') j) =
        fun t' : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) u0 •
          (_root_.fourier (T := 2 * Real.pi) (-(-k)) t' •
            realToComplex (f t') j) := by
      ext t'
      dsimp only
      rw [sub_eq_add_neg, _root_.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
      simp only [_root_.fourier_apply, smul_neg, neg_smul, neg_neg, smul_eq_mul, mul_assoc]
    rw [hrew, integral_smul, smul_eq_mul]
  have hsum_neg : Summable (fun k : ℤ ↦
      _root_.fourier (T := 2 * Real.pi) k u0 *
        fourierCoeff (fun t' : Torus ↦ realToComplex (f t') j) k) := by
    have hsj : Summable fun k : ℤ ↦
        ‖fourierCoeff (fun t' : Torus ↦ realToComplex (f t') j) k‖ := (hsum j).norm
    refine Summable.of_norm_bounded hsj fun k ↦ ?_
    rw [norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul]
  have hrev := (Equiv.neg ℤ).summable_iff.mpr hsum_neg
  convert hrev using 1
  ext k
  exact h_coeff k

/-- With constant frequency `ω₀`, the Fourier-series kernel
`(2π)⁻¹ ∑_k h(τ) e^{-j k ω₀ τ} e^{j k \hat{t}}` satisfies both weak kernel-compatibility equations
`SatisfiesWeakKernelEq1` and `SatisfiesWeakKernelEq2` whenever `tHat ↦ \hat{x}(τ', tHat)` has
coordinatewise summable Fourier series. -/
theorem weakKernel_of_fourierSeries {N : ℕ} (h : ℝ → OpMat N) (ω₀ : ℝ)
    {xHat : ℝ → Torus → StateVec N} (hcont : ∀ τ' : ℝ, Continuous (xHat τ'))
    (hsum : ∀ τ' : ℝ, ∀ j : Fin N, Summable fun k : ℤ ↦ xHatCoeff xHat τ' k j)
    (t τ' : ℝ) (θ : Torus) :
    SatisfiesWeakKernelEq1 h
        (fun s _ k ↦ Complex.exp (-Complex.I * k * ω₀ * s) • opMatToComplex (h s))
        (fun _ ↦ ω₀) xHat t τ' θ ∧
      SatisfiesWeakKernelEq2 h
        (fun s k ↦ Complex.exp (-Complex.I * k * ω₀ * s) • opMatToComplex (h s))
        (fun _ ↦ ω₀) xHat t τ' θ := by
  have hx_int : ∀ s : ℝ, Integrable (fun u : Torus ↦ xHat s u) haarAddCircle := fun s ↦
    Continuous.integrable_of_hasCompactSupport (hcont s) (HasCompactSupport.of_compactSpace _)
  have h_vec_hasSum : ∀ (f : Torus → CStateVec N) (a : ℝ),
      Continuous f →
      (∀ j : Fin N, Summable (fourierCoeff fun u : Torus ↦ f u j)) →
      HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        (Complex.exp (-Complex.I * k * ω₀ * a) •
          ∫ u : Torus, (_root_.fourier (T := 2 * Real.pi) k u) • f u))
        (f (((ω₀ * a : ℝ) : Torus))) := fun f a hf_cont hf_sum ↦ by
    have hcoord : ∀ j : Fin N, HasSum
        (fun k : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℂ) •
          (Complex.exp (-Complex.I * k * ω₀ * a) •
            ∫ u : Torus, (_root_.fourier (T := 2 * Real.pi) k u) • f u)) j)
        (f (((ω₀ * a : ℝ) : Torus)) j) := fun j ↦ by
      let fj : Torus → ℂ := fun u ↦ f u j
      have hfj_cont : Continuous fj :=
        (EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).continuous.comp hf_cont
      have hw := weakPeriodicDiracSum_hasSum fj (hf_sum j) hfj_cont ω₀ a
      refine hw.congr_fun fun k ↦ ?_
      have hk_int : Integrable (fun u : Torus ↦ _root_.fourier (T := 2 * Real.pi) k u • f u) :=
        Continuous.integrable_of_hasCompactSupport
          ((_root_.fourier (T := 2 * Real.pi) k).continuous.smul hf_cont)
          (HasCompactSupport.of_compactSpace _)
      have hproj : ∫ u : Torus, _root_.fourier (T := 2 * Real.pi) k u * fj u =
          (∫ u : Torus, _root_.fourier (T := 2 * Real.pi) k u • f u) j := by
        simpa [fj, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).integral_comp_comm hk_int
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hproj, ← mul_assoc]
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ ℂ)).symm.hasSum.mpr
      (Pi.hasSum.mpr hcoord)
  have hsum_coeff : ∀ s : ℝ, ∀ j : Fin N,
      Summable fun k : ℤ ↦ fourierCoeff (fun t' : Torus ↦ realToComplex (xHat s t') j) k :=
    fun s j ↦ by
      convert hsum s j using 1
      ext k; rw [xHatCoeff_coord hx_int s k j]; rfl
  let u0 : Torus := ((ω₀ * t : ℝ) : Torus) + θ
  constructor
  · rw [satisfiesWeakKernelEq1_def]
    have h_mod : HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        (Complex.exp (-Complex.I * k * ω₀ * (t - τ')) •
          ∫ t' : Torus, (_root_.fourier (T := 2 * Real.pi) k (u0 - t')) •
            realToComplex (xHat τ' t')))
        (realToComplex (xHat τ' (((phase (fun _ ↦ ω₀) τ' : ℝ) : Torus) + θ))) := by
      have hu_arg : u0 - ((ω₀ * (t - τ') : ℝ) : Torus) =
          ((phase (fun _ ↦ ω₀) τ' : ℝ) : Torus) + θ := by
        simp only [u0, phase_apply]
        rw [add_sub_right_comm, ← AddCircle.coe_sub]; congr 2; ring
      have hs := h_vec_hasSum (fun s ↦ realToComplex (xHat τ' (u0 - s))) (t - τ')
        (realToComplex.continuous.comp
          ((hcont τ').comp (by fun_prop : Continuous fun s : Torus ↦ u0 - s)))
        (summable_fourierCoeff_sub_left (xHat τ') (hsum_coeff τ') u0)
      rw [hu_arg] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [Complex.ofReal_sub]
      refine congrArg (fun v : CStateVec N ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        (Complex.exp (-Complex.I * k * ω₀ * ((t : ℂ) - τ')) • v)) ?_
      have hin := integral_sub_left_eq_self
        (fun t' : Torus ↦ (_root_.fourier (T := 2 * Real.pi) k (u0 - t')) •
          realToComplex (xHat τ' t')) (volume : Measure Torus) u0
      rw [← hin]
      refine integral_congr_ae (.of_forall fun t' ↦ ?_)
      simp only [sub_sub_cancel]
    have hop := (opMatToComplex (h (t - τ'))).hasSum h_mod
    simp only [opMatToComplex_realToComplex] at hop
    refine hop.congr_fun fun k ↦ ?_
    have hint_k : Integrable (fun t' : Torus ↦
        _root_.fourier (T := 2 * Real.pi) k (u0 - t') •
          realToComplex (xHat τ' t')) :=
      Continuous.integrable_of_hasCompactSupport
        (((_root_.fourier (T := 2 * Real.pi) k).continuous.comp
          (by fun_prop : Continuous fun t' : Torus ↦ u0 - t')).smul
          (realToComplex.continuous.comp (hcont τ'))) (HasCompactSupport.of_compactSpace _)
    have hcomm := (opMatToComplex (h (t - τ'))).integral_comp_comm hint_k
    rw [map_smul, map_smul, ← hcomm]
    refine congrArg (fun v : CStateVec N ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) • v) ?_
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun t' ↦ ?_)
    dsimp only [u0]
    simp only [phase_apply, Complex.ofReal_sub]
    rw [map_smul, smul_apply, smul_comm]
  · rw [satisfiesWeakKernelEq2_def]
    have h_mod := h_vec_hasSum (fun t' ↦ realToComplex (xHat (t - τ') (u0 - t'))) τ'
      (realToComplex.continuous.comp
        ((hcont (t - τ')).comp (by fun_prop : Continuous fun t' : Torus ↦ u0 - t')))
      (summable_fourierCoeff_sub_left (xHat (t - τ')) (hsum_coeff (t - τ')) u0)
    have hu_arg : u0 - ((ω₀ * τ' : ℝ) : Torus) =
        ((phase (fun _ ↦ ω₀) (t - τ') : ℝ) : Torus) + θ := by
      simp only [u0, phase_apply]
      rw [add_sub_right_comm, ← AddCircle.coe_sub]; congr 2; ring
    have hop := (opMatToComplex (h τ')).hasSum h_mod
    simp only [hu_arg, opMatToComplex_realToComplex] at hop
    refine hop.congr_fun fun k ↦ ?_
    have hint_k : Integrable (fun t' : Torus ↦
        _root_.fourier (T := 2 * Real.pi) k t' •
          realToComplex (xHat (t - τ') (u0 - t'))) :=
      Continuous.integrable_of_hasCompactSupport
        ((_root_.fourier (T := 2 * Real.pi) k).continuous.smul
          (realToComplex.continuous.comp ((hcont (t - τ')).comp
            (by fun_prop : Continuous fun t' : Torus ↦ u0 - t'))))
        (HasCompactSupport.of_compactSpace _)
    have hcomm := (opMatToComplex (h τ')).integral_comp_comm hint_k
    rw [map_smul, map_smul, ← hcomm]
    refine congrArg (fun v : CStateVec N ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) • v) ?_
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun t' ↦ ?_)
    dsimp only [u0]
    simp only [phase_apply]
    rw [map_smul, smul_apply, smul_comm]

/-- Bandpass two-mode truncation error bound: approximating an unconditionally convergent modal sum
by the `k = ±1` modes incurs error at most the sum of norms of the remaining modes
`k ∉ ({1, -1} : Finset ℤ)`. -/
theorem bandpass_twoModeApprox_error {N : ℕ}
    (yModes : ℤ → Torus → CStateVec N)
    (hy_sum : ∀ tHat : Torus, Summable fun k : ℤ ↦ ‖yModes k tHat‖)
    (y : Torus → CStateVec N)
    (hy : ∀ tHat : Torus, HasSum (fun k : ℤ ↦ yModes k tHat) (y tHat))
    (tHat : Torus) :
    ‖y tHat - (yModes 1 tHat + yModes (-1) tHat)‖ ≤
      ∑' k : {k : ℤ // k ≠ 1 ∧ k ≠ -1}, ‖yModes k.1 tHat‖ := by
  let S : Finset ℤ := {1, -1}
  have hfin : ∑ k ∈ S, yModes k tHat = yModes 1 tHat + yModes (-1) tHat := by
    have hne : (1 : ℤ) ≠ -1 := by decide
    simp [S, Finset.sum_pair hne]
  have hy' : HasSum (fun k : ℤ ↦ yModes k tHat)
      ((y tHat - (yModes 1 tHat + yModes (-1) tHat)) + ∑ k ∈ S, yModes k tHat) := by
    simpa [hfin, sub_add_cancel] using hy tHat
  have hcompl : HasSum (fun k : {k : ℤ // k ∉ S} ↦ yModes k.1 tHat)
      (y tHat - (yModes 1 tHat + yModes (-1) tHat)) :=
    (Finset.hasSum_compl_iff S).mpr hy'
  have hsub : HasSum (fun k : {k : ℤ // k ≠ 1 ∧ k ≠ -1} ↦ yModes k.1 tHat)
      (y tHat - (yModes 1 tHat + yModes (-1) tHat)) := by
    let e : {k : ℤ // k ≠ 1 ∧ k ≠ -1} ≃ {k : ℤ // k ∉ S} :=
      { toFun := fun k ↦ ⟨k.1, by simp [S, k.2.1, k.2.2]⟩
        invFun := fun k ↦ ⟨k.1, by
          have hk := k.2
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hk⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.hasSum_iff.mpr hcompl)
  calc ‖y tHat - (yModes 1 tHat + yModes (-1) tHat)‖
      = ‖∑' k : {k : ℤ // k ≠ 1 ∧ k ≠ -1}, yModes k.1 tHat‖ := by rw [hsub.tsum_eq]
    _ ≤ ∑' k : {k : ℤ // k ≠ 1 ∧ k ≠ -1}, ‖yModes k.1 tHat‖ :=
        norm_tsum_le_tsum_norm ((hy_sum tHat).subtype _)

/-! ### Non-vacuity witness and Section 4–5 errata counterexamples -/

private def cfWitnessM : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 2 else 3) else -1

private def cfWitnessH (τ : ℝ) : OpMat 2 :=
  if 0 ≤ τ then Real.exp (-τ) • matrixOpCLM cfWitnessM else 0

private def cfWitnessXHat (τ : ℝ) (tHat : Torus) : StateVec 2 :=
  Real.exp (-(τ ^ 2)) • WithLp.toLp 2 (fun j : Fin 2 ↦
    if j = 0 then (_root_.fourier (T := 2 * Real.pi) 1 tHat).re
    else (_root_.fourier (T := 2 * Real.pi) 1 tHat).im)

private lemma cfWitnessH_isCausal : IsCausal cfWitnessH := fun _ ht ↦ by
  simp [cfWitnessH, not_le.mpr ht]

private lemma cfWitnessH_integrable : Integrable cfWitnessH := by
  have hexp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Set.Ici 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have heq : cfWitnessH = (Set.Ici (0 : ℝ)).indicator
      (fun τ : ℝ ↦ Real.exp (-τ) • matrixOpCLM cfWitnessM) := by
    ext τ; simp [cfWitnessH, Set.indicator_apply, Set.mem_Ici]
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Ici).mpr (hexp.smul_const (matrixOpCLM cfWitnessM))

private lemma cfWitnessXHat_continuous (τ : ℝ) : Continuous (cfWitnessXHat τ) := by
  unfold cfWitnessXHat
  refine (continuous_const (y := Real.exp (-(τ ^ 2)))).smul
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun j ↦ ?_ :
        Continuous fun tHat : Torus ↦ fun j : Fin 2 ↦
          if j = 0 then (_root_.fourier (T := 2 * Real.pi) 1 tHat).re
          else (_root_.fourier (T := 2 * Real.pi) 1 tHat).im))
  fin_cases j
  · exact Complex.continuous_re.comp (_root_.fourier (T := 2 * Real.pi) 1).continuous
  · exact Complex.continuous_im.comp (_root_.fourier (T := 2 * Real.pi) 1).continuous

private lemma cfWitnessXHat_diff (τ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ((cfWitnessXHat τ (t : Torus) 0 : ℝ) : ℂ)) ∧
      ContDiff ℝ 2 (fun t : ℝ ↦ ((cfWitnessXHat τ (t : Torus) 1 : ℝ) : ℂ)) := by
  have h1 : (fun t : ℝ ↦ ((cfWitnessXHat τ (t : Torus) 0 : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-(τ ^ 2)) * Real.cos t : ℝ) : ℂ) := by
    ext t
    simp only [cfWitnessXHat, PiLp.smul_apply, Fin.isValue, ↓reduceIte, smul_eq_mul,
      Complex.ofReal_inj]
    rw [fourier_twoPi_coe,
      show Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have h2 : (fun t : ℝ ↦ ((cfWitnessXHat τ (t : Torus) 1 : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-(τ ^ 2)) * Real.sin t : ℝ) : ℂ) := by
    ext t
    simp only [cfWitnessXHat, PiLp.smul_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      smul_eq_mul, Complex.ofReal_inj]
    rw [fourier_twoPi_coe,
      show Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  rw [h1, h2]
  constructor
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_cos)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)

/-- Concrete non-degenerate `N = 2` constant-frequency coupled witness verifying the periodic
Dirac reduction identities, weak kernel-compatibility equations, Fourier mode reconstruction, modal
convolution expansion, and angular Fourier transfer relation. -/
theorem constFreqWitness :
    ∃ (h : ℝ → OpMat 2) (xHat : ℝ → Torus → StateVec 2),
      IsCausal h ∧ Integrable h ∧
      (∀ t τ' : ℝ, ∀ θ : Torus,
        SatisfiesMeasureKernelEq1 h (periodicDiracKernel 1) (fun _ ↦ 1) xHat t τ' θ ∧
        SatisfiesMeasureKernelEq2 h (periodicDiracKernel 1) (fun _ ↦ 1) xHat t τ' θ) ∧
      (∀ t : ℝ, ∀ θ : Torus,
        bivariateMeasureConv h (periodicDiracKernel 1) xHat t (((1 * t : ℝ) : Torus) + θ) =
          univariateConv h (xTheta (fun _ ↦ 1) xHat θ) t) ∧
      (∀ τ : ℝ, ∀ tHat : Torus,
        HasSum (fun k : ℤ ↦ (_root_.fourier (T := 2 * Real.pi) k tHat) • xHatCoeff xHat τ k)
          (realToComplex (xHat τ tHat))) ∧
      (∀ (τ : ℝ) (k : ℤ),
        fourierCoeff (fun tHat : Torus ↦ realToComplex (constFreqConv h xHat 1 τ tHat)) k =
          ∫ τ' in Set.Ici (0 : ℝ),
            (Complex.exp (-Complex.I * k * 1 * τ')) •
              (opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k))) ∧
      (∀ (t τ' : ℝ) (θ : Torus),
        SatisfiesWeakKernelEq1 h
          (fun s _ k ↦ Complex.exp (-Complex.I * k * 1 * s) • opMatToComplex (h s))
          (fun _ ↦ 1) xHat t τ' θ ∧
        SatisfiesWeakKernelEq2 h
          (fun s k ↦ Complex.exp (-Complex.I * k * 1 * s) • opMatToComplex (h s))
          (fun _ ↦ 1) xHat t τ' θ) ∧
      (∀ (k : ℤ) (ω : ℝ),
        angFourier (fun τ ↦ ∫ τ' in Set.Ici (0 : ℝ),
            Complex.exp (-Complex.I * k * 1 * τ') •
              opMatToComplex (h τ') (xHatCoeff xHat (τ - τ') k)) ω =
          (angFourier (fun t ↦ opMatToComplex (h t)) (ω + k * 1))
            (angFourier (fun τ' ↦ xHatCoeff xHat τ' k) ω)) := by
  have hx_int : ∀ τ : ℝ, Integrable (fun u : Torus ↦ cfWitnessXHat τ u) haarAddCircle := fun τ ↦
    Continuous.integrable_of_hasCompactSupport (cfWitnessXHat_continuous τ)
      (HasCompactSupport.of_compactSpace _)
  have hx_bd : ∀ s : ℝ, ∀ u : Torus, ‖cfWitnessXHat s u‖ ≤ 2 := fun s u ↦ by
    have hexp : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    rw [cfWitnessXHat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hexp).trans ?_
    rw [PiLp.norm_eq_of_L2]
    calc √(∑ i : Fin 2, ‖if i = 0 then (_root_.fourier (T := 2 * Real.pi) 1 u).re
            else (_root_.fourier (T := 2 * Real.pi) 1 u).im‖ ^ 2)
        ≤ √(1 + 1) := by
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs,
            sq_abs]
          have hnorm1 : ‖_root_.fourier (T := 2 * Real.pi) 1 u‖ = 1 := by
            rw [_root_.fourier_apply, Circle.norm_coe]
          have hre : (_root_.fourier (T := 2 * Real.pi) 1 u).re ^ 2 ≤ 1 := by
            let hr : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 u).re
            have h1 : |hr| ≤ 1 := by
              simpa [hr, hnorm1] using
                Complex.abs_re_le_norm (_root_.fourier (T := 2 * Real.pi) 1 u)
            nlinarith [abs_nonneg hr, sq_abs hr]
          have him : (_root_.fourier (T := 2 * Real.pi) 1 u).im ^ 2 ≤ 1 := by
            let hi : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 u).im
            have h1 : |hi| ≤ 1 := by
              simpa [hi, hnorm1] using
                Complex.abs_im_le_norm (_root_.fourier (T := 2 * Real.pi) 1 u)
            nlinarith [abs_nonneg hi, sq_abs hi]
          linarith
      _ ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hh_prod : ∀ τ : ℝ, Integrable (fun p : ℝ × Torus ↦
      if 0 ≤ p.1 then cfWitnessH p.1 (cfWitnessXHat (τ - p.1) p.2) else 0)
      ((volume : Measure ℝ).prod haarAddCircle) := fun τ ↦ by
    have hcont : Continuous (fun p : ℝ × Torus ↦
        Real.exp (-p.1) • matrixOpCLM cfWitnessM (cfWitnessXHat (τ - p.1) p.2)) := by
      have h1 : Continuous (fun p : ℝ × Torus ↦ cfWitnessXHat (τ - p.1) p.2) := by
        refine (Real.continuous_exp.comp ((continuous_const.sub continuous_fst).pow 2).neg).smul
          ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_))
        fin_cases j
        · exact Complex.continuous_re.comp
            ((_root_.fourier (T := 2 * Real.pi) 1).continuous.comp continuous_snd)
        · exact Complex.continuous_im.comp
            ((_root_.fourier (T := 2 * Real.pi) 1).continuous.comp continuous_snd)
      exact (Real.continuous_exp.comp continuous_fst.neg).smul
        ((matrixOpCLM cfWitnessM).continuous.comp h1)
    have hsm : AEStronglyMeasurable (fun p : ℝ × Torus ↦
        if 0 ≤ p.1 then cfWitnessH p.1 (cfWitnessXHat (τ - p.1) p.2) else 0)
        ((volume : Measure ℝ).prod haarAddCircle) := by
      have hind : (fun p : ℝ × Torus ↦
          if 0 ≤ p.1 then cfWitnessH p.1 (cfWitnessXHat (τ - p.1) p.2) else 0) =
          (Set.Ici (0 : ℝ) ×ˢ Set.univ).indicator (fun p : ℝ × Torus ↦
            Real.exp (-p.1) • matrixOpCLM cfWitnessM (cfWitnessXHat (τ - p.1) p.2)) := by
        ext ⟨s, u⟩; by_cases hs : 0 ≤ s <;> simp [cfWitnessH, hs]
      rw [hind]
      exact hcont.aestronglyMeasurable.indicator (measurableSet_Ici.prod MeasurableSet.univ)
    have hdom : Integrable (fun p : ℝ × Torus ↦ 2 * ‖cfWitnessH p.1‖)
        ((volume : Measure ℝ).prod haarAddCircle) :=
      (cfWitnessH_integrable.norm.const_mul 2).comp_fst haarAddCircle
    refine hdom.mono' hsm (.of_forall fun ⟨s, u⟩ ↦ ?_)
    by_cases hs : 0 ≤ s
    · simp only [hs, ↓reduceIte]
      calc ‖cfWitnessH s (cfWitnessXHat (τ - s) u)‖
          ≤ ‖cfWitnessH s‖ * ‖cfWitnessXHat (τ - s) u‖ := (cfWitnessH s).le_opNorm _
        _ ≤ ‖cfWitnessH s‖ * 2 := by gcongr; exact hx_bd (τ - s) u
        _ = 2 * ‖cfWitnessH s‖ := by ring
    · simp [hs, norm_nonneg]
  have hsum_cf : ∀ (τ : ℝ) (j : Fin 2), Summable fun k : ℤ ↦ xHatCoeff cfWitnessXHat τ k j :=
    fun τ j ↦ by
      convert c2_periodic_summable_fourierCoeff
        (fun u : Torus ↦ ((cfWitnessXHat τ u j : ℝ) : ℂ)) ?_ using 1
      · ext k; exact xHatCoeff_coord hx_int τ k j
      · fin_cases j
        · exact (cfWitnessXHat_diff τ).1
        · exact (cfWitnessXHat_diff τ).2
  have hxk_int : ∀ k : ℤ, Integrable (fun τ' : ℝ ↦ xHatCoeff cfWitnessXHat τ' k) := fun k ↦ by
    let v0 : Torus → StateVec 2 := fun u ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
      if j = 0 then (_root_.fourier (T := 2 * Real.pi) 1 u).re
      else (_root_.fourier (T := 2 * Real.pi) 1 u).im)
    have hcoeff_eq : ∀ τ' : ℝ, xHatCoeff cfWitnessXHat τ' k =
        Real.exp (-1 * τ' ^ 2) • fourierCoeff (fun u : Torus ↦ realToComplex (v0 u)) k := by
      intro τ'
      rw [xHatCoeff_def, fourierCoeff, fourierCoeff]
      have hfun : (fun tHat : Torus ↦ _root_.fourier (T := 2 * Real.pi) (-k) tHat •
          realToComplex (cfWitnessXHat τ' tHat)) =
          fun tHat : Torus ↦ Real.exp (-1 * τ' ^ 2) •
            (_root_.fourier (T := 2 * Real.pi) (-k) tHat • realToComplex (v0 tHat)) := by
        ext tHat
        have hcf : cfWitnessXHat τ' tHat = Real.exp (-1 * τ' ^ 2) • v0 tHat := by
          simp [cfWitnessXHat, v0, neg_mul, one_mul]
        rw [hcf, realToComplex.map_smul, smul_comm]
      rw [hfun, integral_smul]
    have hrew : (fun τ' : ℝ ↦ xHatCoeff cfWitnessXHat τ' k) =
        fun τ' : ℝ ↦ Real.exp (-1 * τ' ^ 2) •
          fourierCoeff (fun u : Torus ↦ realToComplex (v0 u)) k :=
      funext hcoeff_eq
    rw [hrew]
    exact (integrable_exp_neg_mul_sq zero_lt_one).smul_const _
  refine ⟨cfWitnessH, cfWitnessXHat, cfWitnessH_isCausal, cfWitnessH_integrable,
    fun t τ' θ ↦ ⟨satisfiesMeasureKernelEq1_periodicDirac cfWitnessH 1 cfWitnessXHat t τ' θ,
      satisfiesMeasureKernelEq2_periodicDirac cfWitnessH 1 cfWitnessXHat t τ' θ⟩,
    fun t θ ↦
      bivariateMeasureConv_periodicDirac_along_characteristic cfWitnessH 1 cfWitnessXHat t θ,
    fun τ tHat ↦ hasSum_xHatCoeff_fourier (cfWitnessXHat_continuous τ) (hsum_cf τ) tHat,
    fun τ k ↦ fourierCoeff_constFreqConv 1 τ k (fun τ' _ ↦ hx_int (τ - τ')) (hh_prod τ),
    fun t τ' θ ↦
      weakKernel_of_fourierSeries cfWitnessH 1 cfWitnessXHat_continuous hsum_cf t τ' θ,
    fun k ω ↦ angFourier_modulated_causal_conv cfWitnessH_isCausal cfWitnessH_integrable
      (hxk_int k) 1 k ω⟩

/-- Counterexample showing that replacing the upper integration limit `t` by `τ ≠ t` in the
characteristic convolution alters the integral: for `h(s) = 1_{[0,\infty)}(s) e^{-s} I`,
`\hat{x} \equiv 1` on `StateVec 1`, `ω₀ = 1`, `θ = 0`, `t = 1`, and `τ = 0`,
`bivariateMeasureConv h (periodicDiracKernel 1) xHat 1 1` strictly differs from the integral with
upper limit `τ = 0`. -/
theorem characteristic_60_upperLimit_counterexample :
    ∃ (h : ℝ → OpMat 1) (xHat : ℝ → Torus → StateVec 1),
      IsCausal h ∧ Integrable h ∧
      bivariateMeasureConv h (periodicDiracKernel 1) xHat 1 ((1 : ℝ) : Torus) ≠
        ∫ τ' in Set.Iic (0 : ℝ), h (1 - τ') (xHat τ' (((1 * τ' : ℝ) : Torus))) := by
  let h : ℝ → OpMat 1 := fun s ↦ if 0 ≤ s then Real.exp (-s) • ContinuousLinearMap.id ℝ _ else 0
  let xHat : ℝ → Torus → StateVec 1 := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hc : IsCausal h := fun s hs ↦ by simp [h, not_le.mpr hs]
  have hh : Integrable h := by
    have hexp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Set.Ici 0) :=
      (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have heq : h = (Set.Ici (0 : ℝ)).indicator
        (fun s : ℝ ↦ Real.exp (-s) • ContinuousLinearMap.id ℝ _) := by
      ext s; simp [h, Set.indicator_apply, Set.mem_Ici]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ici).mpr
      (hexp.smul_const (ContinuousLinearMap.id ℝ _))
  have hint_Iic1 : IntegrableOn (fun τ' : ℝ ↦ Real.exp (-(1 - τ'))) (Set.Iic 1) := by
    have h1 : (Set.Iic (1 : ℝ)).indicator (fun τ' ↦ Real.exp (-(1 - τ'))) =
        fun τ' ↦ (Set.Ici (0 : ℝ)).indicator (fun u ↦ Real.exp (-u)) (1 - τ') := by
      ext τ'; simp [Set.indicator_apply, sub_nonneg]
    have hexp : Integrable (fun u : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (-s)) u) :=
      (integrable_indicator_iff measurableSet_Ici).mpr
        ((integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm)
    have hsub := ((Measure.measurePreserving_sub_left volume 1).integrable_comp_emb
      (MeasurableEquiv.subLeft 1).measurableEmbedding).mpr hexp
    rw [IntegrableOn]
    exact (integrable_indicator_iff measurableSet_Iic).mp (h1 ▸ hsub)
  refine ⟨h, xHat, hc, hh, fun hneq ↦ ?_⟩
  have hlhs : bivariateMeasureConv h (periodicDiracKernel 1) xHat 1 ((1 : ℝ) : Torus) =
      ∫ τ' in Set.Iic (1 : ℝ), h (1 - τ') (xHat τ' (0 : Torus)) := by
    simp only [bivariateMeasureConv_apply, periodicDiracKernel, integral_periodicDirac, xHat]
  rw [hlhs] at hneq
  have hproj := congrArg (EuclideanSpace.proj (0 : Fin 1) : StateVec 1 →L[ℝ] ℝ) hneq
  have hcoord1 : (∫ τ' in Set.Iic (1 : ℝ), h (1 - τ') (xHat τ' (0 : Torus))) 0 =
      ∫ τ' in Set.Iic (1 : ℝ), Real.exp (-(1 - τ')) := by
    have hint_v : IntegrableOn (fun τ' : ℝ ↦ Real.exp (-(1 - τ')) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (Set.Iic 1) := hint_Iic1.smul_const _
    have hcongr : Set.EqOn (fun τ' : ℝ ↦ h (1 - τ') (xHat τ' (0 : Torus)))
        (fun τ' : ℝ ↦ Real.exp (-(1 - τ')) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (Set.Iic 1) := fun τ' hτ ↦ by
      have h0 : 0 ≤ 1 - τ' := sub_nonneg.mpr (Set.mem_Iic.mp hτ)
      simp [h, xHat, h0]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    exact ((EuclideanSpace.proj (0 : Fin 1) : StateVec 1 →L[ℝ] ℝ).integral_comp_comm
      hint_v).symm.trans (by simp)
  have hcoord0 : (∫ τ' in Set.Iic (0 : ℝ), h (1 - τ') (xHat τ' (((1 * τ' : ℝ) : Torus)))) 0 =
      ∫ τ' in Set.Iic (0 : ℝ), Real.exp (-(1 - τ')) := by
    have hint_v : IntegrableOn (fun τ' : ℝ ↦ Real.exp (-(1 - τ')) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (Set.Iic 0) :=
      (hint_Iic1.mono_set (Set.Iic_subset_Iic.mpr zero_le_one)).smul_const _
    have hcongr : Set.EqOn (fun τ' : ℝ ↦ h (1 - τ') (xHat τ' (((1 * τ' : ℝ) : Torus))))
        (fun τ' : ℝ ↦ Real.exp (-(1 - τ')) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (Set.Iic 0) := fun τ' hτ ↦ by
      have h0 : 0 ≤ 1 - τ' := sub_nonneg.mpr ((Set.mem_Iic.mp hτ).trans zero_le_one)
      simp [h, xHat, h0]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    exact ((EuclideanSpace.proj (0 : Fin 1) : StateVec 1 →L[ℝ] ℝ).integral_comp_comm
      hint_v).symm.trans (by simp)
  change (∫ τ' in Set.Iic (1 : ℝ), h (1 - τ') (xHat τ' (0 : Torus))) 0 =
      (∫ τ' in Set.Iic (0 : ℝ), h (1 - τ') (xHat τ' (((1 * τ' : ℝ) : Torus)))) 0 at hproj
  rw [hcoord1, hcoord0] at hproj
  have hsplit : Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Ioc 0 1 := by
    ext τ'; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hτ
      rcases le_or_gt τ' 0 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hτ⟩
    · rintro (hle | ⟨_, hle⟩)
      · exact hle.trans zero_le_one
      · exact hle
  have h1_eq : ∫ τ' in Set.Iic (1 : ℝ), Real.exp (-(1 - τ')) =
      (∫ τ' in Set.Iic (0 : ℝ), Real.exp (-(1 - τ'))) +
        ∫ τ' in (0 : ℝ)..1, Real.exp (-(1 - τ')) := by
    rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint_Iic1.mono_set (Set.Iic_subset_Iic.mpr zero_le_one))
      (hint_Iic1.mono_set Set.Ioc_subset_Iic_self),
      intervalIntegral.integral_of_le zero_le_one]
  have hpos : 0 < ∫ τ' in (0 : ℝ)..1, Real.exp (-(1 - τ')) :=
    intervalIntegral.integral_pos zero_lt_one
      (by fun_prop : Continuous fun τ' : ℝ ↦ Real.exp (-(1 - τ'))).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, Set.left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩
  linarith

/-- Counterexample showing why `1 / ω₀` requires `|ω₀|` and `ω₀ ≠ 0` when rescaling the periodic
Dirac delta: omitting `|·|` in `δ(a t - t₀) = |a|⁻¹ δ(t - t₀ / a)` produces the signed Jacobian
factor `|ω₀| / ω₀` when `ω₀ < 0` (yielding `-1 ≠ +1` for `ω₀ = -2`), whereas
`weakPeriodicDiracSum_hasSum` holds unconditionally for all `ω₀ ∈ ℝ` including `ω₀ = -2` and
`ω₀ = 0` at every `τ : ℝ`. -/
theorem theorem_5_2_negFreq_counterexample :
    let ω₀ : ℝ := -2
    let φ : Torus → ℂ := fun _ ↦ 1
    (∀ τ : ℝ, ((|ω₀| / ω₀ : ℝ) : ℂ) * φ (((ω₀ * τ : ℝ) : Torus)) ≠
        φ (((ω₀ * τ : ℝ) : Torus))) ∧
      (∀ τ : ℝ, HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          Complex.exp (-Complex.I * k * ω₀ * τ) *
          (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat))
        (φ (((ω₀ * τ : ℝ) : Torus)))) ∧
      (∀ τ : ℝ, HasSum (fun k : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          Complex.exp (-Complex.I * k * (0 : ℝ) * τ) *
          (∫ tHat : Torus, _root_.fourier (T := 2 * Real.pi) k tHat * φ tHat))
        (φ (((0 * τ : ℝ) : Torus)))) := by
  dsimp
  have hsum_const : Summable (fourierCoeff (fun _ : Torus ↦ (1 : ℂ))) := by
    have hcoeff : fourierCoeff (fun _ : Torus ↦ (1 : ℂ)) = Pi.single 0 1 := by
      have heq : (fun _ : Torus ↦ (1 : ℂ)) = ⇑(_root_.fourier (T := 2 * Real.pi) 0) := by
        ext t; simp
      rw [heq]
      exact fourierCoeff_fourier (T := 2 * Real.pi) 0
    rw [hcoeff]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
  refine ⟨fun _ ↦ by norm_num, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · exact weakPeriodicDiracSum_hasSum (fun _ ↦ 1) hsum_const continuous_const (-2) τ
  · exact weakPeriodicDiracSum_hasSum (fun _ ↦ 1) hsum_const continuous_const 0 τ

end Papers.arxiv_2609_25854

