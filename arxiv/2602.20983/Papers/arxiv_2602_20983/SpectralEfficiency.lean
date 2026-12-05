module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2602_20983.Defs

import PaperLib.Probability.Moments.ProperComplexQuadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Papers.arxiv_2602_20983.ChannelEstimation
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Ergodic Downlink Spectral Efficiency with PPZF Precoding

Downlink use-and-then-forget (UTF) signal decomposition, PPZF/PMRT biorthogonality,
measure-theoretic second-order proper complex Gaussian expectations wired directly to
`zfPrecoder` and `pmrtPrecoder`, isotropic exact SINR equivalence, universal achievable
spectral-efficiency lower bounds, MMSE specialization via `ChannelEstimation`, a genuine `N = 2`
passive-SIM PPZF/PMRT + MMSE joint non-vacuity witness, and genuine-carrier counterexamples for
Section III-A and Appendix B of `arXiv:2602.20983v1`, proved under standard Lean axioms.

## Source correspondence

* `arXiv:2602.20983v1`, Section III-A (`\label{eq:yi:hardening}`, `\label{eq:yi:components}`,
  `\label{eq:SEk:Ex}`, `\label{eq:SINE:general}`, Proposition 1 `\label{Theorem:SE:PPZF}`).
* `arXiv:2602.20983v1`, Appendix B (`\label{appendix:B}`, `\label{eq:proofIUIb}`,
  `\label{eq:proofIUI}`, `\label{eq:proofEUI}`).
-/

public section
namespace Papers.arxiv_2602_20983
open MeasureTheory TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ### 1. Use-and-Then-Forget Signal Decomposition and PPZF Orthogonality -/

/-- Downlink baseband signal received at information receiver `ki` from `M` access points. -/
noncomputable def receivedSignalIR {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Fin M → Fin K_I → Fin N → ℂ) (wE : Fin M → Fin K_E → Fin N → ℂ)
    (xI : Fin K_I → ℂ) (xE : Fin K_E → ℂ) (nI : ℂ) (ki : Fin K_I) : ℂ :=
  (∑ ki' : Fin K_I, (∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) *
      (star (gI m ki) ⬝ᵥ wI m ki')) * xI ki') +
    (∑ ke : Fin K_E, (∑ m : Fin M, (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) *
      (star (gI m ki) ⬝ᵥ wE m ke)) * xE ke) + nI
theorem receivedSignalIR_def {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Fin M → Fin K_I → Fin N → ℂ) (wE : Fin M → Fin K_E → Fin N → ℂ)
    (xI : Fin K_I → ℂ) (xE : Fin K_E → ℂ) (nI : ℂ) :
    receivedSignalIR rhoD a etaI etaE gI wI wE xI xE nI = fun ki ↦
      (∑ ki' : Fin K_I, (∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) *
          (star (gI m ki) ⬝ᵥ wI m ki')) * xI ki') +
        (∑ ke : Fin K_E, (∑ m : Fin M, (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) *
          (star (gI m ki) ⬝ᵥ wE m ke)) * xE ke) + nI := by rfl
@[simp] theorem receivedSignalIR_apply {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Fin M → Fin K_I → Fin N → ℂ) (wE : Fin M → Fin K_E → Fin N → ℂ)
    (xI : Fin K_I → ℂ) (xE : Fin K_E → ℂ) (nI : ℂ) (ki : Fin K_I) :
    receivedSignalIR rhoD a etaI etaE gI wI wE xI xE nI ki =
      (∑ ki' : Fin K_I, (∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) *
          (star (gI m ki) ⬝ᵥ wI m ki')) * xI ki') +
        (∑ ke : Fin K_E, (∑ m : Fin M, (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) *
          (star (gI m ki) ⬝ᵥ wE m ke)) * xE ke) + nI := by rfl

/-- Deterministic desired-signal gain $\mathrm{DS}_{k_i}$ under channel-precoder law `μ`. -/
noncomputable def dsComponent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I) : ℂ :=
  ∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * ∫ ω, star (gI ω m ki) ⬝ᵥ wI ω m ki ∂μ
theorem dsComponent_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) :
    dsComponent μ rhoD a etaI gI wI = fun ki ↦ ∑ m : Fin M,
      (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * ∫ ω, star (gI ω m ki) ⬝ᵥ wI ω m ki ∂μ := by rfl
@[simp] theorem dsComponent_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I) :
    dsComponent μ rhoD a etaI gI wI ki = ∑ m : Fin M,
      (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * ∫ ω, star (gI ω m ki) ⬝ᵥ wI ω m ki ∂μ := by rfl

/-- Beamforming-uncertainty fluctuation $\mathrm{BU}_{k_i}(\omega)$ at receiver `ki`. -/
noncomputable def buComponent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I) (ω : Ω) : ℂ :=
  ∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) *
    (star (gI ω m ki) ⬝ᵥ wI ω m ki - ∫ ω', star (gI ω' m ki) ⬝ᵥ wI ω' m ki ∂μ)
theorem buComponent_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I) :
    buComponent μ rhoD a etaI gI wI ki = fun ω ↦ ∑ m : Fin M,
      (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * (star (gI ω m ki) ⬝ᵥ wI ω m ki -
        ∫ ω', star (gI ω' m ki) ⬝ᵥ wI ω' m ki ∂μ) := by rfl
@[simp] theorem buComponent_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I) (ω : Ω) :
    buComponent μ rhoD a etaI gI wI ki ω = ∑ m : Fin M,
      (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * (star (gI ω m ki) ⬝ᵥ wI ω m ki -
        ∫ ω', star (gI ω' m ki) ⬝ᵥ wI ω' m ki ∂μ) := by rfl

/-- Inter-IR interference coupling $\mathrm{IUI}_{k_i k'_i}$ at `ki` from beam `ki'`. -/
noncomputable def iuiComponent {M N K_I : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (gI wI : Fin M → Fin K_I → Fin N → ℂ) (ki ki' : Fin K_I) : ℂ :=
  ∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) * (star (gI m ki) ⬝ᵥ wI m ki')
theorem iuiComponent_def {M N K_I : ℕ} (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (gI wI : Fin M → Fin K_I → Fin N → ℂ) : iuiComponent rhoD a etaI gI wI = fun ki ki' ↦
      ∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) *
        (star (gI m ki) ⬝ᵥ wI m ki') := by rfl
@[simp] theorem iuiComponent_apply {M N K_I : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (gI wI : Fin M → Fin K_I → Fin N → ℂ) (ki ki' : Fin K_I) :
    iuiComponent rhoD a etaI gI wI ki ki' =
      ∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki') : ℂ) *
        (star (gI m ki) ⬝ᵥ wI m ki') := by rfl

/-- Energy-to-information interference coupling $\mathrm{EUI}_{k_i k_e}$ at `ki` from `ke`. -/
noncomputable def euiComponent {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (gI : Fin M → Fin K_I → Fin N → ℂ)
    (wE : Fin M → Fin K_E → Fin N → ℂ) (ki : Fin K_I) (ke : Fin K_E) : ℂ :=
  ∑ m : Fin M, (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) * (star (gI m ki) ⬝ᵥ wE m ke)
theorem euiComponent_def {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (gI : Fin M → Fin K_I → Fin N → ℂ)
    (wE : Fin M → Fin K_E → Fin N → ℂ) : euiComponent rhoD a etaE gI wE = fun ki ke ↦ ∑ m : Fin M,
      (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) * (star (gI m ki) ⬝ᵥ wE m ke) := by rfl
@[simp] theorem euiComponent_apply {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (gI : Fin M → Fin K_I → Fin N → ℂ)
    (wE : Fin M → Fin K_E → Fin N → ℂ) (ki : Fin K_I) (ke : Fin K_E) :
    euiComponent rhoD a etaE gI wE ki ke = ∑ m : Fin M,
      (Real.sqrt ((1 - a m) * rhoD * etaE m ke) : ℂ) * (star (gI m ki) ⬝ᵥ wE m ke) := by rfl

/-- Exact effective downlink SINR at `ki` under the use-and-then-forget decomposition. -/
noncomputable def utfSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I K_E : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (wE : Ω → Fin M → Fin K_E → Fin N → ℂ)
    (ki : Fin K_I) : ℝ :=
  ‖dsComponent μ rhoD a etaI gI wI ki‖ ^ 2 /
    ((∫ ω, ‖buComponent μ rhoD a etaI gI wI ki ω‖ ^ 2 ∂μ) +
      ((∑ ki' ∈ Finset.univ.erase ki,
          ∫ ω, ‖iuiComponent rhoD a etaI (gI ω) (wI ω) ki ki'‖ ^ 2 ∂μ) +
        (∑ ke : Fin K_E, ∫ ω, ‖euiComponent rhoD a etaE (gI ω) (wE ω) ki ke‖ ^ 2 ∂μ)) + 1)
theorem utfSINR_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I K_E : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (wE : Ω → Fin M → Fin K_E → Fin N → ℂ) :
    utfSINR μ rhoD a etaI etaE gI wI wE = fun ki ↦ ‖dsComponent μ rhoD a etaI gI wI ki‖ ^ 2 /
      ((∫ ω, ‖buComponent μ rhoD a etaI gI wI ki ω‖ ^ 2 ∂μ) +
        ((∑ ki' ∈ Finset.univ.erase ki,
            ∫ ω, ‖iuiComponent rhoD a etaI (gI ω) (wI ω) ki ki'‖ ^ 2 ∂μ) +
          (∑ ke : Fin K_E,
            ∫ ω, ‖euiComponent rhoD a etaE (gI ω) (wE ω) ki ke‖ ^ 2 ∂μ)) + 1) := by rfl
@[simp] theorem utfSINR_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K_I K_E : ℕ}
    (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ) (wE : Ω → Fin M → Fin K_E → Fin N → ℂ)
    (ki : Fin K_I) :
    utfSINR μ rhoD a etaI etaE gI wI wE ki = ‖dsComponent μ rhoD a etaI gI wI ki‖ ^ 2 /
      ((∫ ω, ‖buComponent μ rhoD a etaI gI wI ki ω‖ ^ 2 ∂μ) +
        ((∑ ki' ∈ Finset.univ.erase ki,
            ∫ ω, ‖iuiComponent rhoD a etaI (gI ω) (wI ω) ki ki'‖ ^ 2 ∂μ) +
          (∑ ke : Fin K_E,
            ∫ ω, ‖euiComponent rhoD a etaE (gI ω) (wE ω) ki ke‖ ^ 2 ∂μ)) + 1) := by rfl

/-- Exact use-and-then-forget decomposition of the downlink signal received at `ki`. -/
theorem receivedSignalIR_eq_utf_decomposition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N K_I K_E : ℕ} (rhoD : ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (gI wI : Ω → Fin M → Fin K_I → Fin N → ℂ)
    (wE : Ω → Fin M → Fin K_E → Fin N → ℂ) (xI : Fin K_I → ℂ) (xE : Fin K_E → ℂ) (nI : ℂ)
    (ki : Fin K_I) (ω : Ω) :
    receivedSignalIR rhoD a etaI etaE (gI ω) (wI ω) (wE ω) xI xE nI ki =
      dsComponent μ rhoD a etaI gI wI ki * xI ki + buComponent μ rhoD a etaI gI wI ki ω * xI ki +
        (∑ ki' ∈ Finset.univ.erase ki, iuiComponent rhoD a etaI (gI ω) (wI ω) ki ki' * xI ki') +
        (∑ ke : Fin K_E, euiComponent rhoD a etaE (gI ω) (wE ω) ki ke * xE ke) + nI := by
  rw [receivedSignalIR_apply, dsComponent_apply, buComponent_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ki)]
  simp only [iuiComponent_apply, euiComponent_apply]
  rw [show (∑ m, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * (star (gI ω m ki) ⬝ᵥ wI ω m ki)) =
      (∑ m, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) * ∫ ω', star (gI ω' m ki) ⬝ᵥ wI ω' m ki ∂μ) +
        (∑ m, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) *
          (star (gI ω m ki) ⬝ᵥ wI ω m ki - ∫ ω', star (gI ω' m ki) ⬝ᵥ wI ω' m ki ∂μ)) from by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Biorthogonality of `zfPrecoder` when the estimated IR Gram matrix is invertible. -/
theorem dotProduct_zfPrecoder_eq {N K_I : ℕ} (alphaZF : ℝ) (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (hG : IsUnit (GhatIᴴ * GhatI).det) (ki ki' : Fin K_I) :
    star (fun n ↦ GhatI n ki) ⬝ᵥ zfPrecoder alphaZF GhatI ki' =
      if ki = ki' then (alphaZF : ℂ) else 0 := by
  rw [zfPrecoder_def, zfRawPrecoder_def, dotProduct_smul,
    show star (fun n ↦ GhatI n ki) = GhatIᴴ ki from by ext n; simp]
  change (alphaZF : ℂ) • (GhatIᴴ *ᵥ ((GhatI * (GhatIᴴ * GhatI)⁻¹) *ᵥ Pi.single ki' 1)) ki = _
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  split_ifs with h <;> simp [h]

/-- Exact null-space protection of `pmrtPrecoder` via `irNullProjection`. -/
theorem dotProduct_pmrtPrecoder_eq_zero {N K_I K_E : ℕ} (alphaPMRT : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (GhatE : Matrix (Fin N) (Fin K_E) ℂ)
    (hG : IsUnit (GhatIᴴ * GhatI).det) (ki : Fin K_I) (ke : Fin K_E) :
    star (fun n ↦ GhatI n ki) ⬝ᵥ pmrtPrecoder alphaPMRT GhatI GhatE ke = 0 := by
  rw [pmrtPrecoder_def, pmrtRawPrecoder_def, irNullProjection_def, dotProduct_smul,
    show star (fun n ↦ GhatI n ki) = GhatIᴴ ki from by ext n; simp]
  change (alphaPMRT : ℂ) •
    (GhatIᴴ *ᵥ (((1 - GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ) * GhatE) *ᵥ Pi.single ke 1)) ki = 0
  have hnull : GhatIᴴ * (1 - GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, sub_self]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hnull, Matrix.zero_mul, Matrix.zero_mulVec,
    Pi.zero_apply, smul_zero]

/-! ### 2. Measure-Theoretic Second-Order UTF Expectations (Appendix B) -/

/-- Product probability law of independent centered proper complex Gaussian MMSE errors. -/
noncomputable def mmseErrorPiMeasure {M N : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ) :
    Measure (Fin M → Fin N → ℂ) :=
  Measure.pi fun m ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) (Cerr m)
theorem mmseErrorPiMeasure_def {M N : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ) :
    mmseErrorPiMeasure Cerr = Measure.pi fun m ↦ properComplexGaussianMeasure 0 (Cerr m) := by rfl
instance instIsProbabilityMeasureMmseErrorPiMeasure {M N : ℕ}
    (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ) : IsProbabilityMeasure (mmseErrorPiMeasure Cerr) :=
  by rw [mmseErrorPiMeasure_def]; infer_instance

/-- Realized IR channel family attaching per-AP estimation error `gTilde` at receiver `ki`. -/
noncomputable def channelWithError {M N K_I : ℕ} (gHatI : Fin M → Fin K_I → Fin N → ℂ)
    (ki : Fin K_I) (gTilde : Fin M → Fin N → ℂ) (m : Fin M) (ki' : Fin K_I) : Fin N → ℂ :=
  if ki' = ki then gHatI m ki + gTilde m else gHatI m ki'
theorem channelWithError_def {M N K_I : ℕ} (gHatI : Fin M → Fin K_I → Fin N → ℂ) (ki : Fin K_I)
    (gTilde : Fin M → Fin N → ℂ) : channelWithError gHatI ki gTilde = fun m ki' ↦
      if ki' = ki then gHatI m ki + gTilde m else gHatI m ki' := by rfl
@[simp] theorem channelWithError_self {M N K_I : ℕ} (gHatI : Fin M → Fin K_I → Fin N → ℂ)
    (ki : Fin K_I) (gTilde : Fin M → Fin N → ℂ) (m : Fin M) :
    channelWithError gHatI ki gTilde m ki = gHatI m ki + gTilde m := by simp [channelWithError_def]
@[simp] theorem channelWithError_ne {M N K_I : ℕ} (gHatI : Fin M → Fin K_I → Fin N → ℂ)
    {ki ki' : Fin K_I} (h : ki' ≠ ki) (gTilde : Fin M → Fin N → ℂ) (m : Fin M) :
    channelWithError gHatI ki gTilde m ki' = gHatI m ki' := by simp [channelWithError_def, h]

private lemma complex_norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Hermitian inner product `star z ⬝ᵥ z` equals the embedded real squared Euclidean norm. -/
theorem dotProduct_self_eq_ofReal_sum_norm_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    star z ⬝ᵥ z = ((∑ n : ι, ‖z n‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sesquilinear_eq_double_sum {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ (C *ᵥ u) = ∑ n₁ : Fin N, ∑ n₂ : Fin N, C n₂ n₁ * (u n₁ * star (u n₂)) := by
  rw [Finset.sum_comm]; simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Disjoint partition of `Finset.univ.erase k` into pilot-sharing peers `P.erase k` and
orthogonal-pilot users `Finset.univ \ P` whenever `k ∈ P`. -/
theorem finset_univ_erase_eq_union_sdiff {K : ℕ} {P : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ P) : Finset.univ.erase k = P.erase k ∪ (Finset.univ \ P) ∧
      Disjoint (P.erase k) (Finset.univ \ P) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_of_mem_erase h₁)⟩
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
  by_cases hx : x ∈ P
  · simp only [hx, not_true_eq_false, or_false]
  · have hxk : x ≠ k := fun h ↦ hx (h ▸ hk)
    simp only [hx, hxk, ne_eq, not_false_eq_true, and_true, or_true]

/-- Cauchy–Schwarz squared inner-product bound `‖star u ⬝ᵥ v‖ ^ 2 ≤ ‖u‖₂² * ‖v‖₂²`. -/
theorem norm_sq_dotProduct_le_sum_sq {N : ℕ} (u v : Fin N → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖v n‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by simp)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖u n‖) (fun n ↦ ‖v n‖))

/-- Exact second-order expectation `∫ ‖star g ⬝ᵥ w x‖^2 ∂μ = Re(star g ⬝ᵥ (C *ᵥ g))` from the
entrywise covariance matrix `C` of `w`. -/
theorem integral_norm_sq_dotProduct_of_cov {W ι : Type*} [MeasurableSpace W] [Fintype ι]
    (μ : Measure W) (C : Matrix ι ι ℂ) {w : W → ι → ℂ}
    (hw : ∀ i, MemLp (fun x ↦ w x i) 2 μ)
    (hcov : ∀ i₁ i₂ : ι, ∫ x, w x i₁ * star (w x i₂) ∂μ = C i₁ i₂) (g : ι → ℂ) :
    Integrable (fun x ↦ ‖star g ⬝ᵥ w x‖ ^ 2) μ ∧
      ∫ x, ‖star g ⬝ᵥ w x‖ ^ 2 ∂μ = (star g ⬝ᵥ (C *ᵥ g)).re := by
  have hpi (i₁ i₂ : ι) :
      Integrable (fun x ↦ (star (g i₁) * g i₂) * (w x i₁ * star (w x i₂))) μ :=
    ((hw i₁).integrable_mul (hw i₂).star).const_mul _
  have hexp (x : W) : (star g ⬝ᵥ w x) * star (star g ⬝ᵥ w x) =
      ∑ i₁ : ι, ∑ i₂ : ι, (star (g i₁) * g i₂) * (w x i₁ * star (w x i₂)) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul : Integrable (fun x ↦ (star g ⬝ᵥ w x) * star (star g ⬝ᵥ w x)) μ := by
    simp_rw [hexp]; exact integrable_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum Finset.univ fun i₂ _ ↦ hpi i₁ i₂
  refine ⟨?_, ?_⟩
  · simpa only [RCLike.re_eq_complex_re, ← complex_norm_sq_eq_re_mul_conj] using hmul.re
  have hcplx : ∫ x, (star g ⬝ᵥ w x) * star (star g ⬝ᵥ w x) ∂μ = star g ⬝ᵥ (C *ᵥ g) := by
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun i₁ _ ↦ integrable_finsetSum Finset.univ fun i₂ _ ↦
      hpi i₁ i₂]
    simp_rw [integral_finsetSum Finset.univ fun i₂ _ ↦ hpi _ i₂, integral_const_mul, hcov]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hre := congrArg Complex.re hcplx
  rw [← RCLike.re_eq_complex_re, ← integral_re hmul] at hre
  simpa only [RCLike.re_eq_complex_re, ← complex_norm_sq_eq_re_mul_conj] using hre

private lemma integral_coord_properComplexGaussianMeasure_zero {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    ∫ u, u n ∂properComplexGaussianMeasure (0 : Fin N → ℂ) C = 0 := by
  have hid : Integrable (fun u : Fin N → ℂ ↦ u) (properComplexGaussianMeasure 0 C) :=
    (memLp_pi_iff.mpr fun i ↦
      memLp_apply_properComplexGaussianMeasure 0 C i 1 (by simp)).integrable le_rfl
  simpa only [ContinuousLinearMap.proj_apply, integral_id_properComplexGaussianMeasure,
    Pi.zero_apply] using
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) n).integral_comp_comm hid

private lemma memLp_eval_mmseErrorPiMeasure {M N : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    MemLp (fun e : Fin M → Fin N → ℂ ↦ e m n) 2 (mmseErrorPiMeasure Cerr) :=
  (memLp_apply_properComplexGaussianMeasure 0 (Cerr m) n 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval _ m)

private lemma integral_conj_mul_mmseErrorPiMeasure {M N : ℕ}
    {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ} (hCerr : ∀ m, (Cerr m).PosSemidef)
    (m₁ m₂ : Fin M) (n₁ n₂ : Fin N) :
    ∫ e, star (e m₁ n₁) * e m₂ n₂ ∂mmseErrorPiMeasure Cerr =
      if m₁ = m₂ then Cerr m₁ n₂ n₁ else 0 := by
  let μ := fun m ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) (Cerr m)
  split_ifs with hm
  · subst hm; have hmp := measurePreserving_eval μ m₁
    have hmap := integral_map (μ := Measure.pi μ) (f := fun u : Fin N → ℂ ↦ star (u n₁) * u n₂)
      hmp.measurable.aemeasurable (by fun_prop)
    rw [← mmseErrorPiMeasure_def] at hmap; rw [← hmap, mmseErrorPiMeasure_def, hmp.map_eq]
    simpa only [Pi.zero_apply, sub_zero, mul_comm] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) (hCerr m₁) n₂ n₁
  · have hmp := TauCeti.measurePreserving_eval_pair μ hm
    have hmap := integral_map (μ := Measure.pi μ)
      (f := fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ star (p.1 n₁) * p.2 n₂)
      hmp.measurable.aemeasurable (by fun_prop)
    rw [← mmseErrorPiMeasure_def] at hmap; rw [← hmap, mmseErrorPiMeasure_def, hmp.map_eq,
      integral_prod_mul (fun u : Fin N → ℂ ↦ star (u n₁)) (fun u : Fin N → ℂ ↦ u n₂),
      integral_coord_properComplexGaussianMeasure_zero, mul_zero]

private lemma integrable_and_integral_error_dotProduct {W : Type*} [MeasurableSpace W]
    (μW : Measure W) [IsProbabilityMeasure μW] {M N : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ)
    (m : Fin M) {v : W → Fin N → ℂ} (hv : MemLp v 2 μW) :
    Integrable (fun ω : W × (Fin M → Fin N → ℂ) ↦ star (ω.2 m) ⬝ᵥ v ω.1)
        (μW.prod (mmseErrorPiMeasure Cerr)) ∧
      ∫ ω, star (ω.2 m) ⬝ᵥ v ω.1 ∂(μW.prod (mmseErrorPiMeasure Cerr)) = 0 := by
  have hexp (ω : W × (Fin M → Fin N → ℂ)) :
      star (ω.2 m) ⬝ᵥ v ω.1 = ∑ n : Fin N, v ω.1 n * star (ω.2 m n) := by
    simp only [dotProduct, Pi.star_apply, mul_comm]
  have hint (n : Fin N) : Integrable (fun ω : W × (Fin M → Fin N → ℂ) ↦ v ω.1 n * star (ω.2 m n))
      (μW.prod (mmseErrorPiMeasure Cerr)) :=
    ((memLp_pi_iff.mp hv n).integrable one_le_two).mul_prod
      ((memLp_eval_mmseErrorPiMeasure Cerr m n).star.integrable one_le_two)
  simp_rw [hexp]; refine ⟨integrable_finsetSum Finset.univ fun n _ ↦ hint n, ?_⟩
  rw [integral_finsetSum Finset.univ fun n _ ↦ hint n]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [integral_prod_mul (fun x : W ↦ v x n) (fun e : Fin M → Fin N → ℂ ↦ star (e m n))]
  simp_rw [Complex.star_def, integral_conj]
  have hmp := measurePreserving_eval
    (fun m ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) (Cerr m)) m
  have hmap := integral_map (μ := mmseErrorPiMeasure Cerr) (f := fun u : Fin N → ℂ ↦ u n)
    hmp.measurable.aemeasurable (continuous_apply n).aestronglyMeasurable
  rw [← hmap, mmseErrorPiMeasure_def, hmp.map_eq, integral_coord_properComplexGaussianMeasure_zero,
    map_zero, mul_zero]

private lemma integrable_sesquilinear_of_memLp {W : Type*} [MeasurableSpace W] {μW : Measure W}
    {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) {u : W → Fin N → ℂ} (hu : MemLp u 2 μW) :
    Integrable (fun x ↦ star (u x) ⬝ᵥ (C *ᵥ u x)) μW := by
  simp_rw [sesquilinear_eq_double_sum]
  exact integrable_finsetSum Finset.univ fun n₁ _ ↦ integrable_finsetSum Finset.univ fun n₂ _ ↦
    ((memLp_pi_iff.mp hu n₁).integrable_mul (memLp_pi_iff.mp hu n₂).star).const_mul _

private lemma integrable_and_integral_norm_sq_sum_error {W : Type*} [MeasurableSpace W]
    (μW : Measure W) [IsProbabilityMeasure μW] {M N : ℕ}
    {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ} (hCerr : ∀ m, (Cerr m).PosSemidef)
    {p : Fin M → ℝ} (hp : ∀ m, 0 ≤ p m) {v : W → Fin M → Fin N → ℂ}
    (hv : ∀ m, MemLp (fun x ↦ v x m) 2 μW) :
    Integrable (fun ω : W × (Fin M → Fin N → ℂ) ↦
        ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)‖ ^ 2)
        (μW.prod (mmseErrorPiMeasure Cerr)) ∧
      (∫ ω, ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)‖ ^ 2
          ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
        ∑ m : Fin M, p m * ∫ x, (star (v x m) ⬝ᵥ (Cerr m *ᵥ v x m)).re ∂μW := by
  let μE := mmseErrorPiMeasure Cerr; let μJ := μW.prod μE
  have hintJ : Integrable (fun ω : W × (Fin M → Fin N → ℂ) ↦
      ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)‖ ^ 2) μJ := by
    have haes_mn : AEStronglyMeasurable (fun ω : W × (Fin M → Fin N → ℂ) ↦ ∑ q : Fin M × Fin N,
        (Real.sqrt (p q.1) : ℂ) * (star (ω.2 q.1 q.2) * v ω.1 q.1 q.2)) μJ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ ↦
        ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun e : Fin M → Fin N → ℂ ↦
          star (e q.1 q.2))).comp_snd.mul
          ((memLp_pi_iff.mp (hv q.1) q.2).aestronglyMeasurable.comp_fst)).const_mul _
    have haes : AEStronglyMeasurable (fun ω : W × (Fin M → Fin N → ℂ) ↦
        ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)) μJ := by
      simpa only [Fintype.sum_prod_type, dotProduct, Pi.star_apply, Finset.mul_sum] using haes_mn
    have hdom : Integrable (fun ω : W × (Fin M → Fin N → ℂ) ↦
        (M : ℝ) * ∑ m : Fin M, p m * ((∑ n : Fin N, ‖v ω.1 m n‖ ^ 2) *
          (∑ n : Fin N, ‖ω.2 m n‖ ^ 2))) μJ :=
      (integrable_finsetSum Finset.univ fun m _ ↦ (((integrable_finsetSum Finset.univ fun n _ ↦
        (memLp_pi_iff.mp (hv m) n).integrable_norm_pow (by positivity)).mul_prod
        (integrable_finsetSum Finset.univ fun n _ ↦
          (memLp_eval_mmseErrorPiMeasure Cerr m n).integrable_norm_pow (by positivity))).const_mul
        (p m))).const_mul M
    refine hdom.mono' (haes.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M ↦ (1 : ℝ))
      (fun m ↦ ‖(Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hp m), mul_comm (∑ n, ‖v ω.1 m n‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (norm_sq_dotProduct_le_sum_sq (ω.2 m) (v ω.1 m)) (hp m)
  refine ⟨hintJ, ?_⟩
  have he_inner (x : W) : ∫ e : Fin M → Fin N → ℂ,
      ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (e m) ⬝ᵥ v x m)‖ ^ 2 ∂μE =
      ∑ m : Fin M, p m * (star (v x m) ⬝ᵥ (Cerr m *ᵥ v x m)).re := by
    let Cbig : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
      Matrix.of fun q₁ q₂ ↦ if q₁.1 = q₂.1 then Cerr q₁.1 q₁.2 q₂.2 else 0
    let g : Fin M × Fin N → ℂ := fun q ↦ (Real.sqrt (p q.1) : ℂ) * v x q.1 q.2
    have hcov (q₁ q₂ : Fin M × Fin N) :
        ∫ e : Fin M → Fin N → ℂ, e q₁.1 q₁.2 * star (e q₂.1 q₂.2) ∂μE = Cbig q₁ q₂ := by
      have heq : (∫ e, e q₁.1 q₁.2 * star (e q₂.1 q₂.2) ∂μE) =
          if q₂.1 = q₁.1 then Cerr q₂.1 q₁.2 q₂.2 else 0 := by
        simpa only [mul_comm] using integral_conj_mul_mmseErrorPiMeasure hCerr q₂.1 q₁.1 q₂.2 q₁.2
      by_cases hm : q₁.1 = q₂.1
      · simp only [Cbig, Matrix.of_apply, hm, ↓reduceIte] at heq ⊢; exact heq
      · simp only [Cbig, Matrix.of_apply, hm, Ne.symm hm, ↓reduceIte] at heq ⊢; exact heq
    have heval := (integral_norm_sq_dotProduct_of_cov μE Cbig
      (fun q ↦ memLp_eval_mmseErrorPiMeasure Cerr q.1 q.2) hcov g).2
    have hnorm (e : Fin M → Fin N → ℂ) :
        ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (e m) ⬝ᵥ v x m)‖ ^ 2 =
          ‖star g ⬝ᵥ (fun q : Fin M × Fin N ↦ e q.1 q.2)‖ ^ 2 := by
      rw [← norm_star (star g ⬝ᵥ fun q : Fin M × Fin N ↦ e q.1 q.2)]; congr 2
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Fintype.sum_prod_type,
        g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : star g ⬝ᵥ (Cbig *ᵥ g) =
        ∑ m : Fin M, ((p m : ℝ) : ℂ) * (star (v x m) ⬝ᵥ (Cerr m *ᵥ v x m)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Cbig,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hite : (∑ m₂ : Fin M, ∑ n₁ : Fin N, ∑ n₂ : Fin N, star (g (m₁, n₁)) *
          ((if m₁ = m₂ then Cerr m₁ n₁ n₂ else 0) * g (m₂, n₂))) =
          ∑ n₁ : Fin N, ∑ n₂ : Fin N, star (g (m₁, n₁)) * (Cerr m₁ n₁ n₂ * g (m₁, n₂)) := by
        refine (Finset.sum_eq_single m₁ (fun m₂ _ hm ↦ Finset.sum_eq_zero fun n₁ _ ↦
          Finset.sum_eq_zero fun n₂ _ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ m₁) h)).trans
          (Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by simp)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm, zero_mul, mul_zero]
      rw [hite]; refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
      simp only [g, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [show (Real.sqrt (p m₁) : ℂ) * (starRingEnd ℂ) (v x m₁ n₁) *
          (Cerr m₁ n₁ n₂ * ((Real.sqrt (p m₁) : ℂ) * v x m₁ n₂)) =
          ((Real.sqrt (p m₁) * Real.sqrt (p m₁) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (v x m₁ n₁) * (Cerr m₁ n₁ n₂ * v x m₁ n₂)) by push_cast; ring,
        Real.mul_self_sqrt (hp m₁)]
    simp_rw [hnorm]; rw [heval, hsub, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Complex.re_ofReal_mul _ _
  rw [integral_prod _ hintJ]; simp_rw [he_inner]
  rw [integral_finsetSum Finset.univ fun m _ ↦ ((by simpa only [RCLike.re_eq_complex_re] using
    (integrable_sesquilinear_of_memLp (Cerr m) (hv m)).re :
      Integrable (fun x ↦ (star (v x m) ⬝ᵥ (Cerr m *ᵥ v x m)).re) μW)).const_mul (p m)]
  exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _

private lemma integral_norm_sq_offset_plus_error {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {p : Fin M → ℝ} (hp : ∀ m, 0 ≤ p m) (c : Fin M → ℝ)
    {gHat v : W → Fin M → Fin N → ℂ} (hv : ∀ m, MemLp (fun x ↦ v x m) 2 μW)
    (hc : ∀ m, ∀ᵐ x ∂μW, star (gHat x m) ⬝ᵥ v x m = (c m : ℂ)) :
    (∫ ω, ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (gHat ω.1 m + ω.2 m) ⬝ᵥ v ω.1 m)‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      (∑ m : Fin M, c m * Real.sqrt (p m)) ^ 2 +
        ∑ m : Fin M, p m * ∫ x, (star (v x m) ⬝ᵥ (Cerr m *ᵥ v x m)).re ∂μW := by
  let μJ := μW.prod (mmseErrorPiMeasure Cerr); let c₀ : ℝ := ∑ m : Fin M, c m * Real.sqrt (p m)
  let E (ω : W × (Fin M → Fin N → ℂ)) : ℂ :=
    ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (ω.2 m) ⬝ᵥ v ω.1 m)
  have hae : (fun ω : W × (Fin M → Fin N → ℂ) ↦
      ‖∑ m : Fin M, (Real.sqrt (p m) : ℂ) * (star (gHat ω.1 m + ω.2 m) ⬝ᵥ v ω.1 m)‖ ^ 2)
      =ᵐ[μJ] fun ω ↦ ‖(c₀ : ℂ) + E ω‖ ^ 2 := by
    filter_upwards [Filter.eventually_all.mpr fun m ↦
      (Measure.quasiMeasurePreserving_fst).ae (hc m)] with ω hω
    congr 2; simp only [c₀, E, star_add, add_dotProduct, mul_add, Finset.sum_add_distrib,
      Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hω m]; ring
  have hnorm (z : ℂ) : ‖(c₀ : ℂ) + z‖ ^ 2 = c₀ ^ 2 + ‖z‖ ^ 2 + 2 * c₀ * z.re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]; ring
  rw [integral_congr_ae hae]; simp_rw [hnorm]
  have hE_int : Integrable E μJ := integrable_finsetSum Finset.univ fun m _ ↦
    ((integrable_and_integral_error_dotProduct μW Cerr m (hv m)).1).const_mul _
  have hE_zero : ∫ ω, E ω ∂μJ = 0 := by
    dsimp only [E]
    rw [integral_finsetSum Finset.univ fun m _ ↦
      ((integrable_and_integral_error_dotProduct μW Cerr m (hv m)).1).const_mul _]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [integral_const_mul, (integrable_and_integral_error_dotProduct μW Cerr m (hv m)).2,
        mul_zero]
  have hE_sq := integrable_and_integral_norm_sq_sum_error μW hCerr hp hv
  rw [integral_add (f := fun ω ↦ c₀ ^ 2 + ‖E ω‖ ^ 2) (g := fun ω ↦ 2 * c₀ * (E ω).re)
      ((integrable_const _).add hE_sq.1) (hE_int.re.const_mul (2 * c₀)),
    integral_add (f := fun _ ↦ c₀ ^ 2) (g := fun ω ↦ ‖E ω‖ ^ 2) (integrable_const _) hE_sq.1,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hre := integral_re hE_int
  simp only [RCLike.re_eq_complex_re, hE_zero, Complex.zero_re] at hre
  rw [hre, mul_zero, add_zero]; change c₀ ^ 2 + (∫ ω, ‖E ω‖ ^ 2 ∂μJ) = _; rw [hE_sq.2]

/-- Expected inner product $\mathbb{E}\{(\hat{\mathbf{g}}_{m k_i} +
\tilde{\mathbf{g}}_{m k_i})^\dagger \mathbf{w}_{m k_i}\} = \alpha_{m k_i}$. -/
theorem integral_zf_channel_inner_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ)
    {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ} (alphaZF : Fin M → Fin K_I → ℝ) (m : Fin M)
    (ki : Fin K_I) (hwI : MemLp (fun x ↦ wI x m ki) 2 μW)
    (hzf : ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki = (alphaZF m ki : ℂ)) :
    (∫ ω, star (gHatI ω.1 m ki + ω.2 m) ⬝ᵥ wI ω.1 m ki ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      (alphaZF m ki : ℂ) := by
  have hae : (fun ω : W × (Fin M → Fin N → ℂ) ↦
      star (gHatI ω.1 m ki + ω.2 m) ⬝ᵥ wI ω.1 m ki) =ᵐ[μW.prod (mmseErrorPiMeasure Cerr)]
        fun ω ↦ (alphaZF m ki : ℂ) + star (ω.2 m) ⬝ᵥ wI ω.1 m ki := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae hzf] with ω hω
    rw [star_add, add_dotProduct, hω]
  have herr := integrable_and_integral_error_dotProduct μW Cerr m hwI
  rw [integral_congr_ae hae, integral_add (integrable_const _) herr.1, integral_const,
    probReal_univ, one_smul, herr.2, add_zero]

/-- Desired-signal squared magnitude $|\mathrm{DS}_{k_i}|^2$. -/
theorem norm_sq_dsComponent_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I : ℕ} (Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ)
    (rhoD : ℝ) (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ} (ki : Fin K_I)
    (hwI : ∀ m, MemLp (fun x ↦ wI x m ki) 2 μW)
    (hzf : ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki = (alphaZF m ki : ℂ)) :
    ‖dsComponent (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI
        (fun ω ↦ channelWithError (gHatI ω.1) ki ω.2) (fun ω ↦ wI ω.1) ki‖ ^ 2 =
      (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 := by
  rw [dsComponent_apply]; simp only [channelWithError_self]
  have hsum : (∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) *
      ∫ ω, star (gHatI ω.1 m ki + ω.2 m) ⬝ᵥ wI ω.1 m ki ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
        ((∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_zf_channel_inner_eq μW Cerr alphaZF m ki (hwI m) (hzf m),
      Complex.ofReal_mul, mul_comm]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Beamforming-uncertainty variance $\mathbb{E}\{|\mathrm{BU}_{k_i}|^2\}$ on MMSE errors. -/
theorem integral_norm_sq_buComponent_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD)
    (alphaZF : Fin M → Fin K_I → ℝ) {a : Fin M → ℝ} (ha : ∀ m, 0 ≤ a m) {ki : Fin K_I}
    {etaI : Fin M → Fin K_I → ℝ} (hetaI : ∀ m, 0 ≤ etaI m ki)
    {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ} (hwI : ∀ m, MemLp (fun x ↦ wI x m ki) 2 μW)
    (hzf : ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki = (alphaZF m ki : ℂ)) :
    (∫ ω, ‖buComponent (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI
          (fun ω' ↦ channelWithError (gHatI ω'.1) ki ω'.2) (fun ω' ↦ wI ω'.1) ki ω‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      ∑ m : Fin M, a m * rhoD * etaI m ki *
        ∫ x, (star (wI x m ki) ⬝ᵥ (Cerr m *ᵥ wI x m ki)).re ∂μW := by
  have hae : (fun ω : W × (Fin M → Fin N → ℂ) ↦
      ‖buComponent (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI
        (fun ω' ↦ channelWithError (gHatI ω'.1) ki ω'.2) (fun ω' ↦ wI ω'.1) ki ω‖ ^ 2)
      =ᵐ[μW.prod (mmseErrorPiMeasure Cerr)]
      fun ω ↦ ‖∑ m : Fin M, (Real.sqrt (a m * rhoD * etaI m ki) : ℂ) *
        (star (ω.2 m) ⬝ᵥ wI ω.1 m ki)‖ ^ 2 := by
    filter_upwards [Filter.eventually_all.mpr fun m ↦
      (Measure.quasiMeasurePreserving_fst).ae (hzf m)] with ω hω
    rw [buComponent_apply]; simp only [channelWithError_self]; congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_zf_channel_inner_eq μW Cerr alphaZF m ki (hwI m) (hzf m), star_add,
      add_dotProduct, hω m, add_sub_cancel_left]
  rw [integral_congr_ae hae, (integrable_and_integral_norm_sq_sum_error μW hCerr
    (fun m ↦ mul_nonneg (mul_nonneg (ha m) hrhoD) (hetaI m)) (v := fun x m ↦ wI x m ki) hwI).2]

/-- Orthogonal-pilot inter-IR interference variance $\mathbb{E}\{|\mathrm{IUI}_{k_i k'_i}|^2\}$. -/
theorem integral_norm_sq_iuiComponent_orth_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD) {a : Fin M → ℝ}
    (ha : ∀ m, 0 ≤ a m) {etaI : Fin M → Fin K_I → ℝ} {ki ki' : Fin K_I}
    (hetaI : ∀ m, 0 ≤ etaI m ki') {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ}
    (hwI : ∀ m, MemLp (fun x ↦ wI x m ki') 2 μW)
    (hzf_orth : ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki' = 0) :
    (∫ ω, ‖iuiComponent rhoD a etaI (channelWithError (gHatI ω.1) ki ω.2) (wI ω.1) ki ki'‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      ∑ m : Fin M, a m * rhoD * etaI m ki' *
        ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW := by
  simp_rw [iuiComponent_apply, channelWithError_self]
  simpa using integral_norm_sq_offset_plus_error μW hCerr
    (fun m ↦ mul_nonneg (mul_nonneg (ha m) hrhoD) (hetaI m)) (fun _ ↦ 0)
    (gHat := fun x m ↦ gHatI x m ki) (v := fun x m ↦ wI x m ki') hwI
    (fun m ↦ by filter_upwards [hzf_orth m] with x hx; simp [hx])

/-- Shared-pilot inter-IR interference variance $\mathbb{E}\{|\mathrm{IUI}_{k_i k'_i}|^2\}$. -/
theorem integral_norm_sq_iuiComponent_shared_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD) {a : Fin M → ℝ}
    (ha : ∀ m, 0 ≤ a m) {etaI : Fin M → Fin K_I → ℝ} {ki ki' : Fin K_I}
    (hetaI : ∀ m, 0 ≤ etaI m ki') (c : Fin M → ℝ) {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ}
    (hwI : ∀ m, MemLp (fun x ↦ wI x m ki') 2 μW)
    (hzf_shared : ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki' = (c m : ℂ)) :
    (∫ ω, ‖iuiComponent rhoD a etaI (channelWithError (gHatI ω.1) ki ω.2) (wI ω.1) ki ki'‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      (∑ m : Fin M, c m * Real.sqrt (a m * rhoD * etaI m ki')) ^ 2 +
        ∑ m : Fin M, a m * rhoD * etaI m ki' *
          ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW := by
  simp_rw [iuiComponent_apply, channelWithError_self]
  exact integral_norm_sq_offset_plus_error μW hCerr
    (fun m ↦ mul_nonneg (mul_nonneg (ha m) hrhoD) (hetaI m)) c
    (gHat := fun x m ↦ gHatI x m ki) (v := fun x m ↦ wI x m ki') hwI hzf_shared

/-- Protective ER-to-IR interference variance $\mathbb{E}\{|\mathrm{EUI}_{k_i k_e}|^2\}$. -/
theorem integral_norm_sq_euiComponent_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I K_E : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD) {a : Fin M → ℝ}
    (ha1 : ∀ m, a m ≤ 1) {etaE : Fin M → Fin K_E → ℝ} {ki : Fin K_I} {ke : Fin K_E}
    (hetaE : ∀ m, 0 ≤ etaE m ke) {gHatI : W → Fin M → Fin K_I → Fin N → ℂ}
    {wE : W → Fin M → Fin K_E → Fin N → ℂ} (hwE : ∀ m, MemLp (fun x ↦ wE x m ke) 2 μW)
    (hpmrt_null : ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wE x m ke = 0) :
    (∫ ω, ‖euiComponent rhoD a etaE (channelWithError (gHatI ω.1) ki ω.2) (wE ω.1) ki ke‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke *
        ∫ x, (star (wE x m ke) ⬝ᵥ (Cerr m *ᵥ wE x m ke)).re ∂μW := by
  simp_rw [euiComponent_apply, channelWithError_self]
  simpa using integral_norm_sq_offset_plus_error μW hCerr
    (fun m ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha1 m)) hrhoD) (hetaE m)) (fun _ ↦ 0)
    (gHat := fun x m ↦ gHatI x m ki) (v := fun x m ↦ wE x m ke) hwE
    (fun m ↦ by filter_upwards [hpmrt_null m] with x hx; simp [hx])

private theorem utfSINR_eq_of_biorthogonal {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I K_E : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ) {a : Fin M → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) {etaI : Fin M → Fin K_I → ℝ}
    (hetaI : ∀ m ki', 0 ≤ etaI m ki') {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    {gHatI wI : W → Fin M → Fin K_I → Fin N → ℂ} {wE : W → Fin M → Fin K_E → Fin N → ℂ}
    {ki : Fin K_I} (hki : ki ∈ Pset ki) (hwI : ∀ m ki', MemLp (fun x ↦ wI x m ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ wE x m ke) 2 μW)
    (hzf_same : ∀ ki' ∈ Pset ki, ∀ m, ∀ᵐ x ∂μW,
      star (gHatI x m ki) ⬝ᵥ wI x m ki' = (alphaZF m ki' : ℂ))
    (hzf_orth : ∀ ki' ∉ Pset ki, ∀ m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wI x m ki' = 0)
    (hpmrt_null : ∀ ke m, ∀ᵐ x ∂μW, star (gHatI x m ki) ⬝ᵥ wE x m ke = 0) :
    utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (gHatI ω.1) ki ω.2) (fun ω ↦ wI ω.1) (fun ω ↦ wE ω.1) ki =
      (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 /
        (pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
          ((∑ ki' : Fin K_I, ∑ m : Fin M, a m * rhoD * etaI m ki' *
              ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW) +
            (∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke *
              ∫ x, (star (wE x m ke) ⬝ᵥ (Cerr m *ᵥ wE x m ke)).re ∂μW)) + 1) := by
  have hpart := finset_univ_erase_eq_union_sdiff hki
  rw [utfSINR_apply,
    norm_sq_dsComponent_eq μW Cerr rhoD alphaZF a etaI ki (fun m ↦ hwI m ki) (hzf_same ki hki),
    integral_norm_sq_buComponent_eq μW hCerr hrhoD alphaZF ha0 (fun m ↦ hetaI m ki)
      (fun m ↦ hwI m ki) (hzf_same ki hki)]
  congr 1; rw [hpart.1, Finset.sum_union hpart.2]
  have hsh : (∑ ki' ∈ (Pset ki).erase ki, ∫ ω, ‖iuiComponent rhoD a etaI
          (channelWithError (gHatI ω.1) ki ω.2) (wI ω.1) ki ki'‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
        ∑ ki' ∈ (Pset ki).erase ki, ∑ m : Fin M, a m * rhoD * etaI m ki' *
          ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW := by
    rw [pilotContaminationSINRTerm_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ki' hki' ↦ integral_norm_sq_iuiComponent_shared_eq μW hCerr
      hrhoD ha0 (fun m ↦ hetaI m ki') (fun m ↦ alphaZF m ki') (fun m ↦ hwI m ki')
      (hzf_same ki' (Finset.mem_of_mem_erase hki'))
  have horth : (∑ ki' ∈ Finset.univ \ Pset ki, ∫ ω, ‖iuiComponent rhoD a etaI
          (channelWithError (gHatI ω.1) ki ω.2) (wI ω.1) ki ki'‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      ∑ ki' ∈ Finset.univ \ Pset ki, ∑ m : Fin M, a m * rhoD * etaI m ki' *
        ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW :=
    Finset.sum_congr rfl fun ki' hki' ↦ integral_norm_sq_iuiComponent_orth_eq μW hCerr hrhoD ha0
      (fun m ↦ hetaI m ki') (fun m ↦ hwI m ki') (hzf_orth ki' (Finset.mem_sdiff.mp hki').2)
  have heui : (∑ ke : Fin K_E, ∫ ω, ‖euiComponent rhoD a etaE
          (channelWithError (gHatI ω.1) ki ω.2) (wE ω.1) ki ke‖ ^ 2
        ∂(μW.prod (mmseErrorPiMeasure Cerr))) =
      ∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke *
        ∫ x, (star (wE x m ke) ⬝ᵥ (Cerr m *ᵥ wE x m ke)).re ∂μW :=
    Finset.sum_congr rfl fun ke _ ↦ integral_norm_sq_euiComponent_eq μW hCerr hrhoD ha1
      (fun m ↦ hetaE m ke) (fun m ↦ hwE m ke) (hpmrt_null ke)
  have hcomb := Finset.add_sum_erase Finset.univ (fun ki' ↦ ∑ m : Fin M, a m * rhoD * etaI m ki' *
    ∫ x, (star (wI x m ki') ⬝ᵥ (Cerr m *ᵥ wI x m ki')).re ∂μW) (Finset.mem_univ ki)
  rw [hpart.1, Finset.sum_union hpart.2] at hcomb; rw [hsh, horth, heui]; linarith

/-- Exact multi-antenna evaluation of `utfSINR` wired directly to `zfPrecoder` and `pmrtPrecoder`
for positive-semidefinite error covariances under orthogonal IR pilots and a.e. full-column-rank
estimated IR channel matrices. -/
theorem utfSINR_eq {W : Type*} [MeasurableSpace W] (μW : Measure W) [IsProbabilityMeasure μW]
    {M N K_I K_E : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ} (hCerr : ∀ m, (Cerr m).PosSemidef)
    {rhoD : ℝ} (hrhoD : 0 ≤ rhoD) (Pset : Fin K_I → Finset (Fin K_I))
    (alphaZF : Fin M → Fin K_I → ℝ) (alphaPMRT : Fin M → Fin K_E → ℝ) {a : Fin M → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) {etaI : Fin M → Fin K_I → ℝ}
    (hetaI : ∀ m ki', 0 ≤ etaI m ki') {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    (GhatI : W → Fin M → Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : W → Fin M → Matrix (Fin N) (Fin K_E) ℂ) {ki : Fin K_I} (hki : ki ∈ Pset ki)
    (hOrth : (Pset ki).erase ki = ∅)
    (hUnit : ∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det)
    (hwI : ∀ m ki', MemLp (fun x ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) 2 μW) :
    utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') ki ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) ki =
      (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 /
        (pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
          ((∑ ki' : Fin K_I, ∑ m : Fin M, a m * rhoD * etaI m ki' *
              ∫ x, (star (zfPrecoder (alphaZF m ki') (GhatI x m) ki') ⬝ᵥ
                (Cerr m *ᵥ zfPrecoder (alphaZF m ki') (GhatI x m) ki')).re ∂μW) +
            (∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke *
              ∫ x, (star (pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) ⬝ᵥ
                (Cerr m *ᵥ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke)).re ∂μW)) +
          1) := by
  have hzf_same (ki' : Fin K_I) (hki' : ki' ∈ Pset ki) (m : Fin M) :
      ∀ᵐ x ∂μW, star (fun n ↦ GhatI x m n ki) ⬝ᵥ zfPrecoder (alphaZF m ki') (GhatI x m) ki' =
        (alphaZF m ki' : ℂ) := by
    have heq : ki' = ki := by
      by_contra hne
      have hmem : ki' ∈ (Pset ki).erase ki := Finset.mem_erase.mpr ⟨hne, hki'⟩
      rw [hOrth] at hmem; exact Finset.notMem_empty ki' hmem
    rw [heq]; filter_upwards [hUnit] with x hx
    simpa only [↓reduceIte] using dotProduct_zfPrecoder_eq (alphaZF m ki) (GhatI x m) (hx m) ki ki
  have hzf_orth (ki' : Fin K_I) (hki' : ki' ∉ Pset ki) (m : Fin M) :
      ∀ᵐ x ∂μW, star (fun n ↦ GhatI x m n ki) ⬝ᵥ zfPrecoder (alphaZF m ki') (GhatI x m) ki' =
        0 := by
    have hne : ki ≠ ki' := fun h ↦ hki' (h ▸ hki)
    filter_upwards [hUnit] with x hx
    simpa only [hne, ↓reduceIte] using
      dotProduct_zfPrecoder_eq (alphaZF m ki') (GhatI x m) (hx m) ki ki'
  have hpmrt_null (ke : Fin K_E) (m : Fin M) :
      ∀ᵐ x ∂μW, star (fun n ↦ GhatI x m n ki) ⬝ᵥ
          pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke = 0 := by
    filter_upwards [hUnit] with x hx
    exact dotProduct_pmrtPrecoder_eq_zero (alphaPMRT m ke) (GhatI x m) (GhatE x m) (hx m) ki ke
  exact utfSINR_eq_of_biorthogonal μW hCerr hrhoD Pset alphaZF ha0 ha1 hetaI hetaE
    (gHatI := fun x m ki' n ↦ GhatI x m n ki')
    (wI := fun x m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki')
    (wE := fun x m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke)
    hki hwI hwE hzf_same hzf_orth hpmrt_null

/-! ### 3. Isotropic Exact SINR, Counterexamples, and Universal Achievable Bound -/

private lemma posSemidef_smul_one {N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  rw [show ((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = c • 1 from rfl]
  exact Matrix.PosSemidef.one.smul hc

private lemma re_sesquilinear_smul_one {N : ℕ} (c : ℝ) (w : Fin N → ℂ) :
    (star w ⬝ᵥ ((((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ w)).re =
      c * ∑ n : Fin N, ‖w n‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_ofReal_sum_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Under isotropic error covariance `Cerr m = (barE m ki / N) • 1` and unit-power PPZF/PMRT
precoders under orthogonal IR pilots, `utfSINR` equals `closedFormSINR` with `barE` scaled by
`1 / N`. -/
theorem utfSINR_isotropic_eq {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I K_E : ℕ} {rhoD : ℝ} (hrhoD : 0 ≤ rhoD)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ)
    (alphaPMRT : Fin M → Fin K_E → ℝ) (barE : Fin M → Fin K_I → ℝ) {ki : Fin K_I}
    (hbarE : ∀ m, 0 ≤ barE m ki) {a : Fin M → ℝ} (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1)
    {etaI : Fin M → Fin K_I → ℝ} (hetaI : ∀ m ki', 0 ≤ etaI m ki')
    {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    (GhatI : W → Fin M → Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : W → Fin M → Matrix (Fin N) (Fin K_E) ℂ) (hki : ki ∈ Pset ki)
    (hOrth : (Pset ki).erase ki = ∅)
    (hUnit : ∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det)
    (hwI : ∀ m ki', MemLp (fun x ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) 2 μW)
    (hwI_unit : ∀ m ki',
      ∫ x, (∑ n : Fin N, ‖zfPrecoder (alphaZF m ki') (GhatI x m) ki' n‖ ^ 2) ∂μW = 1)
    (hwE_unit : ∀ m ke,
      ∫ x, (∑ n : Fin N, ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2)
        ∂μW = 1) :
    let Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ :=
      fun m ↦ ((barE m ki / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') ki ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) ki =
      closedFormSINR rhoD Pset alphaZF (fun m ki' ↦ barE m ki' / (N : ℝ)) a etaI etaE ki := by
  intro Cerr
  have hCerr (m : Fin M) : (Cerr m).PosSemidef :=
    posSemidef_smul_one (div_nonneg (hbarE m) (Nat.cast_nonneg N))
  rw [utfSINR_eq μW hCerr hrhoD Pset alphaZF alphaPMRT ha0 ha1 hetaI hetaE GhatI GhatE hki hOrth
      hUnit hwI hwE, closedFormSINR_apply, interferenceErrorSINRTerm_apply]
  dsimp only [Cerr]
  simp_rw [re_sesquilinear_smul_one, integral_const_mul, hwI_unit, hwE_unit, mul_one]

/-- Counterexample with passive `‖F‖ < 1`, unit-modulus `ZbarI`, and `kappa = 1` showing App. B's
printed `BU` and `EUI` expressions fail to sum to `Ω_{k_i}`. -/
theorem counterexample_appB_eq51_eq52_typos :
    let F : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let ZbarI : Matrix (Fin 1) (Fin 1) ℂ := 1
    let barBetaI : Fin 1 → ℝ := fun _ ↦ 1
    let gamma0 := mmseGamma 1 1 1 1 1 F
    let alpha0 := alphaZFApprox 1 barBetaI ZbarI F 0
    let barE : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ closedFormErrorVar 1 1 1 1 1 F
    let a : Fin 2 → ℝ := ![1, 0]
    let etaI : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaE : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let appBSum := (∑ m : Fin 2, a m * 1 * etaI m 0 * (1 * simTraceGain F - alpha0)) +
      (∑ m : Fin 2, a m * 1 * etaE m 0 * (1 * simTraceGain F - gamma0))
    ‖F‖ < 1 ∧ (∀ s k, ‖ZbarI s k‖ = 1) ∧ alpha0 ≠ gamma0 ∧
      appBSum ≠ interferenceErrorSINRTerm 1 barE a etaI etaE 0 := by
  intro F ZbarI barBetaI gamma0 alpha0 barE a etaI etaE appBSum
  have hF_norm : ‖F‖ < 1 := by
    rw [show F = Matrix.diagonal (fun _ ↦ ((1 / 2 : ℝ) : ℂ)) from by
        ext i j; fin_cases i; fin_cases j; simp [F],
      Matrix.l2_opNorm_diagonal]
    exact ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
      (fun _ ↦ by norm_num)).trans_lt (by norm_num)
  have hZ_unit : ∀ s k, ‖ZbarI s k‖ = 1 := fun s k ↦ by fin_cases s; fin_cases k; simp [ZbarI]
  have htrF : simTraceGain F = 1 / 4 := by
    rw [simTraceGain_apply]; simp [F, Matrix.trace]; norm_num
  have hgamma : gamma0 = 1 / 20 := by
    dsimp only [gamma0]; rw [mmseGamma_apply, htrF]; norm_num
  have hW : proxyWishartMatrix 1 barBetaI ZbarI F = ((5 / 4 : ℝ) : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [proxyWishartMatrix_apply]
    simp [F, ZbarI, barBetaI]; norm_num
  have hWinv : (proxyWishartMatrix 1 barBetaI ZbarI F)⁻¹ = ((4 / 5 : ℝ) : ℂ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [hW]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have halpha : alpha0 = (Real.sqrt (4 / 5))⁻¹ := by
    dsimp only [alpha0]; rw [alphaZFApprox_apply, hWinv]; simp
  have halpha_gt : 1 < alpha0 := by
    rw [halpha]
    have hsq_pos : 0 < Real.sqrt (4 / 5) := Real.sqrt_pos.mpr (by norm_num)
    have hsq_lt : Real.sqrt (4 / 5) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (one_lt_inv₀ hsq_pos).mpr hsq_lt
  refine ⟨hF_norm, hZ_unit, by linarith, ?_⟩
  rw [interferenceErrorSINRTerm_apply]; dsimp only [appBSum, barE]
  simp only [closedFormErrorVar_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  change (a 0 * 1 * etaI 0 0 * (1 * simTraceGain F - alpha0) +
      a 1 * 1 * etaI 1 0 * (1 * simTraceGain F - alpha0)) +
      (a 0 * 1 * etaE 0 0 * (1 * simTraceGain F - gamma0) +
      a 1 * 1 * etaE 1 0 * (1 * simTraceGain F - gamma0)) ≠
    (a 0 * 1 * etaI 0 0 * (1 * simTraceGain F - gamma0) +
      a 1 * 1 * etaI 1 0 * (1 * simTraceGain F - gamma0)) +
      ((1 - a 0) * 1 * etaE 0 0 * (1 * simTraceGain F - gamma0) +
      (1 - a 1) * 1 * etaE 1 0 * (1 * simTraceGain F - gamma0))
  rw [htrF, hgamma]; simp only [a, etaI, etaE, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

private noncomputable def conjUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U (Matrix.diagonal d)

private lemma conjUnitary_trace {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ) :
    (conjUnitary U d).trace = ∑ n : Fin N, d n := by
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  dsimp only [conjUnitary, Unitary.conjStarAlgAut_apply, Unitary.coe_star]
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma hermitian_spectral_conjUnitary {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.IsHermitian) :
    C = conjUnitary hC.eigenvectorUnitary (fun i ↦ ((hC.eigenvalues i : ℝ) : ℂ)) := by
  simpa only [conjUnitary, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
    hC.spectral_theorem

/-- Real trace of a Hermitian complex matrix equals the sum of its real eigenvalues. -/
theorem trace_re_eq_sum_eigenvalues {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.IsHermitian) : C.trace.re = ∑ i : Fin N, hC.eigenvalues i := by
  conv_lhs => rw [hermitian_spectral_conjUnitary hC, conjUnitary_trace]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Nonnegativity of the real trace of any positive-semidefinite complex matrix. -/
theorem trace_re_nonneg_of_posSemidef {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.PosSemidef) : 0 ≤ C.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hC.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ hC.eigenvalues_nonneg i

/-- Universal PSD quadratic upper bound: `Re(wᴴ C w) ≤ Re(tr C) ∑ n, ‖w n‖^2`. -/
theorem re_sesquilinear_le_trace_mul_sum_norm_sq {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.PosSemidef) (w : Fin N → ℂ) :
    (star w ⬝ᵥ (C *ᵥ w)).re ≤ C.trace.re * ∑ n : Fin N, ‖w n‖ ^ 2 := by
  let Umat : Matrix (Fin N) (Fin N) ℂ := hC.isHermitian.eigenvectorUnitary
  let lam := hC.isHermitian.eigenvalues; let v : Fin N → ℂ := Umatᴴ *ᵥ w
  have hU_mul_star : Umat * Umatᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 hC.isHermitian.eigenvectorUnitary.2
  have hquad : (star w ⬝ᵥ (C *ᵥ w)).re = ∑ i : Fin N, lam i * ‖v i‖ ^ 2 := by
    have h1 : star w ⬝ᵥ (C *ᵥ w) =
        star v ⬝ᵥ (Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) *ᵥ v) := by
      conv_lhs => rw [hermitian_spectral_conjUnitary hC.isHermitian]
      dsimp only [v, lam, Umat, conjUnitary, Unitary.conjStarAlgAut_apply, Unitary.coe_star]
      rw [Matrix.star_eq_conjTranspose]
      simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : star v ⬝ᵥ (Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) *ᵥ v) =
        ((∑ i : Fin N, lam i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.star_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_comm ((starRingEnd ℂ) (v i)) _, mul_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
    rw [h1, h2, Complex.ofReal_re]
  have hnorm : ∑ i : Fin N, ‖v i‖ ^ 2 = ∑ n : Fin N, ‖w n‖ ^ 2 := by
    have hdot (u : Fin N → ℂ) : (star u ⬝ᵥ u).re = ∑ n : Fin N, ‖u n‖ ^ 2 := by
      rw [dotProduct_self_eq_ofReal_sum_norm_sq, Complex.ofReal_re]
    rw [← hdot v, ← hdot w]; congr 1
    simp only [v, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_mul_star, Matrix.one_mulVec]
  rw [hquad, trace_re_eq_sum_eigenvalues hC.isHermitian, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hC.eigenvalues_nonneg j) (Finset.mem_univ i)) (sq_nonneg _)

/-- Universal achievable SINR lower bound: `closedFormSINR ≤ utfSINR` for all `N`, wired directly
to `zfPrecoder` and `pmrtPrecoder` under orthogonal IR pilots. -/
theorem closedFormSINR_le_utfSINR {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I K_E : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {rhoD : ℝ} (hrhoD : 0 ≤ rhoD)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ)
    (alphaPMRT : Fin M → Fin K_E → ℝ) (barE : Fin M → Fin K_I → ℝ) {ki : Fin K_I}
    (hbarE : ∀ m, (Cerr m).trace.re ≤ barE m ki) {a : Fin M → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∀ m, a m ≤ 1) {etaI : Fin M → Fin K_I → ℝ} (hetaI : ∀ m ki', 0 ≤ etaI m ki')
    {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    (GhatI : W → Fin M → Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : W → Fin M → Matrix (Fin N) (Fin K_E) ℂ) (hki : ki ∈ Pset ki)
    (hOrth : (Pset ki).erase ki = ∅)
    (hUnit : ∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det)
    (hwI : ∀ m ki', MemLp (fun x ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) 2 μW)
    (hwI_pow : ∀ m ki',
      ∫ x, (∑ n : Fin N, ‖zfPrecoder (alphaZF m ki') (GhatI x m) ki' n‖ ^ 2) ∂μW ≤ 1)
    (hwE_pow : ∀ m ke,
      ∫ x, (∑ n : Fin N, ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2)
        ∂μW ≤ 1) :
    closedFormSINR rhoD Pset alphaZF barE a etaI etaE ki ≤
      utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') ki ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) ki := by
  rw [utfSINR_eq μW hCerr hrhoD Pset alphaZF alphaPMRT ha0 ha1 hetaI hetaE GhatI GhatE hki hOrth
      hUnit hwI hwE, closedFormSINR_apply, interferenceErrorSINRTerm_apply]
  have hsum_bd {K : ℕ} (c : Fin K → Fin M → ℝ) (hc : ∀ k m, 0 ≤ c k m)
      (v : W → Fin M → Fin K → Fin N → ℂ) (hv : ∀ m k, MemLp (fun x ↦ v x m k) 2 μW)
      (hp : ∀ m k, ∫ x, (∑ n : Fin N, ‖v x m k n‖ ^ 2) ∂μW ≤ 1) :
      0 ≤ (∑ k : Fin K, ∑ m : Fin M, c k m * ∫ x, (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re ∂μW) ∧
        (∑ k : Fin K, ∑ m : Fin M, c k m * ∫ x, (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re ∂μW) ≤
          ∑ k : Fin K, ∑ m : Fin M, c k m * barE m ki := by
    have hq (m : Fin M) (k : Fin K) :
        0 ≤ (∫ x, (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re ∂μW) ∧
          (∫ x, (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re ∂μW) ≤ barE m ki := by
      have h1 : Integrable (fun x ↦ (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re) μW := by
        simpa only [RCLike.re_eq_complex_re] using
          (integrable_sesquilinear_of_memLp (Cerr m) (hv m k)).re
      have h2 : Integrable (fun x ↦ ∑ n : Fin N, ‖v x m k n‖ ^ 2) μW :=
        integrable_finsetSum Finset.univ fun n _ ↦
          (memLp_pi_iff.mp (hv m k) n).integrable_norm_pow (by positivity)
      refine ⟨integral_nonneg fun x ↦ ?_, ?_⟩
      · have hnn := (hCerr m).re_dotProduct_nonneg (v x m k); rwa [RCLike.re_eq_complex_re] at hnn
      calc (∫ x, (star (v x m k) ⬝ᵥ (Cerr m *ᵥ v x m k)).re ∂μW)
          ≤ ∫ x, (Cerr m).trace.re * (∑ n : Fin N, ‖v x m k n‖ ^ 2) ∂μW :=
            integral_mono h1 (h2.const_mul _) fun x ↦
              re_sesquilinear_le_trace_mul_sum_norm_sq (hCerr m) (v x m k)
        _ = (Cerr m).trace.re * ∫ x, (∑ n : Fin N, ‖v x m k n‖ ^ 2) ∂μW := integral_const_mul _ _
        _ ≤ (Cerr m).trace.re * 1 :=
            mul_le_mul_of_nonneg_left (hp m k) (trace_re_nonneg_of_posSemidef (hCerr m))
        _ ≤ barE m ki := by rw [mul_one]; exact hbarE m
    exact ⟨Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hc k m) (hq m k).1,
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hq m k).2 (hc k m)⟩
  have hpc : 0 ≤ pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki := by
    rw [pilotContaminationSINRTerm_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hir := hsum_bd (fun ki' m ↦ a m * rhoD * etaI m ki')
    (fun ki' m ↦ mul_nonneg (mul_nonneg (ha0 m) hrhoD) (hetaI m ki'))
    (fun x m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') hwI hwI_pow
  have her := hsum_bd (fun ke m ↦ (1 - a m) * rhoD * etaE m ke)
    (fun ke m ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha1 m)) hrhoD) (hetaE m ke))
    (fun x m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) hwE hwE_pow
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

/-- Monotonicity of `spectralEfficiency` on nonnegative SINR arguments when `0 ≤ tau ≤ tauC`. -/
theorem spectralEfficiency_mono_of_le {tau tauC s₁ s₂ : ℝ} (htau : 0 ≤ tau) (htauC : tau ≤ tauC)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    spectralEfficiency tau tauC s₁ ≤ spectralEfficiency tau tauC s₂ := by
  rw [spectralEfficiency_apply, spectralEfficiency_apply]
  have hpre : 0 ≤ 1 - tau / tauC := by
    rcases eq_or_lt_of_le (htau.trans htauC) with h0 | hpos
    · simp [← h0]
    · exact sub_nonneg.mpr ((div_le_one hpos).mpr htauC)
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) hpre

/-- Universal achievable ergodic spectral efficiency lower bound for `closedFormSINR`, wired
directly to `zfPrecoder` and `pmrtPrecoder` under orthogonal IR pilots. -/
theorem spectralEfficiency_closedForm_le_utfSINR {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M N K_I K_E : ℕ} {Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ}
    (hCerr : ∀ m, (Cerr m).PosSemidef) {tau tauC rhoD : ℝ} (htau : 0 ≤ tau) (htauC : tau ≤ tauC)
    (hrhoD : 0 ≤ rhoD) (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ)
    (alphaPMRT : Fin M → Fin K_E → ℝ) (barE : Fin M → Fin K_I → ℝ) {ki : Fin K_I}
    (hbarE : ∀ m, (Cerr m).trace.re ≤ barE m ki) {a : Fin M → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∀ m, a m ≤ 1) {etaI : Fin M → Fin K_I → ℝ} (hetaI : ∀ m ki', 0 ≤ etaI m ki')
    {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    (GhatI : W → Fin M → Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : W → Fin M → Matrix (Fin N) (Fin K_E) ℂ) (hki : ki ∈ Pset ki)
    (hOrth : (Pset ki).erase ki = ∅)
    (hUnit : ∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det)
    (hwI : ∀ m ki', MemLp (fun x ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) 2 μW)
    (hwI_pow : ∀ m ki',
      ∫ x, (∑ n : Fin N, ‖zfPrecoder (alphaZF m ki') (GhatI x m) ki' n‖ ^ 2) ∂μW ≤ 1)
    (hwE_pow : ∀ m ke,
      ∫ x, (∑ n : Fin N, ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2)
        ∂μW ≤ 1) :
    spectralEfficiency tau tauC (closedFormSINR rhoD Pset alphaZF barE a etaI etaE ki) ≤
      spectralEfficiency tau tauC (utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') ki ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) ki) := by
  have hcf_nn : 0 ≤ closedFormSINR rhoD Pset alphaZF barE a etaI etaE ki := by
    rw [closedFormSINR_apply, pilotContaminationSINRTerm_apply, interferenceErrorSINRTerm_apply]
    have hbarE_nn (m : Fin M) : 0 ≤ barE m ki :=
      (trace_re_nonneg_of_posSemidef (hCerr m)).trans (hbarE m)
    have hpc : 0 ≤ ∑ ki' ∈ (Pset ki).erase ki,
        (∑ m : Fin M, alphaZF m ki' * Real.sqrt (a m * rhoD * etaI m ki')) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hir := Finset.sum_nonneg (s := Finset.univ) fun (ki' : Fin K_I) _ ↦ Finset.sum_nonneg
      (s := Finset.univ) fun (m : Fin M) _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (ha0 m) hrhoD)
        (hetaI m ki')) (hbarE_nn m)
    have her := Finset.sum_nonneg (s := Finset.univ) fun (ke : Fin K_E) _ ↦ Finset.sum_nonneg
      (s := Finset.univ) fun (m : Fin M) _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (ha1 m)) hrhoD) (hetaE m ke)) (hbarE_nn m)
    exact div_nonneg (sq_nonneg _) (by linarith)
  exact spectralEfficiency_mono_of_le htau htauC hcf_nn (closedFormSINR_le_utfSINR μW hCerr hrhoD
    Pset alphaZF alphaPMRT barE hbarE ha0 ha1 hetaI hetaE GhatI GhatE hki hOrth hUnit hwI hwE
    hwI_pow hwE_pow)

/-- Achievable spectral efficiency specialization to the actual uplink MMSE error covariance
`mmseErrorCovMatrix`, scalar bound `closedFormErrorVar`, and PPZF/PMRT precoders via
`ChannelEstimation`. -/
theorem spectralEfficiency_closedForm_le_utfSINR_mmse {W : Type*} [MeasurableSpace W]
    (μW : Measure W) [IsProbabilityMeasure μW] {M S N K_I K_E : ℕ}
    {tau tauC rhoU sigmaSq rhoD : ℝ} (htau : 0 ≤ tau) (htauC : tau ≤ tauC) (hrhoU : 0 ≤ rhoU)
    (hsigma : 0 < sigmaSq) (hrhoD : 0 ≤ rhoD) (Pset : Fin K_I → Finset (Fin K_I))
    (barBeta pilotBetaSum alphaZF : Fin M → Fin K_I → ℝ) (alphaPMRT : Fin M → Fin K_E → ℝ)
    (F : Fin M → Matrix (Fin S) (Fin N) ℂ) {ki : Fin K_I} (hbarBeta : ∀ m, 0 ≤ barBeta m ki)
    (hpilot : ∀ m, barBeta m ki ≤ pilotBetaSum m ki) {a : Fin M → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha1 : ∀ m, a m ≤ 1) {etaI : Fin M → Fin K_I → ℝ} (hetaI : ∀ m ki', 0 ≤ etaI m ki')
    {etaE : Fin M → Fin K_E → ℝ} (hetaE : ∀ m ke, 0 ≤ etaE m ke)
    (GhatI : W → Fin M → Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : W → Fin M → Matrix (Fin N) (Fin K_E) ℂ) (hki : ki ∈ Pset ki)
    (hOrth : (Pset ki).erase ki = ∅)
    (hUnit : ∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det)
    (hwI : ∀ m ki', MemLp (fun x ↦ zfPrecoder (alphaZF m ki') (GhatI x m) ki') 2 μW)
    (hwE : ∀ m ke, MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke) 2 μW)
    (hwI_pow : ∀ m ki',
      ∫ x, (∑ n : Fin N, ‖zfPrecoder (alphaZF m ki') (GhatI x m) ki' n‖ ^ 2) ∂μW ≤ 1)
    (hwE_pow : ∀ m ke,
      ∫ x, (∑ n : Fin N, ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2)
        ∂μW ≤ 1) :
    let Cerr : Fin M → Matrix (Fin N) (Fin N) ℂ :=
      fun m ↦ mmseErrorCovMatrix tau rhoU sigmaSq (barBeta m ki) (pilotBetaSum m ki) (F m)
    let barE : Fin M → Fin K_I → ℝ :=
      fun m ki' ↦ closedFormErrorVar tau rhoU sigmaSq (barBeta m ki') (pilotBetaSum m ki') (F m)
    spectralEfficiency tau tauC (closedFormSINR rhoD Pset alphaZF barE a etaI etaE ki) ≤
      spectralEfficiency tau tauC (utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) rhoD a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') ki ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) ki) :=
  spectralEfficiency_closedForm_le_utfSINR μW
    (fun m ↦ posSemidef_mmseErrorCovMatrix htau hrhoU hsigma (hbarBeta m) (hpilot m) (F m))
    htau htauC hrhoD Pset alphaZF alphaPMRT _
    (fun m ↦ trace_mmseErrorCovMatrix_le_closedFormErrorVar htau hrhoU hsigma
      ((hbarBeta m).trans (hpilot m)) (F m))
    ha0 ha1 hetaI hetaE GhatI GhatE hki hOrth hUnit hwI hwE hwI_pow hwE_pow

/-! ### 4. Genuine `N = 2` PPZF/PMRT + MMSE Joint Witness and Errata Counterexamples -/

private noncomputable def witnessTwoProbMeasure : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2) + (1 / 2 : ENNReal) • Measure.dirac (1 : Fin 2)

private lemma isProbabilityMeasure_witnessTwoProbMeasure :
    IsProbabilityMeasure witnessTwoProbMeasure := by
  refine ⟨?_⟩
  simp only [witnessTwoProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma integral_witnessTwoProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    ∫ x, f x ∂witnessTwoProbMeasure = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  rw [witnessTwoProbMeasure, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    show ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) by norm_num]

private lemma memLp_two_witnessTwoProbMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (f : Fin 2 → E) :
    MemLp f 2 witnessTwoProbMeasure := by
  have : IsProbabilityMeasure witnessTwoProbMeasure := isProbabilityMeasure_witnessTwoProbMeasure
  refine (memLp_top_of_bound (Measurable.of_discrete.aestronglyMeasurable)
    (max ‖f 0‖ ‖f 1‖) (Filter.Eventually.of_forall fun x ↦ ?_)).mono_exponent le_top
  fin_cases x <;> [exact le_max_left _ _; exact le_max_right _ _]

private def witnessGhatI : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ
  | 0, _ => Matrix.of ![![1], ![0]]
  | 1, _ => Matrix.of ![![0], ![1]]

private def witnessGhatE : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ
  | 0, _ => Matrix.of ![![0], ![1]]
  | 1, _ => Matrix.of ![![1], ![0]]

private lemma witnessGhatI_gram (x : Fin 2) (m : Fin 1) :
    (witnessGhatI x m)ᴴ * witnessGhatI x m = 1 := by
  fin_cases m; fin_cases x <;>
    (ext i j; fin_cases i; fin_cases j; simp [witnessGhatI, Matrix.mul_apply, Fin.sum_univ_two])

private lemma witnessGhatI_det_isUnit (x : Fin 2) (m : Fin 1) :
    IsUnit ((witnessGhatI x m)ᴴ * witnessGhatI x m).det := by
  rw [witnessGhatI_gram, Matrix.det_one]; exact isUnit_one

private lemma witness_zfPrecoder_eq (x : Fin 2) (m ki : Fin 1) :
    zfPrecoder 1 (witnessGhatI x m) ki = fun n ↦ witnessGhatI x m n 0 := by
  obtain rfl : m = 0 := Subsingleton.elim _ _; obtain rfl : ki = 0 := Subsingleton.elim _ _
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [zfPrecoder_def, zfRawPrecoder_def, witnessGhatI_gram, h1inv, Matrix.mul_one,
    Complex.ofReal_one, one_smul]
  ext n; simp [Matrix.mulVec, dotProduct]

private lemma witness_pmrtPrecoder_eq (x : Fin 2) (m ke : Fin 1) :
    pmrtPrecoder 1 (witnessGhatI x m) (witnessGhatE x m) ke = fun n ↦ witnessGhatE x m n 0 := by
  obtain rfl : m = 0 := Subsingleton.elim _ _; obtain rfl : ke = 0 := Subsingleton.elim _ _
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [pmrtPrecoder_def, pmrtRawPrecoder_def, irNullProjection_def, witnessGhatI_gram, h1inv,
    Matrix.mul_one, Complex.ofReal_one, one_smul]
  have hGE : (witnessGhatI x 0)ᴴ * witnessGhatE x 0 = 0 := by
    fin_cases x <;>
      (ext i j; fin_cases i; fin_cases j;
        simp [witnessGhatI, witnessGhatE, Matrix.mul_apply, Fin.sum_univ_two])
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hGE, Matrix.mul_zero, sub_zero]
  ext n; simp [Matrix.mulVec, dotProduct]

private lemma witness_passive_F_facts :
    let F : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ‖F‖ < 1 ∧ Fᴴ * F = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      simTraceGain F = 1 / 2 ∧ mmseGamma 1 1 1 1 1 F = 1 / 10 ∧
      closedFormErrorVar 1 1 1 1 1 F = 2 / 5 ∧
      mmseErrorCovMatrix 1 1 1 1 1 F =
        ((closedFormErrorVar 1 1 1 1 1 F / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro F
  have hF_norm : ‖F‖ < 1 := by
    rw [show F = Matrix.diagonal (fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : ℂ)) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [F],
      Matrix.l2_opNorm_diagonal]
    exact ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
      (fun _ ↦ by norm_num)).trans_lt (by norm_num)
  have hFF : Fᴴ * F = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [F, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1; norm_num
  have htr : simTraceGain F = 1 / 2 := by
    rw [simTraceGain_eq_trace_conjTranspose_mul_self, hFF, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]; norm_num
  have hgam : mmseGamma 1 1 1 1 1 F = 1 / 10 := by rw [mmseGamma_apply, htr]; norm_num
  have hbarE : closedFormErrorVar 1 1 1 1 1 F = 2 / 5 := by
    rw [closedFormErrorVar_apply, htr, hgam]; norm_num
  have hden : mmsePilotDenomMatrix 1 1 1 1 F = ((5 / 4 : ℝ) : ℂ) • 1 := by
    rw [mmsePilotDenomMatrix_def, hFF, smul_smul, ← add_smul]; congr 1; norm_num
  have hden_inv : (mmsePilotDenomMatrix 1 1 1 1 F)⁻¹ = ((4 / 5 : ℝ) : ℂ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [hden, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]; norm_num
  have hCerr : mmseErrorCovMatrix 1 1 1 1 1 F =
      ((closedFormErrorVar 1 1 1 1 1 F / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mmseErrorCovMatrix_def, mmseEstCovMatrix_def, mmseFilterMatrix_def, hden_inv, hFF, hbarE]
    simp only [mul_one, Real.sqrt_one, Complex.ofReal_one, Matrix.mul_smul, smul_smul]
    rw [← sub_smul]; congr 1; norm_num
  exact ⟨hF_norm, hFF, htr, hgam, hbarE, hCerr⟩

private lemma witness_precoder_norm_sq (x : Fin 2) (m ki ke : Fin 1) :
    (∑ n : Fin 2, ‖zfPrecoder 1 (witnessGhatI x m) ki n‖ ^ 2) = 1 ∧
      (∑ n : Fin 2, ‖pmrtPrecoder 1 (witnessGhatI x m) (witnessGhatE x m) ke n‖ ^ 2) = 1 := by
  rw [witness_zfPrecoder_eq, witness_pmrtPrecoder_eq]
  fin_cases m; fin_cases x <;> simp [witnessGhatI, witnessGhatE, Fin.sum_univ_two]

private lemma witness_precoder_cov (m ki ke : Fin 1) (n₁ n₂ : Fin 2) :
    (∫ x, zfPrecoder 1 (witnessGhatI x m) ki n₁ *
          star (zfPrecoder 1 (witnessGhatI x m) ki n₂) ∂witnessTwoProbMeasure) =
        (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) n₁ n₂ ∧
      (∫ x, pmrtPrecoder 1 (witnessGhatI x m) (witnessGhatE x m) ke n₁ *
            star (pmrtPrecoder 1 (witnessGhatI x m) (witnessGhatE x m) ke n₂)
          ∂witnessTwoProbMeasure) =
        (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) n₁ n₂ := by
  simp_rw [witness_zfPrecoder_eq, witness_pmrtPrecoder_eq, integral_witnessTwoProbMeasure]
  fin_cases m; fin_cases n₁ <;> fin_cases n₂ <;>
    simp [witnessGhatI, witnessGhatE, Complex.real_smul]

/-- Genuine `N = 2, S = 2, M = 1, K_I = 1, K_E = 1` passive-SIM PPZF/PMRT + MMSE joint
non-vacuity witness: all hypotheses of `utfSINR_isotropic_eq` and
`spectralEfficiency_closedForm_le_utfSINR_mmse` hold simultaneously with passive `‖F‖ < 1`,
isotropic `mmseErrorCovMatrix`, non-degenerate two-point law `μW`, unit-norm isotropic-covariance
`zfPrecoder` and `pmrtPrecoder`, strictly positive `barE`, `utfSINR`, and `spectralEfficiency`. -/
theorem exists_prop1_ppzf_mmse_nonvacuous :
    let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let Cerr : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun m ↦ mmseErrorCovMatrix 1 1 1 1 1 (F m)
    let barE : Fin 1 → Fin 1 → ℝ := fun m _ ↦ closedFormErrorVar 1 1 1 1 1 (F m)
    let alphaZF : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let alphaPMRT : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let etaI : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Pset : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    ∃ (μW : Measure (Fin 2)) (_ : IsProbabilityMeasure μW)
      (GhatI : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (GhatE : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ),
      ‖F 0‖ < 1 ∧ (Cerr 0).PosSemidef ∧ (Cerr 0).trace.re = barE 0 0 ∧ 0 < barE 0 0 ∧
        (∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det) ∧
        (∀ m ki, ∫ x, (∑ n : Fin 2, ‖zfPrecoder (alphaZF m ki) (GhatI x m) ki n‖ ^ 2) ∂μW = 1) ∧
        (∀ m ke, ∫ x, (∑ n : Fin 2,
          ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2) ∂μW = 1) ∧
        (∀ m ki n₁ n₂,
          ∫ x, zfPrecoder (alphaZF m ki) (GhatI x m) ki n₁ *
              star (zfPrecoder (alphaZF m ki) (GhatI x m) ki n₂) ∂μW =
            (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) n₁ n₂) ∧
        (∀ m ke n₁ n₂,
          ∫ x, pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n₁ *
              star (pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n₂) ∂μW =
            (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) n₁ n₂) ∧
        utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0 =
          closedFormSINR 1 Pset alphaZF (fun m ki' ↦ barE m ki' / (2 : ℝ)) a etaI etaE 0 ∧
        0 < utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0 ∧
        spectralEfficiency 1 2 (closedFormSINR 1 Pset alphaZF barE a etaI etaE 0) ≤
          spectralEfficiency 1 2 (utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0) ∧
        0 < spectralEfficiency 1 2 (utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0) := by
  intro F Cerr barE alphaZF alphaPMRT a etaI etaE Pset
  have : IsProbabilityMeasure witnessTwoProbMeasure := isProbabilityMeasure_witnessTwoProbMeasure
  obtain ⟨hF_norm, hFF, _, _, hbarE_val, hCerr_iso⟩ := witness_passive_F_facts
  have htr_eq : (Cerr 0).trace.re = barE 0 0 :=
    (trace_mmseEstCovMatrix_eq_mmseGamma_of_isotropic (by norm_num : 0 < 2) zero_le_one zero_le_one
      zero_lt_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) hFF).2
  have hCerr_psd : (Cerr 0).PosSemidef :=
    posSemidef_mmseErrorCovMatrix zero_le_one zero_le_one zero_lt_one zero_le_one le_rfl (F 0)
  have hUnit : ∀ᵐ x ∂witnessTwoProbMeasure,
      ∀ m, IsUnit ((witnessGhatI x m)ᴴ * witnessGhatI x m).det :=
    Filter.Eventually.of_forall fun x m ↦ witnessGhatI_det_isUnit x m
  have hwI_lp : ∀ m ki, MemLp (fun x ↦ zfPrecoder (alphaZF m ki) (witnessGhatI x m) ki) 2
      witnessTwoProbMeasure := fun m ki ↦ memLp_two_witnessTwoProbMeasure _
  have hwE_lp : ∀ m ke,
      MemLp (fun x ↦ pmrtPrecoder (alphaPMRT m ke) (witnessGhatI x m) (witnessGhatE x m) ke) 2
        witnessTwoProbMeasure := fun m ke ↦ memLp_two_witnessTwoProbMeasure _
  have hwI_u (m ki : Fin 1) :
      ∫ x, (∑ n : Fin 2, ‖zfPrecoder (alphaZF m ki) (witnessGhatI x m) ki n‖ ^ 2)
        ∂witnessTwoProbMeasure = 1 := by
    simp_rw [alphaZF, (witness_precoder_norm_sq _ m ki 0).1, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  have hwE_u (m ke : Fin 1) :
      ∫ x, (∑ n : Fin 2,
          ‖pmrtPrecoder (alphaPMRT m ke) (witnessGhatI x m) (witnessGhatE x m) ke n‖ ^ 2)
        ∂witnessTwoProbMeasure = 1 := by
    simp_rw [alphaPMRT, (witness_precoder_norm_sq _ m 0 ke).2, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  have hiso : utfSINR (witnessTwoProbMeasure.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ witnessGhatI ω.1 m n ki') 0 ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (witnessGhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (witnessGhatI ω.1 m) (witnessGhatE ω.1 m) ke)
        0 =
      closedFormSINR 1 Pset alphaZF (fun m ki' ↦ barE m ki' / (2 : ℝ)) a etaI etaE 0 := by
    have hC_eq : (fun m : Fin 1 ↦ ((barE m 0 / (2 : ℕ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Cerr := by
      ext m i j; fin_cases m; simp only [Cerr, barE, F, Nat.cast_ofNat]; rw [hCerr_iso]
    have h0 := utfSINR_isotropic_eq witnessTwoProbMeasure (N := 2) (ki := 0) (a := a)
      (etaI := etaI) (etaE := etaE) zero_le_one Pset alphaZF alphaPMRT barE
      (fun m ↦ by fin_cases m; simp only [barE, F]; linarith)
      (fun _ ↦ by norm_num [a]) (fun _ ↦ by norm_num [a]) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one) witnessGhatI witnessGhatE (by simp [Pset]) (by decide) hUnit
      hwI_lp hwE_lp hwI_u hwE_u
    dsimp only at h0; rwa [hC_eq] at h0
  have hsinr_val : closedFormSINR 1 Pset alphaZF (fun m ki' ↦ barE m ki' / (2 : ℝ)) a etaI etaE 0 =
      5 / 12 := by
    rw [closedFormSINR_apply, pilotContaminationSINRTerm_apply, interferenceErrorSINRTerm_apply]
    simp only [Pset, Finset.erase_singleton, Finset.sum_empty, Fin.sum_univ_one, alphaZF, barE, F,
      a, etaI, etaE, hbarE_val, one_mul, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hsinr_pos : 0 < utfSINR (witnessTwoProbMeasure.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ witnessGhatI ω.1 m n ki') 0 ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (witnessGhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (witnessGhatI ω.1 m) (witnessGhatE ω.1 m) ke)
        0 := by rw [hiso, hsinr_val]; norm_num
  have hse_le := spectralEfficiency_closedForm_le_utfSINR_mmse witnessTwoProbMeasure
    (tau := 1) (tauC := 2) (rhoU := 1) (sigmaSq := 1) (rhoD := 1) (ki := 0) (a := a)
    (etaI := etaI) (etaE := etaE) zero_le_one (by norm_num) zero_le_one zero_lt_one zero_le_one
    Pset (fun _ _ ↦ 1) (fun _ _ ↦ 1) alphaZF alphaPMRT F (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num [a]) (fun _ ↦ by norm_num [a]) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) witnessGhatI witnessGhatE (by simp [Pset]) (by decide) hUnit
    hwI_lp hwE_lp (fun m ki ↦ (hwI_u m ki).le) (fun m ke ↦ (hwE_u m ke).le)
  have hse_pos : 0 < spectralEfficiency 1 2
      (utfSINR (witnessTwoProbMeasure.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ witnessGhatI ω.1 m n ki') 0 ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (witnessGhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (witnessGhatI ω.1 m) (witnessGhatE ω.1 m) ke)
        0) := by
    rw [spectralEfficiency_apply]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
  exact ⟨witnessTwoProbMeasure, isProbabilityMeasure_witnessTwoProbMeasure, witnessGhatI,
    witnessGhatE, hF_norm, hCerr_psd, htr_eq, by simp only [barE, F]; linarith, hUnit, hwI_u,
    hwE_u, fun m ki n₁ n₂ ↦ (witness_precoder_cov m ki 0 n₁ n₂).1,
    fun m ke n₁ n₂ ↦ (witness_precoder_cov m 0 ke n₁ n₂).2, hiso, hsinr_pos, hse_le, hse_pos⟩

/-- Genuine `N = 2, S = 2, M = 1, K_I = 1, K_E = 1` passive-SIM PPZF/PMRT + MMSE counterexample
showing that omitting the `1 / N` factor in `closedFormSINR` yields a strict inequality
`closedFormSINR < utfSINR` (`5 / 14 < 5 / 12`) under actual `zfPrecoder`, `pmrtPrecoder`,
`mmseErrorCovMatrix`, and `closedFormErrorVar`. -/
theorem counterexample_prop1_missing_inv_N :
    let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let Cerr : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun m ↦ mmseErrorCovMatrix 1 1 1 1 1 (F m)
    let barE : Fin 1 → Fin 1 → ℝ := fun m _ ↦ closedFormErrorVar 1 1 1 1 1 (F m)
    let alphaZF : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let alphaPMRT : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let etaI : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Pset : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    ∃ (μW : Measure (Fin 2)) (_ : IsProbabilityMeasure μW)
      (GhatI : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (GhatE : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ),
      ‖F 0‖ < 1 ∧ (Cerr 0).PosSemidef ∧ (Cerr 0).trace.re = barE 0 0 ∧
        (∀ᵐ x ∂μW, ∀ m, IsUnit ((GhatI x m)ᴴ * GhatI x m).det) ∧
        (∀ m ki, ∫ x, (∑ n : Fin 2, ‖zfPrecoder (alphaZF m ki) (GhatI x m) ki n‖ ^ 2) ∂μW = 1) ∧
        (∀ m ke, ∫ x, (∑ n : Fin 2,
          ‖pmrtPrecoder (alphaPMRT m ke) (GhatI x m) (GhatE x m) ke n‖ ^ 2) ∂μW = 1) ∧
        closedFormSINR 1 Pset alphaZF barE a etaI etaE 0 = 5 / 14 ∧
        utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0 =
          5 / 12 ∧
        closedFormSINR 1 Pset alphaZF barE a etaI etaE 0 <
          utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
            (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
            (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
            (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0 := by
  intro F Cerr barE alphaZF alphaPMRT a etaI etaE Pset
  obtain ⟨μW, hProb, GhatI, GhatE, hF_norm, hCerr_psd, htr_eq, _, hUnit, hwI_u, hwE_u, _, _,
    hiso, _, _, _⟩ := exists_prop1_ppzf_mmse_nonvacuous
  obtain ⟨_, _, _, _, hbarE_val, _⟩ := witness_passive_F_facts
  have hcf : closedFormSINR 1 Pset alphaZF barE a etaI etaE 0 = 5 / 14 := by
    rw [closedFormSINR_apply, pilotContaminationSINRTerm_apply, interferenceErrorSINRTerm_apply]
    simp only [Pset, Finset.erase_singleton, Finset.sum_empty, Fin.sum_univ_one, alphaZF, barE, F,
      a, etaI, etaE, hbarE_val, one_mul, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hutf : utfSINR (μW.prod (mmseErrorPiMeasure Cerr)) 1 a etaI etaE
        (fun ω ↦ channelWithError (fun m ki' n ↦ GhatI ω.1 m n ki') 0 ω.2)
        (fun ω m ki' ↦ zfPrecoder (alphaZF m ki') (GhatI ω.1 m) ki')
        (fun ω m ke ↦ pmrtPrecoder (alphaPMRT m ke) (GhatI ω.1 m) (GhatE ω.1 m) ke) 0 =
      5 / 12 := by
    rw [hiso, closedFormSINR_apply, pilotContaminationSINRTerm_apply,
      interferenceErrorSINRTerm_apply]
    simp only [Finset.erase_singleton, Finset.sum_empty, Fin.sum_univ_one, hbarE_val, one_mul,
      mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact ⟨μW, hProb, GhatI, GhatE, hF_norm, hCerr_psd, htr_eq, hUnit, hwI_u, hwE_u, hcf, hutf,
    by rw [hcf, hutf]; norm_num⟩

/-- Contradiction between Eq. `(11a)` (`zfPrecoder`) and Proposition 1's shared-IR-pilot term
`PC_{k_i}`: (a) whenever `GhatIᴴ * GhatI` is invertible and `alpha ≠ 0`, `zfPrecoder` produces zero
inner product on every distinct receiver `1 ≠ 0` (contradicting the nonzero coherent coupling
`alpha` required for `PC_{k_i}`), and (b) when co-pilot MMSE channel estimates are collinear
(`GhatI · 1 = c • GhatI · 0`, matching `mmseFilterMatrix_pilotSharing_scale` under `κ = 0`), the
Gram determinant `(GhatIᴴ * GhatI).det` vanishes so `(GhatIᴴ * GhatI)⁻¹` does not exist. -/
theorem counterexample_eq11a_shared_ir_pilot_contradiction :
    (∀ (alpha : ℝ) (GhatI : Matrix (Fin 2) (Fin 2) ℂ),
      alpha ≠ 0 → IsUnit (GhatIᴴ * GhatI).det →
        star (fun n ↦ GhatI n 0) ⬝ᵥ zfPrecoder alpha GhatI 1 = 0 ∧
          star (fun n ↦ GhatI n 0) ⬝ᵥ zfPrecoder alpha GhatI 1 ≠ (alpha : ℂ)) ∧
    (∀ (c : ℂ) (g0 : Fin 2 → ℂ),
      let GhatI : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun n j ↦ if j = 0 then g0 n else c * g0 n
      (GhatIᴴ * GhatI).det = 0 ∧ ¬ IsUnit (GhatIᴴ * GhatI).det) ∧
    (∃ (GhatI : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ n, GhatI n 1 = (2 : ℂ) * GhatI n 0) ∧ GhatI ≠ 0 ∧
        (GhatIᴴ * GhatI).det = 0 ∧ ¬ IsUnit (GhatIᴴ * GhatI).det) := by
  have hpartA : ∀ (alpha : ℝ) (GhatI : Matrix (Fin 2) (Fin 2) ℂ),
      alpha ≠ 0 → IsUnit (GhatIᴴ * GhatI).det →
        star (fun n ↦ GhatI n 0) ⬝ᵥ zfPrecoder alpha GhatI 1 = 0 ∧
          star (fun n ↦ GhatI n 0) ⬝ᵥ zfPrecoder alpha GhatI 1 ≠ (alpha : ℂ) := by
    intro alpha GhatI halpha hUnit
    have h0 := dotProduct_zfPrecoder_eq alpha GhatI hUnit 0 1
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h0
    exact ⟨h0, by rw [h0]; exact Ne.symm (Complex.ofReal_ne_zero.mpr halpha)⟩
  have hpartB : ∀ (c : ℂ) (g0 : Fin 2 → ℂ),
      let GhatI : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun n j ↦ if j = 0 then g0 n else c * g0 n
      (GhatIᴴ * GhatI).det = 0 ∧ ¬ IsUnit (GhatIᴴ * GhatI).det := by
    intro c g0 GhatI
    have hdet : (GhatIᴴ * GhatI).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [GhatI, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, star_mul']
      ring
    exact ⟨hdet, by rw [hdet]; exact not_isUnit_zero⟩
  refine ⟨hpartA, hpartB, ?_⟩
  let g0 : Fin 2 → ℂ := ![1, 0]
  let GhatI : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun n j ↦ if j = 0 then g0 n else (2 : ℂ) * g0 n
  have hne : GhatI ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [GhatI, g0] at h00
  exact ⟨GhatI, fun n ↦ by simp [GhatI], hne, (hpartB 2 g0).1, (hpartB 2 g0).2⟩

end Papers.arxiv_2602_20983
