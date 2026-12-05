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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# System Model, Precoding, and SWIPT Performance Definitions

Core mathematical definitions and evaluation APIs for Stacked Intelligent Metasurface (SIM)
assisted Cell-Free Massive MIMO (CF-mMIMO) Simultaneous Wireless Information and Power Transfer
(SWIPT), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.20983».simPhaseMatrix`, `couplingAwarePhaseMatrix`, `simLayerProduct`,
  `simCascadeMatrix`, `simCascadeMatrixAll`: diagonal and multiport coupling-aware metasurface
  phase-shift matrices and recursive multi-layer SIM cascade matrices.
* `Papers.«arxiv-2602.20983».elemCoordZ`, `elemCoordY`, `interLayerDist`,
  `rayleighSommerfeldCoeff`, `riceanScaledBeta`, `losSteeringEntry`, `riceanSurfaceChannel`,
  `losChannelMean`, `instantaneousChannel`, `losTraceGain`, `simTraceGain`, `channelLaw`:
  planar metasurface geometry, Rayleigh-Sommerfeld diffraction coefficients, and Ricean fading
  effective channels with proper complex Gaussian laws.
* `Papers.«arxiv-2602.20983».mmsePilotDenomMatrix`, `mmseFilterMatrix`, `mmseEstCovMatrix`,
  `mmseErrorCovMatrix`, `mmseGamma`, `closedFormErrorVar`: uplink pilot-contaminated linear MMSE
  estimation matrices and trace variance expressions.
* `Papers.«arxiv-2602.20983».irNullProjection`, `zfRawPrecoder`, `pmrtRawPrecoder`, `zfPrecoder`,
  `pmrtPrecoder`, `proxyWishartMatrix`, `alphaZFApprox`, `alphaPMRTApprox`: protective partial
  zero-forcing (PPZF) and protective maximum-ratio transmission (PMRT) precoders and asymptotic
  deterministic Wishart normalization factors.
* `Papers.«arxiv-2602.20983».pilotContaminationSINRTerm`, `interferenceErrorSINRTerm`,
  `closedFormSINR`, `spectralEfficiency`, `nlehOmega`, `nlehLogistic`, `nlehHarvestedEnergy`,
  `fourthMomentSelf`, `fourthMomentPilotCross`, `heSelfCoeff`, `hePilotCrossCoeff`,
  `heOrthCrossCoeff`, `heIrCrossCoeff`, `averageRfEnergy`, `swiptSumHarvestedEnergy`,
  `IsSwiptOriginFeasible`, `IsSwiptOriginFeasibleSim`: closed-form ergodic downlink spectral
  efficiency, non-linear energy harvesting (NLEH) circuit response, fourth-order Gaussian moment
  expressions, average received RF energy, and joint/SIM-coupled SWIPT optimization constraints.

## Source correspondence

* `arXiv:2602.20983v1`, Section II (`\label{sec:Sysmodel}`), Remark 1, Equations
  `\label{eq:Fm}`, `\label{eq:rayleigh_sommerfeld_coeffi}`, `\label{eq:3D_distance}`, Ricean
  surface channel and steering vector, and Remark 2 (`\label{remark:2ndmoment_gmk}`).
* `arXiv:2602.20983v1`, Section II-B (`\label{phase:ULforCE}`), uplink MMSE filter, covariance,
  and scalar gain expressions.
* `arXiv:2602.20983v1`, Section II-D (`\label{eq:wemrtzf}`, `\label{eq:alphapzf:approx}`,
  `\label{eq:alphapzf2:approx}`, `\label{eq:alphapmrt:approx}`), PPZF precoding and Wishart proxy
  normalizations.
* `arXiv:2602.20983v1`, Section III (`\label{eq:SEk:Ex}`, `\label{eq:numerical:SE:PPZF}`,
  `\label{Theorem:SE:PPZF}`, `\label{eq:NLEH:av}`, `\label{eq:El_average:PMRT}`,
  `\label{Theorem:RF:MRT}`, `\label{eq:ProblemFormulationorigin}`).
-/

public section

namespace Papers.arxiv_2602_20983

open scoped Matrix ComplexConjugate

/-! ### 1. SIM Architecture, Rayleigh-Sommerfeld Diffraction, and Ricean Channel -/

/-- Diagonal metasurface phase-shift matrix $\mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_S})$
for a single metasurface layer of $S$ passive reflective elements. -/
noncomputable def simPhaseMatrix {S : ℕ} (θ : Fin S → ℝ) : Matrix (Fin S) (Fin S) ℂ :=
  Matrix.diagonal fun s ↦ Complex.exp (Complex.I * (θ s : ℂ))

theorem simPhaseMatrix_def {S : ℕ} (θ : Fin S → ℝ) :
    simPhaseMatrix θ = Matrix.diagonal fun s ↦ Complex.exp (Complex.I * (θ s : ℂ)) := by rfl

theorem simPhaseMatrix_apply {S : ℕ} (θ : Fin S → ℝ) (s s' : Fin S) :
    simPhaseMatrix θ s s' =
      if s = s' then Complex.exp (Complex.I * (θ s : ℂ)) else 0 := by
  simp [simPhaseMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem simPhaseMatrix_apply_same {S : ℕ} (θ : Fin S → ℝ) (s : Fin S) :
    simPhaseMatrix θ s s = Complex.exp (Complex.I * (θ s : ℂ)) := by
  simp [simPhaseMatrix_def]

@[simp]
theorem simPhaseMatrix_apply_ne {S : ℕ} (θ : Fin S → ℝ) {s s' : Fin S} (h : s ≠ s') :
    simPhaseMatrix θ s s' = 0 := by
  simp [simPhaseMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Multiport coupling-aware metasurface response $\boldsymbol{\Phi}(I - \boldsymbol{\Phi} S)^{-1}$
with mutual-coupling scattering matrix `Smat`. -/
noncomputable def couplingAwarePhaseMatrix {S : ℕ} (θ : Fin S → ℝ)
    (Smat : Matrix (Fin S) (Fin S) ℂ) : Matrix (Fin S) (Fin S) ℂ :=
  simPhaseMatrix θ * (1 - simPhaseMatrix θ * Smat)⁻¹

theorem couplingAwarePhaseMatrix_def {S : ℕ} (θ : Fin S → ℝ)
    (Smat : Matrix (Fin S) (Fin S) ℂ) :
    couplingAwarePhaseMatrix θ Smat = simPhaseMatrix θ * (1 - simPhaseMatrix θ * Smat)⁻¹ := by
  rfl

@[simp]
theorem couplingAwarePhaseMatrix_apply {S : ℕ} (θ : Fin S → ℝ)
    (Smat : Matrix (Fin S) (Fin S) ℂ) (s s' : Fin S) :
    couplingAwarePhaseMatrix θ Smat s s' =
      (simPhaseMatrix θ * (1 - simPhaseMatrix θ * Smat)⁻¹) s s' := by rfl

/-- Ordered product $\boldsymbol{\Phi}_L \mathbf{H}_L \cdots \boldsymbol{\Phi}_1 \mathbf{H}_1$
across $L$ inter-layer $S \times S$ metasurface propagation stages. -/
noncomputable def simLayerProduct {S : ℕ} :
    (L : ℕ) → (Fin L → Fin S → ℝ) → (Fin L → Matrix (Fin S) (Fin S) ℂ) →
      Matrix (Fin S) (Fin S) ℂ
  | 0, _, _ => 1
  | L + 1, θ, H =>
    simPhaseMatrix (θ (Fin.last L)) * H (Fin.last L) *
      simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc)

theorem simLayerProduct_def {S : ℕ} (L : ℕ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) :
    simLayerProduct L θ H =
      match L, θ, H with
      | 0, _, _ => 1
      | L + 1, θ, H =>
        simPhaseMatrix (θ (Fin.last L)) * H (Fin.last L) *
          simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc) := by
  cases L <;> rfl

@[simp]
theorem simLayerProduct_zero {S : ℕ} (θ : Fin 0 → Fin S → ℝ)
    (H : Fin 0 → Matrix (Fin S) (Fin S) ℂ) :
    simLayerProduct 0 θ H = 1 := by rfl

@[simp]
theorem simLayerProduct_succ {S : ℕ} (L : ℕ) (θ : Fin (L + 1) → Fin S → ℝ)
    (H : Fin (L + 1) → Matrix (Fin S) (Fin S) ℂ) :
    simLayerProduct (L + 1) θ H =
      simPhaseMatrix (θ (Fin.last L)) * H (Fin.last L) *
        simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc) := by rfl

/-- Full $(L + 1)$-layer SIM cascade matrix
$\mathbf{F}_m = (\prod_{\ell=2}^{L+1} \boldsymbol{\Phi}^{m,\ell} \mathbf{H}^{m,\ell})
\boldsymbol{\Phi}^{m,1} \mathbf{H}^{m,1} \in \mathbb{C}^{S \times N}$ mapping an $N$-antenna
array into the $S$-element output metasurface aperture. -/
noncomputable def simCascadeMatrix {S N L : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) : Matrix (Fin S) (Fin N) ℂ :=
  simLayerProduct L θ H * (simPhaseMatrix θ₁ * H₁)

theorem simCascadeMatrix_def {S N L : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) :
    simCascadeMatrix θ₁ H₁ θ H = simLayerProduct L θ H * (simPhaseMatrix θ₁ * H₁) := by rfl

@[simp]
theorem simCascadeMatrix_apply {S N L : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) (s : Fin S) (n : Fin N) :
    simCascadeMatrix θ₁ H₁ θ H s n =
      (simLayerProduct L θ H * (simPhaseMatrix θ₁ * H₁)) s n := by rfl

/-- Unified $(L + 1)$-layer SIM cascade matrix indexed over all $L + 1$ metasurface layers via
`θ : Fin (L + 1) → Fin S → ℝ`, evaluating `simCascadeMatrix` with input-layer phases `θ 0` and
upper-layer phases `fun ℓ ↦ θ ℓ.succ`. -/
noncomputable def simCascadeMatrixAll {S N L : ℕ}
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (H : Fin L → Matrix (Fin S) (Fin S) ℂ)
    (θ : Fin (L + 1) → Fin S → ℝ) : Matrix (Fin S) (Fin N) ℂ :=
  simCascadeMatrix (θ 0) H₁ (fun ℓ ↦ θ ℓ.succ) H

theorem simCascadeMatrixAll_def {S N L : ℕ}
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (H : Fin L → Matrix (Fin S) (Fin S) ℂ)
    (θ : Fin (L + 1) → Fin S → ℝ) :
    simCascadeMatrixAll H₁ H θ = simCascadeMatrix (θ 0) H₁ (fun ℓ ↦ θ ℓ.succ) H := by rfl

@[simp]
theorem simCascadeMatrixAll_apply {S N L : ℕ}
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (H : Fin L → Matrix (Fin S) (Fin S) ℂ)
    (θ : Fin (L + 1) → Fin S → ℝ) (s : Fin S) (n : Fin N) :
    simCascadeMatrixAll H₁ H θ s n =
      simCascadeMatrix (θ 0) H₁ (fun ℓ ↦ θ ℓ.succ) H s n := by rfl

/-- One-indexed vertical grid coordinate $\lceil (s + 1) / W \rceil$ of 0-indexed metasurface
element `s` on a planar array of row width `gridWidth`. -/
def elemCoordZ (gridWidth s : ℕ) : ℕ :=
  (s + 1 + gridWidth - 1) / gridWidth

theorem elemCoordZ_def (gridWidth : ℕ) :
    elemCoordZ gridWidth = fun s ↦ (s + 1 + gridWidth - 1) / gridWidth := by rfl

@[simp]
theorem elemCoordZ_apply (gridWidth s : ℕ) :
    elemCoordZ gridWidth s = (s + gridWidth) / gridWidth := by
  simp [elemCoordZ]

/-- One-indexed horizontal grid coordinate $(s \bmod W) + 1$ of 0-indexed metasurface element `s`
on a planar array of row width `gridWidth`. -/
def elemCoordY (gridWidth s : ℕ) : ℕ :=
  s % gridWidth + 1

theorem elemCoordY_def (gridWidth : ℕ) :
    elemCoordY gridWidth = fun s ↦ s % gridWidth + 1 := by rfl

@[simp]
theorem elemCoordY_apply (gridWidth s : ℕ) :
    elemCoordY gridWidth s = s % gridWidth + 1 := by rfl

/-- Three-dimensional Euclidean propagation distance between metasurface elements at grid
coordinates `(sz, sy)` and `(s'z, s'y)` with element pitch `dPS` and layer spacing `dSIM`. -/
noncomputable def interLayerDist (dPS dSIM sz sy s'z s'y : ℝ) : ℝ :=
  Real.sqrt ((dPS * Real.sqrt ((sz - s'z) ^ 2 + (sy - s'y) ^ 2)) ^ 2 + dSIM ^ 2)

theorem interLayerDist_def (dPS dSIM : ℝ) :
    interLayerDist dPS dSIM = fun sz sy s'z s'y ↦
      Real.sqrt ((dPS * Real.sqrt ((sz - s'z) ^ 2 + (sy - s'y) ^ 2)) ^ 2 + dSIM ^ 2) := by rfl

@[simp]
theorem interLayerDist_apply (dPS dSIM sz sy s'z s'y : ℝ) :
    interLayerDist dPS dSIM sz sy s'z s'y =
      Real.sqrt ((dPS * Real.sqrt ((sz - s'z) ^ 2 + (sy - s'y) ^ 2)) ^ 2 + dSIM ^ 2) := by rfl

/-- Rayleigh-Sommerfeld diffraction propagation coefficient at wavelength `lam`, obliquity angle
`chi`, and inter-element distance `dist`. -/
noncomputable def rayleighSommerfeldCoeff (lam chi dist : ℝ) : ℂ :=
  ((lam ^ 2 * Real.cos chi / (4 * dist) : ℝ) : ℂ) *
    (((1 / (2 * Real.pi * dist) : ℝ) : ℂ) - Complex.I / (lam : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * dist / lam : ℝ) : ℂ))

theorem rayleighSommerfeldCoeff_def (lam : ℝ) :
    rayleighSommerfeldCoeff lam = fun chi dist ↦
      ((lam ^ 2 * Real.cos chi / (4 * dist) : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * dist) : ℝ) : ℂ) - Complex.I / (lam : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * dist / lam : ℝ) : ℂ)) := by rfl

@[simp]
theorem rayleighSommerfeldCoeff_apply (lam chi dist : ℝ) :
    rayleighSommerfeldCoeff lam chi dist =
      ((lam ^ 2 * Real.cos chi / (4 * dist) : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * dist) : ℝ) : ℂ) - Complex.I / (lam : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * dist / lam : ℝ) : ℂ)) := by rfl

/-- Ricean-scaled large-scale fading coefficient $\bar{\beta} = \beta / (1 + \kappa)$. -/
noncomputable def riceanScaledBeta (beta kappa : ℝ) : ℝ :=
  beta / (1 + kappa)

theorem riceanScaledBeta_def :
    riceanScaledBeta = fun beta kappa ↦ beta / (1 + kappa) := by rfl

@[simp]
theorem riceanScaledBeta_apply (beta kappa : ℝ) :
    riceanScaledBeta beta kappa = beta / (1 + kappa) := by rfl

/-- Planar array line-of-sight (LoS) steering entry at grid coordinates `(sz, sy)` for element
spacing `dPS`, wavelength `lam`, elevation angle `chi`, and azimuth angle `eps`. -/
noncomputable def losSteeringEntry (dPS lam sz sy chi eps : ℝ) : ℂ :=
  Complex.exp
    (Complex.I *
      ((2 * Real.pi * dPS / lam *
          (sz * Real.sin chi + sy * Real.sin eps * Real.cos chi) : ℝ) : ℂ))

theorem losSteeringEntry_def (dPS lam : ℝ) :
    losSteeringEntry dPS lam = fun sz sy chi eps ↦
      Complex.exp
        (Complex.I *
          ((2 * Real.pi * dPS / lam *
              (sz * Real.sin chi + sy * Real.sin eps * Real.cos chi) : ℝ) : ℂ)) := by rfl

@[simp]
theorem losSteeringEntry_apply (dPS lam sz sy chi eps : ℝ) :
    losSteeringEntry dPS lam sz sy chi eps =
      Complex.exp
        (Complex.I *
          ((2 * Real.pi * dPS / lam *
              (sz * Real.sin chi + sy * Real.sin eps * Real.cos chi) : ℝ) : ℂ)) := by rfl

/-- Ricean channel vector $\mathbf{z} = \sqrt{\bar{\beta}}(\sqrt{\kappa}\,\bar{\mathbf{z}} +
\tilde{\mathbf{z}})$ from the output SIM layer to a single-antenna receiver. -/
noncomputable def riceanSurfaceChannel {S : ℕ} (barBeta kappa : ℝ)
    (zBar zTilde : Fin S → ℂ) : Fin S → ℂ :=
  fun s ↦ (Real.sqrt barBeta : ℂ) * ((Real.sqrt kappa : ℂ) * zBar s + zTilde s)

theorem riceanSurfaceChannel_def {S : ℕ} (barBeta kappa : ℝ)
    (zBar zTilde : Fin S → ℂ) :
    riceanSurfaceChannel barBeta kappa zBar zTilde =
      fun s ↦ (Real.sqrt barBeta : ℂ) * ((Real.sqrt kappa : ℂ) * zBar s + zTilde s) := by rfl

@[simp]
theorem riceanSurfaceChannel_apply {S : ℕ} (barBeta kappa : ℝ)
    (zBar zTilde : Fin S → ℂ) (s : Fin S) :
    riceanSurfaceChannel barBeta kappa zBar zTilde s =
      (Real.sqrt barBeta : ℂ) * ((Real.sqrt kappa : ℂ) * zBar s + zTilde s) := by rfl

/-- Deterministic LoS mean $\bar{\mathbf{g}} = \sqrt{\bar{\beta} \kappa}\,\mathbf{F}^\dagger
\bar{\mathbf{z}}$ of the effective SIM-assisted channel vector. -/
noncomputable def losChannelMean {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) : Fin N → ℂ :=
  (Real.sqrt (barBeta * kappa) : ℂ) • (Fᴴ *ᵥ zBar)

theorem losChannelMean_def {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    losChannelMean barBeta kappa F zBar =
      (Real.sqrt (barBeta * kappa) : ℂ) • (Fᴴ *ᵥ zBar) := by rfl

@[simp]
theorem losChannelMean_apply {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) (n : Fin N) :
    losChannelMean barBeta kappa F zBar n =
      (Real.sqrt (barBeta * kappa) : ℂ) * (Fᴴ *ᵥ zBar) n := by rfl

/-- Instantaneous SIM-assisted channel vector $\mathbf{g} = \mathbf{F}^\dagger \mathbf{z} \in
\mathbb{C}^N$ between an $N$-antenna access point and a single-antenna receiver. -/
noncomputable def instantaneousChannel {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar zTilde : Fin S → ℂ) : Fin N → ℂ :=
  Fᴴ *ᵥ riceanSurfaceChannel barBeta kappa zBar zTilde

theorem instantaneousChannel_def {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar zTilde : Fin S → ℂ) :
    instantaneousChannel barBeta kappa F zBar zTilde =
      Fᴴ *ᵥ riceanSurfaceChannel barBeta kappa zBar zTilde := by rfl

@[simp]
theorem instantaneousChannel_apply {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar zTilde : Fin S → ℂ) (n : Fin N) :
    instantaneousChannel barBeta kappa F zBar zTilde n =
      (Fᴴ *ᵥ riceanSurfaceChannel barBeta kappa zBar zTilde) n := by rfl

/-- Real trace quadratic form $\mathrm{Re}\,\mathrm{tr}(\mathbf{F}\mathbf{F}^\dagger
\bar{\mathbf{z}}\bar{\mathbf{z}}^\dagger)$ measuring SIM-focused LoS array gain. -/
noncomputable def losTraceGain {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) : ℝ :=
  (F * Fᴴ * Matrix.vecMulVec zBar (star zBar)).trace.re

theorem losTraceGain_def {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    losTraceGain F = fun zBar ↦ (F * Fᴴ * Matrix.vecMulVec zBar (star zBar)).trace.re := by rfl

@[simp]
theorem losTraceGain_apply {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    losTraceGain F zBar = (F * Fᴴ * Matrix.vecMulVec zBar (star zBar)).trace.re := by rfl

/-- Total SIM cascade power gain $\mathrm{Re}\,\mathrm{tr}(\mathbf{F}\mathbf{F}^\dagger)$. -/
noncomputable def simTraceGain {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) : ℝ :=
  (F * Fᴴ).trace.re

theorem simTraceGain_def {S N : ℕ} :
    simTraceGain (S := S) (N := N) = fun F ↦ (F * Fᴴ).trace.re := by rfl

@[simp]
theorem simTraceGain_apply {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    simTraceGain F = (F * Fᴴ).trace.re := by rfl

/-- Proper complex Gaussian probability law $\mathcal{CN}(\bar{\mathbf{g}}, \bar{\beta}\,
\mathbf{F}^\dagger \mathbf{F})$ of the effective SIM-assisted Ricean channel vector. -/
noncomputable def channelLaw {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    MeasureTheory.Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (losChannelMean barBeta kappa F zBar) (((barBeta : ℝ) : ℂ) • (Fᴴ * F))

theorem channelLaw_def {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    channelLaw barBeta kappa F zBar =
      TauCeti.Probability.properComplexGaussianMeasure
        (losChannelMean barBeta kappa F zBar) (((barBeta : ℝ) : ℂ) • (Fᴴ * F)) := by rfl

@[simp]
theorem channelLaw_apply {S N : ℕ} (barBeta kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) (s : Set (Fin N → ℂ)) :
    channelLaw barBeta kappa F zBar s =
      TauCeti.Probability.properComplexGaussianMeasure
        (losChannelMean barBeta kappa F zBar) (((barBeta : ℝ) : ℂ) • (Fᴴ * F)) s := by rfl

/-! ### 2. Uplink MMSE Channel Estimation -/

/-- Covariance matrix
$\tau \rho_u (\sum_{k' \in \mathcal{P}_k} \bar{\beta}_{mk'}) \mathbf{F}^\dagger \mathbf{F} +
\sigma_n^2 I_N$ of the despread uplink pilot observation. -/
noncomputable def mmsePilotDenomMatrix {S N : ℕ} (tau rhoU sigmaSq pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((tau * rhoU * pilotBetaSum : ℝ) : ℂ) • (Fᴴ * F) +
    ((sigmaSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem mmsePilotDenomMatrix_def {S N : ℕ} (tau rhoU sigmaSq pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F =
      ((tau * rhoU * pilotBetaSum : ℝ) : ℂ) • (Fᴴ * F) +
        ((sigmaSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

@[simp]
theorem mmsePilotDenomMatrix_apply {S N : ℕ} (tau rhoU sigmaSq pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (n₁ n₂ : Fin N) :
    mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F n₁ n₂ =
      (((tau * rhoU * pilotBetaSum : ℝ) : ℂ) • (Fᴴ * F) +
        ((sigmaSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂ := by rfl

/-- Linear MMSE smoothing filter matrix $\mathbf{A}_{mk} = (\sqrt{\tau \rho_u}\,\bar{\beta}_{mk}
\mathbf{F}^\dagger \mathbf{F}) (\tau \rho_u \sum_{k' \in \mathcal{P}_k} \bar{\beta}_{mk'}
\mathbf{F}^\dagger \mathbf{F} + \sigma_n^2 I_N)^{-1}$. -/
noncomputable def mmseFilterMatrix {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
    (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F)⁻¹

theorem mmseFilterMatrix_def {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F =
      (((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
        (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F)⁻¹ := by rfl

@[simp]
theorem mmseFilterMatrix_apply {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (n₁ n₂ : Fin N) :
    mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F n₁ n₂ =
      ((((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
        (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F)⁻¹) n₁ n₂ := by rfl

/-- Covariance matrix $\boldsymbol{\Sigma}_{\hat{\mathbf{g}}_{mk}} = \sqrt{\tau \rho_u}\,
\bar{\beta}_{mk} \mathbf{F}^\dagger \mathbf{F} \mathbf{A}_{mk}$ of the uplink MMSE channel
estimate. -/
noncomputable def mmseEstCovMatrix {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
    mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F

theorem mmseEstCovMatrix_def {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F =
      (((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
        mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F := by rfl

@[simp]
theorem mmseEstCovMatrix_apply {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (n₁ n₂ : Fin N) :
    mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F n₁ n₂ =
      ((((Real.sqrt (tau * rhoU) * barBeta : ℝ) : ℂ) • (Fᴴ * F)) *
        mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F) n₁ n₂ := by rfl

/-- Covariance matrix $\mathbf{C}_{\tilde{\mathbf{g}}_{mk}} = \bar{\beta}_{mk} \mathbf{F}^\dagger
\mathbf{F} - \boldsymbol{\Sigma}_{\hat{\mathbf{g}}_{mk}}$ of the uplink MMSE estimation error. -/
noncomputable def mmseErrorCovMatrix {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((barBeta : ℝ) : ℂ) • (Fᴴ * F) -
    mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F

theorem mmseErrorCovMatrix_def {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F =
      ((barBeta : ℝ) : ℂ) • (Fᴴ * F) -
        mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F := by rfl

@[simp]
theorem mmseErrorCovMatrix_apply {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (n₁ n₂ : Fin N) :
    mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F n₁ n₂ =
      (((barBeta : ℝ) : ℂ) • (Fᴴ * F) -
        mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F) n₁ n₂ := by rfl

/-- Closed-form scalar estimation variance gain $\gamma_{mk} = \frac{\tau \rho_u \bar{\beta}_{mk}^2
(\mathrm{tr}(\mathbf{F}\mathbf{F}^\dagger))^2}{\tau \rho_u (\sum_{k' \in \mathcal{P}_k}
\bar{\beta}_{mk'}) \mathrm{tr}(\mathbf{F}\mathbf{F}^\dagger) + N \sigma_n^2}$. -/
noncomputable def mmseGamma {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : ℝ :=
  (tau * rhoU * barBeta ^ 2 * simTraceGain F ^ 2) /
    (tau * rhoU * pilotBetaSum * simTraceGain F + (N : ℝ) * sigmaSq)

theorem mmseGamma_def {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ) :
    mmseGamma (S := S) (N := N) tau rhoU sigmaSq barBeta pilotBetaSum = fun F ↦
      (tau * rhoU * barBeta ^ 2 * simTraceGain F ^ 2) /
        (tau * rhoU * pilotBetaSum * simTraceGain F + (N : ℝ) * sigmaSq) := by rfl

@[simp]
theorem mmseGamma_apply {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F =
      (tau * rhoU * barBeta ^ 2 * simTraceGain F ^ 2) /
        (tau * rhoU * pilotBetaSum * simTraceGain F + (N : ℝ) * sigmaSq) := by rfl

/-- Closed-form total estimation error variance $\bar{e}_{mk} = \bar{\beta}_{mk}
\mathrm{tr}(\mathbf{F}\mathbf{F}^\dagger) - \gamma_{mk}$. -/
noncomputable def closedFormErrorVar {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) : ℝ :=
  barBeta * simTraceGain F - mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F

theorem closedFormErrorVar_def {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ) :
    closedFormErrorVar (S := S) (N := N) tau rhoU sigmaSq barBeta pilotBetaSum = fun F ↦
      barBeta * simTraceGain F - mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F := by rfl

@[simp]
theorem closedFormErrorVar_apply {S N : ℕ} (tau rhoU sigmaSq barBeta pilotBetaSum : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    closedFormErrorVar tau rhoU sigmaSq barBeta pilotBetaSum F =
      barBeta * simTraceGain F - mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F := by rfl

/-! ### 3. PPZF Precoding and Deterministic Wishart Proxy Matrices -/

/-- Orthogonal-complement projection matrix $\mathbf{B}_m = I_N - \hat{\mathbf{G}}^{\mathtt{I}}
((\hat{\mathbf{G}}^{\mathtt{I}})^\dagger \hat{\mathbf{G}}^{\mathtt{I}})^{-1}
(\hat{\mathbf{G}}^{\mathtt{I}})^\dagger$ nulling estimated information-receiver channels. -/
noncomputable def irNullProjection {N K_I : ℕ}
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ

theorem irNullProjection_def {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ) :
    irNullProjection GhatI = 1 - GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ := by rfl

@[simp]
theorem irNullProjection_apply {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (n₁ n₂ : Fin N) :
    irNullProjection GhatI n₁ n₂ =
      ((1 : Matrix (Fin N) (Fin N) ℂ) - GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ) n₁ n₂ := by
  rfl

/-- Unnormalized zero-forcing direction $\hat{\mathbf{G}}^{\mathtt{I}}
((\hat{\mathbf{G}}^{\mathtt{I}})^\dagger \hat{\mathbf{G}}^{\mathtt{I}})^{-1} \mathbf{e}_{k_i}$
for information receiver `ki`. -/
noncomputable def zfRawPrecoder {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (ki : Fin K_I) : Fin N → ℂ :=
  (GhatI * (GhatIᴴ * GhatI)⁻¹) *ᵥ Pi.single ki 1

theorem zfRawPrecoder_def {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (ki : Fin K_I) :
    zfRawPrecoder GhatI ki = (GhatI * (GhatIᴴ * GhatI)⁻¹) *ᵥ Pi.single ki 1 := by rfl

@[simp]
theorem zfRawPrecoder_apply {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (ki : Fin K_I) (n : Fin N) :
    zfRawPrecoder GhatI ki n = ((GhatI * (GhatIᴴ * GhatI)⁻¹) *ᵥ Pi.single ki 1) n := by rfl

/-- Unnormalized protective maximum-ratio transmission direction $\mathbf{B}_m
\hat{\mathbf{G}}^{\mathtt{E}} \mathbf{e}_{k_e}$ for energy receiver `ke`. -/
noncomputable def pmrtRawPrecoder {N K_I K_E : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ke : Fin K_E) : Fin N → ℂ :=
  (irNullProjection GhatI * GhatE) *ᵥ Pi.single ke 1

theorem pmrtRawPrecoder_def {N K_I K_E : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ke : Fin K_E) :
    pmrtRawPrecoder GhatI GhatE ke =
      (irNullProjection GhatI * GhatE) *ᵥ Pi.single ke 1 := by rfl

@[simp]
theorem pmrtRawPrecoder_apply {N K_I K_E : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ)
    (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ke : Fin K_E) (n : Fin N) :
    pmrtRawPrecoder GhatI GhatE ke n =
      ((irNullProjection GhatI * GhatE) *ᵥ Pi.single ke 1) n := by rfl

/-- Normalized zero-forcing precoder $\mathbf{w}^{\mathrm{PZF}}_{m k_i} = \alpha_{\mathrm{ZF}}\,
\hat{\mathbf{G}}^{\mathtt{I}} ((\hat{\mathbf{G}}^{\mathtt{I}})^\dagger
\hat{\mathbf{G}}^{\mathtt{I}})^{-1} \mathbf{e}_{k_i}$ for information receiver `ki`. -/
noncomputable def zfPrecoder {N K_I : ℕ} (alphaZF : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (ki : Fin K_I) : Fin N → ℂ :=
  (alphaZF : ℂ) • zfRawPrecoder GhatI ki

theorem zfPrecoder_def {N K_I : ℕ} (alphaZF : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (ki : Fin K_I) :
    zfPrecoder alphaZF GhatI ki = (alphaZF : ℂ) • zfRawPrecoder GhatI ki := by rfl

@[simp]
theorem zfPrecoder_apply {N K_I : ℕ} (alphaZF : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (ki : Fin K_I) (n : Fin N) :
    zfPrecoder alphaZF GhatI ki n = (alphaZF : ℂ) * zfRawPrecoder GhatI ki n := by rfl

/-- Normalized protective maximum-ratio transmission precoder $\mathbf{w}^{\mathrm{PMRT}}_{m k_e} =
\alpha_{\mathrm{PMRT}}\,\mathbf{B}_m \hat{\mathbf{G}}^{\mathtt{E}} \mathbf{e}_{k_e}$ for energy
receiver `ke`. -/
noncomputable def pmrtPrecoder {N K_I K_E : ℕ} (alphaPMRT : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (GhatE : Matrix (Fin N) (Fin K_E) ℂ)
    (ke : Fin K_E) : Fin N → ℂ :=
  (alphaPMRT : ℂ) • pmrtRawPrecoder GhatI GhatE ke

theorem pmrtPrecoder_def {N K_I K_E : ℕ} (alphaPMRT : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (GhatE : Matrix (Fin N) (Fin K_E) ℂ)
    (ke : Fin K_E) :
    pmrtPrecoder alphaPMRT GhatI GhatE ke =
      (alphaPMRT : ℂ) • pmrtRawPrecoder GhatI GhatE ke := by rfl

@[simp]
theorem pmrtPrecoder_apply {N K_I K_E : ℕ} (alphaPMRT : ℝ)
    (GhatI : Matrix (Fin N) (Fin K_I) ℂ) (GhatE : Matrix (Fin N) (Fin K_E) ℂ)
    (ke : Fin K_E) (n : Fin N) :
    pmrtPrecoder alphaPMRT GhatI GhatE ke n =
      (alphaPMRT : ℂ) * pmrtRawPrecoder GhatI GhatE ke n := by rfl

/-- Deterministic proxy Wishart matrix $\hat{\mathbf{W}} = \kappa \mathbf{D}^{1/2}
\bar{\mathbf{Z}}^\dagger \mathbf{F}\mathbf{F}^\dagger \bar{\mathbf{Z}} \mathbf{D}^{1/2} +
\mathbf{D}$ with $\mathbf{D} = \mathrm{diag}(\bar{\beta}_1, \dots, \bar{\beta}_K)$. -/
noncomputable def proxyWishartMatrix {S N K : ℕ} (kappa : ℝ) (barBeta : Fin K → ℝ)
    (Zbar : Matrix (Fin S) (Fin K) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  let Dsqrt : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ ((Real.sqrt (barBeta k) : ℝ) : ℂ)
  let D : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ ((barBeta k : ℝ) : ℂ)
  ((kappa : ℝ) : ℂ) • (Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt) + D

theorem proxyWishartMatrix_def {S N K : ℕ} (kappa : ℝ) (barBeta : Fin K → ℝ)
    (Zbar : Matrix (Fin S) (Fin K) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) :
    proxyWishartMatrix kappa barBeta Zbar F =
      let Dsqrt : Matrix (Fin K) (Fin K) ℂ :=
        Matrix.diagonal fun k ↦ ((Real.sqrt (barBeta k) : ℝ) : ℂ)
      let D : Matrix (Fin K) (Fin K) ℂ :=
        Matrix.diagonal fun k ↦ ((barBeta k : ℝ) : ℂ)
      ((kappa : ℝ) : ℂ) • (Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt) + D := by rfl

@[simp]
theorem proxyWishartMatrix_apply {S N K : ℕ} (kappa : ℝ) (barBeta : Fin K → ℝ)
    (Zbar : Matrix (Fin S) (Fin K) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (k₁ k₂ : Fin K) :
    proxyWishartMatrix kappa barBeta Zbar F k₁ k₂ =
      (((kappa : ℝ) : ℂ) •
          (Matrix.diagonal (fun k ↦ ((Real.sqrt (barBeta k) : ℝ) : ℂ)) *
            Zbarᴴ * F * Fᴴ * Zbar *
            Matrix.diagonal (fun k ↦ ((Real.sqrt (barBeta k) : ℝ) : ℂ))) +
        Matrix.diagonal (fun k ↦ ((barBeta k : ℝ) : ℂ))) k₁ k₂ := by rfl

/-- Asymptotic deterministic approximation
$([(\hat{\mathbf{W}}^{\mathtt{I}})^{-1}]_{k_i, k_i})^{-1/2}$ of the zero-forcing precoder
normalization scalar. -/
noncomputable def alphaZFApprox {S N K_I : ℕ} (kappa : ℝ) (barBetaI : Fin K_I → ℝ)
    (ZbarI : Matrix (Fin S) (Fin K_I) ℂ) (F : Matrix (Fin S) (Fin N) ℂ)
    (ki : Fin K_I) : ℝ :=
  (Real.sqrt (((proxyWishartMatrix kappa barBetaI ZbarI F)⁻¹ ki ki).re))⁻¹

theorem alphaZFApprox_def {S N K_I : ℕ} (kappa : ℝ) (barBetaI : Fin K_I → ℝ)
    (ZbarI : Matrix (Fin S) (Fin K_I) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) :
    alphaZFApprox kappa barBetaI ZbarI F = fun ki ↦
      (Real.sqrt (((proxyWishartMatrix kappa barBetaI ZbarI F)⁻¹ ki ki).re))⁻¹ := by rfl

@[simp]
theorem alphaZFApprox_apply {S N K_I : ℕ} (kappa : ℝ) (barBetaI : Fin K_I → ℝ)
    (ZbarI : Matrix (Fin S) (Fin K_I) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ki : Fin K_I) :
    alphaZFApprox kappa barBetaI ZbarI F ki =
      (Real.sqrt (((proxyWishartMatrix kappa barBetaI ZbarI F)⁻¹ ki ki).re))⁻¹ := by rfl

/-- Equivalence between the inverse square-root form of `alphaZFApprox` and real power exponent
$-1/2$ for nonnegative diagonal inverse entries. -/
theorem alphaZFApprox_eq_rpow {S N K_I : ℕ} (kappa : ℝ) (barBetaI : Fin K_I → ℝ)
    (ZbarI : Matrix (Fin S) (Fin K_I) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ki : Fin K_I)
    (h : 0 ≤ ((proxyWishartMatrix kappa barBetaI ZbarI F)⁻¹ ki ki).re) :
    alphaZFApprox kappa barBetaI ZbarI F ki =
      (((proxyWishartMatrix kappa barBetaI ZbarI F)⁻¹ ki ki).re) ^ (-(1 / 2 : ℝ)) := by
  rw [alphaZFApprox_apply, Real.sqrt_eq_rpow, Real.rpow_neg h]

/-- Asymptotic deterministic approximation $([\hat{\mathbf{W}}^{\mathtt{E}}]_{k_e, k_e})^{-1/2}$
of the PMRT precoder normalization scalar. -/
noncomputable def alphaPMRTApprox {S N K_E : ℕ} (kappa : ℝ) (barBetaE : Fin K_E → ℝ)
    (ZbarE : Matrix (Fin S) (Fin K_E) ℂ) (F : Matrix (Fin S) (Fin N) ℂ)
    (ke : Fin K_E) : ℝ :=
  (Real.sqrt ((proxyWishartMatrix kappa barBetaE ZbarE F ke ke).re))⁻¹

theorem alphaPMRTApprox_def {S N K_E : ℕ} (kappa : ℝ) (barBetaE : Fin K_E → ℝ)
    (ZbarE : Matrix (Fin S) (Fin K_E) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) :
    alphaPMRTApprox kappa barBetaE ZbarE F = fun ke ↦
      (Real.sqrt ((proxyWishartMatrix kappa barBetaE ZbarE F ke ke).re))⁻¹ := by rfl

@[simp]
theorem alphaPMRTApprox_apply {S N K_E : ℕ} (kappa : ℝ) (barBetaE : Fin K_E → ℝ)
    (ZbarE : Matrix (Fin S) (Fin K_E) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ke : Fin K_E) :
    alphaPMRTApprox kappa barBetaE ZbarE F ke =
      (Real.sqrt ((proxyWishartMatrix kappa barBetaE ZbarE F ke ke).re))⁻¹ := by rfl

/-- Equivalence between the inverse square-root form of `alphaPMRTApprox` and real power exponent
$-1/2$ for nonnegative diagonal entries. -/
theorem alphaPMRTApprox_eq_rpow {S N K_E : ℕ} (kappa : ℝ) (barBetaE : Fin K_E → ℝ)
    (ZbarE : Matrix (Fin S) (Fin K_E) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ke : Fin K_E)
    (h : 0 ≤ (proxyWishartMatrix kappa barBetaE ZbarE F ke ke).re) :
    alphaPMRTApprox kappa barBetaE ZbarE F ke =
      ((proxyWishartMatrix kappa barBetaE ZbarE F ke ke).re) ^ (-(1 / 2 : ℝ)) := by
  rw [alphaPMRTApprox_apply, Real.sqrt_eq_rpow, Real.rpow_neg h]

/-! ### 4. Closed-Form Spectral Efficiency, NLEH Model, and Joint SWIPT Optimization -/

/-- Coherent pilot-contamination interference power $\mathrm{PC}_{k_i} =
\sum_{k'_i \in \mathcal{P}_{k_i} \setminus \{k_i\}} (\sum_m \alpha_{m k'_i}
\sqrt{a_m \rho_d \eta^{\mathtt{I}}_{m k'_i}})^2$ at information receiver `ki`. -/
noncomputable def pilotContaminationSINRTerm {M K_I : ℕ} (rhoD : ℝ)
    (Pset : Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) : ℝ :=
  ∑ ki' ∈ Pset.erase ki,
    (∑ m : Fin M, alphaZF m ki' * Real.sqrt (a m * rhoD * etaI m ki')) ^ 2

theorem pilotContaminationSINRTerm_def {M K_I : ℕ} (rhoD : ℝ)
    (Pset : Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) :
    pilotContaminationSINRTerm rhoD Pset alphaZF a etaI = fun ki ↦
      ∑ ki' ∈ Pset.erase ki,
        (∑ m : Fin M, alphaZF m ki' * Real.sqrt (a m * rhoD * etaI m ki')) ^ 2 := by rfl

@[simp]
theorem pilotContaminationSINRTerm_apply {M K_I : ℕ} (rhoD : ℝ)
    (Pset : Finset (Fin K_I)) (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) :
    pilotContaminationSINRTerm rhoD Pset alphaZF a etaI ki =
      ∑ ki' ∈ Pset.erase ki,
        (∑ m : Fin M, alphaZF m ki' * Real.sqrt (a m * rhoD * etaI m ki')) ^ 2 := by rfl

/-- Non-coherent estimation-error interference power $\Omega_{k_i}$ induced by information and
energy transmissions at information receiver `ki`. -/
noncomputable def interferenceErrorSINRTerm {M K_I K_E : ℕ} (rhoD : ℝ)
    (barE : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (ki : Fin K_I) : ℝ :=
  (∑ ki' : Fin K_I, ∑ m : Fin M, a m * rhoD * etaI m ki' * barE m ki) +
    (∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke * barE m ki)

theorem interferenceErrorSINRTerm_def {M K_I K_E : ℕ} (rhoD : ℝ)
    (barE : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) :
    interferenceErrorSINRTerm rhoD barE a etaI etaE = fun ki ↦
      (∑ ki' : Fin K_I, ∑ m : Fin M, a m * rhoD * etaI m ki' * barE m ki) +
        (∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke * barE m ki) := by rfl

@[simp]
theorem interferenceErrorSINRTerm_apply {M K_I K_E : ℕ} (rhoD : ℝ)
    (barE : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (ki : Fin K_I) :
    interferenceErrorSINRTerm rhoD barE a etaI etaE ki =
      (∑ ki' : Fin K_I, ∑ m : Fin M, a m * rhoD * etaI m ki' * barE m ki) +
        (∑ ke : Fin K_E, ∑ m : Fin M, (1 - a m) * rhoD * etaE m ke * barE m ki) := by rfl

/-- Closed-form effective downlink signal-to-interference-plus-noise ratio $\mathrm{SINR}_{k_i}$
under PPZF precoding. -/
noncomputable def closedFormSINR {M K_I K_E : ℕ} (rhoD : ℝ)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) : ℝ :=
  (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 /
    (pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
      interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1)

theorem closedFormSINR_def {M K_I K_E : ℕ} (rhoD : ℝ)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) :
    closedFormSINR rhoD Pset alphaZF barE a etaI etaE = fun ki ↦
      (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 /
        (pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
          interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1) := by rfl

@[simp]
theorem closedFormSINR_apply {M K_I K_E : ℕ} (rhoD : ℝ)
    (Pset : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) :
    closedFormSINR rhoD Pset alphaZF barE a etaI etaE ki =
      (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 /
        (pilotContaminationSINRTerm rhoD (Pset ki) alphaZF a etaI ki +
          interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1) := by rfl

/-- Achievable ergodic downlink spectral efficiency $(1 - \tau / \tau_c) \log_2(1 + \mathrm{sinr})$
in bits/s/Hz over coherence block length `tauC` with pilot length `tau`. -/
noncomputable def spectralEfficiency (tau tauC sinr : ℝ) : ℝ :=
  (1 - tau / tauC) * Real.logb 2 (1 + sinr)

theorem spectralEfficiency_def (tau tauC : ℝ) :
    spectralEfficiency tau tauC = fun sinr ↦ (1 - tau / tauC) * Real.logb 2 (1 + sinr) := by rfl

@[simp]
theorem spectralEfficiency_apply (tau tauC sinr : ℝ) :
    spectralEfficiency tau tauC sinr = (1 - tau / tauC) * Real.logb 2 (1 + sinr) := by rfl

/-- Zero-input offset constant $\Omega = (1 + e^{\xi \chi})^{-1}$ of the non-linear energy
harvesting circuit model. -/
noncomputable def nlehOmega (xi chi : ℝ) : ℝ :=
  (1 + Real.exp (xi * chi))⁻¹

theorem nlehOmega_def :
    nlehOmega = fun xi chi ↦ (1 + Real.exp (xi * chi))⁻¹ := by rfl

@[simp]
theorem nlehOmega_apply (xi chi : ℝ) :
    nlehOmega xi chi = (1 + Real.exp (xi * chi))⁻¹ := by rfl

/-- Unshifted logistic saturation curve $\Lambda(q) = \phi / (1 + e^{-\xi(q - \chi)})$ of the
non-linear energy harvesting circuit. -/
noncomputable def nlehLogistic (phi xi chi q : ℝ) : ℝ :=
  phi / (1 + Real.exp (-xi * (q - chi)))

theorem nlehLogistic_def (phi xi chi : ℝ) :
    nlehLogistic phi xi chi = fun q ↦ phi / (1 + Real.exp (-xi * (q - chi))) := by rfl

@[simp]
theorem nlehLogistic_apply (phi xi chi q : ℝ) :
    nlehLogistic phi xi chi q = phi / (1 + Real.exp (-xi * (q - chi))) := by rfl

/-- Zero-offset-calibrated non-linear harvested DC energy
$(\Lambda(q) - \phi \Omega) / (1 - \Omega)$ as a function of input RF energy `q`. -/
noncomputable def nlehHarvestedEnergy (phi xi chi q : ℝ) : ℝ :=
  (nlehLogistic phi xi chi q - phi * nlehOmega xi chi) / (1 - nlehOmega xi chi)

theorem nlehHarvestedEnergy_def (phi xi chi : ℝ) :
    nlehHarvestedEnergy phi xi chi = fun q ↦
      (nlehLogistic phi xi chi q - phi * nlehOmega xi chi) / (1 - nlehOmega xi chi) := by rfl

@[simp]
theorem nlehHarvestedEnergy_apply (phi xi chi q : ℝ) :
    nlehHarvestedEnergy phi xi chi q =
      (nlehLogistic phi xi chi q - phi * nlehOmega xi chi) / (1 - nlehOmega xi chi) := by rfl

/-- Closed-form fourth-order self moment $\bar{a}_{m, k_e} = \mathbb{E}\{\|\hat{\mathbf{g}}\|^4\}$
of a proper complex Gaussian channel estimate $\hat{\mathbf{g}} \sim \mathcal{CN}(\bar{\mathbf{g}},
\boldsymbol{\Sigma})$. -/
noncomputable def fourthMomentSelf {N : ℕ} (gBar : Fin N → ℂ)
    (Sigma : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Sigma.trace.re ^ 2 + (Sigma * Sigma).trace.re +
    (∑ n : Fin N, ‖gBar n‖ ^ 2) ^ 2 +
    2 * (∑ n : Fin N, ‖gBar n‖ ^ 2) * Sigma.trace.re +
    2 * (star gBar ⬝ᵥ (Sigma *ᵥ gBar)).re

theorem fourthMomentSelf_def {N : ℕ} (gBar : Fin N → ℂ) :
    fourthMomentSelf gBar = fun Sigma ↦
      Sigma.trace.re ^ 2 + (Sigma * Sigma).trace.re +
        (∑ n : Fin N, ‖gBar n‖ ^ 2) ^ 2 +
        2 * (∑ n : Fin N, ‖gBar n‖ ^ 2) * Sigma.trace.re +
        2 * (star gBar ⬝ᵥ (Sigma *ᵥ gBar)).re := by rfl

@[simp]
theorem fourthMomentSelf_apply {N : ℕ} (gBar : Fin N → ℂ)
    (Sigma : Matrix (Fin N) (Fin N) ℂ) :
    fourthMomentSelf gBar Sigma =
      Sigma.trace.re ^ 2 + (Sigma * Sigma).trace.re +
        (∑ n : Fin N, ‖gBar n‖ ^ 2) ^ 2 +
        2 * (∑ n : Fin N, ‖gBar n‖ ^ 2) * Sigma.trace.re +
        2 * (star gBar ⬝ᵥ (Sigma *ᵥ gBar)).re := by rfl

/-- Closed-form collinear cross fourth-order moment $\bar{b}_{m, k_e k'_e} =
\mathbb{E}\{|\hat{\mathbf{g}}_{m k_e}^\dagger \hat{\mathbf{g}}_{m k'_e}|^2\}$ for pilot-sharing
receivers whose zero-mean MMSE innovations satisfy $\tilde{\hat{\mathbf{g}}}_{m k'_e} =
(\bar{\beta}_{m k'_e} / \bar{\beta}_{m k_e})\,\tilde{\hat{\mathbf{g}}}_{m k_e}$. -/
noncomputable def fourthMomentPilotCross {N : ℕ} (barBetaKe barBetaKe' : ℝ)
    (gBarKe gBarKe' : Fin N → ℂ) (SigmaKe : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let r := barBetaKe' / barBetaKe
  ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 +
    2 * r * (star gBarKe ⬝ᵥ gBarKe').re * SigmaKe.trace.re +
    r ^ 2 * (SigmaKe.trace.re ^ 2 + (SigmaKe * SigmaKe).trace.re) +
    r ^ 2 * (star gBarKe ⬝ᵥ (SigmaKe *ᵥ gBarKe)).re +
    (star gBarKe' ⬝ᵥ (SigmaKe *ᵥ gBarKe')).re

theorem fourthMomentPilotCross_def {N : ℕ} (barBetaKe barBetaKe' : ℝ)
    (gBarKe gBarKe' : Fin N → ℂ) :
    fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' = fun SigmaKe ↦
      let r := barBetaKe' / barBetaKe
      ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 +
        2 * r * (star gBarKe ⬝ᵥ gBarKe').re * SigmaKe.trace.re +
        r ^ 2 * (SigmaKe.trace.re ^ 2 + (SigmaKe * SigmaKe).trace.re) +
        r ^ 2 * (star gBarKe ⬝ᵥ (SigmaKe *ᵥ gBarKe)).re +
        (star gBarKe' ⬝ᵥ (SigmaKe *ᵥ gBarKe')).re := by rfl

@[simp]
theorem fourthMomentPilotCross_apply {N : ℕ} (barBetaKe barBetaKe' : ℝ)
    (gBarKe gBarKe' : Fin N → ℂ) (SigmaKe : Matrix (Fin N) (Fin N) ℂ) :
    fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' SigmaKe =
      ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 +
        2 * (barBetaKe' / barBetaKe) * (star gBarKe ⬝ᵥ gBarKe').re * SigmaKe.trace.re +
        (barBetaKe' / barBetaKe) ^ 2 *
          (SigmaKe.trace.re ^ 2 + (SigmaKe * SigmaKe).trace.re) +
        (barBetaKe' / barBetaKe) ^ 2 * (star gBarKe ⬝ᵥ (SigmaKe *ᵥ gBarKe)).re +
        (star gBarKe' ⬝ᵥ (SigmaKe *ᵥ gBarKe')).re := by rfl

/-- Direct-beam PMRT harvested-energy gain coefficient $\bar{d}_{m, k_e}$ at energy receiver `ke`
from energy access point `m`. -/
noncomputable def heSelfCoeff {S N : ℕ} (alphaPMRTKe kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ) (gammaKe aBarKe : ℝ) : ℝ :=
  alphaPMRTKe ^ 2 *
    ((barBetaKe * simTraceGain F - gammaKe) *
      (kappa * barBetaKe * losTraceGain F zBarKe + gammaKe) + aBarKe)

theorem heSelfCoeff_def {S N : ℕ} (alphaPMRTKe kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ) :
    heSelfCoeff alphaPMRTKe kappa barBetaKe F zBarKe = fun gammaKe aBarKe ↦
      alphaPMRTKe ^ 2 *
        ((barBetaKe * simTraceGain F - gammaKe) *
          (kappa * barBetaKe * losTraceGain F zBarKe + gammaKe) + aBarKe) := by rfl

@[simp]
theorem heSelfCoeff_apply {S N : ℕ} (alphaPMRTKe kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ) (gammaKe aBarKe : ℝ) :
    heSelfCoeff alphaPMRTKe kappa barBetaKe F zBarKe gammaKe aBarKe =
      alphaPMRTKe ^ 2 *
        ((barBetaKe * simTraceGain F - gammaKe) *
          (kappa * barBetaKe * losTraceGain F zBarKe + gammaKe) + aBarKe) := by rfl

/-- Pilot-sharing cross-beam PMRT harvested-energy gain coefficient $\bar{e}_{m, k_e k'_e}$ at
energy receiver `ke` from a beam intended for co-pilot energy receiver `ke'`. -/
noncomputable def hePilotCrossCoeff {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe' : Fin S → ℂ)
    (gammaKe gammaKe' bBarKeKe' : ℝ) : ℝ :=
  alphaPMRTKe' ^ 2 *
    (bBarKeKe' +
      (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe') *
        (barBetaKe * simTraceGain F - gammaKe))

theorem hePilotCrossCoeff_def {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe' : Fin S → ℂ) :
    hePilotCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe' =
      fun gammaKe gammaKe' bBarKeKe' ↦
        alphaPMRTKe' ^ 2 *
          (bBarKeKe' +
            (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe') *
              (barBetaKe * simTraceGain F - gammaKe)) := by rfl

@[simp]
theorem hePilotCrossCoeff_apply {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe' : Fin S → ℂ)
    (gammaKe gammaKe' bBarKeKe' : ℝ) :
    hePilotCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe'
        gammaKe gammaKe' bBarKeKe' =
      alphaPMRTKe' ^ 2 *
        (bBarKeKe' +
          (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe') *
            (barBetaKe * simTraceGain F - gammaKe)) := by rfl

/-- Orthogonal-pilot cross-beam PMRT harvested-energy gain coefficient $\bar{f}_{m, k_e k'_e}$ at
energy receiver `ke` from a beam intended for an orthogonal-pilot energy receiver `ke'`. -/
noncomputable def heOrthCrossCoeff {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    (gammaKe' : ℝ) : ℝ :=
  alphaPMRTKe' ^ 2 *
    ((kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F) *
      (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe'))

theorem heOrthCrossCoeff_def {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ) :
    heOrthCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe zBarKe' =
      fun gammaKe' ↦
        alphaPMRTKe' ^ 2 *
          ((kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F) *
            (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe')) := by rfl

@[simp]
theorem heOrthCrossCoeff_apply {S N : ℕ}
    (alphaPMRTKe' kappa barBetaKe barBetaKe' : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    (gammaKe' : ℝ) :
    heOrthCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe zBarKe' gammaKe' =
      alphaPMRTKe' ^ 2 *
        ((kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F) *
          (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe')) := by rfl

/-- Information-beam ambient RF energy gain coefficient
$\bar{h}_{m, k_e} = \kappa \bar{\beta}_{m, k_e}
\mathrm{tr}(\mathbf{F}_m \mathbf{F}_m^\dagger \bar{\mathbf{z}}_{m, k_e}
\bar{\mathbf{z}}_{m, k_e}^\dagger) + \bar{\beta}_{m, k_e} \mathrm{tr}(\mathbf{F}_m
\mathbf{F}_m^\dagger)$ at energy receiver `ke`. -/
noncomputable def heIrCrossCoeff {S N : ℕ} (kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ) : ℝ :=
  kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F

theorem heIrCrossCoeff_def {S N : ℕ} (kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    heIrCrossCoeff kappa barBetaKe F = fun zBarKe ↦
      kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F := by rfl

@[simp]
theorem heIrCrossCoeff_apply {S N : ℕ} (kappa barBetaKe : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ) :
    heIrCrossCoeff kappa barBetaKe F zBarKe =
      kappa * barBetaKe * losTraceGain F zBarKe + barBetaKe * simTraceGain F := by rfl

/-- Average received RF energy $\mathcal{Q}_{k_e}$ over $(\tau_c - \tau)$ downlink symbols at
energy receiver `ke` from direct PMRT beams, pilot-sharing PMRT beams, orthogonal-pilot PMRT
beams, information-access-point ZF beams, and receiver noise. -/
noncomputable def averageRfEnergy {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ke : Fin K_E) : ℝ :=
  (tauC - tau) * sigmaSq * rhoD *
    (1 / rhoD +
      (∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke) +
      (∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke,
        (1 - a m) * etaE m ke' * eBar m ke ke') +
      (∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke,
        (1 - a m) * etaE m ke' * fBar m ke ke') +
      (∑ m : Fin M, ∑ ki : Fin K_I,
        a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke))

theorem averageRfEnergy_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) :
    averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE =
      fun ke ↦
        (tauC - tau) * sigmaSq * rhoD *
          (1 / rhoD +
            (∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke) +
            (∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke,
              (1 - a m) * etaE m ke' * eBar m ke ke') +
            (∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke,
              (1 - a m) * etaE m ke' * fBar m ke ke') +
            (∑ m : Fin M, ∑ ki : Fin K_I,
              a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke)) := by rfl

@[simp]
theorem averageRfEnergy_apply {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ke : Fin K_E) :
    averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke =
      (tauC - tau) * sigmaSq * rhoD *
        (1 / rhoD +
          (∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke) +
          (∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke,
            (1 - a m) * etaE m ke' * eBar m ke ke') +
          (∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke,
            (1 - a m) * etaE m ke' * fBar m ke ke') +
          (∑ m : Fin M, ∑ ki : Fin K_I,
            a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke)) := by rfl

/-- Total non-linear harvested DC energy $\sum_{k_e} \mathbb{E}\{\mathcal{E}^{\mathrm{NL}}_{k_e}\}$
summed across all energy receivers. -/
noncomputable def swiptSumHarvestedEnergy {M K_I K_E : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) : ℝ :=
  ∑ ke : Fin K_E,
    nlehHarvestedEnergy phi xi chi
      (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke)

theorem swiptSumHarvestedEnergy_def {M K_I K_E : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) :
    swiptSumHarvestedEnergy tau tauC sigmaSq rhoD phi xi chi N PsetE
        dBar eBar fBar hBar a etaI =
      fun etaE ↦
        ∑ ke : Fin K_E,
          nlehHarvestedEnergy phi xi chi
            (averageRfEnergy tau tauC sigmaSq rhoD N PsetE
              dBar eBar fBar hBar a etaI etaE ke) := by
  rfl

@[simp]
theorem swiptSumHarvestedEnergy_apply {M K_I K_E : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) :
    swiptSumHarvestedEnergy tau tauC sigmaSq rhoD phi xi chi N PsetE
        dBar eBar fBar hBar a etaI etaE =
      ∑ ke : Fin K_E,
        nlehHarvestedEnergy phi xi chi
          (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke) := by
  rfl

/-- Feasibility predicate for the mixed-integer joint AP mode selection, power control, and SIM
phase-shift optimization problem: per-ER harvested-energy QoS `gammaMin`, per-IR spectral
efficiency QoS `seMin`, per-AP normalized transmit power budget with nonnegative power control
coefficients, binary AP mode indicators $a_m \in \{0, 1\}$, and SIM phase shifts in $[0, 2\pi]$.
Here `L` is the total number of SIM metasurface layers (`Fin L`), so an $(L' + 1)$-layer cascade
`simCascadeMatrixAll` uses `L = L' + 1`. -/
def IsSwiptOriginFeasible {M K_I K_E L S : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (theta : Fin M → Fin L → Fin S → ℝ) : Prop :=
  (∀ ke : Fin K_E,
      gammaMin ke ≤
        nlehHarvestedEnergy phi xi chi
          (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke)) ∧
    (∀ ki : Fin K_I,
      seMin ki ≤
        spectralEfficiency tau tauC
          (closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki)) ∧
    (∀ m : Fin M,
      a m * (∑ ki : Fin K_I, etaI m ki) +
          (1 - a m) * (∑ ke : Fin K_E, etaE m ke) ≤ 1) ∧
    (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ etaI m ki) ∧
    (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke) ∧
    (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
    (∀ m : Fin M, ∀ l : Fin L, ∀ s : Fin S, 0 ≤ theta m l s ∧ theta m l s ≤ 2 * Real.pi)

theorem isSwiptOriginFeasible_def {M K_I K_E L S : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) :
    IsSwiptOriginFeasible (L := L) (S := S) tau tauC sigmaSq rhoD phi xi chi N
        PsetI PsetE alphaZF barE dBar eBar fBar hBar gammaMin seMin =
      fun a etaI etaE theta ↦
        (∀ ke : Fin K_E,
            gammaMin ke ≤
              nlehHarvestedEnergy phi xi chi
                (averageRfEnergy tau tauC sigmaSq rhoD N PsetE
                  dBar eBar fBar hBar a etaI etaE ke)) ∧
          (∀ ki : Fin K_I,
            seMin ki ≤
              spectralEfficiency tau tauC
                (closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki)) ∧
          (∀ m : Fin M,
            a m * (∑ ki : Fin K_I, etaI m ki) +
                (1 - a m) * (∑ ke : Fin K_E, etaE m ke) ≤ 1) ∧
          (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ etaI m ki) ∧
          (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke) ∧
          (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
          (∀ m : Fin M, ∀ l : Fin L, ∀ s : Fin S,
            0 ≤ theta m l s ∧ theta m l s ≤ 2 * Real.pi) := by rfl

@[simp]
theorem isSwiptOriginFeasible_iff {M K_I K_E L S : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (alphaZF barE : Fin M → Fin K_I → ℝ) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (theta : Fin M → Fin L → Fin S → ℝ) :
    IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N
        PsetI PsetE alphaZF barE dBar eBar fBar hBar gammaMin seMin a etaI etaE theta ↔
      (∀ ke : Fin K_E,
          gammaMin ke ≤
            nlehHarvestedEnergy phi xi chi
              (averageRfEnergy tau tauC sigmaSq rhoD N PsetE
                dBar eBar fBar hBar a etaI etaE ke)) ∧
        (∀ ki : Fin K_I,
          seMin ki ≤
            spectralEfficiency tau tauC
              (closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki)) ∧
        (∀ m : Fin M,
          a m * (∑ ki : Fin K_I, etaI m ki) +
              (1 - a m) * (∑ ke : Fin K_E, etaE m ke) ≤ 1) ∧
        (∀ m : Fin M, ∀ ki : Fin K_I, 0 ≤ etaI m ki) ∧
        (∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke) ∧
        (∀ m : Fin M, a m = 0 ∨ a m = 1) ∧
        (∀ m : Fin M, ∀ l : Fin L, ∀ s : Fin S,
          0 ≤ theta m l s ∧ theta m l s ≤ 2 * Real.pi) := by rfl

/-- Phase-coupled feasibility predicate for the mixed-integer joint AP mode selection, power
control, and $(L + 1)$-layer SIM phase-shift optimization problem: computes each AP's cascade
matrix $\mathbf{F}_m(\boldsymbol{\theta}_m)$ via `simCascadeMatrixAll`, derives all
phase-dependent Wishart precoder normalizations, MMSE estimation gains/errors, fourth-order
Gaussian moments, and harvested-energy gain coefficients directly from
$\mathbf{F}_m(\boldsymbol{\theta}_m)$, and asserts `IsSwiptOriginFeasible`. -/
def IsSwiptOriginFeasibleSim {M K_I K_E L S N : ℕ}
    (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (tau tauC sigmaSq rhoD rhoU phi xi chi kappa : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (barBetaI : Fin M → Fin K_I → ℝ) (barBetaE : Fin M → Fin K_E → ℝ)
    (zBarI : Fin M → Fin K_I → Fin S → ℂ) (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (theta : Fin M → Fin (L + 1) → Fin S → ℝ) : Prop :=
  let F : Fin M → Matrix (Fin S) (Fin N) ℂ := fun m ↦
    simCascadeMatrixAll (H₁ m) (H m) (theta m)
  let ZbarI : Fin M → Matrix (Fin S) (Fin K_I) ℂ := fun m ↦
    Matrix.of fun s ki ↦ zBarI m ki s
  let ZbarE : Fin M → Matrix (Fin S) (Fin K_E) ℂ := fun m ↦
    Matrix.of fun s ke ↦ zBarE m ke s
  let alphaZF : Fin M → Fin K_I → ℝ := fun m ki ↦
    alphaZFApprox kappa (barBetaI m) (ZbarI m) (F m) ki
  let alphaPMRT : Fin M → Fin K_E → ℝ := fun m ke ↦
    alphaPMRTApprox kappa (barBetaE m) (ZbarE m) (F m) ke
  let gammaE : Fin M → Fin K_E → ℝ := fun m ke ↦
    mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
  let barE : Fin M → Fin K_I → ℝ := fun m ki ↦
    closedFormErrorVar tau rhoU sigmaSq (barBetaI m ki)
      (∑ ki' ∈ PsetI ki, barBetaI m ki') (F m)
  let gBarE : Fin M → Fin K_E → Fin N → ℂ := fun m ke ↦
    losChannelMean (barBetaE m ke) kappa (F m) (zBarE m ke)
  let SigmaE : Fin M → Fin K_E → Matrix (Fin N) (Fin N) ℂ := fun m ke ↦
    mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke)
      (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
  let dBar : Fin M → Fin K_E → ℝ := fun m ke ↦
    heSelfCoeff (alphaPMRT m ke) kappa (barBetaE m ke) (F m) (zBarE m ke) (gammaE m ke)
      (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
  let eBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
    hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
      (zBarE m ke') (gammaE m ke) (gammaE m ke')
      (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
        (gBarE m ke) (gBarE m ke') (SigmaE m ke))
  let fBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
    heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
      (zBarE m ke) (zBarE m ke') (gammaE m ke')
  let hBar : Fin M → Fin K_E → ℝ := fun m ke ↦
    heIrCrossCoeff kappa (barBetaE m ke) (F m) (zBarE m ke)
  IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
    alphaZF barE dBar eBar fBar hBar gammaMin seMin a etaI etaE theta

theorem isSwiptOriginFeasibleSim_def {M K_I K_E L S N : ℕ}
    (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (tau tauC sigmaSq rhoD rhoU phi xi chi kappa : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (barBetaI : Fin M → Fin K_I → ℝ) (barBetaE : Fin M → Fin K_E → ℝ)
    (zBarI : Fin M → Fin K_I → Fin S → ℂ) (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ) :
    IsSwiptOriginFeasibleSim H₁ H tau tauC sigmaSq rhoD rhoU phi xi chi kappa
        PsetI PsetE barBetaI barBetaE zBarI zBarE gammaMin seMin =
      fun a etaI etaE theta ↦
        let F : Fin M → Matrix (Fin S) (Fin N) ℂ := fun m ↦
          simCascadeMatrixAll (H₁ m) (H m) (theta m)
        let ZbarI : Fin M → Matrix (Fin S) (Fin K_I) ℂ := fun m ↦
          Matrix.of fun s ki ↦ zBarI m ki s
        let ZbarE : Fin M → Matrix (Fin S) (Fin K_E) ℂ := fun m ↦
          Matrix.of fun s ke ↦ zBarE m ke s
        let alphaZF : Fin M → Fin K_I → ℝ := fun m ki ↦
          alphaZFApprox kappa (barBetaI m) (ZbarI m) (F m) ki
        let alphaPMRT : Fin M → Fin K_E → ℝ := fun m ke ↦
          alphaPMRTApprox kappa (barBetaE m) (ZbarE m) (F m) ke
        let gammaE : Fin M → Fin K_E → ℝ := fun m ke ↦
          mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
        let barE : Fin M → Fin K_I → ℝ := fun m ki ↦
          closedFormErrorVar tau rhoU sigmaSq (barBetaI m ki)
            (∑ ki' ∈ PsetI ki, barBetaI m ki') (F m)
        let gBarE : Fin M → Fin K_E → Fin N → ℂ := fun m ke ↦
          losChannelMean (barBetaE m ke) kappa (F m) (zBarE m ke)
        let SigmaE : Fin M → Fin K_E → Matrix (Fin N) (Fin N) ℂ := fun m ke ↦
          mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke)
            (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
        let dBar : Fin M → Fin K_E → ℝ := fun m ke ↦
          heSelfCoeff (alphaPMRT m ke) kappa (barBetaE m ke) (F m) (zBarE m ke) (gammaE m ke)
            (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
        let eBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
          hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
            (zBarE m ke') (gammaE m ke) (gammaE m ke')
            (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
              (gBarE m ke) (gBarE m ke') (SigmaE m ke))
        let fBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
          heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
            (zBarE m ke) (zBarE m ke') (gammaE m ke')
        let hBar : Fin M → Fin K_E → ℝ := fun m ke ↦
          heIrCrossCoeff kappa (barBetaE m ke) (F m) (zBarE m ke)
        IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
          alphaZF barE dBar eBar fBar hBar gammaMin seMin a etaI etaE theta := by rfl

@[simp]
theorem isSwiptOriginFeasibleSim_iff {M K_I K_E L S N : ℕ}
    (H₁ : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (H : Fin M → Fin L → Matrix (Fin S) (Fin S) ℂ)
    (tau tauC sigmaSq rhoD rhoU phi xi chi kappa : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (PsetE : Fin K_E → Finset (Fin K_E))
    (barBetaI : Fin M → Fin K_I → ℝ) (barBetaE : Fin M → Fin K_E → ℝ)
    (zBarI : Fin M → Fin K_I → Fin S → ℂ) (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (gammaMin : Fin K_E → ℝ) (seMin : Fin K_I → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (theta : Fin M → Fin (L + 1) → Fin S → ℝ) :
    IsSwiptOriginFeasibleSim H₁ H tau tauC sigmaSq rhoD rhoU phi xi chi kappa
        PsetI PsetE barBetaI barBetaE zBarI zBarE gammaMin seMin a etaI etaE theta ↔
      let F : Fin M → Matrix (Fin S) (Fin N) ℂ := fun m ↦
        simCascadeMatrixAll (H₁ m) (H m) (theta m)
      let ZbarI : Fin M → Matrix (Fin S) (Fin K_I) ℂ := fun m ↦
        Matrix.of fun s ki ↦ zBarI m ki s
      let ZbarE : Fin M → Matrix (Fin S) (Fin K_E) ℂ := fun m ↦
        Matrix.of fun s ke ↦ zBarE m ke s
      let alphaZF : Fin M → Fin K_I → ℝ := fun m ki ↦
        alphaZFApprox kappa (barBetaI m) (ZbarI m) (F m) ki
      let alphaPMRT : Fin M → Fin K_E → ℝ := fun m ke ↦
        alphaPMRTApprox kappa (barBetaE m) (ZbarE m) (F m) ke
      let gammaE : Fin M → Fin K_E → ℝ := fun m ke ↦
        mmseGamma tau rhoU sigmaSq (barBetaE m ke) (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let barE : Fin M → Fin K_I → ℝ := fun m ki ↦
        closedFormErrorVar tau rhoU sigmaSq (barBetaI m ki)
          (∑ ki' ∈ PsetI ki, barBetaI m ki') (F m)
      let gBarE : Fin M → Fin K_E → Fin N → ℂ := fun m ke ↦
        losChannelMean (barBetaE m ke) kappa (F m) (zBarE m ke)
      let SigmaE : Fin M → Fin K_E → Matrix (Fin N) (Fin N) ℂ := fun m ke ↦
        mmseEstCovMatrix tau rhoU sigmaSq (barBetaE m ke)
          (∑ ke' ∈ PsetE ke, barBetaE m ke') (F m)
      let dBar : Fin M → Fin K_E → ℝ := fun m ke ↦
        heSelfCoeff (alphaPMRT m ke) kappa (barBetaE m ke) (F m) (zBarE m ke) (gammaE m ke)
          (fourthMomentSelf (gBarE m ke) (SigmaE m ke))
      let eBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
        hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke') (gammaE m ke) (gammaE m ke')
          (fourthMomentPilotCross (barBetaE m ke) (barBetaE m ke')
            (gBarE m ke) (gBarE m ke') (SigmaE m ke))
      let fBar : Fin M → Fin K_E → Fin K_E → ℝ := fun m ke ke' ↦
        heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke) (barBetaE m ke') (F m)
          (zBarE m ke) (zBarE m ke') (gammaE m ke')
      let hBar : Fin M → Fin K_E → ℝ := fun m ke ↦
        heIrCrossCoeff kappa (barBetaE m ke) (F m) (zBarE m ke)
      IsSwiptOriginFeasible tau tauC sigmaSq rhoD phi xi chi N PsetI PsetE
        alphaZF barE dBar eBar fBar hBar gammaMin seMin a etaI etaE theta := by rfl

end Papers.arxiv_2602_20983
