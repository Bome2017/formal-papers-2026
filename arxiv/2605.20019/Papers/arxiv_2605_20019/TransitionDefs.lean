module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import Papers.arxiv_2605_20019.PerturbationTheory
public import Papers.arxiv_2605_20019.DysonMap
public import Papers.arxiv_2605_20019.EnergySpectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Shared Definitions for Cavity Transition Amplitudes and Protocols

Provides shared definitions (`energyGapTwo`, `energyGapPlusPlus`, `sectorVecSchwartz`,
`sectorVecL2`, `sectorProjVec`, `dressedSectorVec`, `sectorMatrixOp`, `constSectorProp`,
`firstOrderBlockAmp`, `constBgFirstOrderAmp`, `constBgFirstOrderProb`, `passiveProtocolKappa`,
`passiveProtocolKappaDeriv`, `monochromaticChi`, `smoothPulse`) for Sections 6.3–6.6 of
`MovingBoundRev.tex`.
-/

public section

namespace Papers.arxiv_2605_20019

open scoped InnerProductSpace Matrix

/-- Energy gap $\Delta_{n,\sigma}^{m,\tau} = E_m^\tau - E_n^\sigma$ between dressed eigenstates. -/
noncomputable def energyGap (n m : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  instEnergy m τ af ab g - instEnergy n σ af ab g

theorem energyGap_def : energyGap = fun n m τ σ af ab g ↦
    instEnergy m τ af ab g - instEnergy n σ af ab g := by rfl

theorem energyGap_apply (n m : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) :
    energyGap n m τ σ af ab g = instEnergy m τ af ab g - instEnergy n σ af ab g := by rfl

/-- Two-photon upward energy gap $\Delta_n^{\tau\sigma} = E_{n+2}^\tau - E_n^\sigma$. -/
noncomputable def energyGapTwo (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  instEnergy (n + 2) τ af ab g - instEnergy n σ af ab g

theorem energyGapTwo_def : energyGapTwo = fun n τ σ af ab g ↦
    instEnergy (n + 2) τ af ab g - instEnergy n σ af ab g := by rfl

theorem energyGapTwo_apply (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) :
    energyGapTwo n τ σ af ab g = instEnergy (n + 2) τ af ab g - instEnergy n σ af ab g := by rfl

/-- Upper-branch upward energy gap $\Delta_n^{++} = E_{n+2}^+ - E_n^+$. -/
noncomputable def energyGapPlusPlus (n : ℕ) (af ab : ℝ) (g : ℂ) : ℝ :=
  instEnergy (n + 2) true af ab g - instEnergy n true af ab g

theorem energyGapPlusPlus_def : energyGapPlusPlus = fun n af ab g ↦
    instEnergy (n + 2) true af ab g - instEnergy n true af ab g := by rfl

theorem energyGapPlusPlus_apply (n : ℕ) (af ab : ℝ) (g : ℂ) :
    energyGapPlusPlus n af ab g = instEnergy (n + 2) true af ab g - instEnergy n true af ab g := by
  rfl

@[simp] theorem energyGapTwo_true_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    energyGapTwo n true true af ab g = energyGapPlusPlus n af ab g := by rfl

/-- Embedding of a two-component vector `(v 0, v 1)` into the `n`-th invariant sector
$\mathcal{H}_n = \mathrm{span}\{|\downarrow, n\rangle, |\uparrow, n+1\rangle\}$ inside
`SpinBosonSchwartz SpinHalf`. -/
noncomputable def sectorVecSchwartz (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    SpinBosonSchwartz SpinHalf :=
  v 0 • ketDownSchwartz n + v 1 • ketUpSchwartz (n + 1)

theorem sectorVecSchwartz_def (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    sectorVecSchwartz n v = v 0 • ketDownSchwartz n + v 1 • ketUpSchwartz (n + 1) := by rfl

/-- Embedding of a two-component vector `(v 0, v 1)` into $\mathcal{H}_n \subset$
`SpinHalfBoson`. -/
noncomputable def sectorVecL2 (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) : SpinHalfBoson :=
  v 0 • ketDown n + v 1 • ketUp (n + 1)

theorem sectorVecL2_def (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    sectorVecL2 n v = v 0 • ketDown n + v 1 • ketUp (n + 1) := by rfl

@[simp] theorem sbToSpinHalfBoson_sectorVecSchwartz (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    sbToSpinHalfBoson (sectorVecSchwartz n v) = sectorVecL2 n v := by
  simp [sectorVecSchwartz_def, sectorVecL2_def]

/-- Orthogonal coordinate projection of `φ : SpinHalfBoson` onto the `n`-th 2D invariant sector
`(⟨↓, n | φ⟩, ⟨↑, n + 1 | φ⟩)`. -/
noncomputable def sectorProjVec (n : ℕ) (φ : SpinHalfBoson) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![⟪ketDown n, φ⟫_ℂ, ⟪ketUp (n + 1), φ⟫_ℂ]

theorem sectorProjVec_def (n : ℕ) (φ : SpinHalfBoson) :
    sectorProjVec n φ = WithLp.toLp 2 ![⟪ketDown n, φ⟫_ℂ, ⟪ketUp (n + 1), φ⟫_ℂ] := by rfl

@[simp] theorem sectorProjVec_apply_zero (n : ℕ) (φ : SpinHalfBoson) :
    sectorProjVec n φ 0 = ⟪ketDown n, φ⟫_ℂ := by rfl

@[simp] theorem sectorProjVec_apply_one (n : ℕ) (φ : SpinHalfBoson) :
    sectorProjVec n φ 1 = ⟪ketUp (n + 1), φ⟫_ℂ := by rfl

/-- Coordinate vector of the dressed eigenstate $|\psi_n^\sigma\rangle$ inside $\mathcal{H}_n$. -/
noncomputable def dressedSectorVec (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2
    ![(uCoeff n σ af ab g : ℂ), phaseFactor g * (vCoeff n σ af ab g : ℂ)]

theorem dressedSectorVec_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedSectorVec n σ af ab g = WithLp.toLp 2
      ![(uCoeff n σ af ab g : ℂ), phaseFactor g * (vCoeff n σ af ab g : ℂ)] := by rfl

@[simp] theorem dressedSectorVec_apply_zero (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedSectorVec n σ af ab g 0 = (uCoeff n σ af ab g : ℂ) := by rfl

@[simp] theorem dressedSectorVec_apply_one (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedSectorVec n σ af ab g 1 = phaseFactor g * (vCoeff n σ af ab g : ℂ) := by rfl

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `sectorMatrix n af ab g`.
-/
noncomputable def sectorMatrixOp (n : ℕ) (af ab : ℝ) (g : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (sectorMatrix n af ab g)).toContinuousLinearMap

theorem sectorMatrixOp_def (n : ℕ) (af ab : ℝ) (g : ℂ) :
    sectorMatrixOp n af ab g =
      (Matrix.toEuclideanLin (sectorMatrix n af ab g)).toContinuousLinearMap := by rfl

/-- Exact constant-background 2x2 sector propagator
$\mathcal{U}_{0,n}(t, s) = \exp[-i (t - s) h_0^{(n)}]$. -/
noncomputable def constSectorProp (n : ℕ) (af ab : ℝ) (g : ℂ) (t s : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • sectorMatrixOp n af ab g)

theorem constSectorProp_def (n : ℕ) (af ab : ℝ) (g : ℂ) (t s : ℝ) :
    constSectorProp n af ab g t s =
      NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • sectorMatrixOp n af ab g) := by rfl

/-- First-order transition amplitude (`\ref{exactblockamp}`, `MovingBoundRev.tex:844-848`)
using exact 2x2 block propagators `Um`, `Un` on sectors `m` and `n`:
$\mathcal{A}^{(1)} = -i \int_0^T dt\, \langle c_f | \mathcal{U}_{0,m}(T, t) V_\chi(t)
\mathcal{U}_{0,n}(t, 0) | c_i \rangle$. -/
noncomputable def firstOrderBlockAmp (m n : ℕ)
    (Um Un : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (cf ci : EuclideanSpace ℂ (Fin 2)) (χ : ℝ → ℝ) (T : ℝ) : ℂ :=
  -Complex.I * ∫ t in (0 : ℝ)..T,
    ⟪cf, Um T t (sectorProjVec m (sbToSpinHalfBoson
      (perturbationVchi (χ t) (sectorVecSchwartz n (Un t 0 ci)))))⟫_ℂ

theorem firstOrderBlockAmp_def (m n : ℕ)
    (Um Un : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (cf ci : EuclideanSpace ℂ (Fin 2)) (χ : ℝ → ℝ) (T : ℝ) :
    firstOrderBlockAmp m n Um Un cf ci χ T = -Complex.I * ∫ t in (0 : ℝ)..T,
      ⟪cf, Um T t (sectorProjVec m (sbToSpinHalfBoson
        (perturbationVchi (χ t) (sectorVecSchwartz n (Un t 0 ci)))))⟫_ℂ := by rfl

/-- Constant-background first-order upward transition amplitude (`MovingBoundRev.tex:857-859`):
$\mathcal{A}^{(1)}_{n+2,\tau \leftarrow n,\sigma}(T) = \frac{B_n^{\tau\sigma}}{2}
\int_0^T \chi(t) e^{i \Delta_n^{\tau\sigma} t}\,dt$. -/
noncomputable def constBgFirstOrderAmp (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) : ℂ :=
  ((coeffB n τ σ af ab g / 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
    (χ t : ℂ) * Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))

theorem constBgFirstOrderAmp_def : constBgFirstOrderAmp =
    fun n τ σ af ab g χ T ↦ ((coeffB n τ σ af ab g / 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
      (χ t : ℂ) * Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ)) := by rfl

theorem constBgFirstOrderAmp_apply (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) :
    constBgFirstOrderAmp n τ σ af ab g χ T =
      ((coeffB n τ σ af ab g / 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
        (χ t : ℂ) * Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ)) := by
  rfl

/-- Constant-background first-order transition probability
$P^{(1)}_{n+2,\tau \leftarrow n,\sigma}(T) =
|\mathcal{A}^{(1)}_{n+2,\tau \leftarrow n,\sigma}(T)|^2$. -/
noncomputable def constBgFirstOrderProb (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) : ℝ :=
  ‖constBgFirstOrderAmp n τ σ af ab g χ T‖ ^ 2

theorem constBgFirstOrderProb_def : constBgFirstOrderProb =
    fun n τ σ af ab g χ T ↦ ‖constBgFirstOrderAmp n τ σ af ab g χ T‖ ^ 2 := by rfl

@[simp] theorem constBgFirstOrderProb_apply (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ)
    (χ : ℝ → ℝ) (T : ℝ) :
    constBgFirstOrderProb n τ σ af ab g χ T =
      ‖constBgFirstOrderAmp n τ σ af ab g χ T‖ ^ 2 := by rfl

/-- Closed squeezing-frame protocol $\kappa(t) = \kappa_0 \sin^2(\pi t / T)$
(`MovingBoundRev.tex:763`). -/
noncomputable def passiveProtocolKappa (κ₀ T t : ℝ) : ℝ :=
  κ₀ * Real.sin (Real.pi * t / T) ^ 2

theorem passiveProtocolKappa_def : passiveProtocolKappa =
    fun κ₀ T t ↦ κ₀ * Real.sin (Real.pi * t / T) ^ 2 := by rfl

theorem passiveProtocolKappa_apply (κ₀ T t : ℝ) :
    passiveProtocolKappa κ₀ T t = κ₀ * Real.sin (Real.pi * t / T) ^ 2 := by rfl

/-- Derivative $\dot{\kappa}(t) = \kappa_0 (\pi / T) \sin(2\pi t / T)$ of
`passiveProtocolKappa` used as the active cavity drive $\chi(t) = \dot{\kappa}(t)$
(`MovingBoundRev.tex:771-774`). -/
noncomputable def passiveProtocolKappaDeriv (κ₀ T t : ℝ) : ℝ :=
  κ₀ * (Real.pi / T) * Real.sin (2 * Real.pi * t / T)

theorem passiveProtocolKappaDeriv_def : passiveProtocolKappaDeriv =
    fun κ₀ T t ↦ κ₀ * (Real.pi / T) * Real.sin (2 * Real.pi * t / T) := by rfl

theorem passiveProtocolKappaDeriv_apply (κ₀ T t : ℝ) :
    passiveProtocolKappaDeriv κ₀ T t = κ₀ * (Real.pi / T) * Real.sin (2 * Real.pi * t / T) := by
  rfl

/-- Monochromatic parametric cavity pump $\chi(t) = \chi_0 \cos(\Omega t)$
(`MovingBoundRev.tex:866`). -/
noncomputable def monochromaticChi (χ₀ Ω t : ℝ) : ℝ := χ₀ * Real.cos (Ω * t)

theorem monochromaticChi_def : monochromaticChi = fun χ₀ Ω t ↦ χ₀ * Real.cos (Ω * t) := by rfl

theorem monochromaticChi_apply (χ₀ Ω t : ℝ) :
    monochromaticChi χ₀ Ω t = χ₀ * Real.cos (Ω * t) := by rfl

/-- Smoothly switched cavity drive pulse
$\chi_{\mathrm{p}}(t) = \chi_0 \sin^2(\pi t / T) \cos(\Omega t)$
(`MovingBoundRev.tex:883`, `997`). -/
noncomputable def smoothPulse (χ₀ Ω T t : ℝ) : ℝ :=
  χ₀ * Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t)

theorem smoothPulse_def : smoothPulse =
    fun χ₀ Ω T t ↦ χ₀ * Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) := by rfl

theorem smoothPulse_apply (χ₀ Ω T t : ℝ) :
    smoothPulse χ₀ Ω T t = χ₀ * Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) := by rfl

end Papers.arxiv_2605_20019
