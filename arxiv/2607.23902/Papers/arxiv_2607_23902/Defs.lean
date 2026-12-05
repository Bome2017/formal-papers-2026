module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Data.Int.Order.Units

/-!
# Core Carriers and Definitions for Autonomous Physical Computation

This module defines the shared mathematical carriers, stroboscopic wave-memory dynamics,
coarse-graining relations, metric and stochastic basin structures, internal readout-closure
operations, process-category objects and morphisms, and constructive extension types for the
wave--particle walker reservoir theory.

## Main declarations

- `Papers.arxiv_2607_23902.EuclideanPlane`, `Papers.arxiv_2607_23902.bounceSign`:
  horizontal plane $\mathbb{R}^2$ and real bounce-phase sign $\sigma \in \{+1, -1\}$.
- `Papers.arxiv_2607_23902.faradayFreq`, `Papers.arxiv_2607_23902.faradayPeriod`,
  `Papers.arxiv_2607_23902.impactTime`, `Papers.arxiv_2607_23902.faradayWavenumber`,
  `Papers.arxiv_2607_23902.memoryParam`, `Papers.arxiv_2607_23902.memoryDecay`:
  stroboscopic Faraday clock, wavenumber, dimensionless memory parameter $M_e$, and decay $\lambda$.
- `Papers.arxiv_2607_23902.besselSource`, `Papers.arxiv_2607_23902.kernelSource`,
  `Papers.arxiv_2607_23902.harmonicPotential`: single-impact Bessel source kernel
  $\psi_{\mathbf{r}}(\rho) = h_0 J_0(k_F \lVert \rho - \mathbf{r} \rVert)$, general bath response
  kernel, and harmonic confinement potential.
- `Papers.arxiv_2607_23902.WalkerPoint`, `Papers.arxiv_2607_23902.WeightedWalkerPoint`,
  `Papers.arxiv_2607_23902.writeWave`, `Papers.arxiv_2607_23902.storeWave`,
  `Papers.arxiv_2607_23902.readSlope`, `Papers.arxiv_2607_23902.waveForce`,
  `Papers.arxiv_2607_23902.walkerStep`, `Papers.arxiv_2607_23902.besselWalkerStep`,
  `Papers.arxiv_2607_23902.phaseShift`, `Papers.arxiv_2607_23902.normalizedWaveEnergy`:
  stroboscopic walker phase space, wave writing/storage/reading/feedback, deterministic update $F$,
  phase-shift intervention $P_\pi$, and normalized $L^2(\Omega)$ wave energy $E_W$.
- `Papers.arxiv_2607_23902.coarseEquiv`, `Papers.arxiv_2607_23902.PreservesTransitionsOn`,
  `Papers.arxiv_2607_23902.PreservesEquivOn`, `Papers.arxiv_2607_23902.ApproxPreservesOn`,
  `Papers.arxiv_2607_23902.PreservesFiniteHorizonOn`,
  `Papers.arxiv_2607_23902.ApproxPreservesFiniteHorizonOn`,
  `Papers.arxiv_2607_23902.PreservesControlledOn`: coarse-grained transition preservation.
- `Papers.arxiv_2607_23902.AreDistinguishableAt`,
  `Papers.arxiv_2607_23902.BasinRealization`, `Papers.arxiv_2607_23902.safetyMargin`,
  `Papers.arxiv_2607_23902.IsRobustImplementation`: separated physical basins and Markov-kernel
  robustness.
- `Papers.arxiv_2607_23902.closedLoopMap`, `Papers.arxiv_2607_23902.closedLoopFactor`,
  `Papers.arxiv_2607_23902.actionMap`, `Papers.arxiv_2607_23902.ImplementsClosedComputationOn`,
  `Papers.arxiv_2607_23902.ImplementsClosedControlledOn`,
  `Papers.arxiv_2607_23902.HasNontrivialOperationSelection`: autonomous physical closure.
- `Papers.arxiv_2607_23902.PhysRegion`, `Papers.arxiv_2607_23902.PhysHom`,
  `Papers.arxiv_2607_23902.PhysPiRegion`, `Papers.arxiv_2607_23902.PhysPiHom`,
  `Papers.arxiv_2607_23902.AbsRegion`, `Papers.arxiv_2607_23902.AbsHom`,
  `Papers.arxiv_2607_23902.abstractionMap`, `Papers.arxiv_2607_23902.concretizationMap`:
  categorical carriers for $\mathbf{PhysProc}$, $\mathbf{PhysProc}_\Pi$, $\mathbf{AbsProc}$, and
  the abstraction--concretization Galois pair.
- `Papers.arxiv_2607_23902.WalkerOperation`, `Papers.arxiv_2607_23902.walkerControlledStep`,
  `Papers.arxiv_2607_23902.BranchChoice`, `Papers.arxiv_2607_23902.turingDirOffset`,
  `Papers.arxiv_2607_23902.ClosedWalkerPoint`, `Papers.arxiv_2607_23902.CoupledWalkerPoint`,
  `Papers.arxiv_2607_23902.TuringConfiguration`, `Papers.arxiv_2607_23902.turingStep`:
  closed-loop constructive walker carriers and two-way tape Turing configuration updates.

## Source correspondence

Formalizes the foundational definitions of `arXiv:2607.23902v1` across `waveComp.tex`
(`\label{sec:model}`,
Eqs. (1)--(54)) and supplementary sections `s1_physModelWave.tex`, `s2_memoryErasure.tex`,
`s3_coarseGrain.tex`,
`s4_PhysSymbolization.tex`, `s5_closureAutonomy.tex`, `s6_CatLift.tex`, `s7_walker.tex`, and
`s8_extension.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_23902

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient

universe u v w

/-! ### Physical Plane, Bounce Phase, and Faraday Parameters -/

/-- Horizontal Euclidean plane $\mathbb{R}^2$ equipped with the Euclidean $L^2$ norm and inner
product. -/
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- Real sign $\sigma \in \{+1, -1\}$ associated with a bounce phase unit
$\sigma \in \mathbb{Z}^\times$. -/
def bounceSign (σ : ℤˣ) : ℝ := ((σ : ℤ) : ℝ)

lemma bounceSign_def (σ : ℤˣ) : bounceSign σ = ((σ : ℤ) : ℝ) := rfl

@[simp, grind =]
lemma bounceSign_one : bounceSign 1 = 1 := by simp [bounceSign]

@[simp, grind =]
lemma bounceSign_neg (σ : ℤˣ) : bounceSign (-σ) = -bounceSign σ := by simp [bounceSign]

@[simp, grind =]
lemma bounceSign_mul (σ τ : ℤˣ) : bounceSign (σ * τ) = bounceSign σ * bounceSign τ := by
  simp [bounceSign]

@[simp, grind =]
lemma bounceSign_mul_self (σ : ℤˣ) : bounceSign σ * bounceSign σ = 1 := by
  rw [← bounceSign_mul, Int.units_mul_self, bounceSign_one]

@[simp, grind =]
lemma bounceSign_sq (σ : ℤˣ) : bounceSign σ ^ 2 = 1 := by
  rw [sq, bounceSign_mul_self]

@[simp, grind =]
lemma abs_bounceSign (σ : ℤˣ) : |bounceSign σ| = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

lemma bounceSign_ne_zero (σ : ℤˣ) : bounceSign σ ≠ 0 := by
  intro h
  have habs := abs_bounceSign σ
  rw [h, abs_zero] at habs
  norm_num at habs

/-- Subharmonic Faraday wave frequency $f_F = f_0 / 2$ of a bath driven at frequency $f_0$. -/
def faradayFreq (f₀ : ℝ) : ℝ := f₀ / 2

lemma faradayFreq_def (f₀ : ℝ) : faradayFreq f₀ = f₀ / 2 := rfl

@[simp, grind =]
lemma faradayFreq_zero : faradayFreq 0 = 0 := by simp [faradayFreq]

/-- Stroboscopic Faraday period $T_F = 1 / f_F$. -/
def faradayPeriod (f_F : ℝ) : ℝ := 1 / f_F

lemma faradayPeriod_def (f_F : ℝ) : faradayPeriod f_F = 1 / f_F := rfl

@[simp, grind =]
lemma faradayPeriod_mul_self {f_F : ℝ} (hf : f_F ≠ 0) : faradayPeriod f_F * f_F = 1 :=
  one_div_mul_cancel hf

/-- Stroboscopic impact time $t_n = n T_F$ at bounce index $n \in \mathbb{N}$. -/
def impactTime (T_F : ℝ) (n : ℕ) : ℝ := (n : ℝ) * T_F

lemma impactTime_def (T_F : ℝ) (n : ℕ) : impactTime T_F n = (n : ℝ) * T_F := rfl

@[simp, grind =]
lemma impactTime_zero (T_F : ℝ) : impactTime T_F 0 = 0 := by simp [impactTime]

@[simp, grind =]
lemma impactTime_succ (T_F : ℝ) (n : ℕ) :
    impactTime T_F (n + 1) = impactTime T_F n + T_F := by
  simp [impactTime, add_mul]

/-- Faraday wavenumber $k_F = 2\pi / \lambda_F$ associated with Faraday wavelength $\lambda_F$. -/
def faradayWavenumber (lam_F : ℝ) : ℝ := 2 * Real.pi / lam_F

lemma faradayWavenumber_def (lam_F : ℝ) : faradayWavenumber lam_F = 2 * Real.pi / lam_F := rfl

@[simp, grind =]
lemma faradayWavenumber_mul_wavelength {lam_F : ℝ} (hlam : lam_F ≠ 0) :
    faradayWavenumber lam_F * lam_F = 2 * Real.pi :=
  div_mul_cancel₀ (2 * Real.pi) hlam

/-- Dimensionless Faraday memory parameter $M_e = \tau / T_F$. -/
def memoryParam (τ T_F : ℝ) : ℝ := τ / T_F

lemma memoryParam_def (τ T_F : ℝ) : memoryParam τ T_F = τ / T_F := rfl

lemma memoryParam_pos {τ T_F : ℝ} (hτ : 0 < τ) (hT : 0 < T_F) : 0 < memoryParam τ T_F :=
  div_pos hτ hT

/-- Stroboscopic wave-memory decay factor $\lambda = \exp(-1 / M_e)$ per Faraday period. -/
def memoryDecay (M_e : ℝ) : ℝ := Real.exp (-1 / M_e)

lemma memoryDecay_def (M_e : ℝ) : memoryDecay M_e = Real.exp (-1 / M_e) := rfl

lemma memoryDecay_pos (M_e : ℝ) : 0 < memoryDecay M_e :=
  Real.exp_pos _

lemma memoryDecay_lt_one {M_e : ℝ} (hM : 0 < M_e) : memoryDecay M_e < 1 := by
  rw [memoryDecay, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hM

/-! ### Wave Source Kernels and External Potential -/

/-- Single-impact Bessel wave source
$\psi_{\mathbf{r}}(\rho) = h_0 J_0(k_F \lVert \rho - \mathbf{r} \rVert)$ centered at horizontal
impact position $\mathbf{r} \in \mathbb{R}^2$. -/
def besselSource (h₀ k_F : ℝ) (r : EuclideanPlane) (ρ : EuclideanPlane) : ℝ :=
  h₀ * Real.besselJ 0 (k_F * ‖ρ - r‖)

lemma besselSource_def (h₀ k_F : ℝ) (r ρ : EuclideanPlane) :
    besselSource h₀ k_F r ρ = h₀ * Real.besselJ 0 (k_F * ‖ρ - r‖) := rfl

@[simp, grind =]
lemma besselSource_self (h₀ k_F : ℝ) (r : EuclideanPlane) :
    besselSource h₀ k_F r r = h₀ := by
  simp [besselSource]

/-- General bath-dependent single-impact source
$\psi_{\mathbf{r}}(\rho) = h_0 G_\Omega(\rho, \mathbf{r})$. -/
def kernelSource (h₀ : ℝ) (G_Ω : EuclideanPlane → EuclideanPlane → ℝ)
    (r : EuclideanPlane) (ρ : EuclideanPlane) : ℝ :=
  h₀ * G_Ω ρ r

lemma kernelSource_def (h₀ : ℝ) (G_Ω : EuclideanPlane → EuclideanPlane → ℝ)
    (r ρ : EuclideanPlane) : kernelSource h₀ G_Ω r ρ = h₀ * G_Ω ρ r := rfl

@[simp, grind =]
lemma kernelSource_zero_amp (G_Ω : EuclideanPlane → EuclideanPlane → ℝ)
    (r ρ : EuclideanPlane) : kernelSource 0 G_Ω r ρ = 0 := by
  simp [kernelSource]

/-- Isotropic harmonic confinement potential
$V(\mathbf{r}) = \frac{1}{2} m \omega^2 \lVert \mathbf{r} \rVert^2$. -/
def harmonicPotential (m_mass ω : ℝ) (r : EuclideanPlane) : ℝ :=
  (1 / 2) * m_mass * ω ^ 2 * ‖r‖ ^ 2

lemma harmonicPotential_def (m_mass ω : ℝ) (r : EuclideanPlane) :
    harmonicPotential m_mass ω r = (1 / 2) * m_mass * ω ^ 2 * ‖r‖ ^ 2 := rfl

@[simp, grind =]
lemma harmonicPotential_zero (m_mass ω : ℝ) : harmonicPotential m_mass ω 0 = 0 := by
  simp [harmonicPotential]

/-! ### Stroboscopic Walker Phase Space and Primitive Operations -/

/-- Stroboscopic physical point $x = (\mathbf{r}, \mathbf{v}, \sigma, H)$ combining horizontal
droplet position $\mathbf{r} \in \mathbb{R}^2$, horizontal velocity $\mathbf{v} \in \mathbb{R}^2$,
bounce phase $\sigma \in \{+1, -1\}$, and wave-memory field $H \in \mathcal{H}$. -/
@[ext]
structure WalkerPoint (𝓗 : Type u) where
  /-- Horizontal droplet impact position $\mathbf{r} \in \mathbb{R}^2$. -/
  pos : EuclideanPlane
  /-- Horizontal droplet velocity $\mathbf{v} \in \mathbb{R}^2$. -/
  vel : EuclideanPlane
  /-- Bounce phase $\sigma \in \{+1, -1\}$ relative to the Faraday reference phase. -/
  phase : ℤˣ
  /-- Surface-wave memory field $H \in \mathcal{H}$. -/
  field : 𝓗

/-- Wrapper equipping `WalkerPoint 𝓗` with positive relative physical scale weights
$(\alpha_r, \alpha_v, \alpha_\sigma, \alpha_H)$ for finite-resolution metric distinguishability. -/
@[ext]
structure WeightedWalkerPoint (α_r α_v α_σ α_H : ℝ) (𝓗 : Type u) where
  /-- Underlying stroboscopic walker point. -/
  ofPoint : WalkerPoint 𝓗

/-- Bath-domain subset $\{x \in \mathrm{WalkerPoint}(\mathcal{H}) : \mathbf{r} \in \Omega\}$. -/
def walkerDomain (Ω : Set EuclideanPlane) (𝓗 : Type u) : Set (WalkerPoint 𝓗) :=
  {x | x.pos ∈ Ω}

lemma walkerDomain_def (Ω : Set EuclideanPlane) (𝓗 : Type u) :
    walkerDomain Ω 𝓗 = {x | x.pos ∈ Ω} := rfl

@[simp, grind =]
lemma mem_walkerDomain_iff {Ω : Set EuclideanPlane} {𝓗 : Type u} {x : WalkerPoint 𝓗} :
    x ∈ walkerDomain Ω 𝓗 ↔ x.pos ∈ Ω := Iff.rfl

/-- Projection $\pi_{\mathbf{r}}(x) = \mathbf{r}$ from the full stroboscopic point to droplet
position. -/
def posProj {𝓗 : Type u} (x : WalkerPoint 𝓗) : EuclideanPlane := x.pos

lemma posProj_def {𝓗 : Type u} (x : WalkerPoint 𝓗) : posProj x = x.pos := rfl

@[simp, grind =]
lemma posProj_mk {𝓗 : Type u} (r v : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) :
    posProj (WalkerPoint.mk r v σ H) = r := rfl

/-- Wave-storage passive decay operation $H \mapsto \lambda H$ on a reservoir module
$\mathcal{H}$. -/
def storeWave {𝓗 : Type u} [SMul ℝ 𝓗] (lam : ℝ) (H : 𝓗) : 𝓗 := lam • H

lemma storeWave_def {𝓗 : Type u} [SMul ℝ 𝓗] (lam : ℝ) (H : 𝓗) :
    storeWave lam H = lam • H := rfl

@[simp, grind =]
lemma storeWave_one {𝓗 : Type u} [MulAction ℝ 𝓗] (H : 𝓗) : storeWave 1 H = H :=
  one_smul ℝ H

/-- Wave-writing update $W_{\mathbf{r}, \sigma}(H) = \lambda H + \sigma \psi_{\mathbf{r}}$ on a
real vector space $\mathcal{H}$. -/
def writeWave {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) : 𝓗 :=
  lam • H + bounceSign σ • ψ r

lemma writeWave_def {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) :
    writeWave lam ψ r σ H = lam • H + bounceSign σ • ψ r := rfl

@[simp, grind =]
lemma writeWave_zero_field {𝓗 : Type u} [AddCommMonoid 𝓗] [Module ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : EuclideanPlane) (σ : ℤˣ) :
    writeWave lam ψ r σ 0 = bounceSign σ • ψ r := by
  simp [writeWave]

/-- Local wave-slope readout $\mathbf{g} = \nabla H(\mathbf{r})$ sampled at droplet position
$\mathbf{r}$. -/
def readSlope (H : EuclideanPlane → ℝ) (r : EuclideanPlane) : EuclideanPlane :=
  ∇ H r

lemma readSlope_def (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    readSlope H r = ∇ H r := rfl

@[simp, grind =]
lemma readSlope_zero (r : EuclideanPlane) : readSlope (fun _ ↦ 0) r = 0 := by
  simp [readSlope]

/-- Wave-mediated horizontal force $\mathbf{F}^{\mathrm{wave}} = -C \sigma \nabla H(\mathbf{r})$. -/
def waveForce (C_coup : ℝ) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    EuclideanPlane :=
  -(C_coup * bounceSign σ) • readSlope H r

lemma waveForce_def (C_coup : ℝ) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    waveForce C_coup σ H r = -(C_coup * bounceSign σ) • readSlope H r := rfl

@[simp, grind =]
lemma waveForce_neg_phase (C_coup : ℝ) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    waveForce C_coup (-σ) H r = -waveForce C_coup σ H r := by
  simp [waveForce, mul_neg, neg_smul]

/-- Stroboscopic horizontal velocity update
$\mathbf{v}_{n+1} = a \mathbf{v}_n - \kappa \sigma_n \nabla H_n(\mathbf{r}_n)
- \chi \nabla V(\mathbf{r}_n) + \boldsymbol{\xi}_n$. -/
def nextVelocity (a κ χ : ℝ) (V : EuclideanPlane → ℝ)
    (v r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (ξ : EuclideanPlane) :
    EuclideanPlane :=
  a • v - (κ * bounceSign σ) • readSlope H r - χ • ∇ V r + ξ

lemma nextVelocity_def (a κ χ : ℝ) (V : EuclideanPlane → ℝ)
    (v r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (ξ : EuclideanPlane) :
    nextVelocity a κ χ V v r σ H ξ =
      a • v - (κ * bounceSign σ) • readSlope H r - χ • ∇ V r + ξ := rfl

@[simp, grind =]
lemma nextVelocity_zero_noise (a κ χ : ℝ) (V : EuclideanPlane → ℝ)
    (v r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ) :
    nextVelocity a κ χ V v r σ H 0 =
      a • v - (κ * bounceSign σ) • readSlope H r - χ • ∇ V r := by
  simp [nextVelocity]

/-- Stroboscopic horizontal position update
$\mathbf{r}_{n+1} = \mathbf{r}_n + T_F \mathbf{v}_{n+1}$. -/
def nextPosition (T_F : ℝ) (r v_next : EuclideanPlane) : EuclideanPlane :=
  r + T_F • v_next

lemma nextPosition_def (T_F : ℝ) (r v_next : EuclideanPlane) :
    nextPosition T_F r v_next = r + T_F • v_next := rfl

@[simp, grind =]
lemma nextPosition_zero_vel (T_F : ℝ) (r : EuclideanPlane) :
    nextPosition T_F r 0 = r := by simp [nextPosition]

/-- Deterministic stroboscopic physical evolution $F : X \to X$ for general wave source family
$\psi_{\mathbf{r}}$. -/
def walkerStep (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) : WalkerPoint (EuclideanPlane → ℝ) :=
  let v' := nextVelocity a κ χ V x.vel x.pos x.phase x.field 0
  { pos := nextPosition T_F x.pos v'
    vel := v'
    phase := x.phase
    field := writeWave lam ψ x.pos x.phase x.field }

lemma walkerStep_def (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    walkerStep a κ χ T_F lam V ψ x =
      { pos := nextPosition T_F x.pos (nextVelocity a κ χ V x.vel x.pos x.phase x.field 0)
        vel := nextVelocity a κ χ V x.vel x.pos x.phase x.field 0
        phase := x.phase
        field := writeWave lam ψ x.pos x.phase x.field } := rfl

@[simp, grind =]
lemma walkerStep_phase (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    (walkerStep a κ χ T_F lam V ψ x).phase = x.phase := rfl

@[simp, grind =]
lemma walkerStep_field (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    (walkerStep a κ χ T_F lam V ψ x).field = writeWave lam ψ x.pos x.phase x.field := rfl

/-- Deterministic stroboscopic evolution $F : X \to X$ specialized to the Bessel Faraday-wave
source $\psi_{\mathbf{r}}(\rho) = h_0 J_0(k_F \lVert \rho - \mathbf{r} \rVert)$. -/
def besselWalkerStep (a κ χ T_F lam h₀ k_F : ℝ) (V : EuclideanPlane → ℝ) :
    WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ) :=
  walkerStep a κ χ T_F lam V (besselSource h₀ k_F)

lemma besselWalkerStep_def (a κ χ T_F lam h₀ k_F : ℝ) (V : EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    besselWalkerStep a κ χ T_F lam h₀ k_F V x =
      walkerStep a κ χ T_F lam V (besselSource h₀ k_F) x := rfl

@[simp, grind =]
lemma besselWalkerStep_phase (a κ χ T_F lam h₀ k_F : ℝ) (V : EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    (besselWalkerStep a κ χ T_F lam h₀ k_F V x).phase = x.phase := rfl

/-- Noisy stroboscopic evolution step $F(x, \boldsymbol{\xi})$ with velocity fluctuation
$\boldsymbol{\xi} \in \mathbb{R}^2$. -/
def noisyWalkerStep (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) (ξ : EuclideanPlane) :
    WalkerPoint (EuclideanPlane → ℝ) :=
  let v' := nextVelocity a κ χ V x.vel x.pos x.phase x.field ξ
  { pos := nextPosition T_F x.pos v'
    vel := v'
    phase := x.phase
    field := writeWave lam ψ x.pos x.phase x.field }

lemma noisyWalkerStep_def (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) (ξ : EuclideanPlane) :
    noisyWalkerStep a κ χ T_F lam V ψ x ξ =
      { pos := nextPosition T_F x.pos (nextVelocity a κ χ V x.vel x.pos x.phase x.field ξ)
        vel := nextVelocity a κ χ V x.vel x.pos x.phase x.field ξ
        phase := x.phase
        field := writeWave lam ψ x.pos x.phase x.field } := rfl

@[simp, grind =]
lemma noisyWalkerStep_zero (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    noisyWalkerStep a κ χ T_F lam V ψ x 0 = walkerStep a κ χ T_F lam V ψ x := rfl

/-- Phase-shift intervention
$P_\pi(\mathbf{r}, \mathbf{v}, \sigma, H) = (\mathbf{r}, \mathbf{v}, -\sigma, H)$ flipping the
bounce phase while preserving position, velocity, and stored wave field. -/
def phaseShift {𝓗 : Type u} (x : WalkerPoint 𝓗) : WalkerPoint 𝓗 :=
  { x with phase := -x.phase }

lemma phaseShift_def {𝓗 : Type u} (x : WalkerPoint 𝓗) :
    phaseShift x = { x with phase := -x.phase } := rfl

@[simp, grind =]
lemma phaseShift_pos {𝓗 : Type u} (x : WalkerPoint 𝓗) : (phaseShift x).pos = x.pos := rfl

@[simp, grind =]
lemma phaseShift_vel {𝓗 : Type u} (x : WalkerPoint 𝓗) : (phaseShift x).vel = x.vel := rfl

@[simp, grind =]
lemma phaseShift_phase {𝓗 : Type u} (x : WalkerPoint 𝓗) : (phaseShift x).phase = -x.phase := rfl

@[simp, grind =]
lemma phaseShift_field {𝓗 : Type u} (x : WalkerPoint 𝓗) : (phaseShift x).field = x.field := rfl

@[simp, grind =]
lemma phaseShift_phaseShift {𝓗 : Type u} (x : WalkerPoint 𝓗) :
    phaseShift (phaseShift x) = x := by
  ext <;> simp

/-- Normalized $L^2(\Omega)$ wave-memory energy
$E_W = \int_\Omega H(\rho)^2\,d\rho \;/\; \int_\Omega \psi_{\mathbf{0}}(\rho)^2\,d\rho$. -/
def normalizedWaveEnergy (Ω : Set EuclideanPlane) (h₀ k_F : ℝ) (H : EuclideanPlane → ℝ) : ℝ :=
  (∫ ρ in Ω, (H ρ) ^ 2) / (∫ ρ in Ω, (besselSource h₀ k_F 0 ρ) ^ 2)

lemma normalizedWaveEnergy_def (Ω : Set EuclideanPlane) (h₀ k_F : ℝ) (H : EuclideanPlane → ℝ) :
    normalizedWaveEnergy Ω h₀ k_F H =
      (∫ ρ in Ω, (H ρ) ^ 2) / (∫ ρ in Ω, (besselSource h₀ k_F 0 ρ) ^ 2) := rfl

@[simp, grind =]
lemma normalizedWaveEnergy_zero (Ω : Set EuclideanPlane) (h₀ k_F : ℝ) :
    normalizedWaveEnergy Ω h₀ k_F (fun _ ↦ 0) = 0 := by
  simp [normalizedWaveEnergy]

/-- Erasure efficiency
$\eta_{\mathrm{erase}} = 1 - \lVert H_{\mathrm{old}} + H_{\mathrm{new}} \rVert^2
/ \lVert H_{\mathrm{old}} \rVert^2$ comparing post-shift wave energy against passive decay of the
pre-shift field. -/
def erasureEfficiency {𝓗 : Type u} [SeminormedAddCommGroup 𝓗] (h_old h_new : 𝓗) : ℝ :=
  1 - ‖h_old + h_new‖ ^ 2 / ‖h_old‖ ^ 2

lemma erasureEfficiency_def {𝓗 : Type u} [SeminormedAddCommGroup 𝓗] (h_old h_new : 𝓗) :
    erasureEfficiency h_old h_new = 1 - ‖h_old + h_new‖ ^ 2 / ‖h_old‖ ^ 2 := rfl

/-- Complete wave cancellation $H_{\mathrm{new}} = -H_{\mathrm{old}}$ achieves unit erasure
efficiency $\eta_{\mathrm{erase}} = 1$ for any nonzero pre-shift field $H_{\mathrm{old}} \neq 0$. -/
theorem erasureEfficiency_neg_self {𝓗 : Type u} [NormedAddCommGroup 𝓗] {h_old : 𝓗}
    (hh : h_old ≠ 0) : erasureEfficiency h_old (-h_old) = 1 := by
  have hne : ‖h_old‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)
  rw [erasureEfficiency_def, add_neg_cancel, norm_zero, sq (0 : ℝ), mul_zero, sub_eq_self,
    div_eq_iff hne, zero_mul]

/-! ### Coarse-Graining and Transition Preservation -/

/-- Equivalence relation $x \sim_\Pi x' \iff \Pi(x) = \Pi(x')$ induced by a coarse-graining
$\Pi : X \to A$. -/
def coarseEquiv {X : Type u} {A : Type v} (proj : X → A) (x x' : X) : Prop :=
  proj x = proj x'

@[simp, grind =]
lemma coarseEquiv_iff {X : Type u} {A : Type v} (proj : X → A) (x x' : X) :
    coarseEquiv proj x x' ↔ proj x = proj x' := Iff.rfl

lemma coarseEquiv_refl {X : Type u} {A : Type v} (proj : X → A) (x : X) :
    coarseEquiv proj x x := rfl

/-- Exact coarse-grained transition preservation $\Pi(F(x)) = G(\Pi(x))$ on a physical domain
$U \subseteq X$. -/
def PreservesTransitionsOn {X : Type u} {A : Type v}
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) : Prop :=
  ∀ x ∈ U, proj (F x) = G (proj x)

@[simp, grind =]
lemma preservesTransitionsOn_iff {X : Type u} {A : Type v}
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) :
    PreservesTransitionsOn F G proj U ↔ ∀ x ∈ U, proj (F x) = G (proj x) := Iff.rfl

/-- Quotient compatibility $\Pi(x) = \Pi(x') \implies \Pi(F(x)) = \Pi(F(x'))$ on $U \subseteq X$. -/
def PreservesEquivOn {X : Type u} {A : Type v}
    (F : X → X) (proj : X → A) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ x' ∈ U, proj x = proj x' → proj (F x) = proj (F x')

@[simp, grind =]
lemma preservesEquivOn_iff {X : Type u} {A : Type v}
    (F : X → X) (proj : X → A) (U : Set X) :
    PreservesEquivOn F proj U ↔
      ∀ x ∈ U, ∀ x' ∈ U, proj x = proj x' → proj (F x) = proj (F x') := Iff.rfl

/-- Approximate transition preservation $d_A(\Pi(F(x)), G(\Pi(x))) \le \varepsilon_A$ on $U$. -/
def ApproxPreservesOn {X : Type u} {A : Type v} [Dist A]
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (ε_A : ℝ) : Prop :=
  ∀ x ∈ U, dist (proj (F x)) (G (proj x)) ≤ ε_A

@[simp, grind =]
lemma approxPreservesOn_iff {X : Type u} {A : Type v} [Dist A]
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (ε_A : ℝ) :
    ApproxPreservesOn F G proj U ε_A ↔ ∀ x ∈ U, dist (proj (F x)) (G (proj x)) ≤ ε_A := Iff.rfl

/-- Finite-time exact transition preservation $\Pi(F^m(x)) = G^m(\Pi(x))$ for $0 \le m \le T$
on $U \subseteq X$. -/
def PreservesFiniteHorizonOn {X : Type u} {A : Type v}
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (T : ℕ) : Prop :=
  ∀ m ≤ T, ∀ x ∈ U, proj (F^[m] x) = G^[m] (proj x)

@[simp, grind =]
lemma preservesFiniteHorizonOn_iff {X : Type u} {A : Type v}
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (T : ℕ) :
    PreservesFiniteHorizonOn F G proj U T ↔
      ∀ m ≤ T, ∀ x ∈ U, proj (F^[m] x) = G^[m] (proj x) := Iff.rfl

/-- Finite-time approximate transition preservation
$d_A(\Pi(F^m(x)), G^m(\Pi(x))) \le \varepsilon_A$ for $0 \le m \le T$ on $U \subseteq X$. -/
def ApproxPreservesFiniteHorizonOn {X : Type u} {A : Type v} [Dist A]
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (T : ℕ) (ε_A : ℝ) : Prop :=
  ∀ m ≤ T, ∀ x ∈ U, dist (proj (F^[m] x)) (G^[m] (proj x)) ≤ ε_A

@[simp, grind =]
lemma approxPreservesFiniteHorizonOn_iff {X : Type u} {A : Type v} [Dist A]
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) (T : ℕ) (ε_A : ℝ) :
    ApproxPreservesFiniteHorizonOn F G proj U T ε_A ↔
      ∀ m ≤ T, ∀ x ∈ U, dist (proj (F^[m] x)) (G^[m] (proj x)) ≤ ε_A := Iff.rfl

/-- Controlled transition preservation $\Pi(F_o(x)) = G_{\Theta(o)}(\Pi(x))$ across a physical
operation set $\mathcal{O}$ mapped via $\Theta : \mathcal{O} \to \mathcal{U}$. -/
def PreservesControlledOn {X : Type u} {A : Type v} {𝓞 : Type w} {𝓤 : Type*}
    (F : 𝓞 → X → X) (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (proj : X → A) (U : Set X) : Prop :=
  ∀ (o : 𝓞), ∀ x ∈ U, proj (F o x) = G (Θ o) (proj x)

@[simp, grind =]
lemma preservesControlledOn_iff {X : Type u} {A : Type v} {𝓞 : Type w} {𝓤 : Type*}
    (F : 𝓞 → X → X) (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (proj : X → A) (U : Set X) :
    PreservesControlledOn F G Θ proj U ↔
      ∀ (o : 𝓞), ∀ x ∈ U, proj (F o x) = G (Θ o) (proj x) := Iff.rfl

/-! ### Separated Physical Basins and Robust Stochastic Implementation -/

/-- Finite-resolution distinguishability
$N_{\varepsilon_X}(B_1) \cap N_{\varepsilon_X}(B_2) = \varnothing$ using closed metric thickenings
`Metric.cthickening`. -/
def AreDistinguishableAt {X : Type u} [PseudoEMetricSpace X]
    (ε_X : ℝ) (B₁ B₂ : Set X) : Prop :=
  Disjoint (Metric.cthickening ε_X B₁) (Metric.cthickening ε_X B₂)

@[simp, grind =]
lemma areDistinguishableAt_iff {X : Type u} [PseudoEMetricSpace X]
    (ε_X : ℝ) (B₁ B₂ : Set X) :
    AreDistinguishableAt ε_X B₁ B₂ ↔
      Disjoint (Metric.cthickening ε_X B₁) (Metric.cthickening ε_X B₂) := Iff.rfl

/-- Collection of physical realization basins $\{B_a \subseteq X\}_{a \in A}$ indexed by an
abstract state space $A$. -/
@[ext]
structure BasinRealization (X : Type u) (A : Type v) where
  /-- Physical region $B_a \subseteq X$ realizing abstract symbol $a \in A$. -/
  basin : A → Set X

/-- Union $U = \bigcup_{a \in A} B_a$ of all physical realization basins. -/
def BasinRealization.domain {X : Type u} {A : Type v} (𝓑 : BasinRealization X A) : Set X :=
  ⋃ a : A, 𝓑.basin a

lemma BasinRealization.domain_def {X : Type u} {A : Type v} (𝓑 : BasinRealization X A) :
    𝓑.domain = ⋃ a : A, 𝓑.basin a := rfl

@[simp, grind =]
lemma BasinRealization.mem_domain_iff {X : Type u} {A : Type v}
    (𝓑 : BasinRealization X A) (x : X) :
    x ∈ 𝓑.domain ↔ ∃ a : A, x ∈ 𝓑.basin a := Set.mem_iUnion

/-- Safety margin $m_a(x) = \mathrm{dist}(F(x), X \setminus B_{G(a)})$ from the deterministic
image $F(x)$ to the complement of the target basin. -/
def safetyMargin {X : Type u} {A : Type v} [PseudoMetricSpace X]
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) (a : A) (x : X) : ℝ :=
  Metric.infDist (F x) (𝓑.basin (G a))ᶜ

lemma safetyMargin_def {X : Type u} {A : Type v} [PseudoMetricSpace X]
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) (a : A) (x : X) :
    safetyMargin 𝓑 F G a x = Metric.infDist (F x) (𝓑.basin (G a))ᶜ := rfl

@[simp]
lemma safetyMargin_nonneg {X : Type u} {A : Type v} [PseudoMetricSpace X]
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) (a : A) (x : X) :
    0 ≤ safetyMargin 𝓑 F G a x := Metric.infDist_nonneg

/-- Robust $(\varepsilon_X, \delta)$-implementation of $G : A \to A$ by a stochastic transition
kernel $K$ across physical basins $\{B_a\}_{a \in A}$: pairwise disjoint $\varepsilon_X$-thickenings
and transition probability $K(x, B_{G(a)}) \ge 1 - \delta$ on $N_{\varepsilon_X}(B_a)$. -/
def IsRobustImplementation {X : Type u} {A : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    (𝓑 : BasinRealization X A) (K : Kernel X X) (G : A → A) (ε_X δ : ℝ) : Prop :=
  (∀ a b : A, a ≠ b → AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b)) ∧
    ∀ a : A, ∀ x ∈ Metric.cthickening ε_X (𝓑.basin a),
      ENNReal.ofReal (1 - δ) ≤ K x (𝓑.basin (G a))

@[simp, grind =]
lemma isRobustImplementation_iff {X : Type u} {A : Type v}
    [PseudoEMetricSpace X] [MeasurableSpace X]
    (𝓑 : BasinRealization X A) (K : Kernel X X) (G : A → A) (ε_X δ : ℝ) :
    IsRobustImplementation 𝓑 K G ε_X δ ↔
      (∀ a b : A, a ≠ b → AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b)) ∧
        ∀ a : A, ∀ x ∈ Metric.cthickening ε_X (𝓑.basin a),
          ENNReal.ofReal (1 - δ) ≤ K x (𝓑.basin (G a)) := Iff.rfl

/-! ### Autonomous Closure and Internal Operation Selection -/

/-- Evaluation action $\mathrm{Act}(o, x) = F_o(x)$ applying physical operation $o \in \mathcal{O}$
to physical state $x \in X$. -/
def actionMap {X : Type u} {𝓞 : Type w} (F : 𝓞 → X → X) (p : 𝓞 × X) : X :=
  F p.1 p.2

lemma actionMap_def {X : Type u} {𝓞 : Type w} (F : 𝓞 → X → X) (p : 𝓞 × X) :
    actionMap F p = F p.1 p.2 := rfl

@[simp, grind =]
lemma actionMap_mk {X : Type u} {𝓞 : Type w} (F : 𝓞 → X → X) (o : 𝓞) (x : X) :
    actionMap F (o, x) = F o x := rfl

/-- Closed-loop physical evolution $\Phi(x) = F_{C(p_Y(x))}(x)$ where internal physical readout
projection $p_Y : X \to X_Y$ selects the next operation via $C : X_Y \to \mathcal{O}$. -/
def closedLoopMap {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) : X :=
  F (C (p_Y x)) x

lemma closedLoopMap_def {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) :
    closedLoopMap F p_Y C x = F (C (p_Y x)) x := rfl

lemma closedLoopMap_eq_actionMap {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) :
    closedLoopMap F p_Y C x = actionMap F (C (p_Y x), x) := rfl

/-- Graph pairing $\langle C \circ p_Y, \mathrm{id}_X \rangle(x) = (C(p_Y(x)), x)$ coupling
internal operation selection with physical state $x \in X$. -/
def closedLoopFactor {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) : 𝓞 × X :=
  (C (p_Y x), x)

lemma closedLoopFactor_def {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) :
    closedLoopFactor p_Y C x = (C (p_Y x), x) := rfl

@[simp, grind =]
lemma closedLoopFactor_fst {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) :
    (closedLoopFactor p_Y C x).1 = C (p_Y x) := rfl

@[simp, grind =]
lemma closedLoopFactor_snd {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (x : X) :
    (closedLoopFactor p_Y C x).2 = x := rfl

/-- Categorical and functional factorization
$\Phi = \mathrm{Act}_F \circ \langle C \circ p_Y, \mathrm{id}_X \rangle$ of the closed-loop
evolution map. -/
theorem closedLoopMap_eq_actionMap_comp_factor {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) :
    closedLoopMap F p_Y C = actionMap F ∘ closedLoopFactor p_Y C :=
  funext fun x ↦ by rw [Function.comp_apply, closedLoopMap_eq_actionMap, closedLoopFactor_def]

/-- Closed physical computation $\Pi(\Phi(x)) = G(\Pi(x))$ implementing a fixed abstract transition
$G : A \to A$ on $U \subseteq X$. -/
def ImplementsClosedComputationOn {X : Type u} {X_Y : Type v} {𝓞 : Type w} {A : Type*}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (G : A → A) (proj : X → A) (U : Set X) : Prop :=
  PreservesTransitionsOn (closedLoopMap F p_Y C) G proj U

@[simp, grind =]
lemma implementsClosedComputationOn_iff {X : Type u} {X_Y : Type v} {𝓞 : Type w} {A : Type*}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (G : A → A) (proj : X → A) (U : Set X) :
    ImplementsClosedComputationOn F p_Y C G proj U ↔
      ∀ x ∈ U, proj (F (C (p_Y x)) x) = G (proj x) := Iff.rfl

/-- State-dependent closed controlled computation
$\Pi(F_{C(p_Y(x))}(x)) = G_{\Theta(C(p_Y(x)))}(\Pi(x))$ on $U \subseteq X$. -/
def ImplementsClosedControlledOn {X : Type u} {X_Y : Type v} {𝓞 : Type w} {𝓤 A : Type*}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞)
    (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (proj : X → A) (U : Set X) : Prop :=
  ∀ x ∈ U, proj (closedLoopMap F p_Y C x) = G (Θ (C (p_Y x))) (proj x)

@[simp, grind =]
lemma implementsClosedControlledOn_iff {X : Type u} {X_Y : Type v} {𝓞 : Type w} {𝓤 A : Type*}
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞)
    (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (proj : X → A) (U : Set X) :
    ImplementsClosedControlledOn F p_Y C G Θ proj U ↔
      ∀ x ∈ U, proj (F (C (p_Y x)) x) = G (Θ (C (p_Y x))) (proj x) := Iff.rfl

/-- Genuinely state-dependent operation selection $|\mathrm{Im}(C)| \ge 2$, witnessed by two
readout states selecting distinct physical operations. -/
def HasNontrivialOperationSelection {X_Y : Type u} {𝓞 : Type v} (C : X_Y → 𝓞) : Prop :=
  ∃ y₁ y₂ : X_Y, C y₁ ≠ C y₂

@[simp, grind =]
lemma hasNontrivialOperationSelection_iff {X_Y : Type u} {𝓞 : Type v} (C : X_Y → 𝓞) :
    HasNontrivialOperationSelection C ↔ ∃ y₁ y₂ : X_Y, C y₁ ≠ C y₂ := Iff.rfl

/-! ### Process-Category Objects, Morphisms, and Galois Maps -/

/-- Object of the physical process category $\mathbf{PhysProc}$: a physical region
$U \subseteq X$. -/
@[ext]
structure PhysRegion (X : Type u) where
  /-- Underlying subset $U \subseteq X$ of physical states. -/
  carrier : Set X

/-- Morphism $f : U \to V$ in $\mathbf{PhysProc}$ carrying physical states in $U$ into $V$. -/
@[ext]
structure PhysHom {X : Type u} (U V : PhysRegion X) where
  /-- Restricted physical state map $U \to V$. -/
  toFun : ↥U.carrier → ↥V.carrier

/-- Object of the coarse-graining-preserving subcategory $\mathbf{PhysProc}_\Pi$. -/
@[ext]
structure PhysPiRegion {X : Type u} {A : Type v} (proj : X → A) where
  /-- Underlying subset $U \subseteq X$ of physical states. -/
  carrier : Set X

/-- Morphism $f : U \to V$ in $\mathbf{PhysProc}_\Pi$: a physical process respecting
$\Pi$-equivalence on $U$. -/
@[ext]
structure PhysPiHom {X : Type u} {A : Type v} {proj : X → A} (U V : PhysPiRegion proj) where
  /-- Underlying region transition map $U \to V$. -/
  toFun : ↥U.carrier → ↥V.carrier
  /-- Quotient-compatibility condition $\Pi(x) = \Pi(x') \implies \Pi(f(x)) = \Pi(f(x'))$. -/
  preserves_equiv :
    ∀ x x' : ↥U.carrier, proj x.1 = proj x'.1 → proj (toFun x).1 = proj (toFun x').1

/-- Object of the abstract process category $\mathbf{AbsProc}$: an abstract region
$S \subseteq A$. -/
@[ext]
structure AbsRegion (A : Type u) where
  /-- Underlying subset $S \subseteq A$ of abstract states. -/
  carrier : Set A

/-- Morphism $g : S \to T$ in $\mathbf{AbsProc}$ carrying abstract states in $S$ into $T$. -/
@[ext]
structure AbsHom {A : Type u} (S T : AbsRegion A) where
  /-- Underlying abstract transition map $S \to T$. -/
  toFun : ↥S.carrier → ↥T.carrier

/-- Direct-image abstraction map $\alpha(U) = \Pi(U)$ from physical regions to abstract regions. -/
def abstractionMap {X : Type u} {A : Type v} (proj : X → A) (U : Set X) : Set A :=
  proj '' U

lemma abstractionMap_def {X : Type u} {A : Type v} (proj : X → A) (U : Set X) :
    abstractionMap proj U = proj '' U := rfl

@[simp, grind =]
lemma mem_abstractionMap_iff {X : Type u} {A : Type v} (proj : X → A) (U : Set X) (a : A) :
    a ∈ abstractionMap proj U ↔ ∃ x ∈ U, proj x = a := Iff.rfl

/-- Preimage concretization map $\gamma(S) = \Pi^{-1}(S)$ from abstract regions to physical
realization regions. -/
def concretizationMap {X : Type u} {A : Type v} (proj : X → A) (S : Set A) : Set X :=
  proj ⁻¹' S

lemma concretizationMap_def {X : Type u} {A : Type v} (proj : X → A) (S : Set A) :
    concretizationMap proj S = proj ⁻¹' S := rfl

@[simp, grind =]
lemma mem_concretizationMap_iff {X : Type u} {A : Type v} (proj : X → A) (S : Set A) (x : X) :
    x ∈ concretizationMap proj S ↔ proj x ∈ S := Iff.rfl

/-! ### Constructive Closed-Loop Walker and Turing Configuration Carriers -/

/-- Minimal physical operation alphabet $\mathcal{O} = \{o_{\mathrm{normal}}, o_\pi\}$ for normal
stroboscopic propagation versus $\pi$-phase-shifted propagation. -/
inductive WalkerOperation : Type
  /-- Normal unperturbed stroboscopic propagation $o_{\mathrm{normal}}$. -/
  | normal
  /-- Phase-flipping intervention $o_\pi$. -/
  | phaseShift
  deriving DecidableEq, Repr

/-- Controlled stroboscopic walker step pairing normal propagation $o_{\mathrm{normal}} \mapsto F$
with phase-shifted propagation $o_\pi \mapsto F \circ P_\pi$. -/
def walkerControlledStep {𝓗 : Type u} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗) :
    WalkerOperation → WalkerPoint 𝓗 → WalkerPoint 𝓗
  | .normal, x => F x
  | .phaseShift, x => F (phaseShift x)

lemma walkerControlledStep_def {𝓗 : Type u} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗)
    (o : WalkerOperation) (x : WalkerPoint 𝓗) :
    walkerControlledStep F o x =
      match o with
      | .normal => F x
      | .phaseShift => F (phaseShift x) := by cases o <;> rfl

@[simp, grind =]
lemma walkerControlledStep_normal {𝓗 : Type u} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗)
    (x : WalkerPoint 𝓗) :
    walkerControlledStep F .normal x = F x := rfl

@[simp, grind =]
lemma walkerControlledStep_phaseShift {𝓗 : Type u} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗)
    (x : WalkerPoint 𝓗) :
    walkerControlledStep F .phaseShift x = F (phaseShift x) := rfl

/-- Spatial routing branch choice $\{L, R\}$ for wave-slope conditional branching. -/
inductive BranchChoice : Type
  /-- Route to left spatial basin $B_L$. -/
  | left
  /-- Route to right spatial basin $B_R$. -/
  | right
  deriving DecidableEq, Repr

/-- Integer offset $\pm 1$ associated with a Turing tape head movement direction. -/
def turingDirOffset : Turing.Dir → ℤ
  | .left => -1
  | .right => 1

lemma turingDirOffset_def (d : Turing.Dir) :
    turingDirOffset d = match d with | .left => -1 | .right => 1 := rfl

@[simp, grind =]
lemma turingDirOffset_left : turingDirOffset .left = -1 := rfl

@[simp, grind =]
lemma turingDirOffset_right : turingDirOffset .right = 1 := rfl

/-- Extended physical point $\tilde{x} = (\mathbf{r}, \mathbf{v}, \sigma, H, y) \in \tilde{X}$
augmenting the stroboscopic walker with an intrinsic physical readout coordinate $y \in X_Y$. -/
@[ext]
structure ClosedWalkerPoint (𝓗 : Type u) (X_Y : Type v) where
  /-- Horizontal droplet impact position $\mathbf{r} \in \mathbb{R}^2$. -/
  pos : EuclideanPlane
  /-- Horizontal droplet velocity $\mathbf{v} \in \mathbb{R}^2$. -/
  vel : EuclideanPlane
  /-- Bounce phase $\sigma \in \{+1, -1\}$. -/
  phase : ℤˣ
  /-- Surface-wave memory field $H \in \mathcal{H}$. -/
  field : 𝓗
  /-- Intrinsic physical readout-control coordinate $y \in X_Y$. -/
  readout : X_Y

/-- Forgetful projection $\tilde{X} \to X$ extracting the underlying walker point. -/
def ClosedWalkerPoint.toWalkerPoint {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : WalkerPoint 𝓗 :=
  ⟨x.pos, x.vel, x.phase, x.field⟩

lemma ClosedWalkerPoint.toWalkerPoint_def {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) :
    x.toWalkerPoint = ⟨x.pos, x.vel, x.phase, x.field⟩ := rfl

@[simp, grind =]
lemma ClosedWalkerPoint.toWalkerPoint_pos {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : x.toWalkerPoint.pos = x.pos := rfl

/-- Internal readout projection $p_Y(\tilde{x}) = y$ onto the readout subsystem $X_Y$. -/
def ClosedWalkerPoint.readoutProj {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : X_Y :=
  x.readout

lemma ClosedWalkerPoint.readoutProj_def {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : x.readoutProj = x.readout := rfl

@[simp, grind =]
lemma ClosedWalkerPoint.readoutProj_mk {𝓗 : Type u} {X_Y : Type v}
    (r v : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) (y : X_Y) :
    (ClosedWalkerPoint.mk r v σ H y).readoutProj = y := rfl

/-- Coupled two-walker physical point
$(\mathbf{r}^A, \mathbf{v}^A, \sigma^A, \mathbf{r}^B, \mathbf{v}^B, \sigma^B, H)$ sharing a
common Faraday wave-memory field $H \in \mathcal{H}$. -/
@[ext]
structure CoupledWalkerPoint (𝓗 : Type u) where
  /-- Primary walker $A$ horizontal position $\mathbf{r}^A$. -/
  posA : EuclideanPlane
  /-- Primary walker $A$ horizontal velocity $\mathbf{v}^A$. -/
  velA : EuclideanPlane
  /-- Primary walker $A$ bounce phase $\sigma^A$. -/
  phaseA : ℤˣ
  /-- Controller walker $B$ horizontal position $\mathbf{r}^B$. -/
  posB : EuclideanPlane
  /-- Controller walker $B$ horizontal velocity $\mathbf{v}^B$. -/
  velB : EuclideanPlane
  /-- Controller walker $B$ bounce phase $\sigma^B$. -/
  phaseB : ℤˣ
  /-- Shared Faraday wave-memory field $H \in \mathcal{H}$. -/
  field : 𝓗

/-- Two-way infinite tape Turing machine configuration
$(q, \tau, h) \in Q \times \Gamma^{\mathbb{Z}} \times \mathbb{Z}$. -/
@[ext]
structure TuringConfiguration (Q : Type u) (Γ : Type v) where
  /-- Current internal control state $q \in Q$. -/
  control : Q
  /-- Two-way infinite tape contents $\tau : \mathbb{Z} \to \Gamma$. -/
  tape : ℤ → Γ
  /-- Current read/write head cell index $h \in \mathbb{Z}$. -/
  head : ℤ

/-- Global Turing configuration update
$\Delta_\delta : Q \times \Gamma^{\mathbb{Z}} \times \mathbb{Z} \to
Q \times \Gamma^{\mathbb{Z}} \times \mathbb{Z}$ induced by a local transition rule
$\delta : Q \times \Gamma \to Q \times \Gamma \times \{L, R\}$. -/
def turingStep {Q : Type u} {Γ : Type v} (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) : TuringConfiguration Q Γ :=
  let step := δ (c.control, c.tape c.head)
  { control := step.1
    tape := fun k ↦ if k = c.head then step.2.1 else c.tape k
    head := c.head + turingDirOffset step.2.2 }

lemma turingStep_def {Q : Type u} {Γ : Type v} (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) :
    turingStep δ c =
      { control := (δ (c.control, c.tape c.head)).1
        tape := fun k ↦ if k = c.head then (δ (c.control, c.tape c.head)).2.1 else c.tape k
        head := c.head + turingDirOffset (δ (c.control, c.tape c.head)).2.2 } := rfl

@[simp, grind =]
lemma turingStep_head {Q : Type u} {Γ : Type v} (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) :
    (turingStep δ c).head = c.head + turingDirOffset (δ (c.control, c.tape c.head)).2.2 := rfl

@[simp, grind =]
lemma turingStep_tape_of_ne {Q : Type u} {Γ : Type v} (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) {k : ℤ} (hk : k ≠ c.head) :
    (turingStep δ c).tape k = c.tape k := by
  simp [turingStep, hk]

end Papers.arxiv_2607_23902
