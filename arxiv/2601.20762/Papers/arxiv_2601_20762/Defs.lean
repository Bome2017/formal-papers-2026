module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for the Zero-Range Born-Oppenheimer Efimov Model

Core mathematical definitions and structural properties from Section 1 of G. Basti, D. Ferretti,
and A. Teta, *A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation*
(`arXiv:2601.20762v1`):

1. **Particle masses and Jacobi coordinates**: `MassParams`, reduced masses `reducedMassY`
   ($\mu = M$) and `reducedMassX` ($\nu = \frac{4Mm}{2M+m}$), center-of-mass and relative Jacobi
   coordinates `jacobiCM`, `jacobiY`, `jacobiX`, bosonic exchange symmetries, and coincidence
   hyperplanes `coincidencePlanePlus`, `coincidencePlaneMinus`.
2. **Bosonic symmetry Hilbert space**: `bosonicL2` ($L^2_s(\mathbb{R}^6)$) as a complex submodule
   of $L^2(\mathbb{R}^3 \times \mathbb{R}^3; \mathbb{C})$.
3. **Three-body regularizer and fast Hamiltonian**: `ThreeBodyCutoff` ($\theta$), Yukawa Green's
   function `yukawaGreen3D` ($G^\lambda$), domain `fastHamiltonianDomain` ($D(h(\vec{y}))$),
   boundary condition `SatisfiesFastBoundaryCond`, and negative eigenpair predicate
   `IsFastNegativeEigenpair`.
4. **Born-Oppenheimer effective potential and slow Hamiltonian**: `boEffectivePotential`
   ($\mathcal{E}(r)$), Efimov exponent `efimovExponent` ($\beta$), Gamma phase `efimovGammaPhase`
   ($\vartheta_\beta$), the three-dimensional Hamiltonian eigenpair `IsSlowHamiltonianEigenpair`,
   and the radial $s$-wave eigenvalue problems `IsSWaveEigenpair` and `IsRadialSWaveEigenpair`.

## Main declarations

* `Vec3`, `Config6`, `L2R3`, `H2R3`, `L2R6`: canonical Euclidean, Lebesgue, and Sobolev spaces.
* `MassParams`, `MassParams.reducedMassY`, `MassParams.reducedMassX`, `MassParams.jacobiCM`,
  `jacobiY`, `jacobiX`, `coincidencePlanePlus`, `coincidencePlaneMinus`.
* `bosonicL2`: the bosonic exchange-symmetric subspace $L^2_s(\mathbb{R}^6)$.
* `ThreeBodyCutoff`: smooth compactly supported three-body regularizing cutoff $\theta$.
* `yukawaGreen3D`, `fastHamiltonianDomain`, `SatisfiesFastBoundaryCond`, `IsFastNegativeEigenpair`.
* `boEffectivePotential`, `efimovExponent`, `efimovGammaPhase`, `IsSlowHamiltonianEigenpair`,
  `IsSWaveEigenpair`, `IsRadialSWaveEigenpair`.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`, Section 1):
  - Lines 416–421: `MassParams.jacobiCM`, `jacobiY`, `jacobiX`.
  - `\label{L2}` (line 427): `bosonicL2`.
  - Eq. (1.5) (line 438): `MassParams.reducedMassY`, `MassParams.reducedMassX`.
  - Eq. (1.7) (line 451): `coincidencePlanePlus`, `coincidencePlaneMinus`.
  - `\label{BC}` (lines 460–468): `ThreeBodyCutoff`.
  - `\label{bc}`, `\label{bc1}` (lines 517–525): `SatisfiesFastBoundaryCond`.
  - `\label{aule}` (line 547): `boEffectivePotential`.
  - `\label{lege}` (lines 560–563): `efimovExponent`.
  - `\label{eq:dom_fast}`, `\label{eq:act_fast}` (lines 620–629): `yukawaGreen3D`,
    `fastHamiltonianDomain`, `IsFastNegativeEigenpair`.
  - `\label{hslow}` (lines 502, 727),
    `\label{eq:entireProblem}` (lines 742–758): `IsSlowHamiltonianEigenpair`, `IsSWaveEigenpair`,
    `IsRadialSWaveEigenpair`, `efimovGammaPhase`.

## Formalization notes

* `ThreeBodyCutoff` encodes solely the regularity, normalization, and support conditions stated
  in lines 467–468 of the paper ($\theta \in C^\infty$, $\theta(0) = 1$, $\theta(r) = 0$ for
  $r \ge r_0 > 0$). The sub-unit condition $\theta(\|\vec{y}\|) < 1$ needed for Theorem 1.1(i) is
  isolated explicitly in `FastDynamics.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal InnerProductSpace Laplacian Real
  SchwartzMap Topology ZeroAtInfty

namespace Papers.arxiv_2601_20762

/-! ### Canonical Euclidean, Lebesgue, and Sobolev Spaces -/

/-- Three-dimensional Euclidean position space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Relative center-of-mass configuration space
$\mathbb{R}^3 \times \mathbb{R}^3 \cong \mathbb{R}^6$ for the Jacobi coordinates
$(\vec{x}, \vec{y})$. -/
abbrev Config6 : Type := Vec3 × Vec3

/-- Complex Hilbert space $L^2(\mathbb{R}^3; \mathbb{C})$ for the fast one-body dynamics. -/
abbrev L2R3 : Type := Lp ℂ 2 (volume : Measure Vec3)

/-- Second-order complex Bessel-potential Sobolev space $H^2(\mathbb{R}^3; \mathbb{C})$. -/
abbrev H2R3 : Type := H^{2}(Vec3)

/-- Complex Hilbert space $L^2(\mathbb{R}^6; \mathbb{C})$ in center-of-mass Jacobi coordinates. -/
abbrev L2R6 : Type := Lp ℂ 2 ((volume : Measure Vec3).prod (volume : Measure Vec3))

/-! ### Particle Masses and Jacobi Coordinates -/

/-- Positive masses $M > 0$ of the two identical bosons and $m > 0$ of the third particle. -/
@[ext]
structure MassParams where
  /-- Mass $M > 0$ of each of the two identical scalar bosons. -/
  M : ℝ
  /-- Mass $m > 0$ of the third distinct spinless particle. -/
  m : ℝ
  /-- Strict positivity of the bosonic mass $M$. -/
  hM : 0 < M
  /-- Strict positivity of the third particle's mass $m$. -/
  hm : 0 < m

namespace MassParams

/-- Reduced mass parameter $\mu = M$ associated with the relative boson coordinate $\vec{y}$. -/
def reducedMassY (p : MassParams) : ℝ := p.M

/-- Unfolding formula for `MassParams.reducedMassY`. -/
theorem reducedMassY_def (p : MassParams) : p.reducedMassY = p.M := rfl

/-- Positivity of $\mu = M$. -/
theorem reducedMassY_pos (p : MassParams) : 0 < p.reducedMassY := p.hM

/-- Reduced mass parameter $\nu = \frac{4Mm}{2M + m}$ associated with the relative coordinate
$\vec{x}$ of the third particle with respect to the center of mass of the two bosons. -/
def reducedMassX (p : MassParams) : ℝ := 4 * p.M * p.m / (2 * p.M + p.m)

/-- Unfolding formula for `MassParams.reducedMassX`. -/
theorem reducedMassX_def (p : MassParams) :
    p.reducedMassX = 4 * p.M * p.m / (2 * p.M + p.m) := rfl

/-- Positivity of $\nu = \frac{4Mm}{2M + m}$. -/
theorem reducedMassX_pos (p : MassParams) : 0 < p.reducedMassX := by
  have hM := p.hM
  have hm := p.hm
  unfold reducedMassX
  positivity

/-- Mass ratio identity $\frac{\mu}{\nu} = \frac{2M + m}{4m}$. -/
theorem reducedMassY_div_reducedMassX (p : MassParams) :
    p.reducedMassY / p.reducedMassX = (2 * p.M + p.m) / (4 * p.m) := by
  have hM : p.M ≠ 0 := p.hM.ne'
  have hm : p.m ≠ 0 := p.hm.ne'
  have htot : 2 * p.M + p.m ≠ 0 := by linarith [p.hM, p.hm]
  simp only [reducedMassY_def, reducedMassX_def]
  field_simp

/-- Center-of-mass Jacobi coordinate $\vec{r}_{\mathrm{cm}} = \frac{M(\vec{x}_1 + \vec{x}_2) +
m\vec{x}_3}{2M + m}$. -/
def jacobiCM (p : MassParams) (x₁ x₂ x₃ : Vec3) : Vec3 :=
  (2 * p.M + p.m)⁻¹ • (p.M • (x₁ + x₂) + p.m • x₃)

/-- Boson exchange symmetry $\vec{x}_1 \leftrightarrow \vec{x}_2$ leaves the center of mass
$\vec{r}_{\mathrm{cm}}$ invariant. -/
theorem jacobiCM_swap (p : MassParams) (x₁ x₂ x₃ : Vec3) :
    p.jacobiCM x₂ x₁ x₃ = p.jacobiCM x₁ x₂ x₃ := by
  simp only [jacobiCM, add_comm x₂ x₁]

end MassParams

/-- Relative Jacobi coordinate $\vec{y} = \vec{x}_1 - \vec{x}_2$ between the two identical
bosons. -/
def jacobiY (x₁ x₂ : Vec3) : Vec3 := x₁ - x₂

/-- Exchanging the two bosons negates $\vec{y}$. -/
theorem jacobiY_swap (x₁ x₂ : Vec3) : jacobiY x₂ x₁ = -jacobiY x₁ x₂ := by
  simp [jacobiY]

/-- Relative Jacobi coordinate $\vec{x} = \vec{x}_3 - \frac{\vec{x}_1 + \vec{x}_2}{2}$ of the
third particle relative to the midpoint of the two bosons. -/
def jacobiX (x₁ x₂ x₃ : Vec3) : Vec3 := x₃ - (1 / 2 : ℝ) • (x₁ + x₂)

/-- Exchanging the two bosons leaves $\vec{x}$ invariant. -/
theorem jacobiX_swap (x₁ x₂ x₃ : Vec3) : jacobiX x₂ x₁ x₃ = jacobiX x₁ x₂ x₃ := by
  simp [jacobiX, add_comm x₂ x₁]

/-- Coincidence hyperplane $\pi_+ = \{(\vec{x}, \vec{y}) \in \mathbb{R}^6 \mid
\vec{x} = \vec{y}/2\}$ corresponding to $\vec{x}_3 = \vec{x}_1$. -/
def coincidencePlanePlus : Set Config6 := {q | q.1 = (1 / 2 : ℝ) • q.2}

/-- Coincidence hyperplane $\pi_- = \{(\vec{x}, \vec{y}) \in \mathbb{R}^6 \mid
\vec{x} = -\vec{y}/2\}$ corresponding to $\vec{x}_3 = \vec{x}_2$. -/
def coincidencePlaneMinus : Set Config6 := {q | q.1 = -(1 / 2 : ℝ) • q.2}

/-- In Jacobi coordinates, $\vec{x}_3 = \vec{x}_1$ holds if and only if
$(\vec{x}, \vec{y}) \in \pi_+$. -/
theorem mem_coincidencePlanePlus_iff (x₁ x₂ x₃ : Vec3) :
    (jacobiX x₁ x₂ x₃, jacobiY x₁ x₂) ∈ coincidencePlanePlus ↔ x₃ = x₁ := by
  simp only [coincidencePlanePlus, mem_ofPred_eq, jacobiX, jacobiY]
  constructor
  · intro h
    have h1 : x₃ = (1 / 2 : ℝ) • (x₁ - x₂) + (1 / 2 : ℝ) • (x₁ + x₂) := sub_eq_iff_eq_add.mp h
    rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ x₁, smul_smul] at h1
    simpa using h1
  · rintro rfl
    module

/-- In Jacobi coordinates, $\vec{x}_3 = \vec{x}_2$ holds if and only if
$(\vec{x}, \vec{y}) \in \pi_-$. -/
theorem mem_coincidencePlaneMinus_iff (x₁ x₂ x₃ : Vec3) :
    (jacobiX x₁ x₂ x₃, jacobiY x₁ x₂) ∈ coincidencePlaneMinus ↔ x₃ = x₂ := by
  simp only [coincidencePlaneMinus, mem_ofPred_eq, jacobiX, jacobiY]
  constructor
  · intro h
    have h1 : x₃ = -(1 / 2 : ℝ) • (x₁ - x₂) + (1 / 2 : ℝ) • (x₁ + x₂) := sub_eq_iff_eq_add.mp h
    have h2 : -(1 / 2 : ℝ) • (x₁ - x₂) = (1 / 2 : ℝ) • (x₂ - x₁) := by
      rw [neg_smul, ← smul_neg, neg_sub]
    rw [h2, ← smul_add] at h1
    have hsum : x₂ - x₁ + (x₁ + x₂) = (2 : ℝ) • x₂ := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul] at h1
    simpa using h1
  · rintro rfl
    module

/-! ### Bosonic Symmetry Hilbert Space $L^2_s(\mathbb{R}^6)$ -/

private def reflectY : Config6 ≃ᵐ Config6 :=
  (MeasurableEquiv.refl Vec3).prodCongr (MeasurableEquiv.neg Vec3)

private lemma measurePreserving_reflectY :
    MeasurePreserving reflectY ((volume : Measure Vec3).prod volume)
      ((volume : Measure Vec3).prod volume) :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

/-- The bosonic symmetry Hilbert subspace
$L^2_s(\mathbb{R}^6) = \{\psi \in L^2(\mathbb{R}^6) \mid \psi(\vec{x}, \vec{y}) =
\psi(\vec{x}, -\vec{y})\}$ encoding exchange symmetry of the two identical bosons. -/
def bosonicL2 : Submodule ℂ L2R6 where
  carrier := {ψ : L2R6 |
    (fun q : Config6 ↦ ψ q) =ᵐ[(volume : Measure Vec3).prod volume] fun q ↦ ψ (q.1, -q.2)}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure Vec3).prod volume)] with q _
    simp
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    have hadd := Lp.coeFn_add ψ₁ ψ₂
    have hadd_neg := measurePreserving_reflectY.quasiMeasurePreserving.ae_eq_comp hadd
    filter_upwards [h₁, h₂, hadd, hadd_neg] with q hq₁ hq₂ hq_add hq_neg
    change (ψ₁ + ψ₂) q = (ψ₁ + ψ₂) (q.1, -q.2)
    have hq_neg' : (ψ₁ + ψ₂) (q.1, -q.2) = ψ₁ (q.1, -q.2) + ψ₂ (q.1, -q.2) := hq_neg
    rw [hq_add, Pi.add_apply, hq_neg', hq₁, hq₂]
  smul_mem' c {ψ} h := by
    have hsmul := Lp.coeFn_smul c ψ
    have hsmul_neg := measurePreserving_reflectY.quasiMeasurePreserving.ae_eq_comp hsmul
    filter_upwards [h, hsmul, hsmul_neg] with q hq hq_smul hq_neg
    change (c • ψ) q = (c • ψ) (q.1, -q.2)
    have hq_neg' : (c • ψ) (q.1, -q.2) = c * ψ (q.1, -q.2) := hq_neg
    rw [hq_smul, Pi.smul_apply, smul_eq_mul, hq_neg', hq]

/-- Characterization of membership in `bosonicL2`. -/
@[simp]
theorem mem_bosonicL2_iff {ψ : L2R6} :
    ψ ∈ bosonicL2 ↔
      (fun q : Config6 ↦ ψ q) =ᵐ[(volume : Measure Vec3).prod volume] fun q ↦ ψ (q.1, -q.2) :=
  Iff.rfl

/-! ### Three-Body Regularizing Cutoff and Fast One-Body Hamiltonian -/

/-- Smooth compactly supported three-body regularizing function $\theta : \mathbb{R} \to \mathbb{R}$
satisfying $\theta(0) = 1$ and $\theta(r) = 0$ for all $r \ge r_0 > 0$
(Eq. `\eqref{BC}`, lines 467–468). -/
structure ThreeBodyCutoff where
  /-- The radial regularizing profile $\theta(r)$. -/
  θ : ℝ → ℝ
  /-- Short-range cutoff radius $r_0 > 0$. -/
  r₀ : ℝ
  /-- Strict positivity of the cutoff radius $r_0$. -/
  hr₀ : 0 < r₀
  /-- Smoothness ($C^\infty$) of $\theta$. -/
  smooth : ContDiff ℝ ∞ θ
  /-- Normalization $\theta(0) = 1$ eliminating the triple-coincidence divergence. -/
  at_zero : θ 0 = 1
  /-- Compact support condition $\theta(r) = 0$ for $r \ge r_0$. -/
  support_bound : ∀ r : ℝ, r₀ ≤ r → θ r = 0

/-- Three-dimensional Yukawa Green's function
$G^\lambda(\vec{x}) = \frac{e^{-\sqrt{\lambda \nu} \|\vec{x}\|}}{\|\vec{x}\|}$
solving $(-\frac{1}{\nu}\Delta + \lambda) G^\lambda = \frac{4\pi}{\nu}\delta_{\vec{0}}$ for
$\lambda > 0$, $\nu > 0$. -/
def yukawaGreen3D (ν lam : ℝ) (x : Vec3) : ℂ :=
  ((Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖ : ℝ) : ℂ)

/-- Unfolding formula for `yukawaGreen3D`. -/
theorem yukawaGreen3D_def (ν lam : ℝ) (x : Vec3) :
    yukawaGreen3D ν lam x = ((Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖ : ℝ) : ℂ) := rfl

/-- Asymptotic point-interaction boundary condition `(c-2)` at $\pm \vec{y}/2$ for fixed
$\vec{y} \neq \vec{0}$ (Eqs. `\eqref{bc}`–`\eqref{bc1}`). -/
def SatisfiesFastBoundaryCond (c : ThreeBodyCutoff) (y : Vec3) (q : ℂ) (u : Vec3 → ℂ) : Prop :=
  Tendsto (fun x : Vec3 ↦
      u x - q * ((‖x - (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ) -
        ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q)
    (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 0) ∧
  Tendsto (fun x : Vec3 ↦
      u x - q * ((‖x + (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ) -
        ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q)
    (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝 0)

/-- Predicate stating that `u : L2R3` lies in the domain $D(h(\vec{y}))$ at spectral parameter
$\lambda > 0$ with charge $q \in \mathbb{C}$ and regular part $w^\lambda \in H^2(\mathbb{R}^3)$
satisfying the boundary condition $w^\lambda(\pm \vec{y}/2) = q\big(\frac{\theta(\|\vec{y}\|)}
{\|\vec{y}\|} + \sqrt{\lambda\nu} - G^\lambda(\vec{y})\big)$. -/
def IsFastDomainDecomp (ν : ℝ) (c : ThreeBodyCutoff) (y : Vec3) (lam : ℝ)
    (u : L2R3) (q : ℂ) (w : H2R3) (wCont : C₀(Vec3, ℂ)) : Prop :=
  (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) w : Vec3 → ℂ) =ᵐ[volume] wCont ∧
  (u : Vec3 → ℂ) =ᵐ[volume] (fun x : Vec3 ↦
    wCont x + q * yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
      q * yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) ∧
  wCont ((1 / 2 : ℝ) • y) =
    q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (lam * ν) : ℝ) : ℂ) - yukawaGreen3D ν lam y) ∧
  wCont (-(1 / 2 : ℝ) • y) =
    q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (lam * ν) : ℝ) : ℂ) - yukawaGreen3D ν lam y)

/-- Domain $D(h(\vec{y})) \subseteq L^2(\mathbb{R}^3)$ of the fast one-body Hamiltonian for
$\nu > 0$, cutoff $c$, and $\vec{y} \neq \vec{0}$ (evaluated at $\lambda = 1$). -/
def fastHamiltonianDomain (ν : ℝ) (c : ThreeBodyCutoff) (y : Vec3) : Set L2R3 :=
  {u : L2R3 | ∃ (q : ℂ) (w : H2R3) (wCont : C₀(Vec3, ℂ)),
    IsFastDomainDecomp ν c y 1 u q w wCont}

/-- Free one-body kinetic operator $(h_0 + \lambda)w = (-\frac{1}{\nu}\Delta + \lambda)w$
in $L^2(\mathbb{R}^3)$ for $w \in H^2(\mathbb{R}^3)$. -/
def freeFastShiftedL2 (ν lam : ℝ) (w : H2R3) : 𝓢'(Vec3, ℂ) :=
  (-((ν : ℂ)⁻¹)) • (Δ (w : 𝓢'(Vec3, ℂ))) + (lam : ℂ) • (w : 𝓢'(Vec3, ℂ))

/-- Eigenvalue condition $(h(\vec{y}) - E) u = 0$ at negative energy $E = -\lambda < 0$
($\lambda > 0$) via $(h(\vec{y}) + \lambda) u = (h_0 + \lambda) w^\lambda = 0$. -/
def IsFastNegativeEigenpair (ν : ℝ) (c : ThreeBodyCutoff) (y : Vec3) (E : ℝ) (u : L2R3) : Prop :=
  E < 0 ∧ u ≠ 0 ∧ ∃ (q : ℂ) (w : H2R3) (wCont : C₀(Vec3, ℂ)),
    IsFastDomainDecomp ν c y (-E) u q w wCont ∧ freeFastShiftedL2 ν (-E) w = 0

/-! ### Born-Oppenheimer Effective Potential, Efimov Exponent, and Slow Problem -/

/-- Born-Oppenheimer effective potential
$\mathcal{E}(r) = -\frac{\big(W(e^{\theta(r)}) - \theta(r)\big)^2}{\nu r^2}$ for $r > 0$,
extended continuously to $r = 0$ by $-\frac{\theta'(0)^2}{4\nu}$. -/
def boEffectivePotential (ν : ℝ) (c : ThreeBodyCutoff) (r : ℝ) : ℝ :=
  if r = 0 then -(deriv c.θ 0) ^ 2 / (4 * ν)
  else -((Real.lambertW (Real.exp (c.θ r)) - c.θ r) ^ 2) / (ν * r ^ 2)

/-- Unfolding formula for `boEffectivePotential` at $r \neq 0$. -/
theorem boEffectivePotential_of_ne_zero (ν : ℝ) (c : ThreeBodyCutoff) {r : ℝ} (hr : r ≠ 0) :
    boEffectivePotential ν c r =
      -((Real.lambertW (Real.exp (c.θ r)) - c.θ r) ^ 2) / (ν * r ^ 2) := by
  simp [boEffectivePotential, hr]

/-- Unfolding formula for `boEffectivePotential` at $r = 0$. -/
theorem boEffectivePotential_zero (ν : ℝ) (c : ThreeBodyCutoff) :
    boEffectivePotential ν c 0 = -(deriv c.θ 0) ^ 2 / (4 * ν) := by
  simp [boEffectivePotential]

/-- Efimov mass-ratio condition $\frac{\mu}{\nu} W(1)^2 > \frac{1}{4}$ guaranteeing a real
positive Efimov scaling exponent $\beta > 0$. -/
def IsEfimovMassRegime (p : MassParams) : Prop :=
  1 / 4 < p.reducedMassY / p.reducedMassX * (Real.lambertW 1) ^ 2

/-- Universal Efimov scaling exponent $\beta = \sqrt{\frac{\mu}{\nu} W(1)^2 - \frac{1}{4}}$. -/
def efimovExponent (p : MassParams) : ℝ :=
  Real.sqrt (p.reducedMassY / p.reducedMassX * (Real.lambertW 1) ^ 2 - 1 / 4)

/-- Unfolding formula for `efimovExponent`. -/
theorem efimovExponent_def (p : MassParams) :
    efimovExponent p =
      Real.sqrt (p.reducedMassY / p.reducedMassX * (Real.lambertW 1) ^ 2 - 1 / 4) := rfl

/-- Positivity of $\beta$ in the Efimov mass regime. -/
theorem efimovExponent_pos {p : MassParams} (hp : IsEfimovMassRegime p) :
    0 < efimovExponent p :=
  Real.sqrt_pos.mpr (sub_pos.mpr hp)

/-- Gamma phase parameter $\vartheta_\beta = \arg \Gamma(1 + i \beta) \in (-\pi, \pi]$. -/
def efimovGammaPhase (β : ℝ) : ℝ :=
  (Complex.Gamma (1 + (β : ℂ) * Complex.I)).arg

/-- Unfolding formula for `efimovGammaPhase`. -/
theorem efimovGammaPhase_def (β : ℝ) :
    efimovGammaPhase β = (Complex.Gamma (1 + (β : ℂ) * Complex.I)).arg := rfl

/-- Range bound $\vartheta_\beta \in (-\pi, \pi]$. -/
theorem efimovGammaPhase_mem_Ioc (β : ℝ) : efimovGammaPhase β ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- The open half-line $\mathbb{R}_+ = (0, \infty)$ as an open set in $\mathbb{R}$. -/
def halfLineOpens : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Three-dimensional Born–Oppenheimer slow Hamiltonian eigenvalue problem
$\big(-\frac{1}{\mu}\Delta + \mathcal{E}(|\cdot|)\big) \psi = E_{\mathrm{BO}} \psi$
for a nonzero function $\psi \in H^2(\mathbb{R}^3)$ with $E_{\mathrm{BO}} < 0$
(Eq. `\eqref{hslow}`, line 727). -/
def IsSlowHamiltonianEigenpair (p : MassParams) (c : ThreeBodyCutoff) (E_BO : ℝ)
    (ψ : H2R3) : Prop :=
  E_BO < 0 ∧
  ψ ≠ 0 ∧
  ∃ fLap : Lp ℂ 2 (volume : Measure Vec3),
    (fLap : 𝓢'(Vec3, ℂ)) = Δ (ψ : 𝓢'(Vec3, ℂ)) ∧
    ∀ᵐ y : Vec3 ∂volume,
      -(p.reducedMassY : ℂ)⁻¹ * fLap y +
        (boEffectivePotential p.reducedMassX c ‖y‖ : ℂ) *
          (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) y =
      (E_BO : ℂ) *
        (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) y

/-- Radial $s$-wave eigenvalue problem on $\mathbb{R}_+ = (0, \infty)$:
$-\zeta''(r) - \frac{2}{r}\zeta'(r) + \mu \mathcal{E}(r) \zeta(r) = \mu E_{\mathrm{BO}} \zeta(r)$
with $\min \mathcal{E} \le E_{\mathrm{BO}} < 0$ and nonzero radial mode
$r \zeta(r) \in H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$
(Eq. `\eqref{eq:sWaveEigenvalueProblem}`, lines 742–747). -/
def IsSWaveEigenpair (p : MassParams) (c : ThreeBodyCutoff) (E_BO : ℝ)
    (ζ : ℝ → ℝ) (uSob : TauCeti.Wkp volume halfLineOpens 2 2) : Prop :=
  sInf (boEffectivePotential p.reducedMassX c '' Ici 0) ≤ E_BO ∧
  E_BO < 0 ∧
  uSob ≠ 0 ∧
  (∃ r ∈ Ioi (0 : ℝ), ζ r ≠ 0) ∧
  (TauCeti.Wkp.value 2 uSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] (fun r ↦ r * ζ r) ∧
  TauCeti.Wkp.lowerOrder 1 uSob ∈ TauCeti.w1p0Submodule volume halfLineOpens 2 ∧
  ContDiffOn ℝ 2 ζ (Ioi 0) ∧
  (∀ r ∈ Ioi (0 : ℝ),
    -deriv (deriv ζ) r - (2 / r) * deriv ζ r +
      p.reducedMassY * boEffectivePotential p.reducedMassX c r * ζ r =
      p.reducedMassY * E_BO * ζ r)

/-- Reduced radial eigenvalue problem on $\mathbb{R}_+ = (0, \infty)$ for $u(r) = r \zeta(r)$ with
$\lambda = \sqrt{-\mu E_{\mathrm{BO}}} > 0$:
$u''(r) - (\mu \mathcal{E}(r) + \lambda^2) u(r) = 0$ and nonzero
$u \in H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$
(Eq. `\eqref{eq:entireProblem}`, lines 753–758). -/
def IsRadialSWaveEigenpair (p : MassParams) (c : ThreeBodyCutoff) (lam : ℝ)
    (u : ℝ → ℝ) (uSob : TauCeti.Wkp volume halfLineOpens 2 2) : Prop :=
  0 < lam ∧
  uSob ≠ 0 ∧
  (∃ r ∈ Ioi (0 : ℝ), u r ≠ 0) ∧
  u 0 = 0 ∧
  (TauCeti.Wkp.value 2 uSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u ∧
  TauCeti.Wkp.lowerOrder 1 uSob ∈ TauCeti.w1p0Submodule volume halfLineOpens 2 ∧
  ContDiff ℝ 1 u ∧
  ContDiffOn ℝ 2 u (Ioi 0) ∧
  (∀ r ∈ Ioi (0 : ℝ),
    deriv (deriv u) r - (p.reducedMassY * boEffectivePotential p.reducedMassX c r + lam ^ 2) * u r =
      0)

end Papers.arxiv_2601_20762

end
