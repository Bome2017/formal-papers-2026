module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhyun Jeong, Sangmok Shin, Seungnyun
   Kim, Jiao Wu, Byonghyo Shim, "Large Multimodal Model-Based Environment-Aware Mobility
   Management", arXiv:2607.09795 (v1), https://arxiv.org/abs/2607.09795. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Downlink UDN MISO-OFDM Channel Model

This module formalizes the downlink millimeter-wave MISO-OFDM ultra-dense network (UDN)
channel model, uniform planar array (UPA) steering vectors, subcarrier phase vectors,
frequency-domain channel matrices, and planar reflector image-source propagation geometry.

## Main declarations

* `Papers.arxiv_2607_09795.subcarrierFreq`: frequency $f_s$ of the $s$-th OFDM subcarrier.
* `Papers.arxiv_2607_09795.channelCapacity`: instantaneous MISO-OFDM capacity $R(m)$.
* `Papers.arxiv_2607_09795.upaSteeringVec`: UPA steering vector $\mathbf{a}(\theta, \phi)$.
* `Papers.arxiv_2607_09795.subcarrierPhaseVec`: OFDM phase vector $\mathbf{b}(\tau)$.
* `Papers.arxiv_2607_09795.channelVec`: multipath channel vector $\mathbf{h}_m[s]$ with
  per-subcarrier large-scale fading coefficients $\beta_{m,l}[s]$.
* `Papers.arxiv_2607_09795.channelMatrix`: frequency-domain channel matrix $\mathbf{H}_m$.
* `Papers.arxiv_2607_09795.PlanarReflector`: planar reflection surface with unit normal and
  material parameters.
* `Papers.arxiv_2607_09795.reflectionDelay`, `incidenceAngle`, `fresnelCoeff`,
  `fresnelReflectance`, `pathGain`: multipath delay, incidence angle, Fresnel reflection
  amplitude and magnitude, and path gain.
* `Papers.arxiv_2607_09795.upaSteeringVec_norm_sq`:
  $\Vert\mathbf{a}(\theta, \phi)\Vert_2^2 = N_x N_y$.
* `Papers.arxiv_2607_09795.mirrorImagePoint_dist_sq`, `incidenceCosRatio_mem_Icc`,
  `cos_incidenceAngle`, `epsilon_sub_sin_sq_nonneg`: image-point distance identity and
  Cauchy–Schwarz domain guarantees for `incidenceAngle` and `fresnelCoeff`.

## Source correspondence

* `Technical-Inputs/Section-II.tex`:
  - Subcarrier frequencies $f_s = f_c + (s - S/2)(B/S)$.
  - Instantaneous capacity `\label{capacity}`.
  - Geometric multipath channel vector `\label{channel}` and UPA steering vector.
  - Large-scale fading coefficient `\label{pathgain}` and planar reflector parameters
    `\label{tau}`, `\label{Gamma}`.
  - Frequency-domain channel matrix `\label{channel_parameter}`.

## Formalization Notes

* In `\label{tau}`, the paper writes $\gamma_{m,l} - b_{m,l}$ where
  $\gamma_{m,l} = \mathbf{n}_{m,l}^{\mathrm{T}}\mathbf{p}_{\mathrm{ue}} - b_{m,l}$ already
  subtracts $b_{m,l}$; `reflectionDelay` uses the true image-point offset $\gamma_{m,l}$, while
  `reflectionDelayPaperLiteral` records the paper's literal formula for comparison.
* In `\label{Gamma}`, the denominator writes $\cos\psi_{m,l} - \sqrt{\epsilon + \sin^2\psi_{m,l}}$
  instead of $\cos\psi_{m,l} + \sqrt{\epsilon - \sin^2\psi_{m,l}}$, and because the signed TE
  Fresnel reflection amplitude is negative for $\epsilon > 1$, `fresnelReflectance` takes its
  nonnegative magnitude $\lvert\Gamma_{m,l}\rvert$ so path gains $\beta_{m,l}[s]$ remain
  nonnegative.
-/

public section

namespace Papers.arxiv_2607_09795

open scoped ComplexConjugate Matrix

/-- Center frequency $f_s = f_c + ((s + 1) - S / 2)\frac{B}{S}$ of the $s$-th OFDM subcarrier
(0-indexed `s : Fin S` corresponding to 1-indexed subcarrier $s + 1 \in \{1, \dots, S\}$). -/
noncomputable def subcarrierFreq (fc B : ℝ) (S : ℕ) (s : Fin S) : ℝ :=
  fc + (((s.1 + 1 : ℝ) - (S : ℝ) / 2) * (B / (S : ℝ)))

theorem subcarrierFreq_def (fc B : ℝ) (S : ℕ) (s : Fin S) :
    subcarrierFreq fc B S s = fc + (((s.1 + 1 : ℝ) - (S : ℝ) / 2) * (B / (S : ℝ))) := by rfl

/-- Instantaneous MISO-OFDM downlink channel capacity
$R(m) = B \sum_{s=1}^S \log_2\bigl(1 + \frac{P_{\mathrm{t}}}{N \sigma_{\mathrm{n}}^2}
\Vert \mathbf{h}_m[s] \Vert_2^2\bigr)$ under equal power allocation. -/
noncomputable def channelCapacity (B Pt σnSq : ℝ) (N S : ℕ)
    (h : Fin S → EuclideanSpace ℂ (Fin N)) : ℝ :=
  B * ∑ s : Fin S, Real.logb 2 (1 + Pt / ((N : ℝ) * σnSq) * ‖h s‖ ^ 2)

theorem channelCapacity_def (B Pt σnSq : ℝ) (N S : ℕ)
    (h : Fin S → EuclideanSpace ℂ (Fin N)) :
    channelCapacity B Pt σnSq N S h =
      B * ∑ s : Fin S, Real.logb 2 (1 + Pt / ((N : ℝ) * σnSq) * ‖h s‖ ^ 2) := by rfl

/-- Uniform linear array (ULA) steering vector of length $M$ with phase increment $\omega$. -/
noncomputable def ulaSteeringVec (ω : ℝ) (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun i ↦ Complex.exp (Complex.I * ((ω * (i.1 : ℝ) : ℝ) : ℂ))

@[simp]
theorem ulaSteeringVec_apply (ω : ℝ) (M : ℕ) (i : Fin M) :
    ulaSteeringVec ω M i = Complex.exp (Complex.I * ((ω * (i.1 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Uniform planar array (UPA) steering vector $\mathbf{a}(\theta, \phi) \in
\mathbb{C}^{N_x \times N_y}$ for azimuth AoD $\theta$, zenith AoD $\phi$, spacing $d$,
and wavelength $\lambda$. -/
noncomputable def upaSteeringVec (d lam θ φ : ℝ) (Nx Ny : ℕ) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  (WithLp.equiv 2 (Fin Nx × Fin Ny → ℂ)).symm fun ij ↦
    Complex.exp (Complex.I * ((2 * Real.pi * d / lam *
      ((ij.1.1 : ℝ) * Real.cos θ * Real.sin φ +
        (ij.2.1 : ℝ) * Real.sin θ * Real.sin φ) : ℝ) : ℂ))

@[simp]
theorem upaSteeringVec_apply (d lam θ φ : ℝ) (Nx Ny : ℕ) (ij : Fin Nx × Fin Ny) :
    upaSteeringVec d lam θ φ Nx Ny ij =
      Complex.exp (Complex.I * ((2 * Real.pi * d / lam *
        ((ij.1.1 : ℝ) * Real.cos θ * Real.sin φ +
          (ij.2.1 : ℝ) * Real.sin θ * Real.sin φ) : ℝ) : ℂ)) := by rfl

/-- The UPA steering vector factors as the Kronecker product of the horizontal and vertical ULA
steering vectors. -/
theorem upaSteeringVec_eq_kronecker (d lam θ φ : ℝ) (Nx Ny : ℕ) (ij : Fin Nx × Fin Ny) :
    upaSteeringVec d lam θ φ Nx Ny ij =
      (ulaSteeringVec (2 * Real.pi * d / lam * Real.cos θ * Real.sin φ) Nx ij.1) *
      (ulaSteeringVec (2 * Real.pi * d / lam * Real.sin θ * Real.sin φ) Ny ij.2) := by
  simp only [upaSteeringVec_apply, ulaSteeringVec_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- OFDM subcarrier phase shift vector $\mathbf{b}(\tau) \in \mathbb{C}^S$ with entries
$[\mathbf{b}(\tau)]_s = e^{-j 2\pi f_s \tau}$. -/
noncomputable def subcarrierPhaseVec (fc B τ : ℝ) (S : ℕ) : EuclideanSpace ℂ (Fin S) :=
  (WithLp.equiv 2 (Fin S → ℂ)).symm fun s ↦
    Complex.exp (Complex.I * ((-(2 * Real.pi * subcarrierFreq fc B S s * τ) : ℝ) : ℂ))

@[simp]
theorem subcarrierPhaseVec_apply (fc B τ : ℝ) (S : ℕ) (s : Fin S) :
    subcarrierPhaseVec fc B τ S s =
      Complex.exp (Complex.I * ((-(2 * Real.pi * subcarrierFreq fc B S s * τ) : ℝ) : ℂ)) := by rfl

/-- Geometric parameters $\mathcal{G}_{m,l}$ of a propagation path between an SBS and a UE across
$S$ OFDM subcarriers: per-subcarrier large-scale fading $\beta_{m,l}[s]$, small-scale fading
$\alpha_{m,l} \in \mathbb{C}$, delay $\tau_{m,l}$, azimuth AoD $\theta_{m,l}$, and zenith AoD
$\phi_{m,l}$. -/
@[ext]
structure GeometricPath (S : ℕ) where
  /-- Per-subcarrier large-scale fading coefficient $\beta_{m,l}[s]$. -/
  β : Fin S → ℝ
  /-- Small-scale fading coefficient $\alpha_{m,l}$. -/
  α : ℂ
  /-- Propagation time delay $\tau_{m,l}$. -/
  τ : ℝ
  /-- Azimuth angle of departure $\theta_{m,l}$. -/
  θ : ℝ
  /-- Zenith angle of departure $\phi_{m,l}$. -/
  φ : ℝ

/-- Downlink channel vector $\mathbf{h}_m[s] \in \mathbb{C}^{N_x \times N_y}$ at subcarrier $s$
formed by summing $L$ multipath components ($l = 0$ LoS and $l \ge 1$ NLoS). -/
noncomputable def channelVec (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (paths : Fin L → GeometricPath S) (s : Fin S) : EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  ∑ l : Fin L,
    ((Real.sqrt ((paths l).β s) : ℂ) * (paths l).α *
      subcarrierPhaseVec fc B (paths l).τ S s) •
        upaSteeringVec d lam (paths l).θ (paths l).φ Nx Ny

theorem channelVec_def (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (paths : Fin L → GeometricPath S) (s : Fin S) :
    channelVec fc B d lam Nx Ny S L paths s =
      ∑ l : Fin L,
        ((Real.sqrt ((paths l).β s) : ℂ) * (paths l).α *
          subcarrierPhaseVec fc B (paths l).τ S s) •
            upaSteeringVec d lam (paths l).θ (paths l).φ Nx Ny := by rfl

/-- Multipath component matrix $\mathbf{P}(\mathcal{G}_{m,l}) \in
\mathbb{C}^{(N_x \times N_y) \times S}$ with $(i, s)$-entry $\sqrt{\beta_{m,l}[s]} \alpha_{m,l}
[\mathbf{a}(\theta_{m,l}, \phi_{m,l})]_i [\mathbf{b}(\tau_{m,l})]_s$. -/
noncomputable def pathComponentMatrix (fc B d lam : ℝ) (Nx Ny S : ℕ) (g : GeometricPath S) :
    Matrix (Fin Nx × Fin Ny) (Fin S) ℂ :=
  Matrix.of fun ij s ↦
    (Real.sqrt (g.β s) : ℂ) * g.α * upaSteeringVec d lam g.θ g.φ Nx Ny ij *
      subcarrierPhaseVec fc B g.τ S s

@[simp]
theorem pathComponentMatrix_apply (fc B d lam : ℝ) (Nx Ny S : ℕ) (g : GeometricPath S)
    (ij : Fin Nx × Fin Ny) (s : Fin S) :
    pathComponentMatrix fc B d lam Nx Ny S g ij s =
      (Real.sqrt (g.β s) : ℂ) * g.α * upaSteeringVec d lam g.θ g.φ Nx Ny ij *
        subcarrierPhaseVec fc B g.τ S s := by rfl

/-- Frequency-domain channel matrix $\mathbf{H}_m = \sum_{l=0}^{L-1} \mathbf{P}(\mathcal{G}_{m,l})
\in \mathbb{C}^{(N_x \times N_y) \times S}$. -/
noncomputable def channelMatrix (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (paths : Fin L → GeometricPath S) : Matrix (Fin Nx × Fin Ny) (Fin S) ℂ :=
  ∑ l : Fin L, pathComponentMatrix fc B d lam Nx Ny S (paths l)

theorem channelMatrix_def (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (paths : Fin L → GeometricPath S) :
    channelMatrix fc B d lam Nx Ny S L paths =
      ∑ l : Fin L, pathComponentMatrix fc B d lam Nx Ny S (paths l) := by rfl

/-- When large-scale fading $\beta_l$ is frequency-flat across the band, `pathComponentMatrix`
is the rank-one outer product $\sqrt{\beta_l}\alpha_l \mathbf{a}(\theta_l,\phi_l)
\mathbf{b}(\tau_l)^{\mathrm{T}}$. -/
theorem pathComponentMatrix_const_beta (fc B d lam β₀ : ℝ) (α : ℂ) (τ θ φ : ℝ)
    (Nx Ny S : ℕ) (ij : Fin Nx × Fin Ny) (s : Fin S) :
    pathComponentMatrix fc B d lam Nx Ny S ⟨fun _ ↦ β₀, α, τ, θ, φ⟩ ij s =
      ((Real.sqrt β₀ : ℂ) * α) *
        (upaSteeringVec d lam θ φ Nx Ny ij * subcarrierPhaseVec fc B τ S s) := by
  rw [pathComponentMatrix_apply]
  ring

/-- Each column $s$ of the frequency-domain channel matrix $\mathbf{H}_m$ matches the subcarrier
channel vector $\mathbf{h}_m[s]$. -/
theorem channelMatrix_col_eq_channelVec (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (paths : Fin L → GeometricPath S) (ij : Fin Nx × Fin Ny) (s : Fin S) :
    channelMatrix fc B d lam Nx Ny S L paths ij s =
      channelVec fc B d lam Nx Ny S L paths s ij := by
  simp only [channelMatrix_def, channelVec_def, Matrix.sum_apply, pathComponentMatrix_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Planar specular reflector $\mathcal{E}_{m,l} = \{\mathbf{x} \in \mathbb{R}^3 \mid
\mathbf{n}^{\mathrm{T}}\mathbf{x} = b\}$ with unit normal $\mathbf{n}$, surface roughness
$\sigma$, and relative dielectric permittivity $\varepsilon$. -/
@[ext]
structure PlanarReflector where
  /-- Unit normal vector $\mathbf{n}_{m,l} \in \mathbb{R}^3$. -/
  normal : EuclideanSpace ℝ (Fin 3)
  /-- Plane offset $b_{m,l} \in \mathbb{R}$. -/
  offset : ℝ
  /-- Surface roughness standard deviation $\sigma_{m,l} \ge 0$. -/
  roughness : ℝ
  /-- Relative dielectric permittivity $\varepsilon$. -/
  permittivity : ℝ
  /-- Unit-norm condition $\Vert \mathbf{n}_{m,l} \Vert_2 = 1$. -/
  normal_norm : ‖normal‖ = 1

/-- Signed perpendicular distance $\gamma = \mathbf{n}^{\mathrm{T}}\mathbf{p}_{\mathrm{ue}} - b$
from the UE position to the reflector plane. -/
noncomputable def ueSignedDist (ref : PlanarReflector) (pUE : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ ref.normal pUE - ref.offset

theorem ueSignedDist_def (ref : PlanarReflector) (pUE : EuclideanSpace ℝ (Fin 3)) :
    ueSignedDist ref pUE = inner ℝ ref.normal pUE - ref.offset := by rfl

/-- Signed perpendicular distance $\delta = \mathbf{n}^{\mathrm{T}}\mathbf{p}_{\mathrm{sbs}} - b$
from the SBS position to the reflector plane. -/
noncomputable def sbsSignedDist (ref : PlanarReflector) (pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ ref.normal pSBS - ref.offset

theorem sbsSignedDist_def (ref : PlanarReflector) (pSBS : EuclideanSpace ℝ (Fin 3)) :
    sbsSignedDist ref pSBS = inner ℝ ref.normal pSBS - ref.offset := by rfl

/-- Mirror image of $\mathbf{p}_{\mathrm{ue}}$ across the reflector plane
$\{\mathbf{x} \mid \mathbf{n}^{\mathrm{T}}\mathbf{x} = b\}$:
$\mathbf{p}_{\mathrm{ue}}' = \mathbf{p}_{\mathrm{ue}} -
2(\mathbf{n}^{\mathrm{T}}\mathbf{p}_{\mathrm{ue}} - b)\mathbf{n}$. -/
noncomputable def mirrorImagePoint (ref : PlanarReflector)
    (pUE : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pUE - (2 * ueSignedDist ref pUE) • ref.normal

theorem mirrorImagePoint_def (ref : PlanarReflector) (pUE : EuclideanSpace ℝ (Fin 3)) :
    mirrorImagePoint ref pUE = pUE - (2 * ueSignedDist ref pUE) • ref.normal := by rfl

/-- Specular reflection propagation delay $\tau_{m,l} = \frac{1}{c}
\Vert \mathbf{p}_{\mathrm{ue}}' - \mathbf{p}_{\mathrm{sbs}} \Vert_2$ via the mirror image point. -/
noncomputable def reflectionDelay (c : ℝ) (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖mirrorImagePoint ref pUE - pSBS‖ / c

theorem reflectionDelay_def (c : ℝ) (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    reflectionDelay c ref pUE pSBS = ‖mirrorImagePoint ref pUE - pSBS‖ / c := by rfl

/-- Paper's literal expression $\frac{1}{c}\Vert \mathbf{d}_m - 2(\gamma_{m,l} - b_{m,l})
\mathbf{n}_{m,l} \Vert_2$ in Eq. `(5)`, which subtracts $b_{m,l}$ a second time. -/
noncomputable def reflectionDelayPaperLiteral (c : ℝ) (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖(pUE - pSBS) - (2 * (ueSignedDist ref pUE - ref.offset)) • ref.normal‖ / c

theorem reflectionDelayPaperLiteral_def (c : ℝ) (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    reflectionDelayPaperLiteral c ref pUE pSBS =
      ‖(pUE - pSBS) - (2 * (ueSignedDist ref pUE - ref.offset)) • ref.normal‖ / c := by rfl

/-- Cosine ratio $\frac{\lvert \gamma_{m,l} + \delta_{m,l}\rvert}
{\sqrt{\Vert \mathbf{d}_m \Vert_2^2 + 4\gamma_{m,l}\delta_{m,l}}}$ appearing inside $\arccos$
in the incidence-angle formula `\label{psi}`. -/
noncomputable def incidenceCosRatio (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |ueSignedDist ref pUE + sbsSignedDist ref pSBS| /
    Real.sqrt (‖pUE - pSBS‖ ^ 2 + 4 * ueSignedDist ref pUE * sbsSignedDist ref pSBS)

theorem incidenceCosRatio_def (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    incidenceCosRatio ref pUE pSBS =
      |ueSignedDist ref pUE + sbsSignedDist ref pSBS| /
        Real.sqrt (‖pUE - pSBS‖ ^ 2 + 4 * ueSignedDist ref pUE * sbsSignedDist ref pSBS) := by rfl

/-- Angle of incidence $\psi_{m,l} = \arccos\Bigl(
\frac{|\gamma_{m,l} + \delta_{m,l}|}
{\sqrt{\Vert \mathbf{d}_m \Vert_2^2 + 4\gamma_{m,l}\delta_{m,l}}}\Bigr)$ on the reflector plane. -/
noncomputable def incidenceAngle (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (incidenceCosRatio ref pUE pSBS)

theorem incidenceAngle_def (ref : PlanarReflector) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    incidenceAngle ref pUE pSBS = Real.arccos (incidenceCosRatio ref pUE pSBS) := by rfl

/-- Signed perpendicular (TE / $s$-polarized) Fresnel electric-field reflection amplitude
$\Gamma_{\mathrm{TE}}(\psi) = \frac{\cos\psi - \sqrt{\varepsilon - \sin^2\psi}}
{\cos\psi + \sqrt{\varepsilon - \sin^2\psi}}$. -/
noncomputable def fresnelCoeff (ε ψ : ℝ) : ℝ :=
  (Real.cos ψ - Real.sqrt (ε - Real.sin ψ ^ 2)) /
    (Real.cos ψ + Real.sqrt (ε - Real.sin ψ ^ 2))

theorem fresnelCoeff_def (ε ψ : ℝ) :
    fresnelCoeff ε ψ =
      (Real.cos ψ - Real.sqrt (ε - Real.sin ψ ^ 2)) /
        (Real.cos ψ + Real.sqrt (ε - Real.sin ψ ^ 2)) := by rfl

/-- Nonnegative Fresnel reflection magnitude $\lvert\Gamma_{\mathrm{TE}}(\psi)\rvert \ge 0$ used
in nonnegative large-scale fading coefficients $\beta_{m,l}[s]$. -/
noncomputable def fresnelReflectance (ε ψ : ℝ) : ℝ :=
  |fresnelCoeff ε ψ|

theorem fresnelReflectance_def (ε ψ : ℝ) :
    fresnelReflectance ε ψ = |fresnelCoeff ε ψ| := by rfl

theorem fresnelReflectance_nonneg (ε ψ : ℝ) : 0 ≤ fresnelReflectance ε ψ :=
  abs_nonneg _

/-- Literal Fresnel expression with a minus sign and $+\sin^2\psi$ in the denominator. -/
noncomputable def fresnelCoeffPaperLiteral (ε ψ : ℝ) : ℝ :=
  (Real.cos ψ - Real.sqrt (ε - Real.sin ψ ^ 2)) /
    (Real.cos ψ - Real.sqrt (ε + Real.sin ψ ^ 2))

theorem fresnelCoeffPaperLiteral_def (ε ψ : ℝ) :
    fresnelCoeffPaperLiteral ε ψ =
      (Real.cos ψ - Real.sqrt (ε - Real.sin ψ ^ 2)) /
        (Real.cos ψ - Real.sqrt (ε + Real.sin ψ ^ 2)) := by rfl

/-- Large-scale fading coefficient $\beta_{m,l}[s]$ combining free-space spreading, Fresnel
reflection factor, Rayleigh surface roughness attenuation, and molecular absorption. -/
noncomputable def pathGain (c fs kAbs Γ σ ψ τ : ℝ) : ℝ :=
  Γ / (4 * Real.pi * fs * τ) *
    Real.exp (-(8 * Real.pi ^ 2 * σ ^ 2 * fs ^ 2 * Real.cos ψ ^ 2 / c ^ 2 +
      c * τ * kAbs / 2))

theorem pathGain_def (c fs kAbs Γ σ ψ τ : ℝ) :
    pathGain c fs kAbs Γ σ ψ τ =
      Γ / (4 * Real.pi * fs * τ) *
        Real.exp (-(8 * Real.pi ^ 2 * σ ^ 2 * fs ^ 2 * Real.cos ψ ^ 2 / c ^ 2 +
          c * τ * kAbs / 2)) := by rfl

/-- Path gain $\beta_{m,l}[s]$ is nonnegative whenever $\Gamma \ge 0$, $f_s > 0$, and $\tau > 0$
(with nonzero denominator $4\pi f_s \tau > 0$). -/
theorem pathGain_nonneg {c fs kAbs Γ σ ψ τ : ℝ} (hΓ : 0 ≤ Γ) (hfs : 0 < fs) (hτ : 0 < τ) :
    0 ≤ pathGain c fs kAbs Γ σ ψ τ := by
  rw [pathGain_def]
  have hden : 0 < 4 * Real.pi * fs * τ := by positivity
  exact mul_nonneg (div_nonneg hΓ hden.le) (Real.exp_pos _).le

/-- Every entry of the UPA steering vector lies on the unit circle, so its squared Euclidean norm
equals the total number of antenna elements $N_x N_y$. -/
theorem upaSteeringVec_norm_sq (d lam θ φ : ℝ) (Nx Ny : ℕ) :
    ‖upaSteeringVec d lam θ φ Nx Ny‖ ^ 2 = (Nx * Ny : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ ij : Fin Nx × Fin Ny, ‖upaSteeringVec d lam θ φ Nx Ny ij‖ ^ 2 = 1 := by
    intro ij
    rw [upaSteeringVec_apply, Complex.norm_exp_I_mul_ofReal]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]

/-- Every entry of the OFDM subcarrier phase vector has unit modulus, so
$\Vert \mathbf{b}(\tau) \Vert_2^2 = S$. -/
theorem subcarrierPhaseVec_norm_sq (fc B τ : ℝ) (S : ℕ) :
    ‖subcarrierPhaseVec fc B τ S‖ ^ 2 = (S : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ s : Fin S, ‖subcarrierPhaseVec fc B τ S s‖ ^ 2 = 1 := by
    intro s
    rw [subcarrierPhaseVec_apply, Complex.norm_exp_I_mul_ofReal]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The instantaneous MISO-OFDM channel capacity is nonnegative whenever bandwidth and transmit
power are nonnegative, noise variance is strictly positive, and $N \ge 1$. -/
theorem channelCapacity_nonneg {B Pt σnSq : ℝ} {N : ℕ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt)
    (hσ : 0 < σnSq) (hN : 1 ≤ N) (S : ℕ) (h : Fin S → EuclideanSpace ℂ (Fin N)) :
    0 ≤ channelCapacity B Pt σnSq N S h := by
  rw [channelCapacity_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine mul_nonneg hB (Finset.sum_nonneg fun s _ ↦ Real.logb_nonneg (by norm_num) ?_)
  have hpos : 0 ≤ Pt / ((N : ℝ) * σnSq) * ‖h s‖ ^ 2 :=
    mul_nonneg (div_nonneg hPt (mul_pos hNpos hσ).le) (sq_nonneg _)
  linarith

/-- Instantaneous channel capacity is monotone in the per-subcarrier squared channel norm when
$B \ge 0$, $P_{\mathrm{t}} \ge 0$, $\sigma_{\mathrm{n}}^2 > 0$, and $N \ge 1$. -/
theorem channelCapacity_mono_norm {B Pt σnSq : ℝ} {N : ℕ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt)
    (hσ : 0 < σnSq) (hN : 1 ≤ N) (S : ℕ) (h₁ h₂ : Fin S → EuclideanSpace ℂ (Fin N))
    (hle : ∀ s : Fin S, ‖h₁ s‖ ^ 2 ≤ ‖h₂ s‖ ^ 2) :
    channelCapacity B Pt σnSq N S h₁ ≤ channelCapacity B Pt σnSq N S h₂ := by
  rw [channelCapacity_def, channelCapacity_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hB
  have hc : 0 ≤ Pt / ((N : ℝ) * σnSq) := div_nonneg hPt (mul_pos hNpos hσ).le
  have hp₁ : 0 ≤ Pt / ((N : ℝ) * σnSq) * ‖h₁ s‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
  have hmul : Pt / ((N : ℝ) * σnSq) * ‖h₁ s‖ ^ 2 ≤ Pt / ((N : ℝ) * σnSq) * ‖h₂ s‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (hle s) hc
  refine (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)

/-- The squared Euclidean distance between the mirror image point $\mathbf{p}_{\mathrm{ue}}'$
and $\mathbf{p}_{\mathrm{sbs}}$ equals $\Vert \mathbf{p}_{\mathrm{ue}} -
\mathbf{p}_{\mathrm{sbs}} \Vert_2^2 + 4\gamma_{m,l}\delta_{m,l}$. -/
theorem mirrorImagePoint_dist_sq (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    ‖mirrorImagePoint ref pUE - pSBS‖ ^ 2 =
      ‖pUE - pSBS‖ ^ 2 + 4 * ueSignedDist ref pUE * sbsSignedDist ref pSBS := by
  have hdiff : mirrorImagePoint ref pUE - pSBS =
      (pUE - pSBS) - (2 * ueSignedDist ref pUE) • ref.normal := by
    rw [mirrorImagePoint_def]
    abel
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ref.normal_norm, mul_one]
  have hinner_sub : inner ℝ (pUE - pSBS) ref.normal =
      ueSignedDist ref pUE - sbsSignedDist ref pSBS := by
    rw [inner_sub_left, real_inner_comm ref.normal pUE, real_inner_comm ref.normal pSBS,
      ueSignedDist_def, sbsSignedDist_def]
    ring
  rw [inner_smul_right, hinner_sub, sq_abs]
  ring

/-- When $c > 0$, the image-source propagation delay satisfies
$c \cdot \tau_{m,l} = \sqrt{\Vert \mathbf{d}_m \Vert_2^2 + 4\gamma_{m,l}\delta_{m,l}}$. -/
theorem reflectionDelay_mul_c {c : ℝ} (hc : 0 < c) (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    c * reflectionDelay c ref pUE pSBS =
      Real.sqrt (‖pUE - pSBS‖ ^ 2 + 4 * ueSignedDist ref pUE * sbsSignedDist ref pSBS) := by
  rw [reflectionDelay_def, mul_div_cancel₀ _ hc.ne', ← mirrorImagePoint_dist_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- When $c > 0$ and the mirror image point does not coincide with the SBS, the reflection delay
is strictly positive. -/
theorem reflectionDelay_pos {c : ℝ} (hc : 0 < c) {ref : PlanarReflector}
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hne : mirrorImagePoint ref pUE ≠ pSBS) :
    0 < reflectionDelay c ref pUE pSBS := by
  rw [reflectionDelay_def]
  exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hc

/-- The inner product of $\mathbf{n}$ with $\mathbf{p}_{\mathrm{sbs}} - \mathbf{p}_{\mathrm{ue}}'$
equals $\gamma_{m,l} + \delta_{m,l}$. -/
theorem inner_normal_sub_mirrorImagePoint (ref : PlanarReflector)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ref.normal (pSBS - mirrorImagePoint ref pUE) =
      ueSignedDist ref pUE + sbsSignedDist ref pSBS := by
  have hnorm_sq : inner ℝ ref.normal ref.normal = 1 := by
    rw [real_inner_self_eq_norm_sq, ref.normal_norm, one_pow]
  rw [mirrorImagePoint_def, sub_sub_eq_add_sub, inner_sub_right, inner_add_right,
    inner_smul_right, hnorm_sq, ueSignedDist_def, sbsSignedDist_def]
  ring

/-- By Cauchy–Schwarz and `mirrorImagePoint_dist_sq`, when $\mathbf{p}_{\mathrm{ue}}' \neq
\mathbf{p}_{\mathrm{sbs}}$, `incidenceCosRatio` has a strictly positive denominator and lies in
$[0, 1]$ (guarding `Real.arccos` against out-of-domain clamping and division by zero). -/
theorem incidenceCosRatio_mem_Icc {ref : PlanarReflector}
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hne : mirrorImagePoint ref pUE ≠ pSBS) :
    incidenceCosRatio ref pUE pSBS ∈ Set.Icc (0 : ℝ) 1 := by
  rw [incidenceCosRatio_def, ← mirrorImagePoint_dist_sq, Real.sqrt_sq (norm_nonneg _)]
  have hden : 0 < ‖mirrorImagePoint ref pUE - pSBS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨div_nonneg (abs_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  rw [← inner_normal_sub_mirrorImagePoint]
  calc |inner ℝ ref.normal (pSBS - mirrorImagePoint ref pUE)|
      ≤ ‖ref.normal‖ * ‖pSBS - mirrorImagePoint ref pUE‖ := abs_real_inner_le_norm _ _
    _ = ‖mirrorImagePoint ref pUE - pSBS‖ := by
      rw [ref.normal_norm, one_mul, norm_sub_rev]

/-- When $\mathbf{p}_{\mathrm{ue}}' \neq \mathbf{p}_{\mathrm{sbs}}$, the incidence angle lies in
$[0, \pi / 2]$ and its cosine recovers `incidenceCosRatio`. -/
theorem cos_incidenceAngle {ref : PlanarReflector}
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hne : mirrorImagePoint ref pUE ≠ pSBS) :
    0 ≤ incidenceAngle ref pUE pSBS ∧
      incidenceAngle ref pUE pSBS ≤ Real.pi / 2 ∧
      Real.cos (incidenceAngle ref pUE pSBS) = incidenceCosRatio ref pUE pSBS := by
  have hmem := incidenceCosRatio_mem_Icc hne
  rw [incidenceAngle_def]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hmem.1,
    Real.cos_arccos (by linarith [hmem.1]) hmem.2⟩

/-- For physical dielectrics with permittivity $\varepsilon \ge 1$, the Fresnel square-root
radicand $\varepsilon - \sin^2\psi$ is nonnegative for all angles $\psi$ (guarding `Real.sqrt`). -/
theorem epsilon_sub_sin_sq_nonneg {ε : ℝ} (hε : 1 ≤ ε) (ψ : ℝ) :
    0 ≤ ε - Real.sin ψ ^ 2 := by
  linarith [Real.sin_sq_le_one ψ]

/-- For a physical dielectric reflector with permittivity $\varepsilon > 1$ and acute incidence
angle $\cos\psi \ge 0$, the signed TE Fresnel reflection amplitude is strictly negative (and its
denominator is strictly positive). -/
theorem fresnelCoeff_neg_of_one_lt {ε ψ : ℝ} (hε : 1 < ε) (hcos : 0 ≤ Real.cos ψ) :
    fresnelCoeff ε ψ < 0 := by
  rw [fresnelCoeff_def]
  have hrad : Real.cos ψ ^ 2 < ε - Real.sin ψ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  have hlt : Real.cos ψ < Real.sqrt (ε - Real.sin ψ ^ 2) := by
    rw [← Real.sqrt_sq hcos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end Papers.arxiv_2607_09795
