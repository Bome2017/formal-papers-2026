/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Free-Boundary Tumor Invasion Model Driven by Angiogenesis

Foundational Euclidean geometry, chemotactic drift-diffusion operators, spherical-shell mass
conservation, and classical radial and three-dimensional solution predicates for the
three-dimensional free-boundary tumor growth model with angiogenesis and fixed necrotic core.

## Main declarations

* `Papers.arxiv_2607_05610.AngiogenesisParams`: positive biological parameters
  `(\mu, \varepsilon, \Gamma, u_B, \lambda, \widetilde u, \underline u, \overline u)` together with
  derived equilibrium density `\Gamma u_B / \lambda`, linear proliferation rate
  `S(u) = \mu(u - \widetilde u)`, and parameter-regime predicates `HasBoundaryOrder`,
  `HasSurvivalRegime`, and `HasInitialBounds`.
* `Papers.arxiv_2607_05610.sphericalShell`, `Papers.arxiv_2607_05610.closedSphericalShell`:
  open and closed concentric spherical shells `B_{r_2} \setminus \overline{B_{r_1}}` and
  `\overline{B_{r_2}} \setminus B_{r_1}` in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2607_05610.logSensitivity`, `Papers.arxiv_2607_05610.chemoattractantDensity`:
  logarithmic chemotactic sensitivity `\chi(c) = \chi_0 / c` and radial harmonic chemoattractant
  density `c(r) = c(\varepsilon)\varepsilon / r`, with 3D radial Laplacian and drift identities
  `radial_laplacian_three`, `radial_fderiv_self`, `radial_laplacian_sub_two_drift_three`,
  `radial_harmonic_eq_chemoattractantDensity`, and `logSensitivity_chemoattractant_drift_eq`.
* `Papers.arxiv_2607_05610.tumorCellVolume`,
  `Papers.arxiv_2607_05610.setIntegral_sphericalShell_radial_three`,
  `Papers.arxiv_2607_05610.mass_conservation_free_boundary_iff`: spherical-shell radial
  integration in `ℝ³` and mass-conservation derivation of the free-boundary ODE for `s(t)`.
* `Papers.arxiv_2607_05610.IsClassicalRadialSolution`,
  `Papers.arxiv_2607_05610.IsClassical3DSolution`: classical radial and three-dimensional
  solutions of the coupled parabolic free-boundary problem, with lifting
  `IsClassicalRadialSolution.to3DSolution`.

## Source correspondence

* **Section 1.1 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{chilog}`, and
  `\label{mainfinal1:DUE}`.
* **Section 1.2 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{NEWBORN}`,
  `\label{freeboundary}` (including Footnote
  `\label{ATTEFOO223er}`), and `\label{relationutilde2}`.
* **Section 2 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{laplradial}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Biological parameters and threshold regimes -/

/-- Positive physical and biological parameters of the angiogenesis-driven tumor growth model,
excluding the reciprocal diffusion coefficient `κ > 0` so uniform estimates across compact or
unbounded `κ`-regimes can quantify `κ` independently. -/
@[ext]
structure AngiogenesisParams where
  /-- Proliferation rate Proportionality constant `μ > 0`. -/
  μ : ℝ
  /-- Radius `ε > 0` of the fixed central necrotic core `B_ε`. -/
  ε : ℝ
  /-- Relaxation rate `Γ > 0` toward the reference bulk tumor cell density. -/
  Γ : ℝ
  /-- Preferred bulk tumor cell density `u_B > 0`. -/
  uB : ℝ
  /-- Effective cell loss and relaxation rate `λ > 0`. -/
  lam : ℝ
  /-- Critical proliferation threshold density `ũ > 0`. -/
  uTilde : ℝ
  /-- Cell concentration `u̲ > 0` at the necrotic-core boundary `∂B_ε`. -/
  uUnder : ℝ
  /-- Cell concentration `ū > 0` at the outer moving tumor boundary `∂B_{s(t)}`. -/
  uOver : ℝ
  /-- Positivity of the proliferation constant `μ`. -/
  μ_pos : 0 < μ
  /-- Positivity of the necrotic-core radius `ε`. -/
  ε_pos : 0 < ε
  /-- Positivity of the relaxation rate `Γ`. -/
  Γ_pos : 0 < Γ
  /-- Positivity of the bulk reference density `u_B`. -/
  uB_pos : 0 < uB
  /-- Positivity of the effective loss rate `λ`. -/
  lam_pos : 0 < lam
  /-- Positivity of the proliferation threshold `ũ`. -/
  uTilde_pos : 0 < uTilde
  /-- Positivity of the inner boundary concentration `u̲`. -/
  uUnder_pos : 0 < uUnder
  /-- Positivity of the outer boundary concentration `ū`. -/
  uOver_pos : 0 < uOver

namespace AngiogenesisParams

variable (P : AngiogenesisParams)

/-- Baseline surviving threshold cell density `Γ u_B / λ`. -/
def equilDensity : ℝ := P.Γ * P.uB / P.lam

/-- Explicit formula for the baseline surviving threshold density `Γ u_B / λ`. -/
theorem equilDensity_def : P.equilDensity = P.Γ * P.uB / P.lam := rfl

/-- The surviving threshold density `Γ u_B / λ` is strictly positive. -/
theorem equilDensity_pos : 0 < P.equilDensity := by
  have hΓ := P.Γ_pos
  have huB := P.uB_pos
  have hlam := P.lam_pos
  rw [equilDensity_def]
  positivity

/-- Linear net cell proliferation rate `S(u) = μ (u - ũ)`. -/
def proliferationRate (uVal : ℝ) : ℝ := P.μ * (uVal - P.uTilde)

@[simp]
theorem proliferationRate_apply (uVal : ℝ) :
    P.proliferationRate uVal = P.μ * (uVal - P.uTilde) := rfl

/-- Ordering `ũ < u̲ < ū` between the proliferation threshold and the inner and outer boundary
concentrations. -/
def HasBoundaryOrder : Prop := P.uTilde < P.uUnder ∧ P.uUnder < P.uOver

@[simp]
theorem hasBoundaryOrder_iff :
    P.HasBoundaryOrder ↔ P.uTilde < P.uUnder ∧ P.uUnder < P.uOver := Iff.rfl

/-- Full survival ordering `Γ u_B / λ < ũ < u̲ < ū` ensuring existence of a stationary tumor radius
and strict ordering of all concentration thresholds. -/
def HasSurvivalRegime : Prop :=
  P.equilDensity < P.uTilde ∧ P.uTilde < P.uUnder ∧ P.uUnder < P.uOver

@[simp]
theorem hasSurvivalRegime_iff :
    P.HasSurvivalRegime ↔
      P.equilDensity < P.uTilde ∧ P.uTilde < P.uUnder ∧ P.uUnder < P.uOver := Iff.rfl

/-- `HasSurvivalRegime` implies `HasBoundaryOrder`. -/
theorem HasSurvivalRegime.hasBoundaryOrder {P : AngiogenesisParams} (h : P.HasSurvivalRegime) :
    P.HasBoundaryOrder := ⟨h.2.1, h.2.2⟩

/-- Under `HasSurvivalRegime`, `ũ - Γ u_B / λ > 0`. -/
theorem HasSurvivalRegime.uTilde_sub_equilDensity_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uTilde - P.equilDensity := sub_pos.mpr h.1

/-- Under `HasSurvivalRegime`, `u̲ - Γ u_B / λ > 0`. -/
theorem HasSurvivalRegime.uUnder_sub_equilDensity_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uUnder - P.equilDensity :=
  sub_pos.mpr (h.1.trans h.2.1)

/-- Under `HasSurvivalRegime`, `ū - Γ u_B / λ > 0`. -/
theorem HasSurvivalRegime.uOver_sub_equilDensity_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uOver - P.equilDensity :=
  sub_pos.mpr ((h.1.trans h.2.1).trans h.2.2)

/-- Under `HasSurvivalRegime`, `u̲ - ũ > 0`. -/
theorem HasSurvivalRegime.uUnder_sub_uTilde_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uUnder - P.uTilde := sub_pos.mpr h.2.1

/-- Under `HasSurvivalRegime`, `ū - u̲ > 0`. -/
theorem HasSurvivalRegime.uOver_sub_uUnder_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uOver - P.uUnder := sub_pos.mpr h.2.2

/-- Under `HasSurvivalRegime`, `ū - ũ > 0`. -/
theorem HasSurvivalRegime.uOver_sub_uTilde_pos {P : AngiogenesisParams}
    (h : P.HasSurvivalRegime) : 0 < P.uOver - P.uTilde :=
  sub_pos.mpr (h.2.1.trans h.2.2)

/-- Initial cell-density bounds `Γ u_B / λ ≤ u₀(r) ≤ ū` across `[ε, s₀]`. -/
def HasInitialBounds (s0 : ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc P.ε s0, P.equilDensity ≤ u₀ r ∧ u₀ r ≤ P.uOver

@[simp]
theorem hasInitialBounds_iff {s0 : ℝ} {u₀ : ℝ → ℝ} :
    P.HasInitialBounds s0 u₀ ↔ ∀ r ∈ Icc P.ε s0, P.equilDensity ≤ u₀ r ∧ u₀ r ≤ P.uOver := Iff.rfl

end AngiogenesisParams

/-! ### Three-dimensional concentric spherical shells and radial calculus -/

/-- Open concentric spherical shell `{x ∈ ℝ³ : r₁ < ‖x‖ < r₂}` (`B_{r₂} \ B̄_{r₁}`). -/
def sphericalShell (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

@[simp]
theorem mem_sphericalShell {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ sphericalShell r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := Iff.rfl

/-- Closed concentric spherical shell `{x ∈ ℝ³ : r₁ ≤ ‖x‖ ≤ r₂}`. -/
def closedSphericalShell (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

@[simp]
theorem mem_closedSphericalShell {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ closedSphericalShell r₁ r₂ ↔ r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ := Iff.rfl

/-- An open spherical shell is an open subset of `ℝ³`. -/
theorem isOpen_sphericalShell (r₁ r₂ : ℝ) : IsOpen (sphericalShell r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A closed spherical shell is a compact subset of `ℝ³`. -/
theorem isCompact_closedSphericalShell (r₁ r₂ : ℝ) : IsCompact (closedSphericalShell r₁ r₂) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r₂).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) ?_
  intro x hx
  simp [hx.2]

/-- Logarithmic (Weber–Fechner) chemotactic sensitivity law `χ(c) = χ₀ / c`. -/
def logSensitivity (χ₀ c : ℝ) : ℝ := χ₀ / c

@[simp]
theorem logSensitivity_apply (χ₀ c : ℝ) : logSensitivity χ₀ c = χ₀ / c := rfl

/-- Steady-state radial chemoattractant concentration `c(r) = c_ε ε / r` decaying at infinity. -/
def chemoattractantDensity (cEps ε r : ℝ) : ℝ := cEps * ε / r

@[simp]
theorem chemoattractantDensity_apply (cEps ε r : ℝ) :
    chemoattractantDensity cEps ε r = cEps * ε / r := rfl

/-- Fréchet derivative of the Euclidean norm on `ℝ³` away from the origin. -/
theorem hasFDerivAt_norm_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- Gradient of the Euclidean norm on `ℝ³` away from the origin. -/
theorem gradient_norm_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x = (1 / ‖x‖) • x := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (hasFDerivAt_norm_three hx).congr_fderiv ?_
  ext v
  rw [toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The gradient of the Euclidean norm has unit length away from the origin. -/
theorem norm_gradient_norm_three_sq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x‖ ^ 2 = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_norm_three hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hpos.ne']

/-- Laplacian of the Euclidean norm `Δ(‖·‖)(x) = 2 / ‖x‖` on `ℝ³ \ {0}`. -/
theorem laplacian_norm_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x = 2 / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ 2) ‖x‖ := (contDiff_id.pow 2).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hchain := hF.laplacian_comp hq
  have hcomp : ((fun r : ℝ ↦ r ^ 2) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 := rfl
  have hd1 : deriv (fun r : ℝ ↦ r ^ 2) = fun r : ℝ ↦ 2 * r := by
    funext r
    simp
  have hd2 : deriv (deriv (fun r : ℝ ↦ r ^ 2)) ‖x‖ = 2 := by
    rw [hd1]
    simp
  have hgn : ‖gradient (norm : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 = 1 :=
    norm_gradient_norm_three_sq hx
  rw [hcomp, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, hgn, hd2, hd1] at hchain
  push_cast at hchain
  change Δ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) x = 2 / ‖x‖
  field_simp [hpos.ne']
  linarith

/-- Radial directional derivative `x · ∇(f ∘ ‖·‖)(x) = ‖x‖ f'(‖x‖)` on `ℝ³ \ {0}`. -/
theorem radial_fderiv_self {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f ‖x‖) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x x = ‖x‖ * deriv f ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := hf.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_three hx)
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) _ x at hcomp
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [hpos.ne']

/-- Three-dimensional radial Laplacian formula `Δ(f ∘ ‖·‖)(x) = f''(‖x‖) + (2 / ‖x‖) f'(‖x‖)`
for `x ≠ 0`. -/
theorem radial_laplacian_three {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x =
      deriv (deriv f) ‖x‖ + (2 / ‖x‖) * deriv f ‖x‖ := by
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hchain := hf.laplacian_comp hq
  rw [norm_gradient_norm_three_sq hx, laplacian_norm_three hx] at hchain
  simpa [Function.comp_def, mul_comm] using hchain

/-- Exact cancellation of the first-order radial curvature term when `χ₀ = 2`:
`Δ(f ∘ ‖·‖)(x) - (2 / ‖x‖²) (x · ∇(f ∘ ‖·‖)(x)) = f''(‖x‖)` for `x ≠ 0`. -/
theorem radial_laplacian_sub_two_drift_three {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x -
        (2 / ‖x‖ ^ 2) * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x x =
      deriv (deriv f) ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radial_laplacian_three hx hf, radial_fderiv_self hx (hf.differentiableAt (by norm_num))]
  field_simp [hpos.ne']
  ring

/-- A radial `C²` function `x ↦ f ‖x‖` that is harmonic on `{x ∈ ℝ³ : ε < ‖x‖}`, continuous at
`ε > 0` from the right, and vanishes as `r → +∞` is uniquely given by `f(r) = f(ε) ε / r`. -/
theorem radial_harmonic_eq_chemoattractantDensity {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcd : ∀ r > ε, ContDiffAt ℝ 2 f r)
    (hharm : ∀ x : EuclideanSpace ℝ (Fin 3), ε < ‖x‖ →
      Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x = 0)
    (hcont : ContinuousWithinAt f (Ici ε) ε) (hlim : Tendsto f atTop (𝓝 0)) :
    ∀ r ≥ ε, f r = chemoattractantDensity (f ε) ε r := by
  -- Along the first coordinate ray `r • e₀`, harmonicity gives `(r² f'(r))' = 0` on `(ε, ∞)`.
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hode : ∀ r > ε, deriv (deriv f) r + (2 / r) * deriv f r = 0 := by
    intro r hr
    have hr0 : 0 < r := hε.trans hr
    have hnorm : ‖r • e₀‖ = r := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr0.le]
    have hx0 : r • e₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      linarith
    have hlap := hharm (r • e₀) (by linarith)
    rw [radial_laplacian_three hx0 (by simpa [hnorm] using hcd r hr), hnorm] at hlap
    exact hlap
  -- Hence `r ↦ r² * deriv f r` has zero derivative on `Ioi ε`, so it equals a constant `C₁`.
  have hderiv_flux : ∀ r ∈ Ioi ε, HasDerivAt (fun ρ ↦ ρ ^ 2 * deriv f ρ) 0 r := by
    intro r hr
    have hr0 : 0 < r := hε.trans hr
    have hdf : DifferentiableAt ℝ (deriv f) r :=
      ((hcd r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hp := (hasDerivAt_pow 2 r).mul hdf.hasDerivAt
    refine hp.congr_deriv ?_
    have h := hode r hr
    field_simp [hr0.ne'] at h
    norm_num
    linear_combination r * h
  let r₁ := ε + 1
  have hr₁ : r₁ ∈ Ioi ε := by simp [r₁]
  set C₁ := r₁ ^ 2 * deriv f r₁
  have hflux_const : ∀ r > ε, r ^ 2 * deriv f r = C₁ := by
    intro r hr
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun ρ hρ ↦ (hderiv_flux ρ hρ).differentiableAt.differentiableWithinAt)
      (fun ρ hρ ↦ (hderiv_flux ρ hρ).deriv) hr hr₁
  -- Therefore `r ↦ f r + C₁ / r` has zero derivative on `Ioi ε`, so `f r = -C₁ / r + B`.
  have hderiv_pot : ∀ r ∈ Ioi ε, HasDerivAt (fun ρ ↦ f ρ + C₁ / ρ) 0 r := by
    intro r hr
    have hr0 : 0 < r := hε.trans hr
    have hf1 : DifferentiableAt ℝ f r := (hcd r hr).differentiableAt (by norm_num)
    have hdiv : HasDerivAt (fun ρ ↦ C₁ / ρ) (-C₁ / r ^ 2) r := by
      refine ((hasDerivAt_const r C₁).div (hasDerivAt_id' r) hr0.ne').congr_deriv ?_
      ring
    refine (hf1.hasDerivAt.add hdiv).congr_deriv ?_
    have hfl := hflux_const r hr
    field_simp [hr0.ne']
    linarith
  set B := f r₁ + C₁ / r₁
  have hpot_const : ∀ r > ε, f r = -C₁ / r + B := by
    intro r hr
    have heq : f r + C₁ / r = B :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun ρ hρ ↦ (hderiv_pot ρ hρ).differentiableAt.differentiableWithinAt)
        (fun ρ hρ ↦ (hderiv_pot ρ hρ).deriv) hr hr₁
    rw [neg_div]
    linarith
  -- Sending `r → +∞` forces `B = 0`.
  have hB0 : B = 0 := by
    have hlim2 : Tendsto (fun r : ℝ ↦ -C₁ / r + B) atTop (𝓝 B) := by
      simpa using (tendsto_const_nhds (x := -C₁).div_atTop tendsto_id).add_const B
    have hev : (fun r : ℝ ↦ -C₁ / r + B) =ᶠ[atTop] f := by
      filter_upwards [eventually_gt_atTop ε] with r hr
      exact (hpot_const r hr).symm
    exact tendsto_nhds_unique (hlim2.congr' hev) hlim
  -- Continuity at `r = ε` from `Ici ε` yields `-C₁ = f ε * ε`.
  have hA : -C₁ = f ε * ε := by
    have hcont_rhs : Tendsto (fun r : ℝ ↦ -C₁ / r) (𝓝[>] ε) (𝓝 (-C₁ / ε)) :=
      (tendsto_const_nhds.div tendsto_id hε.ne').mono_left nhdsWithin_le_nhds
    have hcont_f : Tendsto f (𝓝[>] ε) (𝓝 (f ε)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono ε Ioi_subset_Ici_self)
    have hev : (fun r : ℝ ↦ -C₁ / r) =ᶠ[𝓝[>] ε] f := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [hpot_const r hr, hB0]
    have heq := tendsto_nhds_unique (hcont_rhs.congr' hev) hcont_f
    field_simp [hε.ne'] at heq
    linarith
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [chemoattractantDensity, hε.ne']
  · rw [hpot_const r hlt, hB0, add_zero, hA, chemoattractantDensity]

/-- Logarithmic chemotactic advection identity: for `c(x) = c_ε ε / ‖x‖` with `c_ε ≠ 0` and
`ε ≠ 0`, `χ(c(x)) ∇c(x) · ∇u(x) = -(χ₀ / ‖x‖²) (x · ∇u(x))` away from the origin. -/
theorem logSensitivity_chemoattractant_drift_eq {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {χ₀ cEps ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hc : cEps ≠ 0) (hε : ε ≠ 0) (hx : x ≠ 0) :
    logSensitivity χ₀ (chemoattractantDensity cEps ε ‖x‖) *
        ⟪gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ chemoattractantDensity cEps ε ‖y‖) x,
          gradient u x⟫_ℝ =
      -(χ₀ / ‖x‖ ^ 2) * fderiv ℝ u x x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcd : HasDerivAt (chemoattractantDensity cEps ε) (-(cEps * ε) / ‖x‖ ^ 2) ‖x‖ := by
    change HasDerivAt (fun r : ℝ ↦ cEps * ε / r) _ ‖x‖
    refine ((hasDerivAt_const ‖x‖ (cEps * ε)).div (hasDerivAt_id' ‖x‖) hpos.ne').congr_deriv ?_
    ring
  have hcf := hcd.comp_hasFDerivAt x (hasFDerivAt_norm_three hx)
  have hgrad_c :
      gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ chemoattractantDensity cEps ε ‖y‖) x =
        (-(cEps * ε) / ‖x‖ ^ 3) • x := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine hcf.congr_fderiv ?_
    ext v
    rw [toDual_apply_apply, real_inner_smul_left, smul_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hpos.ne']
  rw [hgrad_c, real_inner_smul_left, real_inner_comm, inner_gradient_left,
    logSensitivity_apply, chemoattractantDensity_apply]
  field_simp [hc, hε, hpos.ne']

/-! ### Three-dimensional spherical-shell mass conservation -/

/-- Normalized total cell count (volume) `(4π / 3) (R³ - ε³)` of the active spherical tumor shell
`B_R \ B_ε`. -/
def tumorCellVolume (ε R : ℝ) : ℝ := (4 * Real.pi / 3) * (R ^ 3 - ε ^ 3)

@[simp]
theorem tumorCellVolume_apply (ε R : ℝ) :
    tumorCellVolume ε R = (4 * Real.pi / 3) * (R ^ 3 - ε ^ 3) := rfl

/-- Total surface area of the unit sphere in `ℝ³` is `4π`. -/
private theorem toSphere_real_univ_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (R := 1)
  rw [finrank_euclideanSpace_fin] at h1
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) =
      4 * Real.pi / 3 := by
    rw [Measure.real_def, InnerProductSpace.volume_ball, finrank_euclideanSpace_fin]
    have hγ : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      have h32 : (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 := by ring
      rw [h32, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
        Real.Gamma_one_half_eq]
      ring
    have hpi : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rw [hγ, hpi]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ 2 = (1 : ℝ) / 3 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  change (∫ s in Ioo (0 : ℝ) 1, s ^ 2) * _ = _ at h1
  rw [hint, hball] at h1
  linarith

/-- Polar integration over a concentric spherical shell `B_R \ B_ε` in `ℝ³`:
`∫_{B_R \ B_ε} g(‖x‖) dx = 4π ∫_ε^{max(R, ε)} g(r) r² dr` for every `ε > 0`, `R ∈ ℝ`, and
`g` continuous on `[ε, max(R, ε)]`. -/
theorem setIntegral_sphericalShell_radial_three {g : ℝ → ℝ} {ε R : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g (Icc ε (max R ε))) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R \ ball 0 ε, g ‖x‖ =
      4 * Real.pi * ∫ r in ε..(max R ε), g r * r ^ 2 := by
  rcases le_or_gt R ε with hRε | hεR
  · have hdiff : ball (0 : EuclideanSpace ℝ (Fin 3)) R \ ball 0 ε = ∅ :=
      Set.sdiff_eq_empty.mpr (ball_subset_ball hRε)
    rw [hdiff, setIntegral_empty, max_eq_right hRε, intervalIntegral.integral_same, mul_zero]
  · rw [max_eq_left hεR.le] at hg ⊢
    -- Clamp `g` continuously to all of `ℝ` so it is bounded and continuous on `closedBall 0 R`.
    let gExt : ℝ → ℝ := fun r ↦ g (max ε (min R r))
    have hgExt_cont : Continuous gExt := by
      refine hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) ?_
      intro r
      exact ⟨le_max_left _ _, max_le hεR.le (min_le_left _ _)⟩
    have hgExt_eq : ∀ r ∈ Icc ε R, gExt r = g r := by
      intro r hr
      simp [gExt, min_eq_right hr.2, max_eq_right hr.1]
    have hcongr_shell :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R \ ball 0 ε, g ‖x‖ =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R \ ball 0 ε, gExt ‖x‖ := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hx
      exact (hgExt_eq ‖x‖ ⟨hx.2, hx.1.le⟩).symm
    have hball_eq : ∀ ρ > 0,
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, gExt ‖x‖ =
          4 * Real.pi * ∫ r in (0 : ℝ)..ρ, gExt r * r ^ 2 := by
      intro ρ hρ
      have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ gExt ‖x‖) (ball 0 ρ) volume :=
        ((hgExt_cont.comp continuous_norm).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
      rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le]
      have hinner : ∀ r ∈ uIoc (0 : ℝ) ρ,
          (r ^ 2 • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            gExt ‖r • (θ : EuclideanSpace ℝ (Fin 3))‖ ∂volume.toSphere) =
              4 * Real.pi * (gExt r * r ^ 2) := by
        intro r hr
        rw [uIoc_of_le hρ.le] at hr
        have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖r • (θ : EuclideanSpace ℝ (Fin 3))‖ = r := by
          intro θ
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
        simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_three]
        ring
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ hinner r hr),
        intervalIntegral.integral_const_mul]
    have hintR : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ gExt ‖x‖) (ball 0 R) volume :=
      ((hgExt_cont.comp continuous_norm).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    rw [hcongr_shell, setIntegral_sdiff measurableSet_ball hintR (ball_subset_ball hεR.le),
      hball_eq R (hε.trans hεR), hball_eq ε hε, ← mul_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hgExt_cont.mul (continuous_pow 2)).intervalIntegrable (μ := volume) 0 ε)
      ((hgExt_cont.mul (continuous_pow 2)).intervalIntegrable (μ := volume) ε R)
    simp only [Pi.mul_apply] at hadj
    have hsub : (∫ r in (0 : ℝ)..R, gExt r * r ^ 2) - (∫ r in (0 : ℝ)..ε, gExt r * r ^ 2) =
        ∫ r in ε..R, gExt r * r ^ 2 := by linarith
    rw [hsub]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hεR.le] at hr
    rw [hgExt_eq r hr]

/-- Equivalence between the mass-balance identity `\dot{\mathcal{N}}(t) = \mathcal{P}(t)` for the
spherical tumor volume `\mathcal{N}(t) = (4π/3)(s(t)³ - ε³)` and the free-boundary ODE
`s(t)² \dot s(t) = μ ∫_ε^{max(s(t), ε)} (u(r, t) - ũ) r² dr`. -/
theorem mass_conservation_free_boundary_iff (P : AngiogenesisParams) {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hs : DifferentiableWithinAt ℝ s (Ici 0) t) :
    derivWithin (fun τ ↦ tumorCellVolume P.ε (s τ)) (Ici 0) t =
        4 * Real.pi * ∫ r in P.ε..(max (s t) P.ε), P.proliferationRate (u r t) * r ^ 2 ↔
      s t ^ 2 * derivWithin s (Ici 0) t =
        P.μ * ∫ r in P.ε..(max (s t) P.ε), (u r t - P.uTilde) * r ^ 2 := by
  have hud : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht
  have hvol : HasDerivWithinAt (fun τ ↦ tumorCellVolume P.ε (s τ))
      (4 * Real.pi * s t ^ 2 * derivWithin s (Ici 0) t) (Ici 0) t := by
    have hcube : HasDerivWithinAt (fun τ ↦ s τ ^ 3 - P.ε ^ 3)
        (3 * s t ^ 2 * derivWithin s (Ici 0) t) (Ici 0) t := by
      simpa [Nat.add_one_sub_one] using (hs.hasDerivWithinAt.pow 3).sub_const (P.ε ^ 3)
    refine (hcube.const_mul (4 * Real.pi / 3)).congr_deriv ?_
    ring
  rw [hvol.derivWithin hud]
  have hmul : (∫ r in P.ε..(max (s t) P.ε), P.proliferationRate (u r t) * r ^ 2) =
      P.μ * ∫ r in P.ε..(max (s t) P.ε), (u r t - P.uTilde) * r ^ 2 := by
    simp only [AngiogenesisParams.proliferationRate_apply]
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul P.μ _
  rw [hmul]
  have h4pi : 4 * Real.pi ≠ 0 := by positivity
  constructor <;> intro h
  · apply mul_left_cancel₀ h4pi
    linear_combination h
  · linear_combination 4 * Real.pi * h

/-! ### Classical radial and three-dimensional solutions -/

/-- Closed active radial parabolic region `{(r, t) : 0 ≤ t, ε < s(t), ε ≤ r ≤ s(t)}`. -/
def activeRadialClosedDomain (ε : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ ε < s p.2 ∧ ε ≤ p.1 ∧ p.1 ≤ s p.2}

@[simp]
theorem mem_activeRadialClosedDomain {ε : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ activeRadialClosedDomain ε s ↔ 0 ≤ p.2 ∧ ε < s p.2 ∧ ε ≤ p.1 ∧ p.1 ≤ s p.2 := Iff.rfl

/-- Open radial parabolic interior `{(r, t) : 0 < t, ε < r < s(t)}`. -/
def activeRadialInterior (ε : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ ε < p.1 ∧ p.1 < s p.2}

@[simp]
theorem mem_activeRadialInterior {ε : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ activeRadialInterior ε s ↔ 0 < p.2 ∧ ε < p.1 ∧ p.1 < s p.2 := Iff.rfl

/-- Closed active 3D parabolic region `{(x, t) : 0 ≤ t, ε < s(t), ε ≤ ‖x‖ ≤ s(t)}`. -/
def active3DClosedDomain (ε : ℝ) (s : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | 0 ≤ p.2 ∧ ε < s p.2 ∧ p.1 ∈ closedSphericalShell ε (s p.2)}

@[simp]
theorem mem_active3DClosedDomain {ε : ℝ} {s : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ active3DClosedDomain ε s ↔
      0 ≤ p.2 ∧ ε < s p.2 ∧ p.1 ∈ closedSphericalShell ε (s p.2) := Iff.rfl

/-- Open 3D parabolic interior `{(x, t) : 0 < t, ε < ‖x‖ < s(t)}`. -/
def active3DInterior (ε : ℝ) (s : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | 0 < p.2 ∧ p.1 ∈ sphericalShell ε (s p.2)}

@[simp]
theorem mem_active3DInterior {ε : ℝ} {s : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ active3DInterior ε s ↔ 0 < p.2 ∧ p.1 ∈ sphericalShell ε (s p.2) := Iff.rfl

/-- Classical radial solution `(u(r, t), s(t))` on `[0, +∞)` of the chemotaxis-diffusion system
with `χ₀ = 2` and mass-conservation free-boundary ODE, without assuming a priori that `s(t) > ε`
for `t > 0`. -/
structure IsClassicalRadialSolution (P : AngiogenesisParams) (κ : ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Positivity of the reciprocal diffusion coefficient `κ`. -/
  κ_pos : 0 < κ
  /-- Initial outer tumor radius strictly exceeds the necrotic-core radius `ε`. -/
  ε_lt_s_zero : P.ε < s 0
  /-- Continuous differentiability of the initial radial density `u₀` on `[ε, s(0)]`. -/
  contDiffOn_u₀ : ContDiffOn ℝ 1 u₀ (Icc P.ε (s 0))
  /-- Continuous differentiability of the tumor boundary curve `s` on `[0, +∞)`. -/
  contDiffOn_s : ContDiffOn ℝ 1 s (Ici 0)
  /-- Joint continuity of `(r, t) ↦ u(r, t)` across the active closed parabolic domain. -/
  continuousOn_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (activeRadialClosedDomain P.ε s)
  /-- Spatial differentiability of `r ↦ u(r, t)` across `[ε, s(t)]` when `t ≥ 0` and `s(t) > ε`. -/
  differentiableOn_r : ∀ t ≥ 0, P.ε < s t → DifferentiableOn ℝ (fun r ↦ u r t) (Icc P.ε (s t))
  /-- Joint continuity of `∂_r u` across the active closed parabolic domain. -/
  continuousOn_deriv_r : ContinuousOn
    (fun p : ℝ × ℝ ↦ derivWithin (fun r ↦ u r p.2) (Icc P.ε (s p.2)) p.1)
    (activeRadialClosedDomain P.ε s)
  /-- Spatial `C²` regularity of `r ↦ u(r, t)` on the open annulus `(ε, s(t))` for `t > 0`. -/
  contDiffAt_r_two : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r
  /-- Time differentiability of `t ↦ u(r, t)` on the open parabolic interior. -/
  differentiableAt_t : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t), DifferentiableAt ℝ (fun τ ↦ u r τ) t
  /-- Joint continuity of `∂_t u` on the open parabolic interior. -/
  continuousOn_deriv_t : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2) (activeRadialInterior P.ε s)
  /-- Local boundedness of `|∂_t u|` on positive-time compact slices `[η, T]` away from `t = 0`. -/
  bddAbove_deriv_t : ∀ η T : ℝ, 0 < η → η ≤ T →
    BddAbove ((fun p : ℝ × ℝ ↦ |deriv (fun τ ↦ u p.1 τ) p.2|) ''
      {p : ℝ × ℝ | p.2 ∈ Icc η T ∧ p.1 ∈ Ioo P.ε (s p.2)})
  /-- Radial drift-diffusion PDE `κ ∂_t u = ∂²_r u - λ u + Γ u_B` on `{t > 0, ε < r < s(t)}`. -/
  pde_eq : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t),
    κ * deriv (fun τ ↦ u r τ) t =
      deriv (deriv (fun ρ ↦ u ρ t)) r - P.lam * u r t + P.Γ * P.uB
  /-- Inner Dirichlet condition `u(ε, t) = u̲` whenever `t ≥ 0` and `s(t) > ε`. -/
  bc_inner : ∀ t ≥ 0, P.ε < s t → u P.ε t = P.uUnder
  /-- Outer Dirichlet condition `u(s(t), t) = ū` whenever `t ≥ 0` and `s(t) > ε`. -/
  bc_outer : ∀ t ≥ 0, P.ε < s t → u (s t) t = P.uOver
  /-- Initial condition `u(r, 0) = u₀(r)` on `[ε, s(0)]`. -/
  ic_eq : ∀ r ∈ Icc P.ε (s 0), u r 0 = u₀ r
  /-- Mass-conservation free-boundary ODE `s(t)² s'(t) = μ ∫_ε^{max(s(t), ε)} (u(r, t) - ũ) r² dr`
  for all `t ≥ 0`. -/
  free_boundary : ∀ t ≥ 0,
    s t ^ 2 * derivWithin s (Ici 0) t =
      P.μ * ∫ r in P.ε..(max (s t) P.ε), (u r t - P.uTilde) * r ^ 2

/-- Classical three-dimensional solution `(U(x, t), s(t))` on `EuclideanSpace ℝ (Fin 3) × [0, +∞)`
of the chemotaxis-diffusion PDE with `χ₀ = 2` and 3D spherical-shell mass conservation. -/
structure IsClassical3DSolution (P : AngiogenesisParams) (κ : ℝ) (u₀ : ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Positivity of the reciprocal diffusion coefficient `κ`. -/
  κ_pos : 0 < κ
  /-- Initial outer tumor radius strictly exceeds the necrotic-core radius `ε`. -/
  ε_lt_s_zero : P.ε < s 0
  /-- Continuous differentiability of the initial radial density `u₀` on `[ε, s(0)]`. -/
  contDiffOn_u₀ : ContDiffOn ℝ 1 u₀ (Icc P.ε (s 0))
  /-- Continuous differentiability of the tumor boundary curve `s` on `[0, +∞)`. -/
  contDiffOn_s : ContDiffOn ℝ 1 s (Ici 0)
  /-- Joint continuity of `(x, t) ↦ U(x, t)` across the active closed 3D parabolic domain. -/
  continuousOn_U : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ U p.1 p.2) (active3DClosedDomain P.ε s)
  /-- Spatial `C²` regularity of `x ↦ U(x, t)` on the open spherical shell `B_{s(t)} \ B̄_ε` for
  `t > 0`. -/
  contDiffAt_x_two : ∀ t > 0, ∀ x ∈ sphericalShell P.ε (s t), ContDiffAt ℝ 2 (fun y ↦ U y t) x
  /-- Time differentiability of `t ↦ U(x, t)` on the open 3D parabolic interior. -/
  differentiableAt_t : ∀ t > 0, ∀ x ∈ sphericalShell P.ε (s t),
    DifferentiableAt ℝ (fun τ ↦ U x τ) t
  /-- Three-dimensional chemotactic drift-diffusion PDE
  `κ ∂_t U = Δ U - (2 / ‖x‖²) (x · ∇U) - λ U + Γ u_B` on `B_{s(t)} \ B̄_ε` for `t > 0`. -/
  pde_eq : ∀ t > 0, ∀ x ∈ sphericalShell P.ε (s t),
    κ * deriv (fun τ ↦ U x τ) t =
      Δ (fun y ↦ U y t) x - (2 / ‖x‖ ^ 2) * fderiv ℝ (fun y ↦ U y t) x x -
        P.lam * U x t + P.Γ * P.uB
  /-- Inner spherical Dirichlet condition `U(x, t) = u̲` on `∂B_ε` when `t ≥ 0` and `s(t) > ε`. -/
  bc_inner : ∀ t ≥ 0, P.ε < s t → ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) P.ε,
    U x t = P.uUnder
  /-- Outer spherical Dirichlet condition `U(x, t) = ū` on `∂B_{s(t)}` whenever `t ≥ 0` and
  `s(t) > ε`. -/
  bc_outer : ∀ t ≥ 0, P.ε < s t → ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (s t),
    U x t = P.uOver
  /-- Radially symmetric initial condition `U(x, 0) = u₀(‖x‖)` on `B̄_{s(0)} \ B_ε`. -/
  ic_eq : ∀ x ∈ closedSphericalShell P.ε (s 0), U x 0 = u₀ ‖x‖
  /-- Three-dimensional spherical-shell mass-conservation free-boundary law
  `4π s(t)² s'(t) = μ ∫_{B_{max(s(t), ε)} \ B_ε} (U(x, t) - ũ) dx` for all `t ≥ 0`. -/
  free_boundary_3D : ∀ t ≥ 0,
    4 * Real.pi * s t ^ 2 * derivWithin s (Ici 0) t =
      P.μ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε,
        (U x t - P.uTilde)

namespace IsClassicalRadialSolution

variable {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

/-- The radius curve `s` of a classical radial solution is continuous on `[0, +∞)`. -/
theorem continuousOn_s (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ContinuousOn s (Ici 0) := hsol.contDiffOn_s.continuousOn

/-- At any positive time `t > 0`, `s` is differentiable at `t` and `derivWithin s (Ici 0) t`
agrees with `deriv s t`. -/
theorem differentiableAt_s (hsol : IsClassicalRadialSolution P κ u₀ u s) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ s t :=
  (hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.le).differentiableAt (Ici_mem_nhds ht)

/-- For `t > 0`, `derivWithin s (Ici 0) t = deriv s t`. -/
theorem derivWithin_s_eq_deriv (hsol : IsClassicalRadialSolution P κ u₀ u s) {t : ℝ}
    (ht : 0 < t) : derivWithin s (Ici 0) t = deriv s t :=
  (hsol.differentiableAt_s ht).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht.le)

/-- Compatibility `u₀(ε) = u̲` at the inner boundary at `t = 0`. -/
theorem u₀_ε_eq (hsol : IsClassicalRadialSolution P κ u₀ u s) : u₀ P.ε = P.uUnder := by
  rw [← hsol.ic_eq P.ε ⟨le_rfl, hsol.ε_lt_s_zero.le⟩, hsol.bc_inner 0 le_rfl hsol.ε_lt_s_zero]

/-- Compatibility `u₀(s(0)) = ū` at the outer boundary at `t = 0`. -/
theorem u₀_s_zero_eq (hsol : IsClassicalRadialSolution P κ u₀ u s) : u₀ (s 0) = P.uOver := by
  rw [← hsol.ic_eq (s 0) ⟨hsol.ε_lt_s_zero.le, le_rfl⟩, hsol.bc_outer 0 le_rfl hsol.ε_lt_s_zero]

/-- Every classical radial solution `(u(r, t), s(t))` lifts via `U(x, t) := u(‖x‖, t)` to a
classical three-dimensional solution on `EuclideanSpace ℝ (Fin 3)`. -/
theorem to3DSolution (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    IsClassical3DSolution P κ u₀ (fun x t ↦ u ‖x‖ t) s where
  κ_pos := hsol.κ_pos
  ε_lt_s_zero := hsol.ε_lt_s_zero
  contDiffOn_u₀ := hsol.contDiffOn_u₀
  contDiffOn_s := hsol.contDiffOn_s
  continuousOn_U := by
    refine hsol.continuousOn_u.comp
      ((continuous_norm.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  contDiffAt_x_two := by
    intro t ht x hx
    have hx0 : x ≠ 0 := by
      intro h0
      have hε := P.ε_pos
      simp [h0] at hx
      linarith
    exact (hsol.contDiffAt_r_two t ht ‖x‖ hx).comp x (contDiffAt_norm ℝ hx0)
  differentiableAt_t := fun t ht x hx ↦ hsol.differentiableAt_t t ht ‖x‖ hx
  pde_eq := by
    intro t ht x hx
    have hx0 : x ≠ 0 := by
      intro h0
      have hε := P.ε_pos
      simp [h0] at hx
      linarith
    rw [radial_laplacian_sub_two_drift_three hx0 (hsol.contDiffAt_r_two t ht ‖x‖ hx)]
    exact hsol.pde_eq t ht ‖x‖ hx
  bc_inner := by
    intro t ht hs x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [hx, hsol.bc_inner t ht hs]
  bc_outer := by
    intro t ht hs x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [hx, hsol.bc_outer t ht hs]
  ic_eq := fun x hx ↦ hsol.ic_eq ‖x‖ hx
  free_boundary_3D := by
    intro t ht
    rcases le_or_gt (s t) P.ε with hle | hgt
    · have hmax : max (s t) P.ε = P.ε := max_eq_right hle
      have hdiff : ball (0 : EuclideanSpace ℝ (Fin 3)) P.ε \ ball 0 P.ε = ∅ := Set.sdiff_self
      have hfb := hsol.free_boundary t ht
      rw [hmax, intervalIntegral.integral_same, mul_zero] at hfb
      rw [hmax, hdiff, setIntegral_empty, mul_zero, mul_assoc, hfb, mul_zero]
    · have hmax : max (s t) P.ε = s t := max_eq_left hgt.le
      have hcont_r : ContinuousOn (fun r ↦ u r t - P.uTilde) (Icc P.ε (max (s t) P.ε)) := by
        rw [hmax]
        refine (hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          ?_).sub continuousOn_const
        intro r hr
        exact ⟨ht, hgt, hr.1, hr.2⟩
      have hshell := setIntegral_sphericalShell_radial_three (R := max (s t) P.ε) P.ε_pos
        (by simpa only [max_eq_left (le_max_right (s t) P.ε)] using hcont_r)
      simp only [max_eq_left (le_max_right (s t) P.ε)] at hshell
      rw [hshell]
      have hfb := hsol.free_boundary t ht
      linear_combination 4 * Real.pi * hfb

end IsClassicalRadialSolution

end Papers.arxiv_2607_05610
