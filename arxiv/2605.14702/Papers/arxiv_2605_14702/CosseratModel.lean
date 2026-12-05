module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Cosserat Rod Kinematics, Balance Laws, and Nondimensionalization

This module formalizes the geometrically exact planar Cosserat rod model under standard Lean
axioms: the orthonormal moving frame and centerline geometry in $\mathbb{R}^2$, kinematic strain
and velocity measures, quadratic elastic energy and constitutive stress-moment laws, linear Stokes
drag, covariant Euclidean force and torque balance, clamped and follower-force boundary
conditions, compressed base-state equilibrium, and nondimensionalization. Two-scale asymptotic jet
expansions through cubic order $\mathcal{O}(\varepsilon^3)$ are formalized in
`Papers.arxiv_2605_14702.TwoScaleJets`.

## Main declarations

- `Papers.arxiv_2605_14702.centerlineVec`, `Papers.arxiv_2605_14702.frameE1`,
  `Papers.arxiv_2605_14702.frameE2`: planar centerline vector and orthonormal cross-section frame
  in `EuclideanSpace ℝ (Fin 2)`, together with orthonormality and covariant contact-force
  differentiation (`Papers.arxiv_2605_14702.hasDerivAt_contactForce`).
- `Papers.arxiv_2605_14702.strainH1`, `Papers.arxiv_2605_14702.strainH2`,
  `Papers.arxiv_2605_14702.strainPi`, `Papers.arxiv_2605_14702.velV1`,
  `Papers.arxiv_2605_14702.velV2`, `Papers.arxiv_2605_14702.velOmega`: exact moving-frame
  strains and velocities via Euclidean inner products and trigonometric expansions.
- `Papers.arxiv_2605_14702.elasticEnergyDensity`, `Papers.arxiv_2605_14702.elasticEnergy`,
  `Papers.arxiv_2605_14702.stressF1`, `Papers.arxiv_2605_14702.stressF2`,
  `Papers.arxiv_2605_14702.momentM`, `Papers.arxiv_2605_14702.SatisfiesCosseratBalance`,
  `Papers.arxiv_2605_14702.SatisfiesClampedBC`, `Papers.arxiv_2605_14702.SatisfiesFollowerBC`:
  hyperelastic constitutive derivatives, Stokes drag, exact moving-frame balance laws, equivalence
  with Euclidean vector force balance, and equilibrium of the compressed straight base state.
- `Papers.arxiv_2605_14702.dimlessK1`, `Papers.arxiv_2605_14702.dimlessK2`,
  `Papers.arxiv_2605_14702.dimlessGamma1`, `Papers.arxiv_2605_14702.dimlessGamma3`,
  `Papers.arxiv_2605_14702.dimlessForce`,
  `Papers.arxiv_2605_14702.SatisfiesDimlessCosseratBalance`,
  `Papers.arxiv_2605_14702.SatisfiesDimlessFollowerBC`: dimensionless parameters and exact
  rescaling equivalence.

## Source correspondence

- `manuscript.tex`, Section II (`\label{sec:problemoverview}`, `eq:definitions`–`eq:basestate`):
  moving frame, strains and velocities, elastic energy, constitutive stresses, Stokes drag,
  covariant balance laws (`eq:explicitdynamics`; also `eq:dynamicsfull` in Appendix A), boundary
  conditions, and compressed base state.
- `manuscript.tex`, Section III (`\label{sec:hopfbifurcation}`,
  `eq:dimensionlessconstitutive`–`eq:dimensionlesscontrol`): nondimensional constitutive and
  follower-force parameters and space-time rescaling.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Planar Moving Frame and Centerline Geometry -/

/-- Planar vector in `EuclideanSpace ℝ (Fin 2)` with coordinates `(x, y)`. -/
noncomputable def centerlineVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

theorem centerlineVec_def (x y : ℝ) : centerlineVec x y = !₂[x, y] := by unfold centerlineVec; rfl

@[simp, grind =]
theorem centerlineVec_apply_zero (x y : ℝ) : centerlineVec x y 0 = x := by
  unfold centerlineVec; rfl

@[simp, grind =]
theorem centerlineVec_apply_one (x y : ℝ) : centerlineVec x y 1 = y := by
  unfold centerlineVec; rfl

/-- First moving-frame unit vector $\mathbf{e}_1(\theta) = (\cos\theta, \sin\theta)$. -/
noncomputable def frameE1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

theorem frameE1_def (θ : ℝ) : frameE1 θ = !₂[Real.cos θ, Real.sin θ] := by unfold frameE1; rfl

@[simp, grind =]
theorem frameE1_apply_zero (θ : ℝ) : frameE1 θ 0 = Real.cos θ := by unfold frameE1; rfl

@[simp, grind =]
theorem frameE1_apply_one (θ : ℝ) : frameE1 θ 1 = Real.sin θ := by unfold frameE1; rfl

/-- Second moving-frame unit vector $\mathbf{e}_2(\theta) = (-\sin\theta, \cos\theta)$. -/
noncomputable def frameE2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin θ, Real.cos θ]

theorem frameE2_def (θ : ℝ) : frameE2 θ = !₂[-Real.sin θ, Real.cos θ] := by unfold frameE2; rfl

@[simp, grind =]
theorem frameE2_apply_zero (θ : ℝ) : frameE2 θ 0 = -Real.sin θ := by unfold frameE2; rfl

@[simp, grind =]
theorem frameE2_apply_one (θ : ℝ) : frameE2 θ 1 = Real.cos θ := by unfold frameE2; rfl

private theorem euclidean_fin2_ext {v w : EuclideanSpace ℝ (Fin 2)}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

private theorem inner_euclidean_fin2 (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem hasDerivAt_euclidean_fin2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {u : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (f' 0) u) (h1 : HasDerivAt (fun s ↦ f s 1) (f' 1) u) :
    HasDerivAt f f' u := by
  have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (f s)) (WithLp.ofLp f') u := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (WithLp.ofLp (f u))).comp_hasDerivAt u hpi

@[grind =]
theorem inner_frameE1_self (θ : ℝ) : inner ℝ (frameE1 θ) (frameE1 θ) = 1 := by
  rw [inner_euclidean_fin2]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]

@[grind =]
theorem inner_frameE2_self (θ : ℝ) : inner ℝ (frameE2 θ) (frameE2 θ) = 1 := by
  rw [inner_euclidean_fin2]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp, grind =]
theorem inner_frameE1_frameE2 (θ : ℝ) : inner ℝ (frameE1 θ) (frameE2 θ) = 0 := by
  rw [inner_euclidean_fin2]; simp; ring

@[simp, grind =]
theorem inner_frameE2_frameE1 (θ : ℝ) : inner ℝ (frameE2 θ) (frameE1 θ) = 0 := by
  rw [real_inner_comm, inner_frameE1_frameE2]

@[simp, grind =]
theorem norm_frameE1 (θ : ℝ) : ‖frameE1 θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_frameE1_self, Real.sqrt_one]

@[simp, grind =]
theorem norm_frameE2 (θ : ℝ) : ‖frameE2 θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_frameE2_self, Real.sqrt_one]

/-- Vanishing of a vector in `EuclideanSpace ℝ (Fin 2)` whose projections onto $(\mathbf{e}_1,
\mathbf{e}_2)$ vanish. -/
theorem eq_zero_of_inner_frame_eq_zero {v : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (h1 : inner ℝ v (frameE1 θ) = 0) (h2 : inner ℝ v (frameE2 θ) = 0) : v = 0 := by
  rw [inner_euclidean_fin2] at h1 h2; simp at h1 h2
  have hc := Real.cos_sq_add_sin_sq θ
  apply euclidean_fin2_ext <;> rw [PiLp.zero_apply]
  · linear_combination Real.cos θ * h1 - Real.sin θ * h2 - v 0 * hc
  · linear_combination Real.sin θ * h1 + Real.cos θ * h2 - v 1 * hc

/-- Spatial/parametric derivative $\partial_u (\mathbf{e}_1(\theta(u))) =
\theta'(u)\mathbf{e}_2(\theta(u))$. -/
theorem hasDerivAt_frameE1 {θ : ℝ → ℝ} {θ' u : ℝ} (hθ : HasDerivAt θ θ' u) :
    HasDerivAt (fun s ↦ frameE1 (θ s)) (θ' • frameE2 (θ u)) u := by
  apply hasDerivAt_euclidean_fin2 <;> simp only [frameE1_apply_zero, frameE1_apply_one,
    PiLp.smul_apply, frameE2_apply_zero, frameE2_apply_one, smul_eq_mul]
  · have hc := hθ.cos; have heq : θ' * -Real.sin (θ u) = -Real.sin (θ u) * θ' := by ring
    rwa [heq]
  · have hs := hθ.sin; have heq : θ' * Real.cos (θ u) = Real.cos (θ u) * θ' := by ring
    rwa [heq]

/-- Spatial/parametric derivative $\partial_u (\mathbf{e}_2(\theta(u))) =
-\theta'(u)\mathbf{e}_1(\theta(u))$. -/
theorem hasDerivAt_frameE2 {θ : ℝ → ℝ} {θ' u : ℝ} (hθ : HasDerivAt θ θ' u) :
    HasDerivAt (fun s ↦ frameE2 (θ s)) ((-θ') • frameE1 (θ u)) u := by
  apply hasDerivAt_euclidean_fin2 <;> simp only [frameE2_apply_zero, frameE2_apply_one,
    PiLp.smul_apply, frameE1_apply_zero, frameE1_apply_one, smul_eq_mul]
  · have hs := hθ.sin.neg; have heq : -θ' * Real.cos (θ u) = -(Real.cos (θ u) * θ') := by ring
    rwa [heq]
  · have hc := hθ.cos; have heq : -θ' * Real.sin (θ u) = -Real.sin (θ u) * θ' := by ring
    rwa [heq]

/-- Exact Euclidean covariant derivative identity $\partial_u (F_1 \mathbf{e}_1 + F_2 \mathbf{e}_2)
= (F_1' - \theta' F_2)\mathbf{e}_1 + (F_2' + \theta' F_1)\mathbf{e}_2$. -/
theorem hasDerivAt_contactForce {F1 F2 θ : ℝ → ℝ} {u : ℝ}
    (hF1 : DifferentiableAt ℝ F1 u) (hF2 : DifferentiableAt ℝ F2 u)
    (hθ : DifferentiableAt ℝ θ u) :
    HasDerivAt (fun s ↦ F1 s • frameE1 (θ s) + F2 s • frameE2 (θ s))
      ((deriv F1 u - deriv θ u * F2 u) • frameE1 (θ u) +
        (deriv F2 u + deriv θ u * F1 u) • frameE2 (θ u)) u := by
  have h1 := hF1.hasDerivAt.smul (hasDerivAt_frameE1 hθ.hasDerivAt)
  have h2 := hF2.hasDerivAt.smul (hasDerivAt_frameE2 hθ.hasDerivAt)
  convert h1.add h2 using 1
  apply euclidean_fin2_ext <;> simp [smul_eq_mul] <;> ring

/-- Derivative form of `hasDerivAt_contactForce`. -/
theorem deriv_contactForce {F1 F2 θ : ℝ → ℝ} {u : ℝ}
    (hF1 : DifferentiableAt ℝ F1 u) (hF2 : DifferentiableAt ℝ F2 u)
    (hθ : DifferentiableAt ℝ θ u) :
    deriv (fun s ↦ F1 s • frameE1 (θ s) + F2 s • frameE2 (θ s)) u =
      (deriv F1 u - deriv θ u * F2 u) • frameE1 (θ u) +
        (deriv F2 u + deriv θ u * F1 u) • frameE2 (θ u) :=
  (hasDerivAt_contactForce hF1 hF2 hθ).deriv

/-! ### Section 2: Exact Kinematic Strains and Velocities -/

/-- Longitudinal stretch strain $h_1(u, t) = \mathbf{e}_1(\theta) \cdot \partial_u \mathbf{r}$. -/
noncomputable def strainH1 (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  inner ℝ (frameE1 (θ u t)) (centerlineVec (deriv (fun s ↦ x s t) u) (deriv (fun s ↦ y s t) u))

theorem strainH1_def (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    strainH1 x y θ u t = inner ℝ (frameE1 (θ u t))
      (centerlineVec (deriv (fun s ↦ x s t) u) (deriv (fun s ↦ y s t) u)) := by
  unfold strainH1; rfl

@[simp, grind =]
theorem strainH1_apply (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    strainH1 x y θ u t =
      Real.cos (θ u t) * deriv (fun s ↦ x s t) u +
        Real.sin (θ u t) * deriv (fun s ↦ y s t) u := by
  rw [strainH1_def, inner_euclidean_fin2]; simp

/-- Transverse shear strain $h_2(u, t) = \mathbf{e}_2(\theta) \cdot \partial_u \mathbf{r}$. -/
noncomputable def strainH2 (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  inner ℝ (frameE2 (θ u t)) (centerlineVec (deriv (fun s ↦ x s t) u) (deriv (fun s ↦ y s t) u))

theorem strainH2_def (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    strainH2 x y θ u t = inner ℝ (frameE2 (θ u t))
      (centerlineVec (deriv (fun s ↦ x s t) u) (deriv (fun s ↦ y s t) u)) := by
  unfold strainH2; rfl

@[simp, grind =]
theorem strainH2_apply (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    strainH2 x y θ u t =
      -Real.sin (θ u t) * deriv (fun s ↦ x s t) u +
        Real.cos (θ u t) * deriv (fun s ↦ y s t) u := by
  rw [strainH2_def, inner_euclidean_fin2]; simp

/-- Bending curvature strain $\Pi(u, t) = \partial_u \theta(u, t)$. -/
noncomputable def strainPi (θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ := deriv (fun s ↦ θ s t) u

theorem strainPi_def (θ : ℝ → ℝ → ℝ) (u t : ℝ) : strainPi θ u t = deriv (fun s ↦ θ s t) u := by
  unfold strainPi; rfl

@[simp, grind =]
theorem strainPi_apply (θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    strainPi θ u t = deriv (fun s ↦ θ s t) u := strainPi_def θ u t

/-- Geometric moving-frame characterization $\Pi = \mathbf{e}_2(\theta) \cdot \partial_u
\mathbf{e}_1(\theta)$. -/
theorem strainPi_eq_inner_frame (θ : ℝ → ℝ → ℝ) (u t : ℝ)
    (hθ : DifferentiableAt ℝ (fun s ↦ θ s t) u) :
    strainPi θ u t = inner ℝ (frameE2 (θ u t)) (deriv (fun s ↦ frameE1 (θ s t)) u) := by
  rw [(hasDerivAt_frameE1 hθ.hasDerivAt).deriv, real_inner_smul_right, inner_frameE2_self, mul_one,
    strainPi_def]

/-- Longitudinal moving-frame velocity $v_1(u, t) = \mathbf{e}_1(\theta) \cdot \partial_t
\mathbf{r}$. -/
noncomputable def velV1 (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  inner ℝ (frameE1 (θ u t)) (centerlineVec (deriv (fun τ ↦ x u τ) t) (deriv (fun τ ↦ y u τ) t))

theorem velV1_def (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    velV1 x y θ u t = inner ℝ (frameE1 (θ u t))
      (centerlineVec (deriv (fun τ ↦ x u τ) t) (deriv (fun τ ↦ y u τ) t)) := by
  unfold velV1; rfl

@[simp, grind =]
theorem velV1_apply (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    velV1 x y θ u t =
      Real.cos (θ u t) * deriv (fun τ ↦ x u τ) t +
        Real.sin (θ u t) * deriv (fun τ ↦ y u τ) t := by
  rw [velV1_def, inner_euclidean_fin2]; simp

/-- Transverse moving-frame velocity $v_2(u, t) = \mathbf{e}_2(\theta) \cdot \partial_t
\mathbf{r}$. -/
noncomputable def velV2 (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ :=
  inner ℝ (frameE2 (θ u t)) (centerlineVec (deriv (fun τ ↦ x u τ) t) (deriv (fun τ ↦ y u τ) t))

theorem velV2_def (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    velV2 x y θ u t = inner ℝ (frameE2 (θ u t))
      (centerlineVec (deriv (fun τ ↦ x u τ) t) (deriv (fun τ ↦ y u τ) t)) := by
  unfold velV2; rfl

@[simp, grind =]
theorem velV2_apply (x y θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    velV2 x y θ u t =
      -Real.sin (θ u t) * deriv (fun τ ↦ x u τ) t +
        Real.cos (θ u t) * deriv (fun τ ↦ y u τ) t := by
  rw [velV2_def, inner_euclidean_fin2]; simp

/-- Angular cross-section velocity $\Omega(u, t) = \partial_t \theta(u, t)$. -/
noncomputable def velOmega (θ : ℝ → ℝ → ℝ) (u t : ℝ) : ℝ := deriv (fun τ ↦ θ u τ) t

theorem velOmega_def (θ : ℝ → ℝ → ℝ) (u t : ℝ) : velOmega θ u t = deriv (fun τ ↦ θ u τ) t := by
  unfold velOmega; rfl

@[simp, grind =]
theorem velOmega_apply (θ : ℝ → ℝ → ℝ) (u t : ℝ) :
    velOmega θ u t = deriv (fun τ ↦ θ u τ) t := velOmega_def θ u t

/-- Geometric moving-frame characterization $\Omega = \mathbf{e}_2(\theta) \cdot \partial_t
\mathbf{e}_1(\theta)$. -/
theorem velOmega_eq_inner_frame (θ : ℝ → ℝ → ℝ) (u t : ℝ)
    (hθ : DifferentiableAt ℝ (fun τ ↦ θ u τ) t) :
    velOmega θ u t = inner ℝ (frameE2 (θ u t)) (deriv (fun τ ↦ frameE1 (θ u τ)) t) := by
  rw [(hasDerivAt_frameE1 hθ.hasDerivAt).deriv, real_inner_smul_right, inner_frameE2_self, mul_one,
    velOmega_def]

/-! ### Section 3: Elastic Energy, Constitutive Law, Stokes Drag, Balance Laws & Base State -/

/-- Quadratic Cosserat elastic energy density
$\frac{1}{2}(k_1(h_1 - 1)^2 + k_2 h_2^2 + k_3 \Pi^2)$. -/
noncomputable def elasticEnergyDensity (k1 k2 k3 h1 h2 pi : ℝ) : ℝ :=
  (1 / 2) * (k1 * (h1 - 1) ^ 2 + k2 * h2 ^ 2 + k3 * pi ^ 2)

theorem elasticEnergyDensity_def (k1 k2 k3 h1 h2 pi : ℝ) :
    elasticEnergyDensity k1 k2 k3 h1 h2 pi =
      (1 / 2) * (k1 * (h1 - 1) ^ 2 + k2 * h2 ^ 2 + k3 * pi ^ 2) := by
  unfold elasticEnergyDensity; rfl

/-- Total elastic energy $\mathcal{U}(t) = \int_0^L w(h_1, h_2, \Pi)\,\mathrm{d}u$. -/
noncomputable def elasticEnergy (L k1 k2 k3 : ℝ) (x y θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L,
    elasticEnergyDensity k1 k2 k3 (strainH1 x y θ u t) (strainH2 x y θ u t) (strainPi θ u t)

theorem elasticEnergy_def (L k1 k2 k3 : ℝ) (x y θ : ℝ → ℝ → ℝ) (t : ℝ) :
    elasticEnergy L k1 k2 k3 x y θ t = ∫ u in (0 : ℝ)..L, elasticEnergyDensity k1 k2 k3
      (strainH1 x y θ u t) (strainH2 x y θ u t) (strainPi θ u t) := by
  unfold elasticEnergy; rfl

/-- Longitudinal internal contact stress $F_1 = k_1 (h_1 - 1)$. -/
def stressF1 (k1 h1 : ℝ) : ℝ := k1 * (h1 - 1)

theorem stressF1_def (k1 h1 : ℝ) : stressF1 k1 h1 = k1 * (h1 - 1) := by unfold stressF1; rfl

@[simp, grind =]
theorem stressF1_apply (k1 h1 : ℝ) : stressF1 k1 h1 = k1 * (h1 - 1) := stressF1_def k1 h1

/-- Transverse shear stress $F_2 = k_2 h_2$. -/
def stressF2 (k2 h2 : ℝ) : ℝ := k2 * h2

theorem stressF2_def (k2 h2 : ℝ) : stressF2 k2 h2 = k2 * h2 := by unfold stressF2; rfl

@[simp, grind =]
theorem stressF2_apply (k2 h2 : ℝ) : stressF2 k2 h2 = k2 * h2 := stressF2_def k2 h2

/-- Internal bending moment $M = k_3 \Pi$. -/
def momentM (k3 pi : ℝ) : ℝ := k3 * pi

theorem momentM_def (k3 pi : ℝ) : momentM k3 pi = k3 * pi := by unfold momentM; rfl

@[simp, grind =]
theorem momentM_apply (k3 pi : ℝ) : momentM k3 pi = k3 * pi := momentM_def k3 pi

/-- Hyperelastic constitutive relation $F_1 = \partial_{h_1} w(h_1, h_2, \Pi)$. -/
theorem hasDerivAt_elasticEnergyDensity_h1 (k1 k2 k3 h1 h2 pi : ℝ) :
    HasDerivAt (fun s ↦ elasticEnergyDensity k1 k2 k3 s h2 pi) (stressF1 k1 h1) h1 := by
  unfold elasticEnergyDensity stressF1
  have hadd : HasDerivAt (fun s : ℝ ↦ k1 * (s - 1) ^ 2 + k2 * h2 ^ 2 + k3 * pi ^ 2)
      (k1 * (2 * (h1 - 1) ^ 1 * 1)) h1 := by
    simpa [add_assoc] using ((((hasDerivAt_id h1).sub_const 1).pow 2).const_mul k1).add_const
      (k2 * h2 ^ 2 + k3 * pi ^ 2)
  convert hadd.const_mul (1 / 2 : ℝ) using 1; ring

/-- Hyperelastic constitutive relation $F_2 = \partial_{h_2} w(h_1, h_2, \Pi)$. -/
theorem hasDerivAt_elasticEnergyDensity_h2 (k1 k2 k3 h1 h2 pi : ℝ) :
    HasDerivAt (fun s ↦ elasticEnergyDensity k1 k2 k3 h1 s pi) (stressF2 k2 h2) h2 := by
  unfold elasticEnergyDensity stressF2
  have hadd : HasDerivAt (fun s : ℝ ↦ k1 * (h1 - 1) ^ 2 + k2 * s ^ 2 + k3 * pi ^ 2)
      (k2 * (2 * h2 ^ 1 * 1)) h2 :=
    ((((hasDerivAt_id h2).pow 2).const_mul k2).const_add
      (k1 * (h1 - 1) ^ 2)).add_const (k3 * pi ^ 2)
  convert hadd.const_mul (1 / 2 : ℝ) using 1; ring

/-- Hyperelastic constitutive relation $M = \partial_\Pi w(h_1, h_2, \Pi)$. -/
theorem hasDerivAt_elasticEnergyDensity_pi (k1 k2 k3 h1 h2 pi : ℝ) :
    HasDerivAt (fun s ↦ elasticEnergyDensity k1 k2 k3 h1 h2 s) (momentM k3 pi) pi := by
  unfold elasticEnergyDensity momentM
  have hadd : HasDerivAt (fun s : ℝ ↦ k1 * (h1 - 1) ^ 2 + k2 * h2 ^ 2 + k3 * s ^ 2)
      (k3 * (2 * pi ^ 1 * 1)) pi :=
    (((hasDerivAt_id pi).pow 2).const_mul k3).const_add (k1 * (h1 - 1) ^ 2 + k2 * h2 ^ 2)
  convert hadd.const_mul (1 / 2 : ℝ) using 1; ring

/-- Longitudinal linear Stokes drag density $f_1 = -\gamma_1 v_1$. -/
def stokesDragF1 (γ1 v1 : ℝ) : ℝ := -γ1 * v1

theorem stokesDragF1_def (γ1 v1 : ℝ) : stokesDragF1 γ1 v1 = -γ1 * v1 := by
  unfold stokesDragF1; rfl

@[simp, grind =]
theorem stokesDragF1_apply (γ1 v1 : ℝ) : stokesDragF1 γ1 v1 = -γ1 * v1 := stokesDragF1_def γ1 v1

/-- Transverse linear Stokes drag density $f_2 = -\gamma_2 v_2$. -/
def stokesDragF2 (γ2 v2 : ℝ) : ℝ := -γ2 * v2

theorem stokesDragF2_def (γ2 v2 : ℝ) : stokesDragF2 γ2 v2 = -γ2 * v2 := by
  unfold stokesDragF2; rfl

@[simp, grind =]
theorem stokesDragF2_apply (γ2 v2 : ℝ) : stokesDragF2 γ2 v2 = -γ2 * v2 := stokesDragF2_def γ2 v2

/-- Rotational linear Stokes torque density $m = -\gamma_3 \Omega$. -/
def stokesTorqueM (γ3 ω : ℝ) : ℝ := -γ3 * ω

theorem stokesTorqueM_def (γ3 ω : ℝ) : stokesTorqueM γ3 ω = -γ3 * ω := by
  unfold stokesTorqueM; rfl

@[simp, grind =]
theorem stokesTorqueM_apply (γ3 ω : ℝ) : stokesTorqueM γ3 ω = -γ3 * ω := stokesTorqueM_def γ3 ω

/-- Geometrically exact overdamped Cosserat force and torque balance on $u \in [0, L]$, $t \in
\mathbb{R}$. -/
def SatisfiesCosseratBalance (L k1 k2 k3 γ1 γ2 γ3 : ℝ) (x y θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
    γ1 * velV1 x y θ u t =
      deriv (fun s ↦ stressF1 k1 (strainH1 x y θ s t)) u -
        strainPi θ u t * stressF2 k2 (strainH2 x y θ u t) ∧
    γ2 * velV2 x y θ u t =
      deriv (fun s ↦ stressF2 k2 (strainH2 x y θ s t)) u +
        strainPi θ u t * stressF1 k1 (strainH1 x y θ u t) ∧
    γ3 * velOmega θ u t =
      deriv (fun s ↦ momentM k3 (strainPi θ s t)) u +
        strainH1 x y θ u t * stressF2 k2 (strainH2 x y θ u t) -
        strainH2 x y θ u t * stressF1 k1 (strainH1 x y θ u t)

theorem SatisfiesCosseratBalance_def (L k1 k2 k3 γ1 γ2 γ3 : ℝ) (x y θ : ℝ → ℝ → ℝ) :
    SatisfiesCosseratBalance L k1 k2 k3 γ1 γ2 γ3 x y θ ↔
      ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
        γ1 * velV1 x y θ u t =
          deriv (fun s ↦ stressF1 k1 (strainH1 x y θ s t)) u -
            strainPi θ u t * stressF2 k2 (strainH2 x y θ u t) ∧
        γ2 * velV2 x y θ u t =
          deriv (fun s ↦ stressF2 k2 (strainH2 x y θ s t)) u +
            strainPi θ u t * stressF1 k1 (strainH1 x y θ u t) ∧
        γ3 * velOmega θ u t =
          deriv (fun s ↦ momentM k3 (strainPi θ s t)) u +
            strainH1 x y θ u t * stressF2 k2 (strainH2 x y θ u t) -
            strainH2 x y θ u t * stressF1 k1 (strainH1 x y θ u t) := by
  unfold SatisfiesCosseratBalance; rfl

/-- Equivalence between the moving-frame Cosserat balance laws and Euclidean vector contact-force
balance $\partial_u \mathbf{F} + \mathbf{f} = 0$ plus scalar torque balance. -/
theorem satisfiesCosseratBalance_iff_euclideanForceBalance
    {L k1 k2 k3 γ1 γ2 γ3 : ℝ} {x y θ : ℝ → ℝ → ℝ}
    (hF1 : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
      DifferentiableAt ℝ (fun s ↦ stressF1 k1 (strainH1 x y θ s t)) u)
    (hF2 : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
      DifferentiableAt ℝ (fun s ↦ stressF2 k2 (strainH2 x y θ s t)) u)
    (hθ : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
      DifferentiableAt ℝ (fun s ↦ θ s t) u) :
    SatisfiesCosseratBalance L k1 k2 k3 γ1 γ2 γ3 x y θ ↔
      ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
        deriv (fun s ↦
            stressF1 k1 (strainH1 x y θ s t) • frameE1 (θ s t) +
              stressF2 k2 (strainH2 x y θ s t) • frameE2 (θ s t)) u +
          stokesDragF1 γ1 (velV1 x y θ u t) • frameE1 (θ u t) +
          stokesDragF2 γ2 (velV2 x y θ u t) • frameE2 (θ u t) = 0 ∧
        deriv (fun s ↦ momentM k3 (strainPi θ s t)) u +
          strainH1 x y θ u t * stressF2 k2 (strainH2 x y θ u t) -
          strainH2 x y θ u t * stressF1 k1 (strainH1 x y θ u t) +
          stokesTorqueM γ3 (velOmega θ u t) = 0 := by
  rw [SatisfiesCosseratBalance_def]
  constructor
  · intro hbal u hu t
    obtain ⟨hb1, hb2, hb3⟩ := hbal u hu t
    rw [deriv_contactForce (hF1 u hu t) (hF2 u hu t) (hθ u hu t)]
    simp only [stokesDragF1_apply, stokesDragF2_apply, stokesTorqueM_apply]
    refine ⟨euclidean_fin2_ext ?_ ?_, by linarith⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        frameE1_apply_zero, frameE2_apply_zero, strainPi_def] at *
      linear_combination -(Real.cos (θ u t)) * hb1 + (Real.sin (θ u t)) * hb2
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        frameE1_apply_one, frameE2_apply_one, strainPi_def] at *
      linear_combination -(Real.sin (θ u t)) * hb1 - (Real.cos (θ u t)) * hb2
  · intro hvec u hu t
    obtain ⟨hforce, htorque⟩ := hvec u hu t
    rw [deriv_contactForce (hF1 u hu t) (hF2 u hu t) (hθ u hu t)] at hforce
    have hi1 := congrArg (fun v ↦ inner ℝ v (frameE1 (θ u t))) hforce
    have hi2 := congrArg (fun v ↦ inner ℝ v (frameE2 (θ u t))) hforce
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, inner_frameE1_self,
      inner_frameE2_self, inner_frameE1_frameE2, inner_frameE2_frameE1, stokesDragF1_apply,
      stokesDragF2_apply, stokesTorqueM_apply, strainPi_def] at hi1 hi2 htorque ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Clamped boundary condition at $u = 0$: $x(0, t) = 0$, $y(0, t) = 0$, $\theta(0, t) = 0$. -/
def SatisfiesClampedBC (x y θ : ℝ → ℝ → ℝ) : Prop := ∀ t : ℝ, x 0 t = 0 ∧ y 0 t = 0 ∧ θ 0 t = 0

theorem SatisfiesClampedBC_def (x y θ : ℝ → ℝ → ℝ) :
    SatisfiesClampedBC x y θ ↔ ∀ t : ℝ, x 0 t = 0 ∧ y 0 t = 0 ∧ θ 0 t = 0 := by
  unfold SatisfiesClampedBC; rfl

/-- Follower-force boundary condition at $u = L$: $F_1(L, t) = -\mathcal{F}$, $F_2(L, t) = 0$,
$M(L, t) = 0$. -/
def SatisfiesFollowerBC (L k1 k2 k3 F : ℝ) (x y θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    stressF1 k1 (strainH1 x y θ L t) = -F ∧
    stressF2 k2 (strainH2 x y θ L t) = 0 ∧
    momentM k3 (strainPi θ L t) = 0

theorem SatisfiesFollowerBC_def (L k1 k2 k3 F : ℝ) (x y θ : ℝ → ℝ → ℝ) :
    SatisfiesFollowerBC L k1 k2 k3 F x y θ ↔
      ∀ t : ℝ,
        stressF1 k1 (strainH1 x y θ L t) = -F ∧
        stressF2 k2 (strainH2 x y θ L t) = 0 ∧
        momentM k3 (strainPi θ L t) = 0 := by
  unfold SatisfiesFollowerBC; rfl

/-- Stress-free straight reference configuration $(u, 0, 0)$ has strains $(1, 0, 0)$ and zero
elastic energy. -/
theorem stressFreeReference_strains_and_energy (L k1 k2 k3 t : ℝ) :
    let x : ℝ → ℝ → ℝ := fun u _ ↦ u
    let y : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let θ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (∀ u : ℝ, strainH1 x y θ u t = 1 ∧ strainH2 x y θ u t = 0 ∧ strainPi θ u t = 0) ∧
      elasticEnergy L k1 k2 k3 x y θ t = 0 := by
  dsimp only
  have hstr : ∀ u : ℝ, strainH1 (fun s _ ↦ s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t = 1 ∧
      strainH2 (fun s _ ↦ s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t = 0 ∧
      strainPi (fun _ _ ↦ 0) u t = 0 := fun u ↦ by simp [strainH1_apply, strainH2_apply]
  refine ⟨hstr, ?_⟩
  rw [elasticEnergy_def]
  have hzero : (fun u ↦ elasticEnergyDensity k1 k2 k3
      (strainH1 (fun s _ ↦ s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t)
      (strainH2 (fun s _ ↦ s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t)
      (strainPi (fun _ _ ↦ 0) u t)) = fun _ ↦ 0 := by
    ext u; obtain ⟨h1, h2, h3⟩ := hstr u; rw [h1, h2, h3, elasticEnergyDensity_def]; ring
  rw [hzero, intervalIntegral.integral_zero]

/-- Base-state axial compression ratio $\nu = 1 - \mathcal{F} / k_1$. -/
noncomputable def baseCompression (F k1 : ℝ) : ℝ := 1 - F / k1

theorem baseCompression_def (F k1 : ℝ) : baseCompression F k1 = 1 - F / k1 := by
  unfold baseCompression; rfl

@[simp, grind =]
theorem baseCompression_apply (F k1 : ℝ) : baseCompression F k1 = 1 - F / k1 :=
  baseCompression_def F k1

/-- Compressed straight centerline axial coordinate $x^{(0)}(u) = \nu u$. -/
def baseX (ν u : ℝ) : ℝ := ν * u

theorem baseX_def (ν u : ℝ) : baseX ν u = ν * u := by unfold baseX; rfl

@[simp, grind =]
theorem baseX_apply (ν u : ℝ) : baseX ν u = ν * u := baseX_def ν u

/-- The compressed straight base state $(\nu u, 0, 0)$ satisfies exact Cosserat balance and both
boundary conditions whenever $k_1 \neq 0$. -/
theorem baseState_equilibrium {L k1 k2 k3 γ1 γ2 γ3 F : ℝ} (hk1 : k1 ≠ 0) :
    let x0 : ℝ → ℝ → ℝ := fun u _ ↦ baseX (baseCompression F k1) u
    let y0 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let θ0 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    SatisfiesCosseratBalance L k1 k2 k3 γ1 γ2 γ3 x0 y0 θ0 ∧
      SatisfiesClampedBC x0 y0 θ0 ∧ SatisfiesFollowerBC L k1 k2 k3 F x0 y0 θ0 := by
  dsimp only
  have hdx : ∀ u : ℝ, deriv (fun s ↦ baseX (baseCompression F k1) s) u = 1 - F / k1 := fun u ↦
    deriv_const_mul_id (1 - F / k1) (x := u)
  have hh1 : ∀ u t : ℝ,
      strainH1 (fun s _ ↦ baseX (baseCompression F k1) s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t =
        1 - F / k1 := fun u t ↦ by rw [strainH1_apply, hdx u]; simp
  have hh2 : ∀ u t : ℝ,
      strainH2 (fun s _ ↦ baseX (baseCompression F k1) s) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t = 0 :=
    fun u t ↦ by rw [strainH2_apply, hdx u]; simp
  have hF1 : ∀ u t : ℝ, stressF1 k1 (strainH1 (fun s _ ↦ baseX (baseCompression F k1) s)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t) = -F :=
    fun u t ↦ by rw [hh1 u t, stressF1_apply]; field_simp [hk1]; ring
  have hF2 : ∀ u t : ℝ, stressF2 k2 (strainH2 (fun s _ ↦ baseX (baseCompression F k1) s)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u t) = 0 :=
    fun u t ↦ by rw [hh2 u t, stressF2_apply, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [SatisfiesCosseratBalance_def]; intro u _ t
    have hF1_fun : (fun s ↦ stressF1 k1
        (strainH1 (fun r _ ↦ baseX (baseCompression F k1) r) (fun _ _ ↦ 0) (fun _ _ ↦ 0) s t)) =
        fun _ ↦ -F := funext fun s ↦ hF1 s t
    have hF2_fun : (fun s ↦ stressF2 k2
        (strainH2 (fun r _ ↦ baseX (baseCompression F k1) r) (fun _ _ ↦ 0) (fun _ _ ↦ 0) s t)) =
        fun _ ↦ 0 := funext fun s ↦ hF2 s t
    rw [hF1_fun, hF2_fun, hh2 u t]; simp [velV1_apply, velV2_apply]
  · rw [SatisfiesClampedBC_def]; intro t; simp [baseX_apply]
  · rw [SatisfiesFollowerBC_def]; intro t; exact ⟨hF1 L t, hF2 L t, by simp⟩

/-! ### Section 4: Nondimensionalization -/

/-- Dimensionless stretch stiffness ratio $\tilde{k}_1 = k_1 L^2 / k_3$. -/
noncomputable def dimlessK1 (k1 k3 L : ℝ) : ℝ := k1 * L ^ 2 / k3
theorem dimlessK1_def (k1 k3 L : ℝ) : dimlessK1 k1 k3 L = k1 * L ^ 2 / k3 := by
  unfold dimlessK1; rfl
@[simp, grind =] theorem dimlessK1_apply (k1 k3 L : ℝ) : dimlessK1 k1 k3 L = k1 * L ^ 2 / k3 :=
  dimlessK1_def k1 k3 L

/-- Dimensionless shear stiffness ratio $\tilde{k}_2 = k_2 L^2 / k_3$. -/
noncomputable def dimlessK2 (k2 k3 L : ℝ) : ℝ := k2 * L ^ 2 / k3
theorem dimlessK2_def (k2 k3 L : ℝ) : dimlessK2 k2 k3 L = k2 * L ^ 2 / k3 := by
  unfold dimlessK2; rfl
@[simp, grind =] theorem dimlessK2_apply (k2 k3 L : ℝ) : dimlessK2 k2 k3 L = k2 * L ^ 2 / k3 :=
  dimlessK2_def k2 k3 L

/-- Dimensionless longitudinal-to-transverse drag ratio $\tilde{\gamma}_1 = \gamma_1 / \gamma_2$. -/
noncomputable def dimlessGamma1 (γ1 γ2 : ℝ) : ℝ := γ1 / γ2
theorem dimlessGamma1_def (γ1 γ2 : ℝ) : dimlessGamma1 γ1 γ2 = γ1 / γ2 := by
  unfold dimlessGamma1; rfl
@[simp, grind =] theorem dimlessGamma1_apply (γ1 γ2 : ℝ) : dimlessGamma1 γ1 γ2 = γ1 / γ2 :=
  dimlessGamma1_def γ1 γ2

/-- Dimensionless rotational drag ratio $\tilde{\gamma}_3 = \gamma_3 / (\gamma_2 L^2)$. -/
noncomputable def dimlessGamma3 (γ3 γ2 L : ℝ) : ℝ := γ3 / (γ2 * L ^ 2)
theorem dimlessGamma3_def (γ3 γ2 L : ℝ) : dimlessGamma3 γ3 γ2 L = γ3 / (γ2 * L ^ 2) := by
  unfold dimlessGamma3; rfl
@[simp, grind =] theorem dimlessGamma3_apply (γ3 γ2 L : ℝ) :
    dimlessGamma3 γ3 γ2 L = γ3 / (γ2 * L ^ 2) := dimlessGamma3_def γ3 γ2 L

/-- Dimensionless follower-force control parameter $\tilde{\mathcal{F}} = \mathcal{F} L^2 / k_3$. -/
noncomputable def dimlessForce (F k3 L : ℝ) : ℝ := F * L ^ 2 / k3
theorem dimlessForce_def (F k3 L : ℝ) : dimlessForce F k3 L = F * L ^ 2 / k3 := by
  unfold dimlessForce; rfl
@[simp, grind =] theorem dimlessForce_apply (F k3 L : ℝ) :
    dimlessForce F k3 L = F * L ^ 2 / k3 := dimlessForce_def F k3 L

/-- Dimensionless Cosserat balance laws on $u \in [0, 1]$, $t \in \mathbb{R}$. -/
def SatisfiesDimlessCosseratBalance (kt1 kt2 gt1 gt3 : ℝ) (x y θ : ℝ → ℝ → ℝ) : Prop :=
  SatisfiesCosseratBalance 1 kt1 kt2 1 gt1 1 gt3 x y θ

theorem SatisfiesDimlessCosseratBalance_def (kt1 kt2 gt1 gt3 : ℝ) (x y θ : ℝ → ℝ → ℝ) :
    SatisfiesDimlessCosseratBalance kt1 kt2 gt1 gt3 x y θ ↔
      SatisfiesCosseratBalance 1 kt1 kt2 1 gt1 1 gt3 x y θ := by
  unfold SatisfiesDimlessCosseratBalance; rfl

/-- Dimensionless follower-force boundary condition at $u = 1$. -/
def SatisfiesDimlessFollowerBC (kt1 kt2 Ft : ℝ) (x y θ : ℝ → ℝ → ℝ) : Prop :=
  SatisfiesFollowerBC 1 kt1 kt2 1 Ft x y θ

theorem SatisfiesDimlessFollowerBC_def (kt1 kt2 Ft : ℝ) (x y θ : ℝ → ℝ → ℝ) :
    SatisfiesDimlessFollowerBC kt1 kt2 Ft x y θ ↔
      SatisfiesFollowerBC 1 kt1 kt2 1 Ft x y θ := by
  unfold SatisfiesDimlessFollowerBC; rfl

/-- Exact space-time rescaling equivalence between dimensional and dimensionless Cosserat rod
dynamics and boundary conditions under $\tilde{u} = u / L$ and
$\tilde{t} = t / (\gamma_2 L^4 / k_3)$ for $L > 0$, $k_3 > 0$, $\gamma_2 > 0$. -/
theorem satisfiesDimlessCosserat_iff_rescaled
    {L k1 k2 k3 γ1 γ2 γ3 F : ℝ} (hL : 0 < L) (hk3 : 0 < k3) (hγ2 : 0 < γ2)
    (x y θ : ℝ → ℝ → ℝ) :
    let Tscale : ℝ := γ2 * L ^ 4 / k3
    let x_nd : ℝ → ℝ → ℝ := fun u t ↦ x (L * u) (Tscale * t) / L
    let y_nd : ℝ → ℝ → ℝ := fun u t ↦ y (L * u) (Tscale * t) / L
    let θ_nd : ℝ → ℝ → ℝ := fun u t ↦ θ (L * u) (Tscale * t)
    (SatisfiesDimlessCosseratBalance (dimlessK1 k1 k3 L) (dimlessK2 k2 k3 L)
        (dimlessGamma1 γ1 γ2) (dimlessGamma3 γ3 γ2 L) x_nd y_nd θ_nd ↔
      SatisfiesCosseratBalance L k1 k2 k3 γ1 γ2 γ3 x y θ) ∧
    (SatisfiesClampedBC x_nd y_nd θ_nd ↔ SatisfiesClampedBC x y θ) ∧
    (SatisfiesDimlessFollowerBC (dimlessK1 k1 k3 L) (dimlessK2 k2 k3 L)
        (dimlessForce F k3 L) x_nd y_nd θ_nd ↔
      SatisfiesFollowerBC L k1 k2 k3 F x y θ) := by
  dsimp only
  let Tscale : ℝ := γ2 * L ^ 4 / k3
  let x_nd : ℝ → ℝ → ℝ := fun u t ↦ x (L * u) (Tscale * t) / L
  let y_nd : ℝ → ℝ → ℝ := fun u t ↦ y (L * u) (Tscale * t) / L
  let θ_nd : ℝ → ℝ → ℝ := fun u t ↦ θ (L * u) (Tscale * t)
  have hL_ne : L ≠ 0 := hL.ne'; have hk3_ne : k3 ≠ 0 := hk3.ne'; have hγ2_ne : γ2 ≠ 0 := hγ2.ne'
  have hT_ne : Tscale ≠ 0 := (by positivity : 0 < Tscale).ne'
  have hdx : ∀ u t : ℝ, deriv (fun s ↦ x_nd s t) u = deriv (fun s ↦ x s (Tscale * t)) (L * u) :=
    fun u t ↦ by dsimp only [x_nd]; rw [deriv_div_const,
      deriv_comp_mul_left L (fun s ↦ x s (Tscale * t)) u]; simp [smul_eq_mul, hL_ne]
  have hdy : ∀ u t : ℝ, deriv (fun s ↦ y_nd s t) u = deriv (fun s ↦ y s (Tscale * t)) (L * u) :=
    fun u t ↦ by dsimp only [y_nd]; rw [deriv_div_const,
      deriv_comp_mul_left L (fun s ↦ y s (Tscale * t)) u]; simp [smul_eq_mul, hL_ne]
  have hdθ : ∀ u t : ℝ, deriv (fun s ↦ θ_nd s t) u = L * deriv (fun s ↦ θ s (Tscale * t)) (L * u) :=
    fun u t ↦ by simpa [θ_nd, smul_eq_mul] using deriv_comp_mul_left L (fun s ↦ θ s (Tscale * t)) u
  have hh1 : ∀ u t : ℝ, strainH1 x_nd y_nd θ_nd u t = strainH1 x y θ (L * u) (Tscale * t) :=
    fun u t ↦ by simp [strainH1_apply, hdx u t, hdy u t, θ_nd]
  have hh2 : ∀ u t : ℝ, strainH2 x_nd y_nd θ_nd u t = strainH2 x y θ (L * u) (Tscale * t) :=
    fun u t ↦ by simp [strainH2_apply, hdx u t, hdy u t, θ_nd]
  have hpi : ∀ u t : ℝ, strainPi θ_nd u t = L * strainPi θ (L * u) (Tscale * t) :=
    fun u t ↦ by rw [strainPi_def, strainPi_def, hdθ u t]
  have hv1 : ∀ u t : ℝ,
      velV1 x_nd y_nd θ_nd u t = (Tscale / L) * velV1 x y θ (L * u) (Tscale * t) :=
    fun u t ↦ by
      rw [velV1_apply, velV1_apply]; dsimp only [x_nd, y_nd, θ_nd]
      rw [deriv_div_const, deriv_div_const, deriv_comp_mul_left Tscale (fun τ ↦ x (L * u) τ) t,
        deriv_comp_mul_left Tscale (fun τ ↦ y (L * u) τ) t]
      simp only [smul_eq_mul]; ring
  have hv2 : ∀ u t : ℝ,
      velV2 x_nd y_nd θ_nd u t = (Tscale / L) * velV2 x y θ (L * u) (Tscale * t) :=
    fun u t ↦ by
      rw [velV2_apply, velV2_apply]; dsimp only [x_nd, y_nd, θ_nd]
      rw [deriv_div_const, deriv_div_const, deriv_comp_mul_left Tscale (fun τ ↦ x (L * u) τ) t,
        deriv_comp_mul_left Tscale (fun τ ↦ y (L * u) τ) t]
      simp only [smul_eq_mul]; ring
  have hω : ∀ u t : ℝ, velOmega θ_nd u t = Tscale * velOmega θ (L * u) (Tscale * t) := fun u t ↦ by
    rw [velOmega_def, velOmega_def]
    simpa [θ_nd, smul_eq_mul] using deriv_comp_mul_left Tscale (fun τ ↦ θ (L * u) τ) t
  have hdF1 : ∀ u t : ℝ,
      deriv (fun s ↦ stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd s t)) u =
        (L ^ 3 / k3) * deriv (fun s ↦ stressF1 k1 (strainH1 x y θ s (Tscale * t))) (L * u) := by
    intro u t
    have hfun : (fun s ↦ stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd s t)) =
        fun s ↦ (L ^ 2 / k3) * stressF1 k1 (strainH1 x y θ (L * s) (Tscale * t)) := by
      ext s; rw [hh1 s t, stressF1_apply, stressF1_apply, dimlessK1_apply]; ring
    rw [hfun, deriv_const_mul_field,
      deriv_comp_mul_left L (fun s ↦ stressF1 k1 (strainH1 x y θ s (Tscale * t))) u]
    simp only [smul_eq_mul]; ring
  have hdF2 : ∀ u t : ℝ,
      deriv (fun s ↦ stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd s t)) u =
        (L ^ 3 / k3) * deriv (fun s ↦ stressF2 k2 (strainH2 x y θ s (Tscale * t))) (L * u) := by
    intro u t
    have hfun : (fun s ↦ stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd s t)) =
        fun s ↦ (L ^ 2 / k3) * stressF2 k2 (strainH2 x y θ (L * s) (Tscale * t)) := by
      ext s; rw [hh2 s t, stressF2_apply, stressF2_apply, dimlessK2_apply]; ring
    rw [hfun, deriv_const_mul_field,
      deriv_comp_mul_left L (fun s ↦ stressF2 k2 (strainH2 x y θ s (Tscale * t))) u]
    simp only [smul_eq_mul]; ring
  have hdM : ∀ u t : ℝ, deriv (fun s ↦ momentM 1 (strainPi θ_nd s t)) u =
      (L ^ 2 / k3) * deriv (fun s ↦ momentM k3 (strainPi θ s (Tscale * t))) (L * u) := by
    intro u t
    have hfun : (fun s ↦ momentM 1 (strainPi θ_nd s t)) =
        fun s ↦ (L / k3) * momentM k3 (strainPi θ (L * s) (Tscale * t)) := by
      ext s; rw [hpi s t, momentM_apply, momentM_apply]; field_simp [hk3_ne]
    rw [hfun, deriv_const_mul_field,
      deriv_comp_mul_left L (fun s ↦ momentM k3 (strainPi θ s (Tscale * t))) u]
    simp only [smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [SatisfiesDimlessCosseratBalance_def, SatisfiesCosseratBalance_def,
      SatisfiesCosseratBalance_def]
    have hpt : ∀ u t : ℝ,
        (dimlessGamma1 γ1 γ2 * velV1 x_nd y_nd θ_nd u t =
          deriv (fun s ↦ stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd s t)) u -
            strainPi θ_nd u t * stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd u t) ∧
        1 * velV2 x_nd y_nd θ_nd u t =
          deriv (fun s ↦ stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd s t)) u +
            strainPi θ_nd u t * stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd u t) ∧
        dimlessGamma3 γ3 γ2 L * velOmega θ_nd u t =
          deriv (fun s ↦ momentM 1 (strainPi θ_nd s t)) u +
            strainH1 x_nd y_nd θ_nd u t *
              stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd u t) -
            strainH2 x_nd y_nd θ_nd u t *
              stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd u t)) ↔
        (γ1 * velV1 x y θ (L * u) (Tscale * t) =
          deriv (fun s ↦ stressF1 k1 (strainH1 x y θ s (Tscale * t))) (L * u) -
            strainPi θ (L * u) (Tscale * t) * stressF2 k2 (strainH2 x y θ (L * u) (Tscale * t)) ∧
        γ2 * velV2 x y θ (L * u) (Tscale * t) =
          deriv (fun s ↦ stressF2 k2 (strainH2 x y θ s (Tscale * t))) (L * u) +
            strainPi θ (L * u) (Tscale * t) * stressF1 k1 (strainH1 x y θ (L * u) (Tscale * t)) ∧
        γ3 * velOmega θ (L * u) (Tscale * t) =
          deriv (fun s ↦ momentM k3 (strainPi θ s (Tscale * t))) (L * u) +
            strainH1 x y θ (L * u) (Tscale * t) *
              stressF2 k2 (strainH2 x y θ (L * u) (Tscale * t)) -
            strainH2 x y θ (L * u) (Tscale * t) *
              stressF1 k1 (strainH1 x y θ (L * u) (Tscale * t))) := by
      intro u t
      rw [hv1 u t, hv2 u t, hω u t, hdF1 u t, hdF2 u t, hdM u t, hh1 u t, hh2 u t, hpi u t]
      simp only [dimlessGamma1_apply, dimlessGamma3_apply, dimlessK1_apply, dimlessK2_apply,
        stressF1_apply, stressF2_apply, Tscale]
      have hc1 : 0 < L ^ 3 / k3 := by positivity
      have hc2 : 0 < L ^ 2 / k3 := by positivity
      constructor
      · rintro ⟨e1, e2, e3⟩
        have e1' : (L ^ 3 / k3) * (γ1 * velV1 x y θ (L * u) (γ2 * L ^ 4 / k3 * t)) =
            (L ^ 3 / k3) * (deriv (fun s ↦ k1 * (strainH1 x y θ s (γ2 * L ^ 4 / k3 * t) - 1))
              (L * u) - strainPi θ (L * u) (γ2 * L ^ 4 / k3 * t) *
              (k2 * strainH2 x y θ (L * u) (γ2 * L ^ 4 / k3 * t))) := by
          field_simp [hL_ne, hk3_ne, hγ2_ne] at e1 ⊢; linarith
        have e2' : (L ^ 3 / k3) * (γ2 * velV2 x y θ (L * u) (γ2 * L ^ 4 / k3 * t)) =
            (L ^ 3 / k3) * (deriv (fun s ↦ k2 * strainH2 x y θ s (γ2 * L ^ 4 / k3 * t))
              (L * u) + strainPi θ (L * u) (γ2 * L ^ 4 / k3 * t) *
              (k1 * (strainH1 x y θ (L * u) (γ2 * L ^ 4 / k3 * t) - 1))) := by
          field_simp [hL_ne, hk3_ne, hγ2_ne] at e2 ⊢; linarith
        have e3' : (L ^ 2 / k3) * (γ3 * velOmega θ (L * u) (γ2 * L ^ 4 / k3 * t)) =
            (L ^ 2 / k3) * (deriv (fun s ↦ momentM k3 (strainPi θ s (γ2 * L ^ 4 / k3 * t)))
              (L * u) + strainH1 x y θ (L * u) (γ2 * L ^ 4 / k3 * t) *
              (k2 * strainH2 x y θ (L * u) (γ2 * L ^ 4 / k3 * t)) -
              strainH2 x y θ (L * u) (γ2 * L ^ 4 / k3 * t) *
              (k1 * (strainH1 x y θ (L * u) (γ2 * L ^ 4 / k3 * t) - 1))) := by
          field_simp [hL_ne, hk3_ne, hγ2_ne] at e3 ⊢; linarith
        exact ⟨mul_left_cancel₀ hc1.ne' e1', mul_left_cancel₀ hc1.ne' e2',
          mul_left_cancel₀ hc2.ne' e3'⟩
      · rintro ⟨e1, e2, e3⟩
        refine ⟨?_, ?_, ?_⟩
        · field_simp [hL_ne, hk3_ne, hγ2_ne] at e1 ⊢; linarith
        · field_simp [hL_ne, hk3_ne, hγ2_ne] at e2 ⊢; linarith
        · field_simp [hL_ne, hk3_ne, hγ2_ne] at e3 ⊢; linarith
    refine ⟨fun hnd u hu t ↦ ?_, fun hd u hu t ↦
      (hpt u t).mpr (hd (L * u) ⟨mul_nonneg hL.le hu.1, by nlinarith [hu.2]⟩ (Tscale * t))⟩
    have h := (hpt (u / L) (t / Tscale)).mp
      (hnd (u / L) ⟨div_nonneg hu.1 hL.le, (div_le_one hL).mpr hu.2⟩ (t / Tscale))
    rwa [mul_div_cancel₀ u hL_ne, mul_div_cancel₀ t hT_ne] at h
  · rw [SatisfiesClampedBC_def, SatisfiesClampedBC_def]
    refine ⟨fun hnd t ↦ ?_, fun hd t ↦ ?_⟩
    · obtain ⟨hx, hy, hθ⟩ := hnd (t / Tscale)
      rw [mul_zero, mul_div_cancel₀ t hT_ne, div_eq_zero_iff] at hx hy
      rw [mul_zero, mul_div_cancel₀ t hT_ne] at hθ
      exact ⟨hx.resolve_right hL_ne, hy.resolve_right hL_ne, hθ⟩
    · obtain ⟨hx, hy, hθ⟩ := hd (Tscale * t)
      rw [mul_zero, hx, hy, hθ, zero_div]; exact ⟨rfl, rfl, rfl⟩
  · rw [SatisfiesDimlessFollowerBC_def, SatisfiesFollowerBC_def, SatisfiesFollowerBC_def]
    have hbc : ∀ t : ℝ,
        (stressF1 (dimlessK1 k1 k3 L) (strainH1 x_nd y_nd θ_nd 1 t) = -dimlessForce F k3 L ∧
          stressF2 (dimlessK2 k2 k3 L) (strainH2 x_nd y_nd θ_nd 1 t) = 0 ∧
          momentM 1 (strainPi θ_nd 1 t) = 0) ↔
        (stressF1 k1 (strainH1 x y θ L (Tscale * t)) = -F ∧
          stressF2 k2 (strainH2 x y θ L (Tscale * t)) = 0 ∧
          momentM k3 (strainPi θ L (Tscale * t)) = 0) := by
      intro t; rw [hh1 1 t, hh2 1 t, hpi 1 t, mul_one]
      simp only [dimlessK1_apply, dimlessK2_apply, dimlessForce_apply, stressF1_apply,
        stressF2_apply, momentM_apply]
      have hc : 0 < L ^ 2 / k3 := by positivity
      constructor
      · rintro ⟨e1, e2, e3⟩; refine ⟨?_, ?_, ?_⟩
        · have e1' : (L ^ 2 / k3) * (k1 * (strainH1 x y θ L (Tscale * t) - 1)) =
              (L ^ 2 / k3) * (-F) := by field_simp [hL_ne, hk3_ne] at e1 ⊢; linarith
          exact mul_left_cancel₀ hc.ne' e1'
        · have e2' : (L ^ 2 / k3) * (k2 * strainH2 x y θ L (Tscale * t)) = 0 := by
            linear_combination e2
          exact (mul_eq_zero.mp e2').resolve_left hc.ne'
        · have hp : strainPi θ L (Tscale * t) = 0 := by nlinarith
          rw [hp, mul_zero]
      · rintro ⟨e1, e2, e3⟩; refine ⟨?_, ?_, ?_⟩
        · field_simp [hL_ne, hk3_ne] at e1 ⊢; linarith
        · linear_combination (L ^ 2 / k3) * e2
        · have hp : strainPi θ L (Tscale * t) = 0 := (mul_eq_zero.mp e3).resolve_left hk3_ne
          rw [hp, mul_zero, mul_zero]
    refine ⟨fun hnd t ↦ ?_, fun hd t ↦ (hbc t).mpr (hd (Tscale * t))⟩
    have h := (hbc (t / Tscale)).mp (hnd (t / Tscale))
    rwa [mul_div_cancel₀ t hT_ne] at h

end Papers.arxiv_2605_14702
