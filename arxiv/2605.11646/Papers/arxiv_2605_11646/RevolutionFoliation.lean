module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.CyclicSurface

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Revolution Foliations, Horizontal Circle Charts, and Planar Witnesses

Coaxial revolution foliations (`RevolutionFoliation`), standard horizontal-plane circle charts
(`horizCircleParam`, `horizCircleFoliation`), rotational symmetry characterizations via vanishing
center derivatives, and concrete planar witnesses (`horizPlaneFoliation`, `obliquePlaneFoliation`).

## Main declarations

- `RevolutionFoliation`, `RevolutionFoliation.axisDir`, `RevolutionFoliation.toCyclicFoliation`,
  `RevolutionFoliation.normalCross_toCyclicFoliation`,
  `RevolutionFoliation.hasParallelPlanes_toCyclicFoliation`,
  `RevolutionFoliation.rotateAroundAxis_toCyclicFoliation_param`,
  `RevolutionFoliation.isSurfaceOfRevolutionAround`.
- `horizCircleParam`, `horizCircleParam_def`, `horizCircleParam_eq_circleParam`,
  `paramTangent_horizCircleParam_zero`, `paramTangent_horizCircleParam_one`,
  `normalCross_horizCircleParam`, `normalCross_horizCircleParam_ne_zero`.
- `horizCircleFoliation`, `hasHorizontalPlanes_horizCircleFoliation`,
  `hasDistinctPlanes_horizCircleFoliation`,
  `exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_const`,
  `exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_deriv_eq_zero`.
- `horizPlaneFoliation`, `obliquePlaneFoliation`, and their geometric properties.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Sections 1, 3 (Equation (12)), 4 (including Section 4.2), and 5.

## Notes

`obliquePlaneFoliation` provides the concrete non-horizontal planar surface of revolution used in
`README.md#formalization-notes` to witness the omitted non-planar hypothesis in Theorems 1.3,
1.6 (for `Λ = 0`), and Corollary 1.4.
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A **smooth coaxial foliation by circles of revolution** in `ℝ³` around the axis through
`axisPoint` with right-handed orthonormal radial basis `(frame1, frame2)`, axial profile `height`,
and radial profile `radius > 0` satisfying `(radius')² + (height')² > 0` on `domain`. -/
@[ext]
structure RevolutionFoliation where
  /-- Parameter domain `I ⊆ ℝ` of the profile curve. -/
  domain : Set ℝ
  /-- Base point `p₀ ∈ ℝ³` on the rotation axis. -/
  axisPoint : ℝ³
  /-- First constant unit radial basis vector orthogonal to the axis. -/
  frame1 : ℝ³
  /-- Second constant unit radial basis vector orthogonal to the axis and `frame1`. -/
  frame2 : ℝ³
  /-- Signed height `s ↦ h(s)` of the `s`-th circle center along `axisDir`. -/
  height : ℝ → ℝ
  /-- Strictly positive circle radius `s ↦ r(s) > 0`. -/
  radius : ℝ → ℝ
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Nonemptiness of `domain`. -/
  nonempty_domain : domain.Nonempty
  /-- Preconnectedness of `domain`. -/
  isPreconnected_domain : IsPreconnected domain
  /-- Smoothness (`C^∞`) of `height` on `domain`. -/
  smooth_height : ContDiffOn ℝ ⊤ height domain
  /-- Smoothness (`C^∞`) of `radius` on `domain`. -/
  smooth_radius : ContDiffOn ℝ ⊤ radius domain
  /-- Unit norm of `frame1`. -/
  norm_frame1 : ‖frame1‖ = 1
  /-- Unit norm of `frame2`. -/
  norm_frame2 : ‖frame2‖ = 1
  /-- Orthogonality of `frame1` and `frame2`. -/
  inner_frame1_frame2 : inner ℝ frame1 frame2 = 0
  /-- Strict positivity of `radius` on `domain`. -/
  radius_pos : ∀ s ∈ domain, 0 < radius s
  /-- Profile immersion condition: `deriv radius s ≠ 0 ∨ deriv height s ≠ 0` on `domain`. -/
  deriv_ne_zero : ∀ s ∈ domain, deriv radius s ≠ 0 ∨ deriv height s ≠ 0

namespace RevolutionFoliation

/-- Unit rotation-axis direction `frame1 × frame2` of `R : RevolutionFoliation`. -/
noncomputable def axisDir (R : RevolutionFoliation) : ℝ³ :=
  toLp 2 (ofLp R.frame1 ⨯₃ ofLp R.frame2)

/-- Defining formula for `RevolutionFoliation.axisDir`. -/
theorem axisDir_def (R : RevolutionFoliation) :
    R.axisDir = toLp 2 (ofLp R.frame1 ⨯₃ ofLp R.frame2) := by rfl

@[simp] theorem norm_axisDir (R : RevolutionFoliation) : ‖R.axisDir‖ = 1 :=
  (TauCeti.cross_orthonormal R.norm_frame1 R.norm_frame2 R.inner_frame1_frame2).1

@[simp] theorem inner_frame1_axisDir (R : RevolutionFoliation) :
    inner ℝ R.frame1 R.axisDir = 0 := by
  simp [axisDir_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]

@[simp] theorem inner_axisDir_frame1 (R : RevolutionFoliation) :
    inner ℝ R.axisDir R.frame1 = 0 := by rw [real_inner_comm, inner_frame1_axisDir]

@[simp] theorem inner_frame2_axisDir (R : RevolutionFoliation) :
    inner ℝ R.frame2 R.axisDir = 0 := by
  simp [axisDir_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]

@[simp] theorem inner_axisDir_frame2 (R : RevolutionFoliation) :
    inner ℝ R.axisDir R.frame2 = 0 := by rw [real_inner_comm, inner_frame2_axisDir]

private lemma normalCross_revolution_formula (R : RevolutionFoliation) {s : ℝ}
    (hs : s ∈ R.domain) (θ : ℝ) :
    normalCross (circleParam (fun t ↦ R.axisPoint + R.height t • R.axisDir)
        (fun _ ↦ R.frame1) (fun _ ↦ R.frame2) R.radius) (toLp 2 ![s, θ]) =
      R.radius s • (-deriv R.height s • (Real.cos θ • R.frame1 + Real.sin θ • R.frame2) +
        deriv R.radius s • R.axisDir) := by
  have hh_diff : DifferentiableAt ℝ R.height s :=
    (R.smooth_height.contDiffAt (R.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)
  have hr_diff : DifferentiableAt ℝ R.radius s :=
    (R.smooth_radius.contDiffAt (R.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)
  have hc_hd : HasDerivAt (fun t ↦ R.axisPoint + R.height t • R.axisDir)
      (deriv R.height s • R.axisDir) s := by
    simpa only [zero_add] using
      (hasDerivAt_const s R.axisPoint).fun_add (hh_diff.hasDerivAt.smul_const R.axisDir)
  have hu₁_hd := hasDerivAt_const s R.frame1
  have hu₂_hd := hasDerivAt_const s R.frame2
  have h0 := paramTangent_circleParam_zero hc_hd.differentiableAt hu₁_hd.differentiableAt
    hu₂_hd.differentiableAt hr_diff θ
  have h1 := paramTangent_circleParam_one hc_hd.differentiableAt hu₁_hd.differentiableAt
    hu₂_hd.differentiableAt hr_diff θ
  rw [hc_hd.deriv, hu₁_hd.deriv, hu₂_hd.deriv] at h0
  simp only [smul_zero, add_zero] at h0
  have hcr := cross_orthonormal_ofLp R.norm_frame1 R.norm_frame2 R.inner_frame1_frame2
  have h21 : ofLp R.frame2 ⨯₃ ofLp R.frame1 = -(ofLp R.frame1 ⨯₃ ofLp R.frame2) :=
    (cross_anticomm (ofLp R.frame1) (ofLp R.frame2)).symm
  rw [normalCross_def, h0, h1]
  ext k
  simp only [axisDir_def, ofLp_add, ofLp_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, cross_self, hcr.1, hcr.2, h21, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  linear_combination
    R.radius s * deriv R.radius s * (ofLp R.frame1 ⨯₃ ofLp R.frame2) k * Real.cos_sq_add_sin_sq θ

/-- Underlying `CyclicFoliation` of `R : RevolutionFoliation`. -/
noncomputable def toCyclicFoliation (R : RevolutionFoliation) : CyclicFoliation where
  domain := R.domain
  center s := R.axisPoint + R.height s • R.axisDir
  frame1 _ := R.frame1
  frame2 _ := R.frame2
  radius := R.radius
  isOpen_domain := R.isOpen_domain
  nonempty_domain := R.nonempty_domain
  isPreconnected_domain := R.isPreconnected_domain
  smooth_center := contDiffOn_const.add (R.smooth_height.smul contDiffOn_const)
  smooth_frame1 := contDiffOn_const
  smooth_frame2 := contDiffOn_const
  smooth_radius := R.smooth_radius
  norm_frame1 _ _ := R.norm_frame1
  norm_frame2 _ _ := R.norm_frame2
  inner_frame1_frame2 _ _ := R.inner_frame1_frame2
  radius_pos := R.radius_pos
  regular s hs θ := by
    rw [R.normalCross_revolution_formula hs θ]
    intro hzero
    rcases smul_eq_zero.mp hzero with hr0 | hvec0
    · exact (R.radius_pos s hs).ne' hr0
    · have h_ax := congrArg (inner ℝ R.axisDir) hvec0
      rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_axisDir_frame1,
        inner_axisDir_frame2, real_inner_self_eq_norm_sq, R.norm_axisDir] at h_ax
      have hdr : deriv R.radius s = 0 := by linarith
      rw [hdr, zero_smul, add_zero, neg_smul, neg_eq_zero, smul_eq_zero] at hvec0
      have hdh : deriv R.height s = 0 := hvec0.resolve_right fun her ↦ by
        have h1 := norm_cos_smul_add_sin_smul_eq_one R.norm_frame1 R.norm_frame2
          R.inner_frame1_frame2 θ
        rw [her, norm_zero] at h1; norm_num at h1
      exact (R.deriv_ne_zero s hs).elim (· hdr) (· hdh)

@[simp, grind =] theorem toCyclicFoliation_domain (R : RevolutionFoliation) :
    R.toCyclicFoliation.domain = R.domain := by rfl
@[simp, grind =] theorem toCyclicFoliation_center (R : RevolutionFoliation) (s : ℝ) :
    R.toCyclicFoliation.center s = R.axisPoint + R.height s • R.axisDir := by rfl
@[simp, grind =] theorem toCyclicFoliation_frame1 (R : RevolutionFoliation) (s : ℝ) :
    R.toCyclicFoliation.frame1 s = R.frame1 := by rfl
@[simp, grind =] theorem toCyclicFoliation_frame2 (R : RevolutionFoliation) (s : ℝ) :
    R.toCyclicFoliation.frame2 s = R.frame2 := by rfl
@[simp, grind =] theorem toCyclicFoliation_radius (R : RevolutionFoliation) :
    R.toCyclicFoliation.radius = R.radius := by rfl
@[simp, grind =] theorem toCyclicFoliation_planeNormal (R : RevolutionFoliation) (s : ℝ) :
    R.toCyclicFoliation.planeNormal s = R.axisDir := by
  rw [CyclicFoliation.planeNormal_def, axisDir_def]; rfl

/-- Closed-form cross-product normal of `R.toCyclicFoliation.param` at `(s, θ)` on `R.domain`. -/
theorem normalCross_toCyclicFoliation (R : RevolutionFoliation) {s : ℝ} (hs : s ∈ R.domain)
    (θ : ℝ) :
    normalCross R.toCyclicFoliation.param (toLp 2 ![s, θ]) =
      R.radius s • (-deriv R.height s • (Real.cos θ • R.frame1 + Real.sin θ • R.frame2) +
        deriv R.radius s • R.axisDir) := by
  rw [CyclicFoliation.param_def]
  exact R.normalCross_revolution_formula hs θ

/-- Every `RevolutionFoliation` has mutually parallel circle planes orthogonal to `R.axisDir`. -/
theorem hasParallelPlanes_toCyclicFoliation (R : RevolutionFoliation) :
    R.toCyclicFoliation.HasParallelPlanes := by
  rw [CyclicFoliation.hasParallelPlanes_iff_planeNormal_eq]; intro _ _ _ _; simp

/-- Rotating `R.toCyclicFoliation.param (s, θ)` around `(R.axisPoint, R.axisDir)` by angle `ψ`
shifts the angular parameter `θ` to `θ + ψ`. -/
theorem rotateAroundAxis_toCyclicFoliation_param (R : RevolutionFoliation) (ψ s θ : ℝ) :
    rotateAroundAxis R.axisPoint R.axisDir ψ (R.toCyclicFoliation.param (toLp 2 ![s, θ])) =
      R.toCyclicFoliation.param (toLp 2 ![s, θ + ψ]) := by
  have hv_sq : inner ℝ R.axisDir R.axisDir = 1 := by
    rw [real_inner_self_eq_norm_sq, R.norm_axisDir, one_pow]
  have hcr := cross_orthonormal_ofLp R.norm_frame1 R.norm_frame2 R.inner_frame1_frame2
  have hsub : R.toCyclicFoliation.param (toLp 2 ![s, θ]) - R.axisPoint =
      R.height s • R.axisDir + R.radius s • (Real.cos θ • R.frame1 + Real.sin θ • R.frame2) := by
    rw [CyclicFoliation.param_apply, toCyclicFoliation_center, toCyclicFoliation_radius,
      toCyclicFoliation_frame1, toCyclicFoliation_frame2]
    change (R.axisPoint + R.height s • R.axisDir) + _ - R.axisPoint = _; abel
  have hinner : inner ℝ (R.toCyclicFoliation.param (toLp 2 ![s, θ]) - R.axisPoint) R.axisDir =
      R.height s := by
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, R.inner_frame1_axisDir, R.inner_frame2_axisDir,
      hv_sq]; ring
  have hperp : R.toCyclicFoliation.param (toLp 2 ![s, θ]) - R.axisPoint -
      inner ℝ (R.toCyclicFoliation.param (toLp 2 ![s, θ]) - R.axisPoint) R.axisDir • R.axisDir =
      R.radius s • (Real.cos θ • R.frame1 + Real.sin θ • R.frame2) := by
    rw [hinner, hsub, add_sub_cancel_left]
  have hcross : toLp 2
      (ofLp R.axisDir ⨯₃ ofLp (R.toCyclicFoliation.param (toLp 2 ![s, θ]) - R.axisPoint)) =
      R.radius s • (Real.cos θ • R.frame2 - Real.sin θ • R.frame1) := by
    ext k
    rw [hsub]
    simp only [axisDir_def, ofLp_toLp, ofLp_add, ofLp_sub, ofLp_smul, map_add, map_smul,
      cross_self, hcr.1, hcr.2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    ring
  rw [rotateAroundAxis_def, hperp, hinner, hcross, CyclicFoliation.param_apply,
    toCyclicFoliation_center, toCyclicFoliation_radius, toCyclicFoliation_frame1,
    toCyclicFoliation_frame2]
  change _ = (R.axisPoint + R.height s • R.axisDir) +
      R.radius s • (Real.cos (θ + ψ) • R.frame1 + Real.sin (θ + ψ) • R.frame2)
  rw [Real.cos_add, Real.sin_add]; ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The geometric surface `R.toCyclicFoliation.surface` of any `RevolutionFoliation` is a surface
of revolution around `(R.axisPoint, R.axisDir)`. -/
theorem isSurfaceOfRevolutionAround (R : RevolutionFoliation) :
    IsSurfaceOfRevolutionAround R.toCyclicFoliation.surface R.axisPoint R.axisDir := by
  rw [isSurfaceOfRevolutionAround_iff]
  refine ⟨R.norm_axisDir, fun ψ x hx ↦ ?_⟩
  rw [CyclicFoliation.mem_surface_iff] at hx ⊢
  rcases hx with ⟨s, hs, θ, rfl⟩
  exact ⟨s, hs, θ + ψ, (R.rotateAroundAxis_toCyclicFoliation_param ψ s θ).symm⟩

end RevolutionFoliation

/-! ### Horizontal-Plane Circle Foliations (`horizCircleParam` and `horizCircleFoliation`) -/

/-- **Horizontal-plane circle chart (`(a(s) + r(s) cos θ, b(s) + r(s) sin θ, s)`).** Standard
parametrization of a surface foliated by circles of radius `r(s)` centered at `(a(s), b(s), s)` in
the horizontal planes `z = s`. -/
noncomputable def horizCircleParam (a b r : ℝ → ℝ) : ℝ² → ℝ³ :=
  fun p ↦ toLp 2 ![a (p 0) + r (p 0) * Real.cos (p 1), b (p 0) + r (p 0) * Real.sin (p 1), p 0]

/-- Defining formula for `horizCircleParam`. -/
theorem horizCircleParam_def (a b r : ℝ → ℝ) :
    horizCircleParam a b r = fun p ↦ toLp 2
      ![a (p 0) + r (p 0) * Real.cos (p 1), b (p 0) + r (p 0) * Real.sin (p 1), p 0] := by rfl

@[simp, grind =] theorem horizCircleParam_apply_zero (a b r : ℝ → ℝ) (p : ℝ²) :
    horizCircleParam a b r p 0 = a (p 0) + r (p 0) * Real.cos (p 1) := by rfl
@[simp, grind =] theorem horizCircleParam_apply_one (a b r : ℝ → ℝ) (p : ℝ²) :
    horizCircleParam a b r p 1 = b (p 0) + r (p 0) * Real.sin (p 1) := by rfl
@[simp, grind =] theorem horizCircleParam_apply_two (a b r : ℝ → ℝ) (p : ℝ²) :
    horizCircleParam a b r p 2 = p 0 := by rfl

/-- Identification of `horizCircleParam a b r` with `circleParam` along `(e₀, e₁)`. -/
theorem horizCircleParam_eq_circleParam (a b r : ℝ → ℝ) :
    horizCircleParam a b r = circleParam (fun s ↦ toLp 2 ![a s, b s, s])
      (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ EuclideanSpace.single 1 1) r := by
  funext p; ext k; fin_cases k <;> simp

private lemma hasDerivAt_horizCenter {a b : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) :
    HasDerivAt (fun t ↦ (toLp 2 ![a t, b t, t] : ℝ³)) (toLp 2 ![deriv a s, deriv b s, 1]) s := by
  have heq : (fun t ↦ (toLp 2 ![a t, b t, t] : ℝ³)) = fun t ↦
      a t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        b t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext t; ext k; fin_cases k <;> simp
  rw [heq]
  refine (((ha.hasDerivAt.smul_const _).add (hb.hasDerivAt.smul_const _)).add
    ((hasDerivAt_id s).smul_const _)).congr_deriv ?_
  ext k; fin_cases k <;> simp

/-- First coordinate tangent `∂_s X(s, θ)` of `horizCircleParam a b r`. -/
theorem paramTangent_horizCircleParam_zero {a b r : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    paramTangent (horizCircleParam a b r) (toLp 2 ![s, θ]) 0 =
      toLp 2 ![deriv a s + deriv r s * Real.cos θ, deriv b s + deriv r s * Real.sin θ, 1] := by
  have hc := hasDerivAt_horizCenter ha hb
  have hu₁ := hasDerivAt_const s (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hu₂ := hasDerivAt_const s (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [horizCircleParam_eq_circleParam, paramTangent_circleParam_zero hc.differentiableAt
    hu₁.differentiableAt hu₂.differentiableAt hr, hc.deriv, hu₁.deriv, hu₂.deriv]
  ext k; fin_cases k <;> simp

/-- Second coordinate tangent `∂_θ X(s, θ)` of `horizCircleParam a b r`. -/
theorem paramTangent_horizCircleParam_one {a b r : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    paramTangent (horizCircleParam a b r) (toLp 2 ![s, θ]) 1 =
      toLp 2 ![-r s * Real.sin θ, r s * Real.cos θ, 0] := by
  have hc := hasDerivAt_horizCenter ha hb
  have hu₁ := hasDerivAt_const s (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hu₂ := hasDerivAt_const s (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [horizCircleParam_eq_circleParam, paramTangent_circleParam_one hc.differentiableAt
    hu₁.differentiableAt hu₂.differentiableAt hr]
  ext k; fin_cases k <;> simp [mul_comm]

/-- **Cross-product normal of `horizCircleParam`.** When `a, b, r` are differentiable at `s`,
`normalCross (horizCircleParam a b r) (s, θ)` equals
`(-r(s) cos θ, -r(s) sin θ, r(s)(r'(s) + a'(s) cos θ + b'(s) sin θ))`. -/
theorem normalCross_horizCircleParam {a b r : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    normalCross (horizCircleParam a b r) (toLp 2 ![s, θ]) =
      toLp 2 ![-r s * Real.cos θ, -r s * Real.sin θ,
        r s * (deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ)] := by
  rw [normalCross_def, paramTangent_horizCircleParam_zero ha hb hr θ,
    paramTangent_horizCircleParam_one ha hb hr θ]
  ext k; fin_cases k
  · simp [cross_apply]
  · simp [cross_apply]
  · simp [cross_apply]; linear_combination r s * deriv r s * Real.cos_sq_add_sin_sq θ

/-- `normalCross (horizCircleParam a b r) (s, θ)` is nonzero whenever `a, b, r` are differentiable
at `s` and `r s ≠ 0`. -/
theorem normalCross_horizCircleParam_ne_zero {a b r : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hr : DifferentiableAt ℝ r s) (hr_ne : r s ≠ 0) (θ : ℝ) :
    normalCross (horizCircleParam a b r) (toLp 2 ![s, θ]) ≠ 0 := by
  rw [normalCross_horizCircleParam ha hb hr θ]
  intro h0
  have hc0 : -r s * Real.cos θ = 0 := congrArg (fun v : ℝ³ ↦ v 0) h0
  have hc1 : -r s * Real.sin θ = 0 := congrArg (fun v : ℝ³ ↦ v 1) h0
  exact hr_ne (sq_eq_zero_iff.mp (by
    linear_combination (-r s * Real.cos θ) * hc0 + (-r s * Real.sin θ) * hc1 -
      r s ^ 2 * Real.cos_sq_add_sin_sq θ))

section HorizCircleFoliation

variable (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
  (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
  (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s)

/-- **Canonical horizontal-plane `CyclicFoliation`** associated to smooth functions `a, b, r` on a
nonempty open preconnected interval `I ⊆ ℝ` with `r > 0` on `I`. -/
noncomputable def horizCircleFoliation : CyclicFoliation where
  domain := I
  center s := toLp 2 ![a s, b s, s]
  frame1 _ := EuclideanSpace.single 0 1
  frame2 _ := EuclideanSpace.single 1 1
  radius := r
  isOpen_domain := hopen
  nonempty_domain := hnonempty
  isPreconnected_domain := hconn
  smooth_center := by
    have heq : (fun s ↦ (toLp 2 ![a s, b s, s] : ℝ³)) = fun s ↦
        a s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          b s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext s; ext k; fin_cases k <;> simp
    rw [heq]
    exact ((ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)).add
      (contDiffOn_id.smul contDiffOn_const)
  smooth_frame1 := contDiffOn_const
  smooth_frame2 := contDiffOn_const
  smooth_radius := hr
  norm_frame1 _ _ := by simp [PiLp.norm_single]
  norm_frame2 _ _ := by simp [PiLp.norm_single]
  inner_frame1_frame2 _ _ := by simp [EuclideanSpace.inner_single_left]
  radius_pos := hr_pos
  regular s hs θ := by
    rw [← horizCircleParam_eq_circleParam]
    exact normalCross_horizCircleParam_ne_zero
      ((ha.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp))
      ((hb.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp))
      ((hr.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp))
      (hr_pos s hs).ne' θ

@[simp, grind =] theorem horizCircleFoliation_domain :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).domain = I := by rfl

@[simp, grind =] theorem horizCircleFoliation_param :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).param =
      horizCircleParam a b r := by
  rw [CyclicFoliation.param_def, horizCircleParam_eq_circleParam]; rfl

@[simp, grind =] theorem horizCircleFoliation_planeNormal (s : ℝ) :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).planeNormal s =
      EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;> simp [CyclicFoliation.planeNormal_def, horizCircleFoliation, cross_apply]

@[simp, grind =] theorem horizCircleFoliation_circlePlane (s : ℝ) :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).circlePlane s =
      {x : ℝ³ | x 2 = s} := by
  ext x
  rw [CyclicFoliation.mem_circlePlane_iff, horizCircleFoliation_planeNormal]
  have hc : (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).center s =
      toLp 2 ![a s, b s, s] := by rfl
  rw [hc]
  simp [EuclideanSpace.inner_single_left]

/-- Every `horizCircleFoliation` has horizontal circle planes. -/
theorem hasHorizontalPlanes_horizCircleFoliation :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).HasHorizontalPlanes := by
  rw [CyclicFoliation.hasHorizontalPlanes_def]
  exact fun s _ ↦
    ⟨s, horizCircleFoliation_circlePlane I a b r hopen hnonempty hconn ha hb hr hr_pos s⟩

/-- Every `horizCircleFoliation` over a nonempty open interval `I` has distinct foliation planes. -/
theorem hasDistinctPlanes_horizCircleFoliation :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).HasDistinctPlanes := by
  rw [CyclicFoliation.hasDistinctPlanes_iff]
  rintro ⟨P, hP⟩
  rcases hnonempty with ⟨s₀, hs₀⟩
  rcases Metric.isOpen_iff.mp hopen s₀ hs₀ with ⟨ε, hε, hball⟩
  let s₁ := s₀ + ε / 2
  have hs₁ : s₁ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [s₁]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  have heq : ({x : ℝ³ | x 2 = s₀} : Set ℝ³) = {x : ℝ³ | x 2 = s₁} := by
    rw [← horizCircleFoliation_circlePlane I a b r hopen ⟨s₀, hs₀⟩ hconn ha hb hr hr_pos s₀,
      ← horizCircleFoliation_circlePlane I a b r hopen ⟨s₀, hs₀⟩ hconn ha hb hr hr_pos s₁,
      hP s₀ hs₀, hP s₁ hs₁]
  have hmem : EuclideanSpace.single (2 : Fin 3) s₀ ∈ ({x : ℝ³ | x 2 = s₁} : Set ℝ³) := by
    rw [← heq]; simp
  simp only [Set.mem_ofPred_eq, PiLp.single_apply, ↓reduceIte] at hmem
  dsimp [s₁] at hmem; linarith

private lemma rotateAroundAxis_single_two_pi (p₀ y : ℝ³) :
    rotateAroundAxis p₀ (EuclideanSpace.single 2 1) Real.pi y =
      toLp 2 ![2 * p₀ 0 - y 0, 2 * p₀ 1 - y 1, y 2] := by
  ext k; fin_cases k <;>
    simp [rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply] <;> ring

/-- **Rotational characterization of horizontal-plane circle foliations (constant center form).**
The surface of `F = horizCircleFoliation I a b r ...` is a surface of revolution around a vertical
axis if and only if both center coordinates `a` and `b` are constant on `I`. -/
theorem exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_const :
    (∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround
        (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface
        p₀ (EuclideanSpace.single 2 1)) ↔
      ∃ a₀ b₀ : ℝ, ∀ s ∈ I, a s = a₀ ∧ b s = b₀ := by
  let F := horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, hp₀⟩
    rw [isSurfaceOfRevolutionAround_iff] at hp₀
    rcases hp₀ with ⟨_, hrot⟩
    refine ⟨p₀ 0, p₀ 1, fun s hs ↦ ?_⟩
    have hmem_sq : ∀ x ∈ F.surface, x 2 = s → (x 0 - a s) ^ 2 + (x 1 - b s) ^ 2 = r s ^ 2 := by
      intro x hx hx2
      rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain,
        horizCircleFoliation_param] at hx
      rcases hx with ⟨t, _, φ, rfl⟩
      have hts : t = s := hx2; subst hts
      simp only [horizCircleParam_apply_zero, horizCircleParam_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_sub_cancel_left]
      linear_combination r t ^ 2 * Real.cos_sq_add_sin_sq φ
    let x0 := horizCircleParam a b r (toLp 2 ![s, 0])
    let xpi := horizCircleParam a b r (toLp 2 ![s, Real.pi])
    have hx0 : x0 ∈ F.surface := by
      rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param]
      exact ⟨s, hs, 0, rfl⟩
    have hxpi : xpi ∈ F.surface := by
      rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param]
      exact ⟨s, hs, Real.pi, rfl⟩
    have hy0 := hrot Real.pi x0 hx0
    have hypi := hrot Real.pi xpi hxpi
    rw [rotateAroundAxis_single_two_pi] at hy0 hypi
    have heq0 := hmem_sq _ hy0 (by simp [x0])
    have heqpi := hmem_sq _ hypi (by simp [xpi])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, x0, xpi, horizCircleParam_apply_zero,
      horizCircleParam_apply_one, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, mul_one,
      mul_zero, mul_neg, add_zero] at heq0 heqpi
    have hsum : (p₀ 0 - a s) ^ 2 + (p₀ 1 - b s) ^ 2 = 0 := by
      linear_combination (heq0 + heqpi) / 8
    constructor <;> nlinarith [sq_nonneg (p₀ 0 - a s), sq_nonneg (p₀ 1 - b s)]
  · rintro ⟨a₀, b₀, hab⟩
    refine ⟨toLp 2 ![a₀, b₀, 0], (isSurfaceOfRevolutionAround_iff _ _ _).mpr
      ⟨by simp [PiLp.norm_single], fun ψ x hx ↦ ?_⟩⟩
    rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain,
      horizCircleFoliation_param] at hx ⊢
    rcases hx with ⟨s, hs, θ, rfl⟩
    rcases hab s hs with ⟨has, hbs⟩
    refine ⟨s, hs, θ + ψ, ?_⟩
    ext k; fin_cases k <;>
      simp [rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply,
        Matrix.vecHead, Matrix.vecTail, has, hbs, Real.cos_add, Real.sin_add] <;> ring

end HorizCircleFoliation

private lemma exists_const_iff_deriv_eq_zero_on {I : Set ℝ} (hopen : IsOpen I)
    (hnonempty : I.Nonempty) (hconn : IsPreconnected I) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I) :
    (∃ a₀ b₀ : ℝ, ∀ s ∈ I, a s = a₀ ∧ b s = b₀) ↔
      ∀ s ∈ I, deriv a s = 0 ∧ deriv b s = 0 := by
  refine ⟨fun ⟨a₀, b₀, hab⟩ s hs ↦ ?_, fun hderiv ↦ ?_⟩
  · have ha_ev : a =ᶠ[𝓝 s] fun _ ↦ a₀ :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hab t ht).1
    have hb_ev : b =ᶠ[𝓝 s] fun _ ↦ b₀ :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hab t ht).2
    exact ⟨by rw [ha_ev.deriv_eq, deriv_const], by rw [hb_ev.deriv_eq, deriv_const]⟩
  · rcases hnonempty with ⟨s₀, hs₀⟩
    refine ⟨a s₀, b s₀, fun s hs ↦
      ⟨hopen.is_const_of_deriv_eq_zero hconn (ha.differentiableOn (by simp))
          (fun t ht ↦ (hderiv t ht).1) hs hs₀,
        hopen.is_const_of_deriv_eq_zero hconn (hb.differentiableOn (by simp))
          (fun t ht ↦ (hderiv t ht).2) hs hs₀⟩⟩

/-- **Rotational characterization of horizontal-plane circle foliations (derivative form).**
The surface of `F = horizCircleFoliation I a b r ...` is a surface of revolution around a vertical
axis if and only if `deriv a s = 0 ∧ deriv b s = 0` for every `s ∈ I`. -/
theorem exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_deriv_eq_zero
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s) :
    (∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround
        (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface
        p₀ (EuclideanSpace.single 2 1)) ↔
      ∀ s ∈ I, deriv a s = 0 ∧ deriv b s = 0 :=
  (exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_const I a b r hopen hnonempty hconn
    ha hb hr hr_pos).trans (exists_const_iff_deriv_eq_zero_on hopen hnonempty hconn ha hb)

/-! ### Concrete Planar Witnesses (`horizPlaneFoliation` and `obliquePlaneFoliation`) -/

/-- **Punctured horizontal plane foliation.** Foliates `{x ∈ ℝ³ | x 2 = z₀ ∧ (x 0, x 1) ≠ 0}` by
concentric circles of radius `s > 0` at constant height `z₀`. -/
noncomputable def horizPlaneFoliation (z₀ : ℝ) : RevolutionFoliation where
  domain := Set.Ioi 0
  axisPoint := 0
  frame1 := EuclideanSpace.single 0 1
  frame2 := EuclideanSpace.single 1 1
  height _ := z₀
  radius s := s
  isOpen_domain := isOpen_Ioi
  nonempty_domain := ⟨1, zero_lt_one⟩
  isPreconnected_domain := isPreconnected_Ioi
  smooth_height := contDiffOn_const
  smooth_radius := contDiffOn_id
  norm_frame1 := by simp [PiLp.norm_single]
  norm_frame2 := by simp [PiLp.norm_single]
  inner_frame1_frame2 := by simp [EuclideanSpace.inner_single_left]
  radius_pos _ hs := hs
  deriv_ne_zero _ _ := Or.inl (by simp)

@[simp, grind =] theorem horizPlaneFoliation_domain (z₀ : ℝ) :
    (horizPlaneFoliation z₀).domain = Set.Ioi 0 := by rfl

@[simp, grind =] theorem horizPlaneFoliation_axisPoint (z₀ : ℝ) :
    (horizPlaneFoliation z₀).axisPoint = 0 := by rfl

@[simp, grind =] theorem horizPlaneFoliation_height (z₀ : ℝ) (s : ℝ) :
    (horizPlaneFoliation z₀).height s = z₀ := by rfl

@[simp, grind =] theorem horizPlaneFoliation_radius (z₀ : ℝ) (s : ℝ) :
    (horizPlaneFoliation z₀).radius s = s := by rfl

@[simp, grind =] theorem horizPlaneFoliation_axisDir (z₀ : ℝ) :
    (horizPlaneFoliation z₀).axisDir = EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;> simp [RevolutionFoliation.axisDir_def, horizPlaneFoliation, cross_apply]

/-- `horizPlaneFoliation z₀` has rotation axis parallel to the `z`-axis. -/
theorem isAxisParallelToZ_horizPlaneFoliation (z₀ : ℝ) :
    IsAxisParallelToZ (horizPlaneFoliation z₀).axisDir :=
  (isAxisParallelToZ_iff _).mpr (Or.inl (horizPlaneFoliation_axisDir z₀))

/-- `horizPlaneFoliation z₀` has horizontal circle planes. -/
theorem hasHorizontalPlanes_horizPlaneFoliation (z₀ : ℝ) :
    (horizPlaneFoliation z₀).toCyclicFoliation.HasHorizontalPlanes := by
  rw [CyclicFoliation.hasHorizontalPlanes_iff]; exact Or.inl fun _ _ ↦ by simp

/-- All circle planes of `horizPlaneFoliation z₀` coincide (`¬ HasDistinctPlanes`). -/
theorem not_hasDistinctPlanes_horizPlaneFoliation (z₀ : ℝ) :
    ¬ (horizPlaneFoliation z₀).toCyclicFoliation.HasDistinctPlanes := by
  rw [CyclicFoliation.hasDistinctPlanes_iff, not_not]
  refine ⟨TauCeti.affineHyperplane (EuclideanSpace.single 2 1) z₀, fun s _ ↦ ?_⟩
  rw [CyclicFoliation.circlePlane_def, RevolutionFoliation.toCyclicFoliation_planeNormal,
    horizPlaneFoliation_axisDir]
  have hc : (horizPlaneFoliation z₀).toCyclicFoliation.center s =
      z₀ • EuclideanSpace.single 2 1 := by
    rw [RevolutionFoliation.toCyclicFoliation_center, horizPlaneFoliation_axisDir]
    simp [horizPlaneFoliation]
  rw [hc]
  congr 1; simp [EuclideanSpace.inner_single_left]

/-- **Punctured oblique plane foliation.** Foliates the punctured tilted plane `{z = x} \ {0}` in
`ℝ³` by concentric circles of radius `s > 0` around the tilted axis `[-1/√2, 0, 1/√2]`. -/
noncomputable def obliquePlaneFoliation : RevolutionFoliation where
  domain := Set.Ioi 0
  axisPoint := 0
  frame1 := toLp 2 ![1 / √2, 0, 1 / √2]
  frame2 := toLp 2 ![0, 1, 0]
  height _ := 0
  radius s := s
  isOpen_domain := isOpen_Ioi
  nonempty_domain := ⟨1, zero_lt_one⟩
  isPreconnected_domain := isPreconnected_Ioi
  smooth_height := contDiffOn_const
  smooth_radius := contDiffOn_id
  norm_frame1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, div_pow, hsq]
    norm_num
  norm_frame2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
  inner_frame1_frame2 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  radius_pos _ hs := hs
  deriv_ne_zero _ _ := Or.inl (by simp)

@[simp, grind =] theorem obliquePlaneFoliation_domain :
    obliquePlaneFoliation.domain = Set.Ioi 0 := by rfl

/-- Explicit axis direction `[-1/√2, 0, 1/√2]` of `obliquePlaneFoliation`. -/
@[simp, grind =] theorem obliquePlaneFoliation_axisDir :
    obliquePlaneFoliation.axisDir = toLp 2 ![-1 / √2, 0, 1 / √2] := by
  ext k; fin_cases k <;>
    simp [RevolutionFoliation.axisDir_def, obliquePlaneFoliation, cross_apply]; ring

/-- The rotation axis of `obliquePlaneFoliation` is not parallel to the `z`-axis. -/
theorem not_isAxisParallelToZ_obliquePlaneFoliation :
    ¬ IsAxisParallelToZ obliquePlaneFoliation.axisDir := by
  rw [isAxisParallelToZ_iff_coords obliquePlaneFoliation.norm_axisDir]
  rintro ⟨h0, _⟩
  rw [obliquePlaneFoliation_axisDir] at h0
  exact (div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (Real.sqrt_pos.mpr (by norm_num)).ne') h0

/-- The circle planes of `obliquePlaneFoliation` are not horizontal. -/
theorem not_hasHorizontalPlanes_obliquePlaneFoliation :
    ¬ obliquePlaneFoliation.toCyclicFoliation.HasHorizontalPlanes := by
  rw [CyclicFoliation.hasHorizontalPlanes_iff]
  rintro (hpos | hneg)
  · have h1 := hpos 1 zero_lt_one
    rw [RevolutionFoliation.toCyclicFoliation_planeNormal] at h1
    exact not_isAxisParallelToZ_obliquePlaneFoliation ((isAxisParallelToZ_iff _).mpr (Or.inl h1))
  · have h1 := hneg 1 zero_lt_one
    rw [RevolutionFoliation.toCyclicFoliation_planeNormal] at h1
    exact not_isAxisParallelToZ_obliquePlaneFoliation ((isAxisParallelToZ_iff _).mpr (Or.inr h1))

/-- The geometric surface of `obliquePlaneFoliation` lies inside the oblique plane
`TauCeti.affineHyperplane obliquePlaneFoliation.axisDir 0`. -/
theorem obliquePlaneFoliation_surface_subset_hyperplane :
    obliquePlaneFoliation.toCyclicFoliation.surface ⊆
      TauCeti.affineHyperplane obliquePlaneFoliation.axisDir 0 := by
  intro x hx
  rw [CyclicFoliation.mem_surface_iff] at hx
  rcases hx with ⟨s, _, θ, rfl⟩
  rw [TauCeti.mem_affineHyperplane_iff, CyclicFoliation.param_apply,
    RevolutionFoliation.toCyclicFoliation_center, RevolutionFoliation.toCyclicFoliation_radius,
    RevolutionFoliation.toCyclicFoliation_frame1, RevolutionFoliation.toCyclicFoliation_frame2]
  change inner ℝ obliquePlaneFoliation.axisDir ((0 + (0 : ℝ) • obliquePlaneFoliation.axisDir) +
      s • (Real.cos θ • obliquePlaneFoliation.frame1 +
        Real.sin θ • obliquePlaneFoliation.frame2)) = 0
  rw [zero_smul, add_zero, zero_add, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, obliquePlaneFoliation.inner_axisDir_frame1,
    obliquePlaneFoliation.inner_axisDir_frame2]; ring

/-- At every `s > 0` and `θ ∈ ℝ`, `unitNormal obliquePlaneFoliation.toCyclicFoliation.param (s, θ)`
equals the constant tilted normal `obliquePlaneFoliation.axisDir`. -/
theorem unitNormal_obliquePlaneFoliation {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    unitNormal obliquePlaneFoliation.toCyclicFoliation.param (toLp 2 ![s, θ]) =
      obliquePlaneFoliation.axisDir := by
  have hnc : normalCross obliquePlaneFoliation.toCyclicFoliation.param (toLp 2 ![s, θ]) =
      s • obliquePlaneFoliation.axisDir := by
    rw [obliquePlaneFoliation.normalCross_toCyclicFoliation hs θ,
      show deriv obliquePlaneFoliation.height s = 0 from deriv_const s (0 : ℝ),
      show deriv obliquePlaneFoliation.radius s = 1 from deriv_id s]
    simp [obliquePlaneFoliation]
  rw [unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hs.le,
    obliquePlaneFoliation.norm_axisDir, mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- At every `s > 0` and `θ ∈ ℝ`, the vertical component `ν₃` of the unit normal to
`obliquePlaneFoliation` is strictly nonzero (`1 / √2 ≠ 0`). -/
theorem unitNormal_obliquePlaneFoliation_two_ne_zero {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    unitNormal obliquePlaneFoliation.toCyclicFoliation.param (toLp 2 ![s, θ]) 2 ≠ 0 := by
  rw [unitNormal_obliquePlaneFoliation hs θ, obliquePlaneFoliation_axisDir]
  exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'

end

end Papers.arxiv_2605_11646

end
