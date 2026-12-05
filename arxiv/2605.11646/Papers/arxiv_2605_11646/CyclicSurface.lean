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

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Papers.arxiv_2605_11646.AxisRotation

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Smooth Regular Circle Foliations (`CyclicFoliation`) in `ℝ³`

Extrinsic Euclidean differential geometry of smooth circle-foliated (*cyclic*) surfaces in
`ℝ³` (`EuclideanSpace ℝ (Fin 3)`): canonical circle parametrizations `circleParam`, moving
orthonormal-frame circle foliations `CyclicFoliation`, plane normals `planeNormal`, affine
foliation planes `circlePlane`, sphere-plane slice identification `circleSlice_eq_inter_sphere`,
and characterizations of parallel (`HasParallelPlanes`), horizontal (`HasHorizontalPlanes`), and
non-coincident (`HasDistinctPlanes`) foliation planes.

## Main declarations

- `circleParam`, `circleParam_def`, `circleParam_apply`, `paramTangent_circleParam_zero`,
  `paramTangent_circleParam_one`.
- `CyclicFoliation`, `CyclicFoliation.param`, `CyclicFoliation.paramDomain`,
  `CyclicFoliation.surface`, `CyclicFoliation.planeNormal`, `CyclicFoliation.circlePlane`,
  `CyclicFoliation.circleSlice`, `CyclicFoliation.circleSlice_eq_inter_sphere`.
- `CyclicFoliation.HasParallelPlanes`, `CyclicFoliation.hasParallelPlanes_iff_planeNormal_eq`,
  `CyclicFoliation.HasHorizontalPlanes`, `CyclicFoliation.hasHorizontalPlanes_iff`,
  `CyclicFoliation.HasDistinctPlanes`,
  `CyclicFoliation.exists_hyperplane_of_not_hasDistinctPlanes`,
  `CyclicFoliation.exists_deriv_inner_center_ne_zero`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Sections 1, 3, and 4 (including Section 4.2).
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma affineHyperplane_eq_iff_of_norm_eq_one {n₁ n₂ : ℝ³} (hn₁ : ‖n₁‖ = 1)
    (hn₂ : ‖n₂‖ = 1) {d₁ d₂ : ℝ} :
    TauCeti.affineHyperplane n₁ d₁ = TauCeti.affineHyperplane n₂ d₂ ↔
      (n₁ = n₂ ∧ d₁ = d₂) ∨ (n₁ = -n₂ ∧ d₁ = -d₂) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hn₁_sq : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
    have hn₂_sq : inner ℝ n₂ n₂ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
    have hx₀_mem₁ : d₁ • n₁ ∈ TauCeti.affineHyperplane n₁ d₁ := by
      rw [TauCeti.mem_affineHyperplane_iff, real_inner_smul_right, hn₁_sq, mul_one]
    have hx₀_mem₂ : d₁ • n₁ ∈ TauCeti.affineHyperplane n₂ d₂ := hP ▸ hx₀_mem₁
    rw [TauCeti.mem_affineHyperplane_iff, real_inner_smul_right] at hx₀_mem₂
    have horth : ∀ w : ℝ³, inner ℝ n₁ w = 0 → inner ℝ n₂ w = 0 := fun w hw ↦ by
      have hm₁ : d₁ • n₁ + w ∈ TauCeti.affineHyperplane n₁ d₁ := by
        rw [TauCeti.mem_affineHyperplane_iff, inner_add_right, real_inner_smul_right, hn₁_sq,
          mul_one, hw, add_zero]
      have hm₂ : d₁ • n₁ + w ∈ TauCeti.affineHyperplane n₂ d₂ := hP ▸ hm₁
      rw [TauCeti.mem_affineHyperplane_iff, inner_add_right, real_inner_smul_right, hx₀_mem₂] at hm₂
      linarith
    let w := n₂ - inner ℝ n₁ n₂ • n₁
    have hw₁ : inner ℝ n₁ w = 0 := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, hn₁_sq, mul_one, sub_self]
    have hw₂ : inner ℝ n₂ w = 0 := horth w hw₁
    have hw0 : w = 0 := inner_self_eq_zero.mp (by
      change inner ℝ (n₂ - inner ℝ n₁ n₂ • n₁) w = 0
      rw [inner_sub_left, real_inner_smul_left, hw₁, hw₂, mul_zero, sub_zero])
    have hn₂_eq : n₂ = inner ℝ n₁ n₂ • n₁ := sub_eq_zero.mp hw0
    have hsq : inner ℝ n₁ n₂ ^ 2 = 1 := by
      have h := congrArg (inner ℝ n₂) hn₂_eq
      rw [hn₂_sq, real_inner_smul_right, real_inner_comm n₁ n₂] at h
      linear_combination -h
    rcases sq_eq_one_iff.mp hsq with hc | hc
    · left
      refine ⟨by rw [hn₂_eq, hc, one_smul], ?_⟩
      rw [real_inner_comm, hc, mul_one] at hx₀_mem₂
      exact hx₀_mem₂
    · right
      refine ⟨by rw [hn₂_eq, hc, neg_one_smul, neg_neg], ?_⟩
      rw [real_inner_comm, hc] at hx₀_mem₂
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact TauCeti.affineHyperplane_neg n₂ d₂

/-- **Canonical circle-foliated surface parametrization.** Sends `(s, θ) : ℝ²` to
`c(s) + r(s) (cos θ · u₁(s) + sin θ · u₂(s))` in `ℝ³`. -/
noncomputable def circleParam (c u₁ u₂ : ℝ → ℝ³) (r : ℝ → ℝ) : ℝ² → ℝ³ :=
  fun p ↦ c (p 0) + r (p 0) • (Real.cos (p 1) • u₁ (p 0) + Real.sin (p 1) • u₂ (p 0))

/-- Defining formula for `circleParam`. -/
theorem circleParam_def (c u₁ u₂ : ℝ → ℝ³) (r : ℝ → ℝ) :
    circleParam c u₁ u₂ r =
      fun p ↦ c (p 0) + r (p 0) • (Real.cos (p 1) • u₁ (p 0) + Real.sin (p 1) • u₂ (p 0)) := by rfl

@[simp, grind =] theorem circleParam_apply (c u₁ u₂ : ℝ → ℝ³) (r : ℝ → ℝ) (p : ℝ²) :
    circleParam c u₁ u₂ r p =
      c (p 0) + r (p 0) • (Real.cos (p 1) • u₁ (p 0) + Real.sin (p 1) • u₂ (p 0)) := by rfl

private lemma hasFDerivAt_circleParam {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hu₂ : DifferentiableAt ℝ u₂ s) (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P₁ : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    HasFDerivAt (circleParam c u₁ u₂ r)
      (P₀.smulRight (deriv c s + deriv r s • (Real.cos θ • u₁ s + Real.sin θ • u₂ s) +
          r s • (Real.cos θ • deriv u₁ s + Real.sin θ • deriv u₂ s)) +
        P₁.smulRight (r s • (-Real.sin θ • u₁ s + Real.cos θ • u₂ s)))
      (toLp 2 ![s, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![s, θ]
  have hp₀ : P₀ p = s := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have h_c : HasFDerivAt (fun q : ℝ² ↦ c (P₀ q)) (P₀.smulRight (deriv c s)) p :=
    ((hp₀ ▸ hc.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have h_r : HasFDerivAt (fun q : ℝ² ↦ r (P₀ q)) (deriv r s • P₀) p :=
    ((hp₀ ▸ hr.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have h_u₁ : HasFDerivAt (fun q : ℝ² ↦ u₁ (P₀ q)) (P₀.smulRight (deriv u₁ s)) p :=
    ((hp₀ ▸ hu₁.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have h_u₂ : HasFDerivAt (fun q : ℝ² ↦ u₂ (P₀ q)) (P₀.smulRight (deriv u₂ s)) p :=
    ((hp₀ ▸ hu₂.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have h_cos : HasFDerivAt (fun q : ℝ² ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have h_sin : HasFDerivAt (fun q : ℝ² ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  refine (h_c.fun_add (h_r.fun_smul ((h_cos.fun_smul h_u₁).fun_add (h_sin.fun_smul h_u₂)))
    ).congr_fderiv ?_
  ext v k
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hp₀, hp₁]
  ring

/-- First coordinate tangent `∂_s X(s, θ)` of `circleParam c u₁ u₂ r`. -/
theorem paramTangent_circleParam_zero {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hu₂ : DifferentiableAt ℝ u₂ s) (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    paramTangent (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) 0 =
      deriv c s + deriv r s • (Real.cos θ • u₁ s + Real.sin θ • u₂ s) +
        r s • (Real.cos θ • deriv u₁ s + Real.sin θ • deriv u₂ s) := by
  rw [paramTangent_def, (hasFDerivAt_circleParam hc hu₁ hu₂ hr θ).fderiv]; simp

/-- Second coordinate tangent `∂_θ X(s, θ)` of `circleParam c u₁ u₂ r`. -/
theorem paramTangent_circleParam_one {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hu₂ : DifferentiableAt ℝ u₂ s) (hr : DifferentiableAt ℝ r s) (θ : ℝ) :
    paramTangent (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) 1 =
      r s • (-Real.sin θ • u₁ s + Real.cos θ • u₂ s) := by
  rw [paramTangent_def, (hasFDerivAt_circleParam hc hu₁ hu₂ hr θ).fderiv]; simp

/-- A **smooth regular cyclic foliation** in `ℝ³`: a smooth one-parameter family of spatial circles
over a nonempty open preconnected interval `domain ⊆ ℝ` with moving centers `center`, moving
orthonormal spanning vectors `frame1`, `frame2`, strictly positive radii `radius`, and everywhere
regular surface parametrization `circleParam center frame1 frame2 radius`. -/
@[ext]
structure CyclicFoliation where
  /-- Parameter domain `I ⊆ ℝ` of the circle family. -/
  domain : Set ℝ
  /-- Curve of circle centers `s ↦ c(s) ∈ ℝ³`. -/
  center : ℝ → ℝ³
  /-- First unit spanning vector `s ↦ u₁(s) ∈ ℝ³` of each foliation plane. -/
  frame1 : ℝ → ℝ³
  /-- Second unit spanning vector `s ↦ u₂(s) ∈ ℝ³` of each foliation plane. -/
  frame2 : ℝ → ℝ³
  /-- Strictly positive circle radius `s ↦ r(s) > 0`. -/
  radius : ℝ → ℝ
  /-- Openness of `domain` in `ℝ`. -/
  isOpen_domain : IsOpen domain
  /-- Nonemptiness of `domain`. -/
  nonempty_domain : domain.Nonempty
  /-- Preconnectedness of `domain`. -/
  isPreconnected_domain : IsPreconnected domain
  /-- Smoothness (`C^∞`) of `center` on `domain`. -/
  smooth_center : ContDiffOn ℝ ⊤ center domain
  /-- Smoothness (`C^∞`) of `frame1` on `domain`. -/
  smooth_frame1 : ContDiffOn ℝ ⊤ frame1 domain
  /-- Smoothness (`C^∞`) of `frame2` on `domain`. -/
  smooth_frame2 : ContDiffOn ℝ ⊤ frame2 domain
  /-- Smoothness (`C^∞`) of `radius` on `domain`. -/
  smooth_radius : ContDiffOn ℝ ⊤ radius domain
  /-- Unit norm of `frame1` on `domain`. -/
  norm_frame1 : ∀ s ∈ domain, ‖frame1 s‖ = 1
  /-- Unit norm of `frame2` on `domain`. -/
  norm_frame2 : ∀ s ∈ domain, ‖frame2 s‖ = 1
  /-- Pointwise orthogonality of `frame1` and `frame2` on `domain`. -/
  inner_frame1_frame2 : ∀ s ∈ domain, inner ℝ (frame1 s) (frame2 s) = 0
  /-- Strict positivity of `radius` on `domain`. -/
  radius_pos : ∀ s ∈ domain, 0 < radius s
  /-- Immersion regularity (`∂_s X × ∂_θ X ≠ 0`) across `domain × ℝ`. -/
  regular : ∀ s ∈ domain, ∀ θ : ℝ,
    normalCross (circleParam center frame1 frame2 radius) (toLp 2 ![s, θ]) ≠ 0

namespace CyclicFoliation

/-- Associated two-variable parametrization `(s, θ) ↦ X(s, θ)` of `F : CyclicFoliation`. -/
noncomputable def param (F : CyclicFoliation) : ℝ² → ℝ³ :=
  circleParam F.center F.frame1 F.frame2 F.radius

/-- Defining formula for `CyclicFoliation.param`. -/
theorem param_def (F : CyclicFoliation) :
    F.param = circleParam F.center F.frame1 F.frame2 F.radius := by rfl

@[simp, grind =] theorem param_apply (F : CyclicFoliation) (p : ℝ²) :
    F.param p = F.center (p 0) +
      F.radius (p 0) • (Real.cos (p 1) • F.frame1 (p 0) + Real.sin (p 1) • F.frame2 (p 0)) := by rfl

/-- The two-dimensional parameter strip `{p : ℝ² | p 0 ∈ F.domain}` in `ℝ²`. -/
def paramDomain (F : CyclicFoliation) : Set ℝ² := {p : ℝ² | p 0 ∈ F.domain}

/-- Defining formula for `CyclicFoliation.paramDomain`. -/
theorem paramDomain_def (F : CyclicFoliation) : F.paramDomain = {p : ℝ² | p 0 ∈ F.domain} := by rfl

@[simp, grind =] theorem mem_paramDomain_iff (F : CyclicFoliation) {p : ℝ²} :
    p ∈ F.paramDomain ↔ p 0 ∈ F.domain := Iff.rfl

@[simp, grind =] theorem toLp_mem_paramDomain_iff (F : CyclicFoliation) {s θ : ℝ} :
    toLp 2 ![s, θ] ∈ F.paramDomain ↔ s ∈ F.domain := by simp

/-- Openness of `F.paramDomain` in `ℝ²`. -/
theorem isOpen_paramDomain (F : CyclicFoliation) : IsOpen F.paramDomain :=
  F.isOpen_domain.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous

/-- Nonemptiness of `F.paramDomain`. -/
theorem nonempty_paramDomain (F : CyclicFoliation) : F.paramDomain.Nonempty := by
  rcases F.nonempty_domain with ⟨s₀, hs₀⟩; exact ⟨toLp 2 ![s₀, 0], hs₀⟩

/-- Preconnectedness of `F.paramDomain`. -/
theorem isPreconnected_paramDomain (F : CyclicFoliation) : IsPreconnected F.paramDomain := by
  let f : ℝ × ℝ → ℝ² :=
    fun q ↦ q.1 • EuclideanSpace.single 0 1 + q.2 • EuclideanSpace.single 1 1
  have hf : Continuous f :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have heq : F.paramDomain = f '' (F.domain ×ˢ Set.univ) := by
    ext p
    refine ⟨fun hp ↦ ⟨(p 0, p 1), ⟨hp, trivial⟩, by ext i; fin_cases i <;> simp [f]⟩, ?_⟩
    rintro ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
    simpa [f] using hs
  rw [heq]; exact (F.isPreconnected_domain.prod isPreconnected_univ).image f hf.continuousOn

/-- `F.param` is `C^∞` smooth on `F.paramDomain`. -/
theorem smooth_param (F : CyclicFoliation) : ContDiffOn ℝ ⊤ F.param F.paramDomain := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hm : MapsTo P₀ F.paramDomain F.domain := fun _ hp ↦ hp
  exact (F.smooth_center.comp P₀.contDiff.contDiffOn hm).add
    ((F.smooth_radius.comp P₀.contDiff.contDiffOn hm).smul
      (((Real.contDiff_cos.comp P₁.contDiff).contDiffOn.smul
          (F.smooth_frame1.comp P₀.contDiff.contDiffOn hm)).add
        ((Real.contDiff_sin.comp P₁.contDiff).contDiffOn.smul
          (F.smooth_frame2.comp P₀.contDiff.contDiffOn hm))))

/-- Pointwise `C^∞` smoothness of `F.param` at `(s, θ)` for `s ∈ F.domain` and `θ ∈ ℝ`. -/
theorem contDiffAt_param (F : CyclicFoliation) {s : ℝ} (hs : s ∈ F.domain) (θ : ℝ) :
    ContDiffAt ℝ ⊤ F.param (toLp 2 ![s, θ]) :=
  F.smooth_param.contDiffAt (F.isOpen_paramDomain.mem_nhds (by simpa using hs))

/-- Geometric image `F.param '' F.paramDomain ⊆ ℝ³` of the cyclic foliation. -/
noncomputable def surface (F : CyclicFoliation) : Set ℝ³ := F.param '' F.paramDomain

/-- Defining formula for `CyclicFoliation.surface`. -/
theorem surface_def (F : CyclicFoliation) : F.surface = F.param '' F.paramDomain := by rfl

@[simp, grind =] theorem mem_surface_iff (F : CyclicFoliation) {x : ℝ³} :
    x ∈ F.surface ↔ ∃ s ∈ F.domain, ∃ θ : ℝ, F.param (toLp 2 ![s, θ]) = x := by
  refine ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p 0, hp, p 1, ?_⟩, fun ⟨s, hs, θ, h⟩ ↦ ⟨toLp 2 ![s, θ], hs, h⟩⟩
  rw [← hpx]; congr 1; ext i; fin_cases i <;> rfl

/-- Unit normal vector `u₁(s) × u₂(s)` to the `s`-th foliation plane of `F`. -/
noncomputable def planeNormal (F : CyclicFoliation) (s : ℝ) : ℝ³ :=
  toLp 2 (ofLp (F.frame1 s) ⨯₃ ofLp (F.frame2 s))

/-- Defining formula for `CyclicFoliation.planeNormal`. -/
theorem planeNormal_def (F : CyclicFoliation) (s : ℝ) :
    F.planeNormal s = toLp 2 (ofLp (F.frame1 s) ⨯₃ ofLp (F.frame2 s)) := by rfl

/-- On `F.domain`, `F.planeNormal s` has Euclidean norm `1`. -/
theorem norm_planeNormal (F : CyclicFoliation) {s : ℝ} (hs : s ∈ F.domain) :
    ‖F.planeNormal s‖ = 1 :=
  (TauCeti.cross_orthonormal (F.norm_frame1 s hs) (F.norm_frame2 s hs)
    (F.inner_frame1_frame2 s hs)).1

@[simp] theorem inner_frame1_planeNormal (F : CyclicFoliation) (s : ℝ) :
    inner ℝ (F.frame1 s) (F.planeNormal s) = 0 := by
  simp [planeNormal_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]

@[simp] theorem inner_planeNormal_frame1 (F : CyclicFoliation) (s : ℝ) :
    inner ℝ (F.planeNormal s) (F.frame1 s) = 0 := by rw [real_inner_comm, inner_frame1_planeNormal]

@[simp] theorem inner_frame2_planeNormal (F : CyclicFoliation) (s : ℝ) :
    inner ℝ (F.frame2 s) (F.planeNormal s) = 0 := by
  simp [planeNormal_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]

@[simp] theorem inner_planeNormal_frame2 (F : CyclicFoliation) (s : ℝ) :
    inner ℝ (F.planeNormal s) (F.frame2 s) = 0 := by rw [real_inner_comm, inner_frame2_planeNormal]

/-- `F.planeNormal` is `C^∞` smooth on `F.domain`. -/
theorem smooth_planeNormal (F : CyclicFoliation) : ContDiffOn ℝ ⊤ F.planeNormal F.domain := by
  have h1 (i : Fin 3) := (EuclideanSpace.proj i).contDiff.comp_contDiffOn F.smooth_frame1
  have h2 (i : Fin 3) := (EuclideanSpace.proj i).contDiff.comp_contDiffOn F.smooth_frame2
  have heq : F.planeNormal = fun s ↦
      (F.frame1 s 1 * F.frame2 s 2 - F.frame1 s 2 * F.frame2 s 1) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (F.frame1 s 2 * F.frame2 s 0 - F.frame1 s 0 * F.frame2 s 2) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (F.frame1 s 0 * F.frame2 s 1 - F.frame1 s 1 * F.frame2 s 0) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext s; ext k; fin_cases k <;> simp [planeNormal_def, cross_apply]
  rw [heq]
  exact ((((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))).smul contDiffOn_const).add
    ((((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))).smul contDiffOn_const) |>.add
    ((((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).smul contDiffOn_const)

/-- The affine plane `{x ∈ ℝ³ | ⟪planeNormal s, x⟫ = ⟪planeNormal s, center s⟫}` containing the
`s`-th circle of `F`. -/
noncomputable def circlePlane (F : CyclicFoliation) (s : ℝ) : Set ℝ³ :=
  TauCeti.affineHyperplane (F.planeNormal s) (inner ℝ (F.planeNormal s) (F.center s))

/-- Defining formula for `CyclicFoliation.circlePlane`. -/
theorem circlePlane_def (F : CyclicFoliation) (s : ℝ) :
    F.circlePlane s =
      TauCeti.affineHyperplane (F.planeNormal s) (inner ℝ (F.planeNormal s) (F.center s)) := by rfl

@[simp, grind =] theorem mem_circlePlane_iff (F : CyclicFoliation) (s : ℝ) (x : ℝ³) :
    x ∈ F.circlePlane s ↔ inner ℝ (F.planeNormal s) x = inner ℝ (F.planeNormal s) (F.center s) := by
  rw [circlePlane_def, TauCeti.mem_affineHyperplane_iff]

/-- The `s`-th spatial circle `(θ ↦ F.param (s, θ)) '' ℝ` of `F`. -/
noncomputable def circleSlice (F : CyclicFoliation) (s : ℝ) : Set ℝ³ :=
  (fun θ : ℝ ↦ F.param (toLp 2 ![s, θ])) '' Set.univ

/-- Defining formula for `CyclicFoliation.circleSlice`. -/
theorem circleSlice_def (F : CyclicFoliation) (s : ℝ) :
    F.circleSlice s = (fun θ : ℝ ↦ F.param (toLp 2 ![s, θ])) '' Set.univ := by rfl

@[simp, grind =] theorem mem_circleSlice_iff (F : CyclicFoliation) (s : ℝ) (x : ℝ³) :
    x ∈ F.circleSlice s ↔ ∃ θ : ℝ, F.param (toLp 2 ![s, θ]) = x := by simp [circleSlice_def]

/-- `F.surface` is the union of `F.circleSlice s` over `s ∈ F.domain`. -/
theorem surface_eq_iUnion_circleSlice (F : CyclicFoliation) :
    F.surface = ⋃ s ∈ F.domain, F.circleSlice s := by
  ext x; simp [mem_surface_iff, mem_circleSlice_iff]

/-- **Geometric circle characterization.** For `s ∈ F.domain`, `F.circleSlice s` is the exact
Euclidean circle of radius `F.radius s` centered at `F.center s` inside `F.circlePlane s`. -/
theorem circleSlice_eq_inter_sphere (F : CyclicFoliation) {s : ℝ} (hs : s ∈ F.domain) :
    F.circleSlice s = {x ∈ F.circlePlane s | ‖x - F.center s‖ = F.radius s} := by
  have hu₁ := F.norm_frame1 s hs
  have hu₂ := F.norm_frame2 s hs
  have h12 := F.inner_frame1_frame2 s hs
  have hr_pos := F.radius_pos s hs
  ext x
  simp only [mem_circleSlice_iff, mem_circlePlane_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hplane, hnorm⟩ ↦ ?_⟩
  · rintro ⟨θ, rfl⟩
    change inner ℝ (F.planeNormal s)
        (F.center s + F.radius s • (Real.cos θ • F.frame1 s + Real.sin θ • F.frame2 s)) = _ ∧
      ‖F.center s + F.radius s • (Real.cos θ • F.frame1 s + Real.sin θ • F.frame2 s) -
        F.center s‖ = F.radius s
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_planeNormal_frame1, inner_planeNormal_frame2]; ring
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
        norm_cos_smul_add_sin_smul_eq_one hu₁ hu₂ h12 θ, mul_one]
  · let w : ℝ³ := (F.radius s)⁻¹ • (x - F.center s)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hnorm,
        inv_mul_cancel₀ hr_pos.ne']
    have hw_orth : inner ℝ (F.planeNormal s) w = 0 := by
      dsimp [w]; rw [real_inner_smul_right, inner_sub_right, hplane, sub_self, mul_zero]
    have hw_decomp : w =
        inner ℝ (F.frame1 s) w • F.frame1 s + inner ℝ (F.frame2 s) w • F.frame2 s := by
      have hbasis := (TauCeti.cross_orthonormal (F.norm_planeNormal hs) hu₁
        (inner_planeNormal_frame1 F s)).2.2.2 w |>.mp hw_orth
      have hcr1 : toLp 2 (ofLp (F.planeNormal s) ⨯₃ ofLp (F.frame1 s)) = F.frame2 s := by
        rw [planeNormal_def, ofLp_toLp, (cross_orthonormal_ofLp hu₁ hu₂ h12).1, toLp_ofLp]
      rwa [hcr1] at hbasis
    let α := inner ℝ (F.frame1 s) w
    let β := inner ℝ (F.frame2 s) w
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      have hsq : ‖α • F.frame1 s + β • F.frame2 s‖ ^ 2 = 1 := by
        rw [← hw_decomp, hw_norm, one_pow]
      rwa [norm_sq_smul_add_smul_orthonormal hu₁ hu₂ h12 α β] at hsq
    let φ := Real.arccos α
    have hcos_φ : Real.cos φ = α := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsin_φ : Real.sin φ = |β| := by
      rw [Real.sin_arccos, show 1 - α ^ 2 = β ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hex_θ : ∃ θ : ℝ, Real.cos θ = α ∧ Real.sin θ = β := by
      by_cases hβ : 0 ≤ β
      · exact ⟨φ, hcos_φ, by rwa [abs_of_nonneg hβ] at hsin_φ⟩
      · exact ⟨-φ, by rw [Real.cos_neg, hcos_φ],
          by rw [Real.sin_neg, hsin_φ, abs_of_neg (lt_of_not_ge hβ), neg_neg]⟩
    rcases hex_θ with ⟨θ, hcos, hsin⟩
    refine ⟨θ, ?_⟩
    change F.center s + F.radius s • (Real.cos θ • F.frame1 s + Real.sin θ • F.frame2 s) = x
    rw [hcos, hsin, ← hw_decomp]; dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]

/-- The foliation planes of `F` are **mutually parallel** if every `circlePlane s₂` (`s₂ ∈ domain`)
is parallel to `circlePlane s₁` (`s₁ ∈ domain`). -/
def HasParallelPlanes (F : CyclicFoliation) : Prop :=
  ∀ s₁ ∈ F.domain, ∀ s₂ ∈ F.domain, ∃ d : ℝ,
    F.circlePlane s₂ = TauCeti.affineHyperplane (F.planeNormal s₁) d

/-- Defining formula for `CyclicFoliation.HasParallelPlanes`. -/
theorem hasParallelPlanes_def (F : CyclicFoliation) :
    F.HasParallelPlanes = (∀ s₁ ∈ F.domain, ∀ s₂ ∈ F.domain, ∃ d : ℝ,
      F.circlePlane s₂ = TauCeti.affineHyperplane (F.planeNormal s₁) d) := by rfl

@[simp, grind =] theorem hasParallelPlanes_iff (F : CyclicFoliation) :
    F.HasParallelPlanes ↔ ∀ s₁ ∈ F.domain, ∀ s₂ ∈ F.domain, ∃ d : ℝ,
      F.circlePlane s₂ = TauCeti.affineHyperplane (F.planeNormal s₁) d := Iff.rfl

/-- Because `F.domain` is preconnected and `F.planeNormal` is smooth unit-valued, the foliation
planes are mutually parallel if and only if `F.planeNormal` is constant on `F.domain`. -/
theorem hasParallelPlanes_iff_planeNormal_eq (F : CyclicFoliation) :
    F.HasParallelPlanes ↔
      ∀ s₁ ∈ F.domain, ∀ s₂ ∈ F.domain, F.planeNormal s₁ = F.planeNormal s₂ := by
  refine ⟨fun hpar s₁ hs₁ s₂ hs₂ ↦ ?_, fun heq s₁ hs₁ s₂ hs₂ ↦
    ⟨inner ℝ (F.planeNormal s₂) (F.center s₂), by rw [circlePlane_def, heq s₁ hs₁ s₂ hs₂]⟩⟩
  let g : ℝ → ℝ := fun s ↦ inner ℝ (F.planeNormal s₁) (F.planeNormal s)
  have hg_cont : ContinuousOn g F.domain :=
    (innerSL ℝ (F.planeNormal s₁)).continuous.comp_continuousOn F.smooth_planeNormal.continuousOn
  have hg_pm : ∀ s ∈ F.domain, F.planeNormal s = F.planeNormal s₁ ∨
      F.planeNormal s = -F.planeNormal s₁ := fun s hs ↦ by
    rcases hpar s₁ hs₁ s hs with ⟨d, hd⟩
    rcases (affineHyperplane_eq_iff_of_norm_eq_one (F.norm_planeNormal hs)
      (F.norm_planeNormal hs₁)).mp hd with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hS_conn := F.isPreconnected_domain.image g hg_cont
  have hn₁_sq : inner ℝ (F.planeNormal s₁) (F.planeNormal s₁) = 1 := by
    rw [real_inner_self_eq_norm_sq, F.norm_planeNormal hs₁, one_pow]
  have hg_pos : ∀ s, F.planeNormal s = F.planeNormal s₁ → g s = 1 := fun s h ↦ by
    dsimp [g]; rw [h, hn₁_sq]
  have hg_neg : ∀ s, F.planeNormal s = -F.planeNormal s₁ → g s = -1 := fun s h ↦ by
    dsimp [g]; rw [h, inner_neg_right, hn₁_sq]
  rcases hg_pm s₂ hs₂ with hpos | hneg
  · exact hpos.symm
  · exfalso
    have hsub : g '' F.domain ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hg_pm s hs with hp | hn
      · exact Or.inl (by rw [hg_pos s hp]; exact zero_lt_one)
      · exact Or.inr (by rw [hg_neg s hn]; norm_num)
    rcases hS_conn (Set.Ioi 0) (Set.Iio 0) isOpen_Ioi isOpen_Iio hsub
      ⟨1, ⟨s₁, hs₁, hg_pos s₁ rfl⟩, zero_lt_one⟩
      ⟨-1, ⟨s₂, hs₂, hg_neg s₂ hneg⟩, by norm_num⟩ with ⟨_, _, hy₁, hy₂⟩
    exact lt_asymm hy₁ hy₂

/-- All foliation planes of `F` are **horizontal** (parallel to the `xy`-plane) if each
`F.circlePlane s` (`s ∈ F.domain`) has the form `{x : ℝ³ | x 2 = z₀}`. -/
def HasHorizontalPlanes (F : CyclicFoliation) : Prop :=
  ∀ s ∈ F.domain, ∃ z₀ : ℝ, F.circlePlane s = {x : ℝ³ | x 2 = z₀}

/-- Defining formula for `CyclicFoliation.HasHorizontalPlanes`. -/
theorem hasHorizontalPlanes_def (F : CyclicFoliation) :
    F.HasHorizontalPlanes =
      (∀ s ∈ F.domain, ∃ z₀ : ℝ, F.circlePlane s = {x : ℝ³ | x 2 = z₀}) := by rfl

private lemma horizontalSet_eq_affineHyperplane (z₀ : ℝ) :
    ({x : ℝ³ | x 2 = z₀} : Set ℝ³) =
      TauCeti.affineHyperplane (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z₀ := by
  ext x; simp [TauCeti.mem_affineHyperplane_iff, EuclideanSpace.inner_single_left]

/-- Every cyclic foliation with horizontal planes has mutually parallel planes. -/
theorem HasHorizontalPlanes.hasParallelPlanes {F : CyclicFoliation} (h : F.HasHorizontalPlanes) :
    F.HasParallelPlanes := by
  intro s₁ hs₁ s₂ hs₂
  have he₂ : ‖(EuclideanSpace.single 2 1 : ℝ³)‖ = 1 := by simp [PiLp.norm_single]
  rcases h s₁ hs₁ with ⟨z₁, hz₁⟩; rcases h s₂ hs₂ with ⟨z₂, hz₂⟩
  rw [horizontalSet_eq_affineHyperplane] at hz₁ hz₂
  rcases (affineHyperplane_eq_iff_of_norm_eq_one (F.norm_planeNormal hs₁) he₂).mp hz₁ with
    ⟨hn₁, _⟩ | ⟨hn₁, _⟩
  · exact ⟨z₂, by rwa [hn₁]⟩
  · exact ⟨-z₂, by rw [hn₁, TauCeti.affineHyperplane_neg]; exact hz₂⟩

/-- A cyclic foliation has horizontal planes if and only if `F.planeNormal` is identically `e₂` on
`F.domain` or identically `-e₂` on `F.domain`. -/
theorem hasHorizontalPlanes_iff (F : CyclicFoliation) :
    F.HasHorizontalPlanes ↔
      (∀ s ∈ F.domain, F.planeNormal s = EuclideanSpace.single 2 1) ∨
        (∀ s ∈ F.domain, F.planeNormal s = -EuclideanSpace.single 2 1) := by
  have he₂ : ‖(EuclideanSpace.single 2 1 : ℝ³)‖ = 1 := by simp [PiLp.norm_single]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hpar := F.hasParallelPlanes_iff_planeNormal_eq.mp h.hasParallelPlanes
    rcases F.nonempty_domain with ⟨s₀, hs₀⟩
    rcases h s₀ hs₀ with ⟨z₀, hz₀⟩
    rw [horizontalSet_eq_affineHyperplane] at hz₀
    rcases (affineHyperplane_eq_iff_of_norm_eq_one (F.norm_planeNormal hs₀) he₂).mp hz₀ with
      ⟨hn₀, _⟩ | ⟨hn₀, _⟩
    · exact Or.inl fun s hs ↦ (hpar s hs s₀ hs₀).trans hn₀
    · exact Or.inr fun s hs ↦ (hpar s hs s₀ hs₀).trans hn₀
  · rintro (hpos | hneg) s hs
    · refine ⟨F.center s 2, ?_⟩
      rw [horizontalSet_eq_affineHyperplane, circlePlane_def, hpos s hs]
      congr 1; simp [EuclideanSpace.inner_single_left]
    · refine ⟨F.center s 2, ?_⟩
      rw [horizontalSet_eq_affineHyperplane, circlePlane_def, hneg s hs, inner_neg_left,
        TauCeti.affineHyperplane_neg]
      congr 1; simp [EuclideanSpace.inner_single_left]

/-- The foliation planes of `F` are **not all coincident** (`HasDistinctPlanes`) if there is no
single plane `P ⊆ ℝ³` equal to `F.circlePlane s` for all `s ∈ F.domain`. -/
def HasDistinctPlanes (F : CyclicFoliation) : Prop :=
  ¬ ∃ P : Set ℝ³, ∀ s ∈ F.domain, F.circlePlane s = P

/-- Defining formula for `CyclicFoliation.HasDistinctPlanes`. -/
theorem hasDistinctPlanes_def (F : CyclicFoliation) :
    F.HasDistinctPlanes = ¬ ∃ P : Set ℝ³, ∀ s ∈ F.domain, F.circlePlane s = P := by rfl

@[simp, grind =] theorem hasDistinctPlanes_iff (F : CyclicFoliation) :
    F.HasDistinctPlanes ↔ ¬ ∃ P : Set ℝ³, ∀ s ∈ F.domain, F.circlePlane s = P := Iff.rfl

/-- **Coincident parallel planes.** If `F` has parallel planes and `¬ F.HasDistinctPlanes`, then
all circle planes coincide with a single affine hyperplane `TauCeti.affineHyperplane v₃ d₀`
(`‖v₃‖ = 1`), and `F.surface` lies inside that plane. -/
theorem exists_hyperplane_of_not_hasDistinctPlanes {F : CyclicFoliation}
    (hpar : F.HasParallelPlanes) (hnot : ¬ F.HasDistinctPlanes) :
    ∃ v₃ : ℝ³, ∃ d₀ : ℝ, ‖v₃‖ = 1 ∧
      (∀ s ∈ F.domain, F.planeNormal s = v₃ ∧ F.circlePlane s = TauCeti.affineHyperplane v₃ d₀) ∧
      F.surface ⊆ TauCeti.affineHyperplane v₃ d₀ := by
  rw [hasDistinctPlanes_iff, not_not] at hnot
  rcases hnot with ⟨P, hP⟩
  rcases F.nonempty_domain with ⟨s₀, hs₀⟩
  let v₃ := F.planeNormal s₀
  let d₀ := inner ℝ v₃ (F.center s₀)
  have hnorm_eq := F.hasParallelPlanes_iff_planeNormal_eq.mp hpar
  have hP_eq : P = TauCeti.affineHyperplane v₃ d₀ := (hP s₀ hs₀).symm
  refine ⟨v₃, d₀, F.norm_planeNormal hs₀, fun s hs ↦ ⟨hnorm_eq s hs s₀ hs₀, (hP s hs).trans hP_eq⟩,
    ?_⟩
  rw [surface_eq_iUnion_circleSlice]
  refine Set.iUnion₂_subset fun s hs ↦ ?_
  rw [F.circleSlice_eq_inter_sphere hs, (hP s hs).trans hP_eq]
  exact fun _ hx ↦ hx.1

/-- **Non-coincident parallel planes.** If `F` has parallel planes and `F.HasDistinctPlanes`, then
for any `s₀ ∈ F.domain`, with `v₃ = F.planeNormal s₀`, there exists `s₁ ∈ F.domain` at which
`deriv (fun t ↦ ⟪v₃, F.center t⟫) s₁ ≠ 0`. -/
theorem exists_deriv_inner_center_ne_zero {F : CyclicFoliation}
    (hpar : F.HasParallelPlanes) (hdist : F.HasDistinctPlanes) {s₀ : ℝ} (hs₀ : s₀ ∈ F.domain) :
    ∃ s₁ ∈ F.domain, deriv (fun t ↦ inner ℝ (F.planeNormal s₀) (F.center t)) s₁ ≠ 0 := by
  by_contra! hall
  let v₃ := F.planeNormal s₀
  let f : ℝ → ℝ := fun t ↦ inner ℝ v₃ (F.center t)
  have hf_diff : DifferentiableOn ℝ f F.domain :=
    ((innerSL ℝ v₃).contDiff.comp_contDiffOn F.smooth_center).differentiableOn (by simp)
  have hf_const : ∀ s ∈ F.domain, f s = f s₀ := fun s hs ↦
    F.isOpen_domain.is_const_of_deriv_eq_zero F.isPreconnected_domain hf_diff hall hs hs₀
  have hnorm_eq := F.hasParallelPlanes_iff_planeNormal_eq.mp hpar
  refine hdist ⟨TauCeti.affineHyperplane v₃ (f s₀), fun s hs ↦ ?_⟩
  rw [circlePlane_def, hnorm_eq s hs s₀ hs₀]
  exact congrArg (TauCeti.affineHyperplane v₃) (hf_const s hs)

end CyclicFoliation

end

end Papers.arxiv_2605_11646

end
