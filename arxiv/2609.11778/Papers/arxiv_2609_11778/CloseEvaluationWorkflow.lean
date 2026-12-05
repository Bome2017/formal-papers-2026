module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11778.AdaptivePolarGL
public import Papers.arxiv_2609_11778.DoubleLayerBIE
public import Papers.arxiv_2609_11778.TargetClassification

/-!
# Tolerance-Driven Close-Evaluation Workflow and Intended-Domain Verification

Unifying bridges between the parametric Stokes double layer potential, scalar component-sum surface
potentials, upsampled tensor-product Gauss–Legendre/trapezoidal quadrature, adaptive polar panel
quadrature, and the tolerance-driven target-classification evaluation workflow in Krantz, Matharu,
and Tornberg (`arXiv:2609.11778v1`), together with joint intended-domain verification on prolate
spheroids and the smooth axisymmetric capsule, proved under standard Lean axioms.

## Main declarations

* `doubleLayerPotential_apply_eq_sum_scalarSurfacePotential`,
  `doubleLayerPotential_unitBasis_eq_scalarSurfacePotential`: bridges from `doubleLayerPotential`
  to `scalarSurfacePotential` at singularity exponent $p = 5 / 2$.
* `polarGaussLegendreNode_succ_eq_polarGLNode`, `polarGLNode_eq_panelGaussLegendreNode`,
  `polarGLQuad_eq_panelGaussLegendre`, `upsampledSurfaceQuad_apply_eq_tensorSurfaceQuad`,
  `norm_doubleLayerPotential_sub_upsampledSurfaceQuad_le`,
  `abs_doubleLayerPotential_sub_upsampledSurfaceQuad_le_dirErrors`: exact node, weight,
  quadrature, and directional/Euclidean error bridges across `DoubleLayerBIE`,
  `SurfaceIndicators`, and `AdaptivePolarGL`.
* `stabilizedS3QPotential`, `doubleLayerPotential_sub_stabilizedS3QPotential_eq_panel_sum`,
  `s3qPanelIndicator`, `tssqAzimuthalEvaluator`, `tssqAzimuthalEvaluator_eq_azimuthalCloseIntegral`,
  `tssqS3QPotential`, `doubleLayerPotential_sub_tssqS3QPotential_eq_panel_sum`,
  `stabilizedS3QPotential_azimuthalCloseIntegral_eq_of_poly`, `toleranceDrivenDoubleLayer`,
  `toleranceDrivenDoubleLayer_of_upsampled`, `toleranceDrivenDoubleLayer_of_specialQuadrature`:
  stabilized surface S3Q evaluator, concrete TSSQ/panel-indicator specialization, polynomial
  exactness, and tolerance-driven hybrid evaluation workflow.
* `type1Spheroid_exterior_joint_verification`, `benchmarkCapsule_exterior_joint_verification`,
  `unitSphere_nonconst_lipschitz_jump_verification`: joint intended-domain verification on
  non-spherical Type 1 prolate spheroids, the smooth non-constant-profile capsule, and a
  non-constant spatially varying Lipschitz vector density on the unit sphere.

## Source correspondence

* `\label{ss:tensor_indicator}`, `\eqref{eq:dbl_sum}`, `\eqref{eq:density_subtraction}`,
  `\eqref{eq:dbl_close_eval}`, `\eqref{eq:adaptive_polar_rule}`, `\eqref{eq:capsule}`, and
  Section 5.1 spheroid configurations (`manuscript.tex:645-1340`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_11778

/-! ### Section 1: Potential and Quadrature Bridges Across Modules -/

/-- Exact component-sum bridge identifying `doubleLayerPotential` with the sum of three
`scalarSurfacePotential` integrals at $p = 5 / 2$ for off-surface targets. -/
theorem doubleLayerPotential_apply_eq_sum_scalarSurfacePotential {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) (i : Fin 3) :
    doubleLayerPotential a c σ x i =
      ∑ j : Fin 3, scalarSurfacePotential a c (5 / 2 : ℝ)
        (fun ϑ φ ↦ stressletSmoothFactor a c ϑ φ x i j) (fun ϑ φ ↦ σ ϑ φ j) x := by
  rw [doubleLayerPotential_apply_eq_sum ha hc hσ hx i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarSurfacePotential_def]
  rfl

/-- Exact unit-basis density bridge from `doubleLayerPotential` on `EuclideanSpace.single j 1` to
unit-density `scalarSurfacePotential` at $p = 5 / 2$. -/
theorem doubleLayerPotential_unitBasis_eq_scalarSurfacePotential (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    doubleLayerPotential a c (fun _ _ ↦ EuclideanSpace.single j (1 : ℝ)) x i =
      scalarSurfacePotential a c (5 / 2 : ℝ)
        (fun ϑ φ ↦ stressletSmoothFactor a c ϑ φ x i j) (fun _ _ ↦ 1) x := by
  rw [doubleLayerPotential_unitBasis_apply, scalarSurfacePotential_def]
  refine intervalIntegral.integral_congr fun ϑ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [scalarSurfaceIntegrand_apply, mul_one]

/-- Agreement of `polarGaussLegendreNode (m + 1)` with `polarGLNode m`. -/
theorem polarGaussLegendreNode_succ_eq_polarGLNode (m : ℕ) (s : Fin (m + 1)) :
    polarGaussLegendreNode (m + 1) s = polarGLNode m s := by
  rw [polarGaussLegendreNode_succ_eq, polarGLNode_def]

/-- Agreement of `polarGaussLegendreWeight (m + 1)` with `polarGLWeight m`. -/
theorem polarGaussLegendreWeight_succ_eq_polarGLWeight (m : ℕ) (s : Fin (m + 1)) :
    polarGaussLegendreWeight (m + 1) s = polarGLWeight m s := by
  rw [polarGaussLegendreWeight_succ_eq, polarGLWeight_def]

/-- Agreement of `polarGLNode m` with `panelGaussLegendreNode m 0 Real.pi`. -/
theorem polarGLNode_eq_panelGaussLegendreNode (m : ℕ) (s : Fin (m + 1)) :
    polarGLNode m s = panelGaussLegendreNode m 0 Real.pi s := by
  rw [polarGLNode_def, panelGaussLegendreNode_apply]; ring

/-- Agreement of `polarGLWeight m` with `panelGaussLegendreWeight m 0 Real.pi`. -/
theorem polarGLWeight_eq_panelGaussLegendreWeight (m : ℕ) (s : Fin (m + 1)) :
    polarGLWeight m s = panelGaussLegendreWeight m 0 Real.pi s := by
  rw [polarGLWeight_def, panelGaussLegendreWeight_apply]; ring

/-- Agreement of `polarGLQuad m` with `panelGaussLegendre m 0 Real.pi` on $[0, \pi]$. -/
theorem polarGLQuad_eq_panelGaussLegendre (m : ℕ) (g : ℝ → ℝ) :
    polarGLQuad m g = panelGaussLegendre m 0 Real.pi g := by
  rw [polarGLQuad_def, lineQuadApprox_def, panelGaussLegendre_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [polarGLNode_eq_panelGaussLegendreNode, polarGLWeight_eq_panelGaussLegendreWeight, mul_comm]

/-- Exact coordinate bridge identifying `upsampledSurfaceQuad` with `tensorSurfaceQuad` applied to
`doubleLayerIntegrand` whenever `1 ≤ κ * nTheta`. -/
theorem upsampledSurfaceQuad_apply_eq_tensorSurfaceQuad {κ nTheta : ℕ} (hNθ : 1 ≤ κ * nTheta)
    (nPhi : ℕ) (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    upsampledSurfaceQuad κ nTheta nPhi a c σ x i =
      tensorSurfaceQuad (κ * nTheta - 1) (κ * nPhi)
        (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ i) := by
  have hproj : ∀ {α : Type} (S : Finset α) (g : α → EuclideanSpace ℝ (Fin 3)),
      (∑ u ∈ S, g u) i = ∑ u ∈ S, g u i := fun S g ↦ map_sum (EuclideanSpace.proj i) g S
  rw [upsampledSurfaceQuad_def, hproj Finset.univ]
  generalize hm : κ * nTheta = N at hNθ ⊢
  rcases N with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [tensorSurfaceQuad_def, polarGLQuad_def, lineQuadApprox_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hproj Finset.univ, periodicTrapezoidalQuad_def, lineQuadApprox_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, polarGaussLegendreNode_succ_eq_polarGLNode,
      polarGaussLegendreWeight_succ_eq_polarGLWeight]
    ring

/-- Coordinate quadrature error identity linking `doubleLayerPotential - upsampledSurfaceQuad` to
`surfaceQuadError`. -/
theorem abs_doubleLayerPotential_sub_upsampledSurfaceQuad_eq {κ nTheta : ℕ} (hNθ : 1 ≤ κ * nTheta)
    (nPhi : ℕ) (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |doubleLayerPotential a c σ x i - upsampledSurfaceQuad κ nTheta nPhi a c σ x i| =
      surfaceQuadError (κ * nTheta - 1) (κ * nPhi)
        (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ i) := by
  rw [doubleLayerPotential_apply, upsampledSurfaceQuad_apply_eq_tensorSurfaceQuad hNθ,
    surfaceQuadError_def]

/-- Euclidean norm error bound for `upsampledSurfaceQuad` in terms of coordinate
`surfaceQuadError` values. -/
theorem norm_doubleLayerPotential_sub_upsampledSurfaceQuad_le {κ nTheta : ℕ}
    (hNθ : 1 ≤ κ * nTheta) (nPhi : ℕ) (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖doubleLayerPotential a c σ x - upsampledSurfaceQuad κ nTheta nPhi a c σ x‖ ≤
      Real.sqrt (∑ i : Fin 3,
        surfaceQuadError (κ * nTheta - 1) (κ * nPhi)
          (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ i) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [PiLp.sub_apply, ← sq_abs, abs_doubleLayerPotential_sub_upsampledSurfaceQuad_eq hNθ]

/-- Coordinate directional-plus-cross quadrature error bound for `upsampledSurfaceQuad` at any
off-surface target $x \notin \mathrm{axisymmetricSurfaceSet}\,a\,c$. -/
theorem abs_doubleLayerPotential_sub_upsampledSurfaceQuad_le_dirErrors {κ nTheta : ℕ}
    (hNθ : 1 ≤ κ * nTheta) (nPhi : ℕ) {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) (i : Fin 3) :
    let v := fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ i
    let ePhi := fun ϑ ↦
      (∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad (κ * nPhi) (v ϑ)
    |doubleLayerPotential a c σ x i - upsampledSurfaceQuad κ nTheta nPhi a c σ x i| ≤
      surfaceDirQuadErrorPhi (κ * nPhi) v + surfaceDirQuadErrorTheta (κ * nTheta - 1) v +
        |(∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) - polarGLQuad (κ * nTheta - 1) ePhi| := by
  intro v ePhi
  rw [abs_doubleLayerPotential_sub_upsampledSurfaceQuad_eq hNθ]
  exact surfaceQuadError_le_dirErrors_add_quad (κ * nTheta - 1) (κ * nPhi)
    (continuousOn_doubleLayerIntegrand_apply ha hc hσ hx i)

/-! ### Section 2: Stabilized Surface S3Q Evaluator and Tolerance-Driven Workflow -/

/-- Stabilized surface singularity-swap quadrature (S3Q) evaluator integrating an inner azimuthal
close-evaluation rule `azEval` over adaptive polar Gauss–Legendre panels on $[0, \pi]$. -/
def stabilizedS3QPotential (nGL maxDepth : ℕ)
    (ind : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ)
    (azEval : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    compositePanelGaussLegendre nGL (adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi)
      (fun ϑ ↦ azEval x ϑ i)

theorem stabilizedS3QPotential_def (nGL maxDepth : ℕ)
    (ind : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ)
    (azEval : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    stabilizedS3QPotential nGL maxDepth ind ε azEval x =
      WithLp.toLp 2 fun i : Fin 3 ↦
        compositePanelGaussLegendre nGL (adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi)
          (fun ϑ ↦ azEval x ϑ i) := rfl

@[simp, grind =] theorem stabilizedS3QPotential_apply (nGL maxDepth : ℕ)
    (ind : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ)
    (azEval : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stabilizedS3QPotential nGL maxDepth ind ε azEval x i =
      compositePanelGaussLegendre nGL (adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi)
        (fun ϑ ↦ azEval x ϑ i) := rfl

private lemma list_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun p ↦ f p - g p).sum := by
  induction L with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- **Exact Exterior Density-Subtracted Panel Error Decomposition for S3Q**: for $C^2$ profiles
$(a, c)$, continuous density $\boldsymbol{\sigma}$, and any exterior target
$x \notin \mathrm{axisymmetricSolidSet}\,a\,c$, the difference between
`doubleLayerPotential a c σ x i` and `stabilizedS3QPotential` equals the sum over
`adaptivePolarPanels` of the panel errors of `azEval` relative to the density-subtracted inner
azimuthal integral `azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x · i`. -/
theorem doubleLayerPotential_sub_stabilizedS3QPotential_eq_panel_sum {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (σBar : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSolidSet a c) (nGL maxDepth : ℕ)
    (ind : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ)
    (azEval : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ) (i : Fin 3) :
    doubleLayerPotential a c σ x i - stabilizedS3QPotential nGL maxDepth ind ε azEval x i =
      ((adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi).map fun P ↦
        (∫ ϑ in P.1..P.2, azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) -
          panelGaussLegendre nGL P.1 P.2 (fun ϑ ↦ azEval x ϑ i)).sum := by
  have hx_surf : x ∉ axisymmetricSurfaceSet a c := fun hm ↦
    hx (axisymmetricSurfaceSet_subset_axisymmetricSolidSet a c hm)
  have hσ_sub : ContinuousOn (fun ϑ' φ' ↦ σ ϑ' φ' - σBar).uncurry
      (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) := hσ.sub continuousOn_const
  have haz_cont : ContinuousOn
      (fun ϑ ↦ azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) (Icc 0 Real.pi) :=
    continuousOn_azimuthalCloseIntegral (ha.of_le one_le_two) (hc.of_le one_le_two) hσ_sub
      hx_surf i
  rw [doubleLayerPotential_apply_eq_subtracted_closeEval ha hc hσ σBar hx i,
    ← sum_integral_adaptivePolarPanels maxDepth (ind x) ε Real.pi_pos.le haz_cont,
    stabilizedS3QPotential_apply, compositePanelGaussLegendre_apply, list_sum_sub]

/-- Target-indexed combined polar panel error indicator built from `polarPanelIndicator`. -/
def s3qPanelIndicator (cSq cSing : ℝ) (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (aPanel bPanel : ℝ) : ℝ :=
  polarPanelIndicator cSq cSing (ηSq x aPanel bPanel) (ηSing x aPanel bPanel)

theorem s3qPanelIndicator_def (cSq cSing : ℝ)
    (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (aPanel bPanel : ℝ) :
    s3qPanelIndicator cSq cSing ηSq ηSing x aPanel bPanel =
      polarPanelIndicator cSq cSing (ηSq x aPanel bPanel) (ηSing x aPanel bPanel) := rfl

@[simp, grind =] theorem s3qPanelIndicator_apply (cSq cSing : ℝ)
    (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (aPanel bPanel : ℝ) :
    s3qPanelIndicator cSq cSing ηSq ηSing x aPanel bPanel =
      polarPanelIndicator cSq cSing (ηSq x aPanel bPanel) (ηSing x aPanel bPanel) := rfl

/-- Concrete stabilized modified-Fourier azimuthal TSSQ evaluator associated with `azimuthalRootPos`
and target azimuth `atan2Real (x 1) (x 0)`. -/
def tssqAzimuthalEvaluator (a c : ℝ → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) : ℝ :=
  (stabilizedAzimuthalSSQ (atan2Real (x 1) (x 0)) (azimuthalRootPos a c x ϑ)
    (a₀ x ϑ i) (b x ϑ i) nHalf).re

theorem tssqAzimuthalEvaluator_def (a c : ℝ → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) :
    tssqAzimuthalEvaluator a c a₀ b nHalf x ϑ i =
      (stabilizedAzimuthalSSQ (atan2Real (x 1) (x 0)) (azimuthalRootPos a c x ϑ)
        (a₀ x ϑ i) (b x ϑ i) nHalf).re := rfl

@[simp, grind =] theorem tssqAzimuthalEvaluator_apply (a c : ℝ → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) :
    tssqAzimuthalEvaluator a c a₀ b nHalf x ϑ i =
      (stabilizedAzimuthalSSQ (atan2Real (x 1) (x 0)) (azimuthalRootPos a c x ϑ)
        (a₀ x ϑ i) (b x ϑ i) nHalf).re := rfl

/-- Exactness of `tssqAzimuthalEvaluator` on any ring $\vartheta \in (0, \pi)$ where
`modifiedFourierExpansion` reproduces the azimuthal SSQ numerator of `closeEvalNumerator`. -/
theorem tssqAzimuthalEvaluator_eq_azimuthalCloseIntegral {a c : ℝ → ℝ}
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (ha : 0 < a ϑ) (hρ : 0 < cylRadius x)
    (hx : x ∉ axisymmetricSurfaceSet a c)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) (a₁ : ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ) (i : Fin 3)
    (hexp : ∀ φ ∈ Icc 0 (2 * Real.pi),
      modifiedFourierExpansion (atan2Real (x 1) (x 0)) (a₀ x ϑ i) a₁ (b x ϑ i) nHalf φ =
        (azimuthalSSQNumerator a c ϑ x (fun φ' ↦ closeEvalNumerator a c σ x ϑ φ' i)
          (azimuthalRootPos a c x ϑ) φ : ℂ)) :
    tssqAzimuthalEvaluator a c a₀ b nHalf x ϑ i = azimuthalCloseIntegral a c σ x ϑ i := by
  rw [tssqAzimuthalEvaluator_apply]
  set α := atan2Real (x 1) (x 0)
  set φ₀ := azimuthalRootPos a c x ϑ
  have hβ : 0 < φ₀.im := azimuthalRootPos_im_pos hϑ ha hρ hx
  have hφ₀_eq : (α : ℂ) + Complex.I * (φ₀.im : ℂ) = φ₀ := by
    rw [Complex.ext_iff]; simp [α, φ₀, azimuthalRootPos_def]
  rw [← hφ₀_eq,
    ← integral_modifiedFourierExpansion_div_eq_stabilizedAzimuthalSSQ α hβ (a₀ x ϑ i) a₁
      (b x ϑ i) nHalf, hφ₀_eq]
  have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      modifiedFourierExpansion α (a₀ x ϑ i) a₁ (b x ϑ i) nHalf φ /
        (azimuthalSwapDist φ₀ φ : ℂ) ^ 5) =
      ((∫ φ in (0 : ℝ)..(2 * Real.pi),
        closeEvalNumerator a c σ x ϑ φ i / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.two_pi_pos.le] at hφ
    have hpos : 0 < azimuthalSwapDist φ₀ φ := by rw [← hφ₀_eq]; exact azimuthalSwapDist_pos α hβ φ
    have hne : azimuthalSwapDist φ₀ φ ^ 5 ≠ 0 := pow_ne_zero 5 hpos.ne'
    rw [hexp φ hφ, azimuthalSSQNumerator_apply, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    congr 1; field_simp
  rw [hcongr, Complex.ofReal_re, azimuthalCloseIntegral_def]

/-- Concrete S3Q double-layer potential combining `s3qPanelIndicator` (`polarPanelIndicator`) with
`tssqAzimuthalEvaluator` (`stabilizedAzimuthalSSQ`). -/
def tssqS3QPotential (nGL maxDepth : ℕ) (cSq cSing : ℝ)
    (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ) (a c : ℝ → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  stabilizedS3QPotential nGL maxDepth (s3qPanelIndicator cSq cSing ηSq ηSing) ε
    (tssqAzimuthalEvaluator a c a₀ b nHalf) x

theorem tssqS3QPotential_def (nGL maxDepth : ℕ) (cSq cSing : ℝ)
    (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ) (a c : ℝ → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tssqS3QPotential nGL maxDepth cSq cSing ηSq ηSing ε a c a₀ b nHalf x =
      stabilizedS3QPotential nGL maxDepth (s3qPanelIndicator cSq cSing ηSq ηSing) ε
        (tssqAzimuthalEvaluator a c a₀ b nHalf) x := rfl

/-- Exterior panel-error decomposition for the concrete `tssqS3QPotential` evaluator. -/
theorem doubleLayerPotential_sub_tssqS3QPotential_eq_panel_sum {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (σBar : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSolidSet a c) (nGL maxDepth : ℕ) (cSq cSing : ℝ)
    (ηSq ηSing : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (b : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℤ → ℂ) (nHalf : ℕ) (i : Fin 3) :
    doubleLayerPotential a c σ x i -
        tssqS3QPotential nGL maxDepth cSq cSing ηSq ηSing ε a c a₀ b nHalf x i =
      ((adaptivePolarPanels maxDepth (s3qPanelIndicator cSq cSing ηSq ηSing x) ε 0 Real.pi).map
        fun P ↦ (∫ ϑ in P.1..P.2,
            azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) -
          panelGaussLegendre nGL P.1 P.2
            (fun ϑ ↦ tssqAzimuthalEvaluator a c a₀ b nHalf x ϑ i)).sum := by
  rw [tssqS3QPotential_def]
  exact doubleLayerPotential_sub_stabilizedS3QPotential_eq_panel_sum ha hc hσ σBar hx nGL maxDepth
    (s3qPanelIndicator cSq cSing ηSq ηSing) ε (tssqAzimuthalEvaluator a c a₀ b nHalf) i

/-- Polynomial polar exactness of `stabilizedS3QPotential`: when the density-subtracted inner
azimuthal integral agrees on $[0, \pi]$ with a polynomial of degree at most $2 n_{\mathrm{GL}} + 1$,
adaptive composite Gauss–Legendre polar integration reproduces `doubleLayerPotential a c σ x i`
with zero quadrature error. -/
theorem stabilizedS3QPotential_azimuthalCloseIntegral_eq_of_poly {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (σBar : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSolidSet a c) (nGL maxDepth : ℕ)
    (ind : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ) (ε : ℝ) (i : Fin 3)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * nGL + 1)
    (hpoly : ∀ ϑ ∈ Icc 0 Real.pi,
      azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i = p.eval ϑ) :
    stabilizedS3QPotential nGL maxDepth ind ε
        (fun x' ϑ' i' ↦ azimuthalCloseIntegral a c (fun u v ↦ σ u v - σBar) x' ϑ' i') x i =
      doubleLayerPotential a c σ x i := by
  have hdiff := doubleLayerPotential_sub_stabilizedS3QPotential_eq_panel_sum ha hc hσ σBar hx
    nGL maxDepth ind ε
    (fun x' ϑ' i' ↦ azimuthalCloseIntegral a c (fun u v ↦ σ u v - σBar) x' ϑ' i') i
  have hzero : ((adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi).map fun P ↦
      (∫ ϑ in P.1..P.2, azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) -
        panelGaussLegendre nGL P.1 P.2
          (fun ϑ ↦ azimuthalCloseIntegral a c (fun u v ↦ σ u v - σBar) x ϑ i)).sum = 0 := by
    suffices ∀ P ∈ adaptivePolarPanels maxDepth (ind x) ε 0 Real.pi,
        (∫ ϑ in P.1..P.2, azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) -
          panelGaussLegendre nGL P.1 P.2
            (fun ϑ ↦ azimuthalCloseIntegral a c (fun u v ↦ σ u v - σBar) x ϑ i) = 0 by
      rw [List.sum_eq_zero]; intro v hv
      rcases List.mem_map.mp hv with ⟨P, hP, rfl⟩; exact this P hP
    intro P hP
    rcases mem_adaptivePolarPanels_bounds maxDepth (ind x) ε Real.pi_pos.le hP with ⟨h0, h12, hpi⟩
    have hint_eq : (∫ ϑ in P.1..P.2,
        azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i) =
        ∫ ϑ in P.1..P.2, p.eval ϑ := by
      refine intervalIntegral.integral_congr fun ϑ hϑ ↦ hpoly ϑ ?_
      rw [uIcc_of_le h12] at hϑ; exact ⟨h0.trans hϑ.1, hϑ.2.trans hpi⟩
    have hgl_eq : panelGaussLegendre nGL P.1 P.2
        (fun ϑ ↦ azimuthalCloseIntegral a c (fun u v ↦ σ u v - σBar) x ϑ i) =
        panelGaussLegendre nGL P.1 P.2 (fun ϑ ↦ p.eval ϑ) := by
      rw [panelGaussLegendre_apply, panelGaussLegendre_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpoly _ ?_)
      have hj := gaussLegendreIccNode_mem_Ioo nGL j
      rw [panelGaussLegendreNode_apply]
      exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
    rw [hint_eq, hgl_eq, panelGaussLegendre_eval_poly nGL P.1 P.2 hp, sub_self]
  linarith

/-- Tolerance-driven hybrid Stokes double layer evaluator dispatching each target $x$ via
`classifyTarget kappas (E x) ε` either to `upsampledSurfaceQuad κ nTheta nPhi a c σ x` or to
close-evaluation special quadrature `closeEval x`. -/
def toleranceDrivenDoubleLayer (kappas : List ℕ) (nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (E : EuclideanSpace ℝ (Fin 3) → ℕ → ℝ) (ε : ℝ)
    (closeEval : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  match classifyTarget kappas (E x) ε with
  | .upsampled κ => upsampledSurfaceQuad κ nTheta nPhi a c σ x
  | .specialQuadrature => closeEval x

theorem toleranceDrivenDoubleLayer_def (kappas : List ℕ) (nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (E : EuclideanSpace ℝ (Fin 3) → ℕ → ℝ) (ε : ℝ)
    (closeEval : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    toleranceDrivenDoubleLayer kappas nTheta nPhi a c σ E ε closeEval x =
      match classifyTarget kappas (E x) ε with
      | .upsampled κ => upsampledSurfaceQuad κ nTheta nPhi a c σ x
      | .specialQuadrature => closeEval x := rfl

/-- When `classifyTarget` selects `upsampled κ`, `toleranceDrivenDoubleLayer` evaluates
`upsampledSurfaceQuad κ`, with guaranteed indicator bound $E(x, \kappa) \le \epsilon$ and
admissibility $\kappa \in \mathrm{kappas}$. -/
theorem toleranceDrivenDoubleLayer_of_upsampled {kappas : List ℕ} (nTheta nPhi : ℕ)
    (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    {E : EuclideanSpace ℝ (Fin 3) → ℕ → ℝ} {ε : ℝ}
    (closeEval : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} {κ : ℕ}
    (h : classifyTarget kappas (E x) ε = .upsampled κ) :
    toleranceDrivenDoubleLayer kappas nTheta nPhi a c σ E ε closeEval x =
      upsampledSurfaceQuad κ nTheta nPhi a c σ x ∧ κ ∈ kappas ∧ E x κ ≤ ε := by
  rw [toleranceDrivenDoubleLayer_def, h]
  exact ⟨rfl, classifyTarget_upsampled_sound h⟩

/-- When `classifyTarget` selects `specialQuadrature` (equivalently $\epsilon < E(x, \kappa)$ for
all $\kappa \in \mathrm{kappas}$), `toleranceDrivenDoubleLayer` invokes `closeEval x`. -/
theorem toleranceDrivenDoubleLayer_of_specialQuadrature {kappas : List ℕ} (nTheta nPhi : ℕ)
    (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    {E : EuclideanSpace ℝ (Fin 3) → ℕ → ℝ} {ε : ℝ}
    (closeEval : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)}
    (h : classifyTarget kappas (E x) ε = .specialQuadrature) :
    toleranceDrivenDoubleLayer kappas nTheta nPhi a c σ E ε closeEval x = closeEval x ∧
      ∀ κ ∈ kappas, ε < E x κ := by
  rw [toleranceDrivenDoubleLayer_def, h]
  exact ⟨rfl, (classifyTarget_eq_specialQuadrature_iff kappas (E x) ε).mp h⟩

/-! ### Section 3: Joint Intended-Domain Verification on Prolate Spheroids and Smooth Capsule -/

private lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_lt_one (Real.cosh_pos u)]
  have hsq : |Real.sinh u| ^ 2 < Real.cosh u ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq u]
  nlinarith [abs_nonneg (Real.sinh u), Real.cosh_pos u]

/-- Joint intended-domain verification on the non-spherical Type 1 prolate spheroid
($a_0 = 1/20$, $c_0 = 1/10$, $a_0 \ne c_0$) at the close off-axis exterior target
$x = (3/50, 0, 1/20)$: simultaneously establishes smooth profile regularity, equatorial symmetry,
strict exteriority, simple complex azimuthal roots across $(0, \pi)$, minimal-imaginary-part
spheroid polar quartic root existence, exterior stresslet Gauss vanishing, and exact exterior
density subtraction. -/
theorem type1Spheroid_exterior_joint_verification :
    let a : ℝ → ℝ := fun _ ↦ 1 / 20
    let c : ℝ → ℝ := fun _ ↦ 1 / 10
    let x : EuclideanSpace ℝ (Fin 3) := !₂[3 / 50, 0, 1 / 20]
    IsSmoothAxisymmetricProfile a c ∧
      IsEquatorialSymmetric a c ∧
      (1 / 20 : ℝ) ≠ 1 / 10 ∧
      x ∉ axisymmetricSolidSet a c ∧
      0 < cylRadius x ∧
      (∀ ϑ ∈ Ioo 0 Real.pi,
        0 < (azimuthalRootPos a c x ϑ).im ∧
          azimuthalSqDistComplex a c ϑ x (azimuthalRootPos a c x ϑ) = 0 ∧
          curveGeomFactor (azimuthalCurveComplex a c ϑ) x (azimuthalRootPos a c x ϑ) ≠ 0) ∧
      (∃ β : ℂ, spheroidBetaQuartic (1 / 20) (1 / 10) x 0 β = 0 ∧
        polarSqDistComplex (fun _ ↦ ((1 / 20 : ℝ) : ℂ)) (fun _ ↦ ((1 / 10 : ℝ) : ℂ)) 0 x
          (spheroidThetaFromBeta β) = 0 ∧
        0 < (spheroidThetaFromBeta β).im) ∧
      (∀ C : EuclideanSpace ℝ (Fin 3), doubleLayerPotential a c (fun _ _ ↦ C) x = 0) ∧
      (∀ {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)},
        ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) →
        ∀ σBar : EuclideanSpace ℝ (Fin 3),
          doubleLayerPotential a c σ x =
            doubleLayerPotential a c (fun ϑ φ ↦ σ ϑ φ - σBar) x) := by
  intro a c x
  have ha₀ : (0 : ℝ) < 1 / 20 := by norm_num
  have hc₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hne : (1 / 20 : ℝ) ≠ 1 / 10 := by norm_num
  have hx_solid : x ∉ axisymmetricSolidSet a c := by
    rw [axisymmetricSolidSet_spheroid ha₀ hc₀, mem_ofPred_eq]
    have hx0 : x 0 = 3 / 50 := rfl
    have hx1 : x 1 = 0 := rfl
    have hx2 : x 2 = 1 / 20 := rfl
    rw [hx0, hx1, hx2]; norm_num
  have hx_surf : x ∉ axisymmetricSurfaceSet a c := fun h ↦
    hx_solid (axisymmetricSurfaceSet_subset_axisymmetricSolidSet a c h)
  have hρ : 0 < cylRadius x := by
    rw [cylRadius_def]
    have hx0 : x 0 = 3 / 50 := rfl
    have hx1 : x 1 = 0 := rfl
    rw [hx0, hx1]; exact Real.sqrt_pos.mpr (by norm_num)
  have hpol := exists_spheroidPolarRoot_pos_im_min ha₀ hc₀ hne hρ hx_surf (φ := 0)
    (fun hz ↦ absurd hz (by change (1 / 20 : ℝ) ≠ 0; norm_num))
  rcases hpol.2 with ⟨β, hβ_q, hβ_r, hβ_im, _⟩
  exact ⟨isSmoothAxisymmetricProfile_type1Spheroid, isEquatorialSymmetric_type1Spheroid, hne,
    hx_solid, hρ,
    fun ϑ hϑ ↦ ⟨azimuthalRootPos_im_pos hϑ ha₀ hρ hx_surf,
      azimuthalSqDistComplex_azimuthalRootPos hϑ ha₀ hρ hx_surf,
      curveGeomFactor_azimuthalRootPos_ne_zero hϑ ha₀ hρ hx_surf⟩,
    ⟨β, hβ_q, hβ_r, hβ_im⟩,
    fun C ↦ doubleLayerPotential_const_exterior_eq_zero contDiff_const contDiff_const C hx_solid,
    fun hσ σBar ↦ doubleLayerPotential_sub_const_exterior contDiff_const contDiff_const hσ σBar
      hx_solid⟩

/-- Joint intended-domain verification on the non-constant-profile smooth benchmark capsule
($R = 1$, $L = 6$, $C = 3$) at the off-axis exterior target $x = (1, 0, 0)$: simultaneously
establishes smooth profile regularity, equatorial symmetry, non-constancy of the radial scale,
strict exteriority, simple complex azimuthal roots across $(0, \pi)$, exterior stresslet Gauss
vanishing, and exact exterior density subtraction. -/
theorem benchmarkCapsule_exterior_joint_verification :
    let a : ℝ → ℝ := capsuleRadialScale 1 3
    let c : ℝ → ℝ := capsuleAxialScale 6
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    IsSmoothAxisymmetricProfile a c ∧
      IsEquatorialSymmetric a c ∧
      a 0 ≠ a (Real.pi / 2) ∧
      x ∉ axisymmetricSolidSet a c ∧
      0 < cylRadius x ∧
      (∀ ϑ ∈ Ioo 0 Real.pi,
        0 < (azimuthalRootPos a c x ϑ).im ∧
          azimuthalSqDistComplex a c ϑ x (azimuthalRootPos a c x ϑ) = 0 ∧
          curveGeomFactor (azimuthalCurveComplex a c ϑ) x (azimuthalRootPos a c x ϑ) ≠ 0) ∧
      (∀ C : EuclideanSpace ℝ (Fin 3), doubleLayerPotential a c (fun _ _ ↦ C) x = 0) ∧
      (∀ {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)},
        ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) →
        ∀ σBar : EuclideanSpace ℝ (Fin 3),
          doubleLayerPotential a c σ x =
            doubleLayerPotential a c (fun ϑ φ ↦ σ ϑ φ - σBar) x) := by
  intro a c x
  have hsm := isSmoothAxisymmetricProfile_benchmarkCapsule
  rcases (isSmoothAxisymmetricProfile_iff.mp hsm) with ⟨ha_cd, hc_cd, hpos, _⟩
  have hne_a : a 0 ≠ a (Real.pi / 2) := by
    dsimp only [a]
    rw [capsuleRadialScale_apply, capsuleRadialScale_apply, Real.sin_zero, mul_zero,
      tanhDivSelf_zero, mul_one, Real.sin_pi_div_two, mul_one, one_mul,
      tanhDivSelf_eq_div (by norm_num : (3 : ℝ) ≠ 0)]
    have hlt : |Real.tanh 3| < 1 := abs_tanh_lt_one 3
    intro heq
    have h3 : Real.tanh 3 = 3 := by linarith
    have habs : |Real.tanh 3| = 3 := by rw [h3]; norm_num
    linarith
  have hx_solid : x ∉ axisymmetricSolidSet a c := by
    rintro ⟨s, ⟨hs0, hs1⟩, ϑ, _, φ, _, heq⟩
    have hx0 : s * radialProfile a ϑ * Real.cos φ = 1 := congrArg (fun v ↦ v 0) heq
    have hx1 : s * radialProfile a ϑ * Real.sin φ = 0 := congrArg (fun v ↦ v 1) heq
    have hsq : (s * radialProfile a ϑ) ^ 2 = 1 := by
      calc (s * radialProfile a ϑ) ^ 2
          = (s * radialProfile a ϑ * Real.cos φ) ^ 2 +
              (s * radialProfile a ϑ * Real.sin φ) ^ 2 := by
            linear_combination -(s * radialProfile a ϑ) ^ 2 * Real.cos_sq_add_sin_sq φ
        _ = 1 := by rw [hx0, hx1]; norm_num
    have hrad : radialProfile a ϑ = (1 / 3 : ℝ) * Real.tanh (3 * Real.sin ϑ) :=
      radialProfile_capsuleRadialScale (by norm_num : (3 : ℝ) ≠ 0) ϑ
    have habs_rad : |s * radialProfile a ϑ| < 1 := by
      rw [abs_mul, hrad, abs_mul, abs_of_nonneg hs0]
      have ht : |Real.tanh (3 * Real.sin ϑ)| < 1 := abs_tanh_lt_one _
      have ha1 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
      rw [ha1]; nlinarith
    have habs_sq : (s * radialProfile a ϑ) ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (s * radialProfile a ϑ)]
    linarith
  have hx_surf : x ∉ axisymmetricSurfaceSet a c := fun h ↦
    hx_solid (axisymmetricSurfaceSet_subset_axisymmetricSolidSet a c h)
  have hρ : 0 < cylRadius x := by
    rw [cylRadius_def]
    have hx0 : x 0 = 1 := rfl
    have hx1 : x 1 = 0 := rfl
    rw [hx0, hx1]; exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hsm, isEquatorialSymmetric_benchmarkCapsule, hne_a, hx_solid, hρ,
    fun ϑ hϑ ↦
      have haϑ : 0 < a ϑ := (hpos ϑ (Ioo_subset_Icc_self hϑ)).1
      ⟨azimuthalRootPos_im_pos hϑ haϑ hρ hx_surf,
        azimuthalSqDistComplex_azimuthalRootPos hϑ haϑ hρ hx_surf,
        curveGeomFactor_azimuthalRootPos_ne_zero hϑ haϑ hρ hx_surf⟩,
    fun C ↦ doubleLayerPotential_const_exterior_eq_zero ha_cd hc_cd C hx_solid,
    fun hσ σBar ↦ doubleLayerPotential_sub_const_exterior ha_cd hc_cd hσ σBar hx_solid⟩

/-- Joint intended-domain verification of the two-sided normal jump limits, two-sided QBX average
recovery, and completed-velocity BIE equivalence on the unit sphere $S^2(1)$ for the non-constant
spatially varying 1-Lipschitz density $\boldsymbol{\sigma}(\boldsymbol{y}) = \boldsymbol{y}$ (with
interior completion source at the origin $\boldsymbol{y}_{\mathrm{src}} = \boldsymbol{0} \ne
\boldsymbol{x}_0$). -/
theorem unitSphere_nonconst_lipschitz_jump_verification
    (force torque : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (uq ωq : EuclideanSpace ℝ (Fin 3)) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ id (axisymmetricParam (fun _ ↦ 1) (fun _ ↦ 1) ϑ φ)
    let ySrc : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    σ 0 0 ≠ σ Real.pi 0 ∧
      Tendsto
        (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ (x₀ + ς • nHat))
        (𝓝[>] 0)
        (𝓝 (doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ x₀ - (4 * Real.pi) • id x₀)) ∧
      Tendsto
        (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ (x₀ - ς • nHat))
        (𝓝[>] 0)
        (𝓝 (doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ x₀ + (4 * Real.pi) • id x₀)) ∧
      Tendsto (fun ς : ℝ ↦ (1 / 2 : ℝ) •
          (doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ (x₀ + ς • nHat) +
            doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ (x₀ - ς • nHat)))
        (𝓝[>] 0)
        (𝓝 (doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ x₀)) ∧
      (Tendsto (fun ς : ℝ ↦
          completedVelocity id (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 0)
            (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ ↦ σ)
            ySrc force torque (x₀ + ς • nHat))
        (𝓝[>] 0) (𝓝 (rigidBodyVel uq ωq 0 x₀)) ↔
        rigidBodyVel uq ωq 0 x₀ = id x₀ + doubleLayerPotential (fun _ ↦ 1) (fun _ ↦ 1) σ x₀ -
          (4 * Real.pi) • id x₀ + completionFlow ySrc force torque x₀) := by
  intro x₀ nHat σ ySrc
  have ha₀ : (0 : ℝ) < 1 := zero_lt_one
  have hne : σ 0 0 ≠ σ Real.pi 0 := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    dsimp only [σ, id] at h2
    rw [axisymmetricParam_apply_two, axisymmetricParam_apply_two, Real.cos_zero, Real.cos_pi] at h2
    norm_num at h2
  have hy : ∀ s : Fin 1, ySrc 0 s ≠ !₂[0, 0, 1] := fun s h ↦ by
    have h2 : (ySrc 0 s) 2 = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    change (0 : ℝ) = 1 at h2
    norm_num at h2
  have hLip : LipschitzWith 1 (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    LipschitzWith.id
  have huBg : ContinuousAt (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] :=
    continuousAt_id
  exact ⟨hne,
    tendsto_doubleLayerPotential_sphere_lipschitz_exterior ha₀ hLip,
    tendsto_doubleLayerPotential_sphere_lipschitz_interior ha₀ hLip,
    tendsto_two_sided_qbx_sphere_lipschitz ha₀ hLip,
    tendsto_completedVelocity_sphere_lipschitz_eq_rigidBodyVel_iff ha₀ hLip
      force torque uq ωq huBg hy⟩

end Papers.arxiv_2609_11778

end
