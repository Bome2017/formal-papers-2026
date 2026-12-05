module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_37584.AntiPlane
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.HalfSpaceKernel
public import Papers.arxiv_2609_37584.PlanarHarmonic
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import all Papers.arxiv_2609_37584.AntiPlane
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Bounded-Domain Dirichlet Corrector, Lemma 6.1, and Reflection Symmetries

This module formalizes the Dirichlet harmonic corrector `V_y`, the reduced-energy representation
`\eqref{eq:Iform}`, **Lemma 6.1** (`\eqref{eq:corrbound}` and `\eqref{eq:enbound}`), and
orthogonal isometry / reflection symmetry properties from Section 6.1 (and reused in Section 6.2)
of Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete localized
plastic increments*, `arXiv:2609.37584v1` (2026-09-29), under standard Lean axioms.

1. **Reflection `reflX₂` and Sobolev boundary/Eshelby elements**: defines the horizontal-axis
   reflection `reflX₂ : Plane ≃ₗᵢ[ℝ] Plane`, the linear shear boundary datum `linearShearW1p`
   (`g(x) = γ x₂`), and the bounded-domain Sobolev restriction `eshelbyDispW1p` of the full-space
   Eshelby displacement `x ↦ v_ν(x - y)`.
2. **Dirichlet harmonic corrector `V_y` (`\eqref{eq:diricorr}`)**: defines `dirichletCorrectorW1p`,
   proves weak harmonicity and linearity in `ν`, constructs the smooth harmonic vector field
   `dirichletCorrectorVec`, scalar corrector `dirichletCorrector`, and gradient
   `dirichletCorrectorGrad`, and proves the decomposition of `∇w_{ν,y}` inside `B_δ(y)` and on any
   disjoint ball `B_δ(y') ⊆ Ω`.
3. **Reduced energy `\eqref{eq:Iform}` and Lemma 6.1 (`\eqref{eq:corrbound}`,
   `\eqref{eq:enbound}`)**: proves the reduced-energy formula `antiPlaneJ0_pureDirichlet_eq`, the
   interior gradient bound `norm_dirichletCorrectorGrad_le`, the whole-space zero-extension energy
   lower bound `antiPlaneJ0_pureDirichlet_ge`, and the two-sided bound
   `antiPlaneJ0_pureDirichlet_bounds`.
4. **Isometry equivariance and `reflX₂`-diagonalization**: proves equivariance of `eshelbyVec`,
   `eshelbyDisp`, `eshelbyGrad`, `displacementUpdate`, `dirichletCorrector`, and
   `dirichletCorrectorGrad` under any linear isometry `R : Plane ≃ₗᵢ[ℝ] Plane` preserving `Ω`,
   and deduces diagonalization of `∇V_y(x)` along the `x₁`-axis for `reflX₂`-symmetric domains
   (both for `ν · ∇V_y(x) ν` and `(reflX₁ ν) · ∇V_y(x) ν`).
5. **Boundary distance helpers**: proves triangle-inequality and interior-margin helpers for
   `Metric.infDist · (frontier Ω)` and `omegaDelta Ω δ`.

## Main declarations

* `BoundedDomains.reflX₂`, `BoundedDomains.linearShearW1p`, `BoundedDomains.eshelbyDispW1p`.
* `BoundedDomains.dirichletCorrectorW1p`, `BoundedDomains.dirichletCorrectorVec`,
  `BoundedDomains.dirichletCorrector`, `BoundedDomains.dirichletCorrectorGrad`,
  `BoundedDomains.harmonicUpdateGrad_pureDirichlet_eq`,
  `BoundedDomains.gradient_displacementUpdate_pureDirichlet_eq_of_disjoint`.
* `BoundedDomains.antiPlaneJ0_pureDirichlet_eq`, `BoundedDomains.norm_dirichletCorrectorGrad_le`,
  `BoundedDomains.antiPlaneJ0_pureDirichlet_ge`, `BoundedDomains.antiPlaneJ0_pureDirichlet_bounds`.
* `BoundedDomains.displacementUpdate_comp_isometry`,
  `BoundedDomains.dirichletCorrector_comp_isometry`,
  `BoundedDomains.dirichletCorrectorGrad_comp_isometry`,
  `BoundedDomains.inner_dirichletCorrectorGrad_diag`,
  `BoundedDomains.inner_dirichletCorrectorGrad_reflX₁_diag`.
* `BoundedDomains.infDist_frontier_sub_le`, `BoundedDomains.mem_omegaDelta_of_dist_lt`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, 2026-09-29), Section 6.1
(lines 1509–1575, 1629–1640) and shared reflection symmetry for Section 6.2 (lines 1773–1788):
* `\eqref{eq:diricorr}`: `dirichletCorrectorW1p`, `dirichletCorrectorVec`, `dirichletCorrector`,
  `dirichletCorrectorGrad`.
* `\eqref{eq:Iform}`: `antiPlaneJ0_pureDirichlet_eq`.
* Lemma 6.1 (`\eqref{eq:corrbound}`, `\eqref{eq:enbound}`): `norm_dirichletCorrectorGrad_le`,
  `antiPlaneJ0_pureDirichlet_ge`, `antiPlaneJ0_pureDirichlet_bounds`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.BoundedDomains

open Papers.arxiv_2609_37584.AntiPlaneShear
open Papers.arxiv_2609_37584.ShearBand.FullSpace
open Papers.arxiv_2609_37584.ShearBand.HalfSpace
open TauCeti

/-! ### 1. Horizontal-axis reflection `reflX₂`, linear shear, and Eshelby `W^{1,2}` elements -/

section ReflectionAndSobolev

/-- Orthogonal reflection across `ℝ × {0}`, mapping `!₂[x₀, x₁]` to `!₂[x₀, -x₁]`. -/
@[expose] def reflX₂ : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -(x 1)]
  invFun x := !₂[x 0, -(x 1)]
  map_add' x y := by ext i; fin_cases i <;> [simp; (simp; ring)]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]

/-- First coordinate of `reflX₂ x` is `x 0`. -/
@[simp] theorem reflX₂_apply_zero (x : Plane) : reflX₂ x 0 = x 0 := by simp [reflX₂]

/-- Second coordinate of `reflX₂ x` is `-x 1`. -/
@[simp] theorem reflX₂_apply_one (x : Plane) : reflX₂ x 1 = -(x 1) := by simp [reflX₂]

/-- `reflX₂` is an involution. -/
@[simp] theorem reflX₂_reflX₂ (x : Plane) : reflX₂ (reflX₂ x) = x := reflX₂.left_inv x

/-- `reflX₂` is its own inverse. -/
@[simp] theorem reflX₂_symm : reflX₂.symm = reflX₂ := rfl

/-- `reflX₂` fixes `e₁`. -/
@[simp] theorem reflX₂_e₁ : reflX₂ e₁ = e₁ := by ext i; fin_cases i <;> simp

/-- `reflX₂` reverses `e₂`. -/
@[simp] theorem reflX₂_e₂ : reflX₂ e₂ = -e₂ := by ext i; fin_cases i <;> simp

/-- `reflX₂` is self-adjoint for the Euclidean inner product. -/
theorem inner_reflX₂_left (x y : Plane) : ⟪reflX₂ x, y⟫_ℝ = ⟪x, reflX₂ y⟫_ℝ := by
  rw [← reflX₂.inner_map_map, reflX₂_reflX₂]

/-- The axis reflections `reflX₁` and `reflX₂` commute. -/
theorem reflX₁_reflX₂_comm (x : Plane) : reflX₁ (reflX₂ x) = reflX₂ (reflX₁ x) := by
  ext i; fin_cases i <;> simp

/-- Underlying submodule of `DirichletSubspace.pureDirichlet hΩ` is `W^{1,2}_0(Ω)`. -/
theorem pureDirichlet_sub_eq {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane)) :
    (DirichletSubspace.pureDirichlet hΩ).sub = (w1p0Submodule volume Ω 2).toSubmodule := by
  have h : (DirichletSubspace.pureDirichlet hΩ).sub = (w1p0Submodule volume Ω 2).toSubmodule := rfl
  exact h

/-- Membership in `(DirichletSubspace.pureDirichlet hΩ).sub` equals membership in
`w1p0Submodule volume Ω 2`. -/
theorem mem_pureDirichlet_iff {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    {v : W1p volume Ω 2} :
    v ∈ (DirichletSubspace.pureDirichlet hΩ).sub ↔ v ∈ w1p0Submodule volume Ω 2 :=
  (ClosedSubmodule.mem_toSubmodule_iff v (w1p0Submodule volume Ω 2)).symm

private lemma plane_eq_decomp (v : Plane) : v = (v 0) • e₁ + (v 1) • e₂ := by
  ext i; fin_cases i <;> simp

private lemma measurePreserving_restrict_of_preimage {Ω : Opens Plane} (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane)) :
    MeasurePreserving R (volume.restrict (Ω : Set Plane)) (volume.restrict (Ω : Set Plane)) := by
  have hR' : (Ω : Set Plane) = R ⁻¹' (Ω : Set Plane) := hR
  have hm := R.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  rwa [← hR'] at hm

/-- Norm bound `‖eshelbyVec δ z‖ ≤ δ / 2` for all `z : Plane` and `0 < δ`. -/
theorem norm_eshelbyVec_le_half_radius {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ‖eshelbyVec δ z‖ ≤ δ / 2 := by
  rw [eshelbyVec_def]
  split_ifs with hz
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show δ ^ 2 / (2 * ‖z‖ ^ 2) * ‖z‖ = δ ^ 2 / (2 * ‖z‖) by field_simp [hz_pos.ne'],
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- Decay bound `‖eshelbyVec δ z‖ ≤ δ ^ 2 / (2 * ‖z‖)` for `0 < δ` and `z ≠ 0`. -/
theorem norm_eshelbyVec_le {δ : ℝ} (hδ : 0 < δ) {z : Plane} (hz : z ≠ 0) :
    ‖eshelbyVec δ z‖ ≤ δ ^ 2 / (2 * ‖z‖) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [eshelbyVec_def]
  split_ifs with hlt
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (show δ ^ 2 / (2 * ‖z‖ ^ 2) * ‖z‖ = δ ^ 2 / (2 * ‖z‖) by field_simp [hz_pos.ne']).le

private lemma norm_eshelbyGrad_le {δ : ℝ} (hδ : 0 < δ) (ν z : Plane) :
    ‖eshelbyGrad δ ν z‖ ≤ (1 / 2 : ℝ) * ‖ν‖ := by
  by_cases hz : z ∈ ball (0 : Plane) δ
  · rw [eshelbyGrad_ball hz, norm_smul, Real.norm_of_nonneg (by positivity)]
  · rw [norm_eshelbyGrad_notMem_ball hδ hz]
    have hle : δ ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hle
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)) (norm_nonneg ν)

private lemma measurable_eshelbyGrad (δ : ℝ) (ν : Plane) : Measurable (eshelbyGrad δ ν) := by
  have hfun : eshelbyGrad δ ν = fun x ↦
      if ‖x‖ < δ then (1 / 2 : ℝ) • ν
      else (δ ^ 2 / (2 * ‖x‖ ^ 4)) • (‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x) :=
    funext (eshelbyGrad_def δ ν)
  rw [hfun]
  refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    measurable_const ?_
  exact (measurable_const.div
      (measurable_const.mul (continuous_norm.measurable.pow_const 4))).smul
    (((continuous_norm.pow 2).smul continuous_const).measurable.sub
      (((continuous_const.mul (innerSL ℝ ν).continuous).smul continuous_id).measurable))

private lemma continuous_eshelbyDisp {δ : ℝ} (hδ : 0 ≤ δ) (ν : Plane) :
    Continuous (eshelbyDisp δ ν) :=
  continuous_const.inner (lipschitzWith_eshelbyVec hδ).continuous

private lemma hasWeakFDerivOn_eshelbyDisp_shift (Ω : Opens Plane) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν y : Plane) :
    HasWeakFDerivOn volume Ω (fun x ↦ eshelbyDisp δ ν (x - y))
      (fun x ↦ innerSL ℝ (eshelbyGrad δ ν (x - y))) := by
  have hLip : LocallyLipschitzOn ((⊤ : Opens Plane) : Set Plane) (fun x : Plane ↦ x - y) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b : Plane ↦ by
      simp [dist_eq_norm]).locallyLipschitz.locallyLipschitzOn
  have h := (hasWeakFDerivOn_eshelbyDisp hδ ν).comp_measurePreserving (Φ := fun x : Plane ↦ x - y)
    (measurePreserving_sub_right volume y) hLip (mapsTo_univ _ _)
  refine (h.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)).mono le_top
  have hd : fderiv ℝ (fun z : Plane ↦ z - y) x = ContinuousLinearMap.id ℝ Plane :=
    ((hasFDerivAt_id x).sub_const y).fderiv
  dsimp only; rw [hd, ContinuousLinearMap.comp_id]

private lemma memLp_eshelbyDisp_shift {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    {δ : ℝ} (hδ : 0 < δ) (ν y : Plane) :
    MemLp (fun x ↦ eshelbyDisp δ ν (x - y)) 2 (volume.restrict (Ω : Set Plane)) :=
  ((continuous_eshelbyDisp hδ.le ν).comp
    (continuous_id.sub continuous_const)).continuousOn.memLp_restrict_of_subset_isCompact
    hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

private lemma memLp_eshelbyGrad_shift {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    {δ : ℝ} (hδ : 0 < δ) (ν y : Plane) :
    MemLp (fun x ↦ eshelbyGrad δ ν (x - y)) 2 (volume.restrict (Ω : Set Plane)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Plane)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact MemLp.of_bound
    ((measurable_eshelbyGrad δ ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    ((1 / 2 : ℝ) * ‖ν‖) (Eventually.of_forall fun x ↦ norm_eshelbyGrad_le hδ ν (x - y))

/-- Linear shear boundary datum `g(x) = γ x₂` as an element of `W^{1,2}(Ω)` on a bounded open
planar domain `Ω`. -/
def linearShearW1p (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane)) (γ : ℝ) :
    W1p volume Ω 2 :=
  (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
    hΩ (innerSL ℝ (γ • e₂))).choose

/-- Almost-everywhere value representation of `linearShearW1p Ω hΩ γ`. -/
theorem linearShearW1p_value_ae (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (γ : ℝ) :
    (W1p.value (linearShearW1p Ω hΩ γ) : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun x ↦ γ * x 1 := by
  unfold linearShearW1p
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
    (p := 2) hΩ (innerSL ℝ (γ • e₂))).choose_spec.1] with x hx
  rw [hx]; simp

/-- Almost-everywhere weak gradient representation of `linearShearW1p Ω hΩ γ`. -/
theorem linearShearW1p_gradient_ae (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (γ : ℝ) :
    (W1p.gradient (linearShearW1p Ω hΩ γ) : Plane → Plane) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun _ ↦ γ • e₂ := by
  unfold linearShearW1p
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
    (p := 2) hΩ (innerSL ℝ (γ • e₂))).choose_spec.2] with x hx
  rw [hx]
  exact ext_inner_right ℝ fun w ↦ by
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Pure-Dirichlet equilibrium displacement for zero plasticity and linear shear boundary data
equals the linear shear itself: `u(0) = g`. -/
theorem antiPlaneDisplacement_pureDirichlet_linearShearW1p_zero (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (γ : ℝ) :
    antiPlaneDisplacement (DirichletSubspace.pureDirichlet hΩ) (linearShearW1p Ω hΩ γ) 0 =
      linearShearW1p Ω hΩ γ := by
  symm; rw [eq_antiPlaneDisplacement_iff]
  refine ⟨by rw [sub_self]; exact (DirichletSubspace.pureDirichlet hΩ).sub.zero_mem, fun v hv ↦ ?_⟩
  rw [sub_zero, L2.inner_def]
  have hae : (fun x ↦ ⟪W1p.gradient (linearShearW1p Ω hΩ γ) x, W1p.gradient v x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] fun x ↦ ⟪W1p.gradient v x, γ • e₂⟫_ℝ :=
    (linearShearW1p_gradient_ae Ω hΩ γ).mono fun x hx ↦ by dsimp only; rw [hx, real_inner_comm]
  rw [integral_congr_ae hae]
  exact W1p0.setIntegral_inner_gradient_eq_zero hΩ ⟨v, (mem_pureDirichlet_iff hΩ).mp hv⟩ (γ • e₂)

/-- `linearShearW1p` is odd under `reflX₂` on a `reflX₂`-symmetric bounded domain `Ω`. -/
theorem linearShearW1p_comp_reflX₂ {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hR : (Ω : Set Plane) = reflX₂.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane)) (γ : ℝ) :
    W1p.compAffineIsometryEquivL reflX₂.toAffineIsometryEquiv hR (linearShearW1p Ω hΩ γ) =
      -linearShearW1p Ω hΩ γ := by
  apply W1p.ext_value; apply Lp.ext
  have hpull := (measurePreserving_restrict_of_preimage reflX₂ hR).quasiMeasurePreserving.ae
    (linearShearW1p_value_ae Ω hΩ γ)
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae reflX₂.toAffineIsometryEquiv hR
      (linearShearW1p Ω hΩ γ), hpull, W1p.value_neg_ae (linearShearW1p Ω hΩ γ),
    linearShearW1p_value_ae Ω hΩ γ] with x h1 h2 h3 h4
  rw [h1]
  change W1p.value (linearShearW1p Ω hΩ γ) (reflX₂ x) = W1p.value (-linearShearW1p Ω hΩ γ) x
  rw [h2, reflX₂_apply_one, h3, Pi.neg_apply, h4]; ring

/-- The shifted full-space Eshelby displacement `x ↦ eshelbyDisp δ ν (x - y)` as an element of
`W^{1,2}(Ω)` on a bounded open planar domain `Ω`. -/
def eshelbyDispW1p (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) : W1p volume Ω 2 :=
  let hu := memLp_eshelbyDisp_shift hΩ hδ ν y
  let hg := memLp_eshelbyGrad_shift hΩ hδ ν y
  W1p.mk (hu.toLp _) (hg.toLp _)
    (((hasWeakFDerivOn_eshelbyDisp_shift Ω hδ.le ν y).congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (innerSL ℝ) hx))

/-- Almost-everywhere value representation of `eshelbyDispW1p`. -/
theorem eshelbyDispW1p_value_ae (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.value (eshelbyDispW1p Ω hΩ δ hδ ν y) : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun x ↦ eshelbyDisp δ ν (x - y) := by
  unfold eshelbyDispW1p; rw [W1p.value_mk]; exact (memLp_eshelbyDisp_shift hΩ hδ ν y).coeFn_toLp

/-- Almost-everywhere weak gradient representation of `eshelbyDispW1p`. -/
theorem eshelbyDispW1p_gradient_ae (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.gradient (eshelbyDispW1p Ω hΩ δ hδ ν y) : Plane → Plane)
      =ᵐ[volume.restrict (Ω : Set Plane)] fun x ↦ eshelbyGrad δ ν (x - y) := by
  unfold eshelbyDispW1p; rw [W1p.gradient_mk]; exact (memLp_eshelbyGrad_shift hΩ hδ ν y).coeFn_toLp

/-- `eshelbyDispW1p` vanishes in the zero direction. -/
theorem eshelbyDispW1p_zero_dir (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (y : Plane) :
    eshelbyDispW1p Ω hΩ δ hδ 0 y = 0 := by
  apply W1p.ext_value; apply Lp.ext
  have hzero : (W1p.value (0 : W1p volume Ω 2) : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)] 0 :=
    by rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [eshelbyDispW1p_value_ae Ω hΩ δ hδ 0 y, hzero] with x h1 h2
  rw [h1, h2, Pi.zero_apply, eshelbyDisp_def, inner_zero_left]

/-- `eshelbyDispW1p` is additive in the shear direction `ν`. -/
theorem eshelbyDispW1p_add_dir (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν₁ ν₂ y : Plane) :
    eshelbyDispW1p Ω hΩ δ hδ (ν₁ + ν₂) y =
      eshelbyDispW1p Ω hΩ δ hδ ν₁ y + eshelbyDispW1p Ω hΩ δ hδ ν₂ y := by
  apply W1p.ext_value; apply Lp.ext
  filter_upwards [eshelbyDispW1p_value_ae Ω hΩ δ hδ (ν₁ + ν₂) y,
    W1p.value_add_ae (eshelbyDispW1p Ω hΩ δ hδ ν₁ y) (eshelbyDispW1p Ω hΩ δ hδ ν₂ y),
    eshelbyDispW1p_value_ae Ω hΩ δ hδ ν₁ y,
    eshelbyDispW1p_value_ae Ω hΩ δ hδ ν₂ y] with x h0 hadd h1 h2
  rw [h0, hadd, Pi.add_apply, h1, h2, eshelbyDisp_def, eshelbyDisp_def, eshelbyDisp_def,
    inner_add_left]

/-- `eshelbyDispW1p` is homogeneous in the shear direction `ν`. -/
theorem eshelbyDispW1p_smul_dir (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (ν y : Plane) :
    eshelbyDispW1p Ω hΩ δ hδ (c • ν) y = c • eshelbyDispW1p Ω hΩ δ hδ ν y := by
  apply W1p.ext_value; apply Lp.ext
  filter_upwards [eshelbyDispW1p_value_ae Ω hΩ δ hδ (c • ν) y,
    W1p.value_smul_ae c (eshelbyDispW1p Ω hΩ δ hδ ν y),
    eshelbyDispW1p_value_ae Ω hΩ δ hδ ν y] with x h0 hsmul h1
  rw [h0, hsmul, Pi.smul_apply, smul_eq_mul, h1, eshelbyDisp_def, eshelbyDisp_def,
    real_inner_smul_left]

end ReflectionAndSobolev

/-! ### 2. Dirichlet harmonic corrector `V_y` (`\eqref{eq:diricorr}`) -/

section DirichletCorrector

/-- `ballPlasticIncrement` vanishes in the zero direction. -/
theorem ballPlasticIncrement_zero_dir {Ω : Opens Plane} (y : Plane) (γ₀ δ : ℝ) :
    (ballPlasticIncrement y 0 γ₀ δ : AntiPlanePlasticity Ω) = 0 := by
  ext1
  filter_upwards [ballPlasticIncrement_coeFn (Ω := Ω) y 0 γ₀ δ,
    Lp.coeFn_zero Plane 2 (volume.restrict (Ω : Set Plane))] with x h1 h2
  rw [h1, h2, Pi.zero_apply, smul_zero]; simp

/-- `ballPlasticIncrement` is additive in the direction `ν`. -/
theorem ballPlasticIncrement_add_dir {Ω : Opens Plane} (y ν₁ ν₂ : Plane) (γ₀ δ : ℝ) :
    (ballPlasticIncrement y (ν₁ + ν₂) γ₀ δ : AntiPlanePlasticity Ω) =
      ballPlasticIncrement y ν₁ γ₀ δ + ballPlasticIncrement y ν₂ γ₀ δ := by
  ext1
  filter_upwards [ballPlasticIncrement_coeFn (Ω := Ω) y (ν₁ + ν₂) γ₀ δ,
    Lp.coeFn_add (ballPlasticIncrement (Ω := Ω) y ν₁ γ₀ δ)
      (ballPlasticIncrement (Ω := Ω) y ν₂ γ₀ δ),
    ballPlasticIncrement_coeFn (Ω := Ω) y ν₁ γ₀ δ,
    ballPlasticIncrement_coeFn (Ω := Ω) y ν₂ γ₀ δ] with x h0 hadd h1 h2
  rw [h0, hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ ball y δ <;> simp [hx, smul_add]

/-- `ballPlasticIncrement` is homogeneous in the direction `ν`. -/
theorem ballPlasticIncrement_smul_dir {Ω : Opens Plane} (y : Plane) (c : ℝ) (ν : Plane)
    (γ₀ δ : ℝ) :
    (ballPlasticIncrement y (c • ν) γ₀ δ : AntiPlanePlasticity Ω) =
      c • ballPlasticIncrement y ν γ₀ δ := by
  ext1
  filter_upwards [ballPlasticIncrement_coeFn (Ω := Ω) y (c • ν) γ₀ δ,
    Lp.coeFn_smul c (ballPlasticIncrement (Ω := Ω) y ν γ₀ δ),
    ballPlasticIncrement_coeFn (Ω := Ω) y ν γ₀ δ] with x h0 hsmul h1
  rw [h0, hsmul, Pi.smul_apply, h1]
  by_cases hx : x ∈ ball y δ
  · rw [indicator_of_mem hx, indicator_of_mem hx, smul_comm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

/-- `displacementUpdate` vanishes in the zero direction. -/
theorem displacementUpdate_zero_dir {Ω : Opens Plane} (D : DirichletSubspace Ω)
    (y : Plane) (δ : ℝ) :
    displacementUpdate D y 0 δ = 0 := by
  symm; rw [eq_displacementUpdate_iff]
  refine ⟨D.sub.zero_mem, fun v _ ↦ ?_⟩
  rw [ballPlasticIncrement_zero_dir, ← W1p.gradientL_apply, map_zero, sub_self, inner_zero_left]

/-- `displacementUpdate` is additive in the direction `ν`. -/
theorem displacementUpdate_add_dir {Ω : Opens Plane} (D : DirichletSubspace Ω)
    (y ν₁ ν₂ : Plane) (δ : ℝ) :
    displacementUpdate D y (ν₁ + ν₂) δ =
      displacementUpdate D y ν₁ δ + displacementUpdate D y ν₂ δ := by
  rw [displacementUpdate_def, displacementUpdate_def, displacementUpdate_def,
    ballPlasticIncrement_add_dir, antiPlaneDisplacement_add]

/-- `displacementUpdate` is homogeneous in the direction `ν`. -/
theorem displacementUpdate_smul_dir {Ω : Opens Plane} (D : DirichletSubspace Ω)
    (y : Plane) (c : ℝ) (ν : Plane) (δ : ℝ) :
    displacementUpdate D y (c • ν) δ = c • displacementUpdate D y ν δ := by
  rw [displacementUpdate_def, displacementUpdate_def, ballPlasticIncrement_smul_dir,
    antiPlaneDisplacement_zero_smul]

/-- Weak `W^{1,2}(Ω)` Dirichlet harmonic corrector `ṽ_{ν,y} = w_{ν,y} - v_ν(· - y)` solving
`Δ ṽ_{ν,y} = 0` in `Ω` with `ṽ_{ν,y} = -v_ν(· - y)` on `∂Ω`. -/
@[expose] def dirichletCorrectorW1p (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) : W1p volume Ω 2 :=
  displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ - eshelbyDispW1p Ω hΩ δ hδ ν y

/-- Definitional expansion of `dirichletCorrectorW1p`. -/
theorem dirichletCorrectorW1p_def (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ ν y =
      displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ -
        eshelbyDispW1p Ω hΩ δ hδ ν y := rfl

/-- Boundary trace condition for `dirichletCorrectorW1p`:
`ṽ_{ν,y} - (-v_ν(· - y)) = w_{ν,y} ∈ W^{1,2}_0(Ω)`. -/
theorem dirichletCorrectorW1p_add_mem_w1p0 (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ ν y - (-eshelbyDispW1p Ω hΩ δ hδ ν y) ∈
      w1p0Submodule volume Ω 2 := by
  have heq : dirichletCorrectorW1p Ω hΩ δ hδ ν y - (-eshelbyDispW1p Ω hΩ δ hδ ν y) =
      displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ := by
    rw [dirichletCorrectorW1p_def]; abel
  rw [heq]
  exact (mem_pureDirichlet_iff hΩ).mp
    (displacementUpdate_mem (DirichletSubspace.pureDirichlet hΩ) y ν δ)

/-- Weak harmonicity of `dirichletCorrectorW1p` on `Ω`:
`⟪∇ ṽ_{ν,y}, ∇ φ⟫_{L²(Ω)} = 0` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem dirichletCorrectorW1p_weaklyHarmonic (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane)
    (φ : 𝓓(Ω, ℝ)) :
    ⟪W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0 := by
  let v : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
  let q : AntiPlanePlasticity Ω := ballPlasticIncrement y ν 1 δ
  have hsplit : W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y) =
      (W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) - q) -
        (W1p.gradient (eshelbyDispW1p Ω hΩ δ hδ ν y) - q) := by
    rw [dirichletCorrectorW1p_def, W1p.gradient_sub]; abel
  rw [hsplit, inner_sub_left,
    displacementUpdate_weak (DirichletSubspace.pureDirichlet hΩ) y ν δ v
      ((mem_pureDirichlet_iff hΩ).mpr (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)),
    zero_sub, neg_eq_zero, L2.inner_def]
  have hae : (fun x ↦ ⟪(W1p.gradient (eshelbyDispW1p Ω hΩ δ hδ ν y) - q) x,
        W1p.gradient v x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun x ↦ ⟪eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x,
        ∇ (φ : Plane → ℝ) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient (eshelbyDispW1p Ω hΩ δ hδ ν y)) q,
      eshelbyDispW1p_gradient_ae Ω hΩ δ hδ ν y,
      ballPlasticIncrement_coeFn (Ω := Ω) y ν 1 δ,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x h1 h2 h3 h4
    dsimp only [v, q] at h1 ⊢
    rw [h1, Pi.sub_apply, h2, h3, one_smul, W1p.gradient_ofTestFunctionₗ, h4, real_inner_comm]
  rw [integral_congr_ae hae,
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient
      (fun x ↦ eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x) φ.tsupport_subset]
  let Φ : 𝓓((⊤ : Opens Plane), ℝ) := TestFunction.monoCLM ℝ φ
  have hΦ : (Φ : Plane → ℝ) = φ := by
    ext x; rw [TestFunction.monoCLM_apply]; split_ifs with h
    · rfl
    · exact absurd ⟨le_top, le_top⟩ h
  simpa only [hΦ] using integral_inner_eshelbyGrad_sub_indicator_gradient_shift_eq_zero hδ y ν Φ

/-- `dirichletCorrectorW1p` vanishes in the zero direction. -/
theorem dirichletCorrectorW1p_zero_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ 0 y = 0 := by
  rw [dirichletCorrectorW1p_def, displacementUpdate_zero_dir, eshelbyDispW1p_zero_dir, sub_self]

/-- `dirichletCorrectorW1p` is additive in the shear direction `ν`. -/
theorem dirichletCorrectorW1p_add_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν₁ ν₂ y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ (ν₁ + ν₂) y =
      dirichletCorrectorW1p Ω hΩ δ hδ ν₁ y + dirichletCorrectorW1p Ω hΩ δ hδ ν₂ y := by
  rw [dirichletCorrectorW1p_def, dirichletCorrectorW1p_def, dirichletCorrectorW1p_def,
    displacementUpdate_add_dir, eshelbyDispW1p_add_dir]; abel

/-- `dirichletCorrectorW1p` is homogeneous in the shear direction `ν`. -/
theorem dirichletCorrectorW1p_smul_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (ν y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ (c • ν) y = c • dirichletCorrectorW1p Ω hΩ δ hδ ν y := by
  rw [dirichletCorrectorW1p_def, dirichletCorrectorW1p_def, displacementUpdate_smul_dir,
    eshelbyDispW1p_smul_dir, smul_sub]

/-- Basis decomposition of `dirichletCorrectorW1p` in the standard `(e₁, e₂)` frame. -/
theorem dirichletCorrectorW1p_eq_decomp (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    dirichletCorrectorW1p Ω hΩ δ hδ ν y =
      (ν 0) • dirichletCorrectorW1p Ω hΩ δ hδ e₁ y +
        (ν 1) • dirichletCorrectorW1p Ω hΩ δ hδ e₂ y := by
  conv_lhs => rw [plane_eq_decomp ν]
  rw [dirichletCorrectorW1p_add_dir, dirichletCorrectorW1p_smul_dir,
    dirichletCorrectorW1p_smul_dir]

private lemma exists_dirichletCorrectorComp (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (i : Fin 2) (y : Plane) :
    ∃ h : Plane → ℝ, HarmonicOnNhd h (Ω : Set Plane) ∧
      (W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ (EuclideanSpace.single i 1) y) : Plane → ℝ)
        =ᵐ[volume.restrict (Ω : Set Plane)] h ∧
      (∀ x ∈ (Ω : Set Plane), |h x| ≤ δ / 2) ∧
      (∀ x ∈ (Ω : Set Plane),
        ‖∇ h x‖ ≤ 2 * (δ / 2) / Metric.infDist x (frontier (Ω : Set Plane))) := by
  let ν : Plane := EuclideanSpace.single i 1
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  let g : Plane → ℝ := fun x ↦ -eshelbyDisp δ ν (x - y)
  have hg_cont : ContinuousOn g (closure (Ω : Set Plane)) :=
    ((continuous_eshelbyDisp hδ.le ν).comp (continuous_id.sub continuous_const)).neg.continuousOn
  have hug : (W1p.value (-eshelbyDispW1p Ω hΩ δ hδ ν y) : Plane → ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] g := by
    filter_upwards [W1p.value_neg_ae (eshelbyDispW1p Ω hΩ δ hδ ν y),
      eshelbyDispW1p_value_ae Ω hΩ δ hδ ν y] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hgM : ∀ x ∈ frontier (Ω : Set Plane), |g x| ≤ δ / 2 := fun x _ ↦ by
    dsimp only [g]; rw [abs_neg, eshelbyDisp_def]
    calc |⟪ν, eshelbyVec δ (x - y)⟫_ℝ|
        ≤ ‖ν‖ * ‖eshelbyVec δ (x - y)‖ := abs_real_inner_le_norm _ _
      _ = ‖eshelbyVec δ (x - y)‖ := by rw [hν, one_mul]
      _ ≤ δ / 2 := norm_eshelbyVec_le_half_radius hδ (x - y)
  exact exists_harmonicRep_abs_le_of_sub_mem_w1p0 hΩ hg_cont hug
    (dirichletCorrectorW1p_add_mem_w1p0 Ω hΩ δ hδ ν y)
    (dirichletCorrectorW1p_weaklyHarmonic Ω hΩ δ hδ ν y) (by positivity) hgM

private def dirichletCorrectorComp (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (i : Fin 2) (y : Plane) : Plane → ℝ :=
  (exists_dirichletCorrectorComp Ω hΩ δ hδ i y).choose

private lemma dirichletCorrectorComp_harmonicOnNhd (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (i : Fin 2) (y : Plane) :
    HarmonicOnNhd (dirichletCorrectorComp Ω hΩ δ hδ i y) (Ω : Set Plane) :=
  (exists_dirichletCorrectorComp Ω hΩ δ hδ i y).choose_spec.1

private lemma dirichletCorrectorComp_ae_eq (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (i : Fin 2) (y : Plane) :
    (W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ (EuclideanSpace.single i 1) y) : Plane → ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] dirichletCorrectorComp Ω hΩ δ hδ i y :=
  (exists_dirichletCorrectorComp Ω hΩ δ hδ i y).choose_spec.2.1

/-- Smooth harmonic Dirichlet corrector vector field `V_y : ℝ² → ℝ²` whose coordinates are the
harmonic representatives of `dirichletCorrectorW1p` along `e₁` and `e₂`. -/
def dirichletCorrectorVec (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (y : Plane) (x : Plane) : Plane :=
  !₂[dirichletCorrectorComp Ω hΩ δ hδ 0 y x, dirichletCorrectorComp Ω hΩ δ hδ 1 y x]

/-- Smooth scalar Dirichlet corrector `ṽ_{ν,y}(x) = ⟪ν, V_y(x)⟫`. -/
@[expose] def dirichletCorrector (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) (x : Plane) : ℝ :=
  ⟪ν, dirichletCorrectorVec Ω hΩ δ hδ y x⟫_ℝ

/-- Definitional expansion of `dirichletCorrector`. -/
theorem dirichletCorrector_def (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) :
    dirichletCorrector Ω hΩ δ hδ ν y x = ⟪ν, dirichletCorrectorVec Ω hΩ δ hδ y x⟫_ℝ := rfl

/-- Gradient `∇(ν · V_y)(x)` of the smooth scalar Dirichlet corrector. -/
@[expose] def dirichletCorrectorGrad (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) (x : Plane) : Plane :=
  ∇ (dirichletCorrector Ω hΩ δ hδ ν y) x

/-- Definitional expansion of `dirichletCorrectorGrad`. -/
theorem dirichletCorrectorGrad_def (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) :
    dirichletCorrectorGrad Ω hΩ δ hδ ν y x = ∇ (dirichletCorrector Ω hΩ δ hδ ν y) x := rfl

/-- `dirichletCorrector` vanishes in the zero direction. -/
@[simp] theorem dirichletCorrector_zero_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (y x : Plane) :
    dirichletCorrector Ω hΩ δ hδ 0 y x = 0 := by simp [dirichletCorrector_def]

/-- `dirichletCorrector` is additive in the shear direction `ν`. -/
theorem dirichletCorrector_add_dir (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν₁ ν₂ y x : Plane) :
    dirichletCorrector Ω hΩ δ hδ (ν₁ + ν₂) y x =
      dirichletCorrector Ω hΩ δ hδ ν₁ y x + dirichletCorrector Ω hΩ δ hδ ν₂ y x := by
  simp only [dirichletCorrector_def, inner_add_left]

/-- `dirichletCorrector` is homogeneous in the shear direction `ν`. -/
theorem dirichletCorrector_smul_dir (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (ν y x : Plane) :
    dirichletCorrector Ω hΩ δ hδ (c • ν) y x = c * dirichletCorrector Ω hΩ δ hδ ν y x := by
  simp only [dirichletCorrector_def, real_inner_smul_left]

private lemma dirichletCorrector_e₁ (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (y : Plane) :
    dirichletCorrector Ω hΩ δ hδ e₁ y = dirichletCorrectorComp Ω hΩ δ hδ 0 y := by
  ext x; simp [dirichletCorrector_def, dirichletCorrectorVec]

private lemma dirichletCorrector_e₂ (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (y : Plane) :
    dirichletCorrector Ω hΩ δ hδ e₂ y = dirichletCorrectorComp Ω hΩ δ hδ 1 y := by
  ext x; simp [dirichletCorrector_def, dirichletCorrectorVec]

/-- Basis decomposition of `dirichletCorrector` in the `(e₁, e₂)` frame. -/
theorem dirichletCorrector_eq_decomp (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) :
    dirichletCorrector Ω hΩ δ hδ ν y x =
      ν 0 * dirichletCorrector Ω hΩ δ hδ e₁ y x +
        ν 1 * dirichletCorrector Ω hΩ δ hδ e₂ y x := by
  conv_lhs => rw [plane_eq_decomp ν]
  rw [dirichletCorrector_add_dir, dirichletCorrector_smul_dir, dirichletCorrector_smul_dir]

/-- Smooth harmonicity of `dirichletCorrector Ω hΩ δ hδ ν y` on `Ω`. -/
theorem dirichletCorrector_harmonicOnNhd (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    HarmonicOnNhd (dirichletCorrector Ω hΩ δ hδ ν y) (Ω : Set Plane) := by
  have hfun : dirichletCorrector Ω hΩ δ hδ ν y =
      (ν 0) • dirichletCorrectorComp Ω hΩ δ hδ 0 y +
        (ν 1) • dirichletCorrectorComp Ω hΩ δ hδ 1 y := by
    ext x; rw [dirichletCorrector_eq_decomp, dirichletCorrector_e₁, dirichletCorrector_e₂]; simp
  rw [hfun]
  exact (dirichletCorrectorComp_harmonicOnNhd Ω hΩ δ hδ 0 y).const_smul.add
    (dirichletCorrectorComp_harmonicOnNhd Ω hΩ δ hδ 1 y).const_smul

/-- Smooth harmonicity of `dirichletCorrectorGrad Ω hΩ δ hδ ν y` on `Ω`. -/
theorem dirichletCorrectorGrad_harmonicOnNhd (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    HarmonicOnNhd (dirichletCorrectorGrad Ω hΩ δ hδ ν y) (Ω : Set Plane) :=
  (dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν y).gradient

/-- `dirichletCorrectorGrad` vanishes in the zero direction. -/
@[simp] theorem dirichletCorrectorGrad_zero_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (y x : Plane) :
    dirichletCorrectorGrad Ω hΩ δ hδ 0 y x = 0 := by
  have hfun : dirichletCorrector Ω hΩ δ hδ 0 y = Function.const Plane (0 : ℝ) := by
    ext z; exact dirichletCorrector_zero_dir Ω hΩ δ hδ y z
  rw [dirichletCorrectorGrad_def, hfun, gradient_const]

/-- `dirichletCorrectorGrad` is additive in `ν` at every point `x ∈ Ω`. -/
theorem dirichletCorrectorGrad_add_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν₁ ν₂ y : Plane)
    {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ (ν₁ + ν₂) y x =
      dirichletCorrectorGrad Ω hΩ δ hδ ν₁ y x + dirichletCorrectorGrad Ω hΩ δ hδ ν₂ y x := by
  have hd₁ : DifferentiableAt ℝ (dirichletCorrector Ω hΩ δ hδ ν₁ y) x :=
    ((dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν₁ y) x hx).1.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ (dirichletCorrector Ω hΩ δ hδ ν₂ y) x :=
    ((dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν₂ y) x hx).1.differentiableAt (by norm_num)
  have hfun : dirichletCorrector Ω hΩ δ hδ (ν₁ + ν₂) y =
      dirichletCorrector Ω hΩ δ hδ ν₁ y + dirichletCorrector Ω hΩ δ hδ ν₂ y := by
    ext z; exact dirichletCorrector_add_dir Ω hΩ δ hδ ν₁ ν₂ y z
  rw [dirichletCorrectorGrad_def, dirichletCorrectorGrad_def, dirichletCorrectorGrad_def, hfun,
    gradient_add hd₁ hd₂]

/-- `dirichletCorrectorGrad` is homogeneous in `ν` at every point `x`. -/
theorem dirichletCorrectorGrad_smul_dir (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (ν y x : Plane) :
    dirichletCorrectorGrad Ω hΩ δ hδ (c • ν) y x =
      c • dirichletCorrectorGrad Ω hΩ δ hδ ν y x := by
  have hfun : dirichletCorrector Ω hΩ δ hδ (c • ν) y =
      c • dirichletCorrector Ω hΩ δ hδ ν y := by
    ext z; exact dirichletCorrector_smul_dir Ω hΩ δ hδ c ν y z
  rw [dirichletCorrectorGrad_def, dirichletCorrectorGrad_def, hfun, gradient_const_smul,
    RCLike.conj_to_real]

/-- Basis decomposition of `dirichletCorrectorGrad` at every point `x ∈ Ω`. -/
theorem dirichletCorrectorGrad_eq_decomp (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane)
    {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ ν y x =
      (ν 0) • dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x +
        (ν 1) • dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x := by
  conv_lhs => rw [plane_eq_decomp ν]
  rw [dirichletCorrectorGrad_add_dir Ω hΩ δ hδ _ _ y hx,
    dirichletCorrectorGrad_smul_dir, dirichletCorrectorGrad_smul_dir]

/-- `W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ ν y)` agrees a.e. on `Ω` with
`dirichletCorrector Ω hΩ δ hδ ν y`. -/
theorem dirichletCorrector_ae_eq (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ ν y) : Plane → ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] dirichletCorrector Ω hΩ δ hδ ν y := by
  rw [dirichletCorrectorW1p_eq_decomp Ω hΩ δ hδ ν y]
  filter_upwards [W1p.value_add_ae ((ν 0) • dirichletCorrectorW1p Ω hΩ δ hδ e₁ y)
      ((ν 1) • dirichletCorrectorW1p Ω hΩ δ hδ e₂ y),
    W1p.value_smul_ae (ν 0) (dirichletCorrectorW1p Ω hΩ δ hδ e₁ y),
    W1p.value_smul_ae (ν 1) (dirichletCorrectorW1p Ω hΩ δ hδ e₂ y),
    dirichletCorrectorComp_ae_eq Ω hΩ δ hδ 0 y,
    dirichletCorrectorComp_ae_eq Ω hΩ δ hδ 1 y] with x hadd hs0 hs1 hc0 hc1
  rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    show e₁ = EuclideanSpace.single 0 1 from rfl, show e₂ = EuclideanSpace.single 1 1 from rfl,
    hc0, hc1, dirichletCorrector_eq_decomp, dirichletCorrector_e₁, dirichletCorrector_e₂]

/-- `W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y)` agrees a.e. on `Ω` with
`dirichletCorrectorGrad Ω hΩ δ hδ ν y`. -/
theorem dirichletCorrectorGrad_ae_eq (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y) : Plane → Plane)
      =ᵐ[volume.restrict (Ω : Set Plane)] dirichletCorrectorGrad Ω hΩ δ hδ ν y := by
  have hw1 : HasWeakFDerivOn volume Ω (dirichletCorrector Ω hΩ δ hδ ν y)
      (fun x ↦ innerSL ℝ (dirichletCorrectorGrad Ω hΩ δ hδ ν y x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn
      ((dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν y).contDiffOn.of_le (by norm_num))
  have hw2 : HasWeakFDerivOn volume Ω (dirichletCorrector Ω hΩ δ hδ ν y)
      (fun x ↦ innerSL ℝ (W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y) x)) :=
    (W1p.hasWeakFDerivOn (dirichletCorrectorW1p Ω hΩ δ hδ ν y)).congr_ae
      (dirichletCorrector_ae_eq Ω hΩ δ hδ ν y)
  exact (hw2.ae_eq hw1).mono fun _ hx ↦ innerSL_inj.mp hx

/-- Almost-everywhere gradient decomposition of `displacementUpdate (pureDirichlet hΩ) y ν δ` on
`Ω`: `∇w_{ν,y}(x) = ∇v_ν(x - y) + ∇(ν · V_y)(x)`. -/
theorem displacementUpdate_pureDirichlet_gradient_ae_eq (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) : Plane → Plane)
      =ᵐ[volume.restrict (Ω : Set Plane)]
      fun x ↦ eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x := by
  have hsum : displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ =
      eshelbyDispW1p Ω hΩ δ hδ ν y + dirichletCorrectorW1p Ω hΩ δ hδ ν y := by
    rw [dirichletCorrectorW1p_def]; abel
  rw [hsum, W1p.gradient_add]
  filter_upwards [Lp.coeFn_add (W1p.gradient (eshelbyDispW1p Ω hΩ δ hδ ν y))
      (W1p.gradient (dirichletCorrectorW1p Ω hΩ δ hδ ν y)),
    eshelbyDispW1p_gradient_ae Ω hΩ δ hδ ν y,
    dirichletCorrectorGrad_ae_eq Ω hΩ δ hδ ν y] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

/-- Inside the plastic ball `ball y δ` (`y ∈ Ω_δ`), the harmonic gradient representative of
`displacementUpdate (pureDirichlet hΩ) y ν δ` decomposes as `(1 / 2) • ν + ∇(ν · V_y)(x)`. -/
theorem harmonicUpdateGrad_pureDirichlet_eq {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) {ν y : Plane}
    (hy : y ∈ omegaDelta Ω δ) {x : Plane} (hx : x ∈ ball y δ) :
    harmonicUpdateGrad (DirichletSubspace.pureDirichlet hΩ) y ν δ hy x =
      (1 / 2 : ℝ) • ν + dirichletCorrectorGrad Ω hΩ δ hδ ν y x := by
  have hball : ball y δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy
  have hae : harmonicUpdateGrad (DirichletSubspace.pureDirichlet hΩ) y ν δ hy
      =ᵐ[volume.restrict (ball y δ)]
      fun z ↦ (1 / 2 : ℝ) • ν + dirichletCorrectorGrad Ω hΩ δ hδ ν y z := by
    filter_upwards [harmonicUpdateGrad_ae_eq (DirichletSubspace.pureDirichlet hΩ) y ν δ hy,
      ae_restrict_of_ae_restrict_of_subset hball
        (displacementUpdate_pureDirichlet_gradient_ae_eq Ω hΩ δ hδ ν y),
      ae_restrict_mem measurableSet_ball] with z h1 h2 hz
    rw [← h1, h2, eshelbyGrad_ball (by simpa [mem_ball, dist_eq_norm] using hz)]
  have hcont₁ :=
    (harmonicUpdateGrad_harmonicOnNhd (DirichletSubspace.pureDirichlet hΩ) y ν δ hy).continuousOn
  have hcont₂ : ContinuousOn (fun z ↦ (1 / 2 : ℝ) • ν + dirichletCorrectorGrad Ω hΩ δ hδ ν y z)
      (ball y δ) :=
    continuousOn_const.add
      ((dirichletCorrectorGrad_harmonicOnNhd Ω hΩ δ hδ ν y).continuousOn.mono hball)
  exact Measure.eqOn_of_ae_eq hae hcont₁ hcont₂
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx

private lemma ball_subset_compl_closedBall_of_disjoint {y' y : Plane} {δ : ℝ}
    (hdisj : Disjoint (ball y' δ) (ball y δ)) :
    ball y' δ ⊆ (closedBall y δ)ᶜ := by
  have hsep : 2 * δ ≤ dist y' y := by
    by_contra hlt; push Not at hlt
    let m : Plane := (1 / 2 : ℝ) • (y' + y)
    have hm1 : m ∈ ball y' δ := by
      rw [mem_ball, dist_eq_norm,
        show m - y' = (1 / 2 : ℝ) • (y - y') by dsimp only [m]; module,
        norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
      linarith
    have hm2 : m ∈ ball y δ := by
      rw [mem_ball, dist_eq_norm,
        show m - y = (1 / 2 : ℝ) • (y' - y) by dsimp only [m]; module,
        norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj hm1 hm2
  intro z hz
  rw [mem_compl_iff, mem_closedBall, not_le]
  have htri := dist_triangle y' z y
  rw [dist_comm y' z] at htri
  linarith [mem_ball.mp hz]

private lemma harmonicOnNhd_eshelbyGrad_compl_closedBall {δ : ℝ} (hδ : 0 ≤ δ) (ν : Plane) :
    HarmonicOnNhd (eshelbyGrad δ ν) (closedBall (0 : Plane) δ)ᶜ := by
  intro z hz
  have hev : eshelbyGrad δ ν =ᶠ[𝓝 z] ∇ (eshelbyDisp δ ν) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    apply (InnerProductSpace.toDual ℝ Plane).injective
    rw [toDual_gradient, (hasFDerivAt_eshelbyDisp_compl_closedBall hδ ν hw).fderiv]; rfl
  exact (harmonicAt_congr_nhds hev).mpr
    ((harmonicOnNhd_eshelbyDisp_compl_closedBall hδ ν).gradient z hz)

/-- On any ball `ball y' δ ⊆ Ω` disjoint from `ball y δ`, the field
`x ↦ eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x` is harmonic. -/
theorem harmonicOnNhd_eshelbyGrad_add_dirichletCorrectorGrad_of_disjoint {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) (ν : Plane) {y y' : Plane}
    (hdisj : Disjoint (ball y' δ) (ball y δ)) (hsub : ball y' δ ⊆ (Ω : Set Plane)) :
    HarmonicOnNhd (fun x ↦ eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x)
      (ball y' δ) := by
  have hcompl := ball_subset_compl_closedBall_of_disjoint hdisj
  have h1 : HarmonicOnNhd (fun x ↦ eshelbyGrad δ ν (x - y)) (ball y' δ) := by
    intro x hx
    rw [show (fun z ↦ eshelbyGrad δ ν (z - y)) = fun z ↦ eshelbyGrad δ ν (z + -y) by
        ext z; rw [sub_eq_add_neg], harmonicAt_comp_add_right_iff]
    have hx' := hcompl hx
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm] at hx'
    exact harmonicOnNhd_eshelbyGrad_compl_closedBall hδ.le ν (x + -y)
      (by simpa [mem_compl_iff, mem_closedBall_zero_iff, sub_eq_add_neg] using hx')
  exact h1.add ((dirichletCorrectorGrad_harmonicOnNhd Ω hΩ δ hδ ν y).mono hsub)

/-- On any ball `ball y' δ ⊆ Ω` disjoint from `ball y δ`, any continuous (in particular harmonic)
representative `H` of `∇w_{ν,y}` on `ball y' δ` satisfies
`H x = eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x` for all `x ∈ ball y' δ`.
-/
theorem gradient_displacementUpdate_pureDirichlet_eq_of_disjoint {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) {ν y y' : Plane}
    (hdisj : Disjoint (ball y' δ) (ball y δ)) (hsub : ball y' δ ⊆ (Ω : Set Plane))
    {H : Plane → Plane} (hH_cont : ContinuousOn H (ball y' δ))
    (hH_ae : (W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) :
        Plane → Plane) =ᵐ[volume.restrict (ball y' δ)] H)
    {x : Plane} (hx : x ∈ ball y' δ) :
    H x = eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x := by
  have hae : H =ᵐ[volume.restrict (ball y' δ)]
      fun z ↦ eshelbyGrad δ ν (z - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y z :=
    hH_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset hsub
      (displacementUpdate_pureDirichlet_gradient_ae_eq Ω hΩ δ hδ ν y))
  have hcont₂ :=
    (harmonicOnNhd_eshelbyGrad_add_dirichletCorrectorGrad_of_disjoint hΩ hδ ν hdisj
      hsub).continuousOn
  exact Measure.eqOn_of_ae_eq hae hH_cont hcont₂
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx

end DirichletCorrector

/-! ### 3. Reduced energy `\eqref{eq:Iform}` and Lemma 6.1 -/

section Lemma61

/-- Every interior point of a bounded open set `Ω ⊂ ℝ²` has strictly positive distance to `∂Ω`. -/
theorem infDist_frontier_pos {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    0 < Metric.infDist x (frontier (Ω : Set Plane)) := by
  have hne_univ : (Ω : Set Plane) ≠ univ := by
    intro huniv
    obtain ⟨R, hR⟩ := (huniv ▸ hΩ).subset_ball (0 : Plane)
    have hz : ((|R| + 1) • e₁) ∈ ball (0 : Plane) R := hR (mem_univ _)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), norm_e₁, mul_one] at hz
    linarith [le_abs_self R]
  have hfr_ne : (frontier (Ω : Set Plane)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, hne_univ⟩
  have hx_not_cl : x ∉ closure (frontier (Ω : Set Plane)) := by
    rw [isClosed_frontier.closure_eq]
    exact fun h ↦ h.2 (Ω.isOpen.interior_eq.symm ▸ hx)
  exact (Metric.infDist_pos_iff_notMem_closure hfr_ne).mp hx_not_cl

/-- Reduced-energy representation for pure Dirichlet boundary conditions: for `0 < δ`, `‖ν‖ = 1`,
and `y ∈ Ω_δ`, `𝒥₀(1_{B_δ(y)} ν) = (μ / 4) |B_δ(0)| - (μ / 2) |B_δ(0)| ⟪∇(ν · V_y)(y), ν⟫`. -/
theorem antiPlaneJ0_pureDirichlet_eq {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) {ν y : Plane}
    (hν : ‖ν‖ = 1) (hy : y ∈ omegaDelta Ω δ) :
    antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ (ballPlasticIncrement y ν 1 δ) =
      (μ / 4) * volume.real (ball (0 : Plane) δ) -
        (μ / 2) * volume.real (ball (0 : Plane) δ) *
          ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν y y, ν⟫_ℝ := by
  rw [antiPlaneJ0_ballPlasticIncrement_eq (DirichletSubspace.pureDirichlet hΩ) μ hδ
      (mem_sphere_zero_iff_norm.mpr hν) hy,
    harmonicUpdateGrad_pureDirichlet_eq hΩ hδ hy (mem_ball_self hδ),
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
    real_inner_comm ν, ← Measure.real_def]
  ring

/-- Interior gradient bound for the Dirichlet harmonic corrector: for a bounded open domain
`Ω ⊂ ℝ²`, `0 < δ`, `y ∈ Ω`, unit `ξ ∈ S¹`, and `x ∈ Ω`,
`‖∇(ξ · V_y)(x)‖ ≤ δ² / (dist(x, ∂Ω) dist(y, ∂Ω))`. -/
theorem norm_dirichletCorrectorGrad_le {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) {y : Plane}
    (hy : y ∈ (Ω : Set Plane)) {ξ : Plane} (hξ : ‖ξ‖ = 1) {x : Plane}
    (hx : x ∈ (Ω : Set Plane)) :
    ‖dirichletCorrectorGrad Ω hΩ δ hδ ξ y x‖ ≤
      δ ^ 2 / (Metric.infDist x (frontier (Ω : Set Plane)) *
        Metric.infDist y (frontier (Ω : Set Plane))) := by
  have hdy : 0 < Metric.infDist y (frontier (Ω : Set Plane)) := infDist_frontier_pos hΩ hy
  have hdx : 0 < Metric.infDist x (frontier (Ω : Set Plane)) := infDist_frontier_pos hΩ hx
  let M : ℝ := δ ^ 2 / (2 * Metric.infDist y (frontier (Ω : Set Plane)))
  let g : Plane → ℝ := fun z ↦ -eshelbyDisp δ ξ (z - y)
  have hg_cont : ContinuousOn g (closure (Ω : Set Plane)) :=
    ((continuous_eshelbyDisp hδ.le ξ).comp (continuous_id.sub continuous_const)).neg.continuousOn
  have hug : (W1p.value (-eshelbyDispW1p Ω hΩ δ hδ ξ y) : Plane → ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] g := by
    filter_upwards [W1p.value_neg_ae (eshelbyDispW1p Ω hΩ δ hδ ξ y),
      eshelbyDispW1p_value_ae Ω hΩ δ hδ ξ y] with z h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hgM : ∀ z ∈ frontier (Ω : Set Plane), |g z| ≤ M := fun z hz ↦ by
    have hz_not : z ∉ (Ω : Set Plane) := by simpa [Ω.isOpen.interior_eq] using hz.2
    have hzy : z - y ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hz_not (heq ▸ hy))
    have hdist : Metric.infDist y (frontier (Ω : Set Plane)) ≤ ‖z - y‖ := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hz
    dsimp only [g, M]; rw [abs_neg, eshelbyDisp_def]
    calc |⟪ξ, eshelbyVec δ (z - y)⟫_ℝ|
        ≤ ‖ξ‖ * ‖eshelbyVec δ (z - y)‖ := abs_real_inner_le_norm _ _
      _ = ‖eshelbyVec δ (z - y)‖ := by rw [hξ, one_mul]
      _ ≤ δ ^ 2 / (2 * ‖z - y‖) := norm_eshelbyVec_le hδ hzy
      _ ≤ δ ^ 2 / (2 * Metric.infDist y (frontier (Ω : Set Plane))) := by gcongr
  have hgrad := harmonicRep_norm_gradient_le_of_sub_mem_w1p0 hΩ hg_cont hug
    (dirichletCorrectorW1p_add_mem_w1p0 Ω hΩ δ hδ ξ y)
    (dirichletCorrectorW1p_weaklyHarmonic Ω hΩ δ hδ ξ y) (by positivity) hgM
    (dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ξ y)
    (dirichletCorrector_ae_eq Ω hΩ δ hδ ξ y) x hx
  refine hgrad.trans_eq ?_
  dsimp only [M]; field_simp [hdx.ne', hdy.ne']

/-- Inner-product form of the Dirichlet harmonic corrector gradient bound: for unit `ξ, η ∈ S¹`
and `x, y ∈ Ω`, `|⟪∇(ξ · V_y)(x), η⟫| ≤ δ² / (dist(x, ∂Ω) dist(y, ∂Ω))`. -/
theorem abs_inner_dirichletCorrectorGrad_le {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) {y : Plane}
    (hy : y ∈ (Ω : Set Plane)) {ξ η : Plane} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) {x : Plane}
    (hx : x ∈ (Ω : Set Plane)) :
    |⟪dirichletCorrectorGrad Ω hΩ δ hδ ξ y x, η⟫_ℝ| ≤
      δ ^ 2 / (Metric.infDist x (frontier (Ω : Set Plane)) *
        Metric.infDist y (frontier (Ω : Set Plane))) :=
  (abs_real_inner_le_norm _ _).trans <| by
    rw [hη, mul_one]; exact norm_dirichletCorrectorGrad_le hΩ hδ hy hξ hx

/-- Whole-space zero-extension lower bound on the pure-Dirichlet reduced energy:
`(μ / 4) |B_δ(0)| ≤ 𝒥₀(1_{B_δ(y)} ν)` for `0 ≤ μ`, `0 < δ`, `‖ν‖ = 1`, and `y ∈ Ω_δ`. -/
theorem antiPlaneJ0_pureDirichlet_ge {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ)
    {ν y : Plane} (hν : ‖ν‖ = 1) (hy : y ∈ omegaDelta Ω δ) :
    (μ / 4) * volume.real (ball (0 : Plane) δ) ≤
      antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ (ballPlasticIncrement y ν 1 δ) := by
  have hball : ball y δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy
  let w : W1p volume Ω 2 := displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ
  have hw_mem : w ∈ w1p0Submodule volume Ω 2 :=
    (mem_pureDirichlet_iff hΩ).mp
      (displacementUpdate_mem (DirichletSubspace.pureDirichlet hΩ) y ν δ)
  let W : W1p volume (⊤ : Opens Plane) 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨w, hw_mem⟩ : W1p volume ⊤ 2)
  have hW_mem : W ∈ w1p0Submodule volume (⊤ : Opens Plane) 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨w, hw_mem⟩).2
  let qFun : Plane → Plane := (ball y δ).indicator (fun _ ↦ ν)
  let eFun : Plane → Plane := fun x ↦ eshelbyGrad δ ν (x - y) - qFun x
  obtain ⟨he_memLp, he_int⟩ := memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq hδ y hν
  have he_top : MemLp eFun 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using he_memLp
  let eLp : Lp Plane 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := he_top.toLp eFun
  have he_ae : (eLp : Plane → Plane) =ᵐ[volume] eFun := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using he_top.coeFn_toLp
  let qTop : Lp Plane 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) :=
    indicatorConstLp 2 (s := ball y δ) measurableSet_ball
      (((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne) ν
  have hqTop_ae : (qTop : Plane → Plane) =ᵐ[volume] qFun := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (indicatorConstLp_coeFn (μ := volume.restrict ((⊤ : Opens Plane) : Set Plane))
        (p := 2) (s := ball y δ) (hs := measurableSet_ball)
        (hμs := ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne) (c := ν))
  let vLp : Lp Plane 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := eLp + qTop
  have hW_grad_ae : (W1p.gradient W : Plane → Plane) =ᵐ[volume]
      (Ω : Set Plane).indicator (W1p.gradient w : Plane → Plane) := by
    change (W1p.gradient (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨w, hw_mem⟩ :
        W1p volume (⊤ : Opens Plane) 2) : Plane → Plane) =ᵐ[volume] _
    rw [W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.gradient w)
  have hnorm_eq : ‖W1p.gradient w - ballPlasticIncrement y ν 1 δ‖ ^ 2 =
      ‖W1p.gradient W - qTop‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hlhs : (fun x ↦ ⟪(W1p.gradient w - ballPlasticIncrement y ν 1 δ : AntiPlanePlasticity Ω) x,
          (W1p.gradient w - ballPlasticIncrement y ν 1 δ : AntiPlanePlasticity Ω) x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set Plane)]
        fun x ↦ ⟪W1p.gradient w x - qFun x, W1p.gradient w x - qFun x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient w) (ballPlasticIncrement y ν 1 δ),
        ballPlasticIncrement_coeFn (Ω := Ω) y ν 1 δ] with x h1 h2
      rw [h1, Pi.sub_apply, h2, one_smul]
    have hrhs : (fun x ↦ ⟪(W1p.gradient W - qTop) x, (W1p.gradient W - qTop) x⟫_ℝ) =ᵐ[volume]
        (Ω : Set Plane).indicator
          (fun x ↦ ⟪W1p.gradient w x - qFun x, W1p.gradient w x - qFun x⟫_ℝ) := by
      have hsub_ae : ((W1p.gradient W - qTop : Lp Plane 2 _) : Plane → Plane) =ᵐ[volume]
          (W1p.gradient W : Plane → Plane) - (qTop : Plane → Plane) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub (W1p.gradient W) qTop
      filter_upwards [hsub_ae, hW_grad_ae, hqTop_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      by_cases hxΩ : x ∈ (Ω : Set Plane)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
        simp [qFun, indicator_of_notMem (fun hb ↦ hxΩ (hball hb))]
    rw [integral_congr_ae hlhs, integral_congr_ae hrhs, integral_indicator Ω.isOpen.measurableSet]
  have hinner_W_e : ⟪W1p.gradient W, eLp⟫_ℝ = 0 := by
    let Φ : W1p volume (⊤ : Opens Plane) 2 →L[ℝ] ℝ := (innerSL ℝ eLp).comp W1p.gradientL
    have hΦ_apply : ∀ u : W1p volume (⊤ : Opens Plane) 2, Φ u = ⟪eLp, W1p.gradient u⟫_ℝ :=
      fun u ↦ by rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply]; rfl
    have htest : ∀ φ : 𝓓((⊤ : Opens Plane), ℝ),
        W1p.ofTestFunctionₗ volume (⊤ : Opens Plane) 2 φ ∈ Φ.ker := by
      intro φ
      rw [LinearMap.mem_ker]
      change Φ (W1p.ofTestFunctionₗ volume (⊤ : Opens Plane) 2 φ) = 0
      rw [hΦ_apply, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      have hae : (fun x ↦ ⟪eLp x,
            W1p.gradient (W1p.ofTestFunctionₗ volume (⊤ : Opens Plane) 2 φ) x⟫_ℝ) =ᵐ[volume]
          fun x ↦ ⟪eFun x, ∇ (φ : Plane → ℝ) x⟫_ℝ := by
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ, he_ae] with
          x h1 h2
        rw [h1, h2]
      rw [integral_congr_ae hae]
      exact integral_inner_eshelbyGrad_sub_indicator_gradient_shift_eq_zero hδ y ν φ
    have hcl : (w1p0Submodule volume (⊤ : Opens Plane) 2 : Set _) ⊆
        (Φ.ker : Set (W1p volume (⊤ : Opens Plane) 2)) := by
      rw [coe_w1p0Submodule]
      exact Φ.isClosed_ker.closure_subset_iff.mpr (by rintro _ ⟨φ, rfl⟩; exact htest φ)
    have hker : Φ W = 0 := hcl hW_mem
    rw [hΦ_apply] at hker
    exact (real_inner_comm _ _).trans hker
  have hnorm_e_sq : ‖eLp‖ ^ 2 = (1 / 2 : ℝ) * volume.real (ball (0 : Plane) δ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hae : (fun x ↦ ⟪eLp x, eLp x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ‖eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 :=
      he_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hae, he_int, Measure.real_def]
  have hinner_q_e : ⟪qTop, eLp⟫_ℝ = -((1 / 2 : ℝ) * volume.real (ball (0 : Plane) δ)) := by
    rw [L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
    have hae : (fun x ↦ ⟪eLp x, qTop x⟫_ℝ) =ᵐ[volume]
        (ball y δ).indicator (fun _ ↦ -(1 / 2 : ℝ)) := by
      filter_upwards [he_ae, hqTop_ae] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ ball y δ
      · rw [indicator_of_mem hx]
        dsimp only [eFun, qFun]
        rw [eshelbyGrad_ball (by simpa [mem_ball, dist_eq_norm] using hx), indicator_of_mem hx,
          show (1 / 2 : ℝ) • ν - ν = (-(1 / 2 : ℝ)) • ν by module,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      · simp [qFun, indicator_of_notMem hx]
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _),
      integral_congr_ae hae, integral_indicator measurableSet_ball, setIntegral_const,
      smul_eq_mul, Measure.real_def, Measure.addHaar_ball_center volume y δ, ← Measure.real_def]
    ring
  have hinner_v_e : ⟪vLp, eLp⟫_ℝ = 0 := by
    rw [show vLp = eLp + qTop from rfl, inner_add_left, real_inner_self_eq_norm_sq, hnorm_e_sq,
      hinner_q_e, add_neg_cancel]
  have hsq_ge : (1 / 2 : ℝ) * volume.real (ball (0 : Plane) δ) ≤
      ‖W1p.gradient w - ballPlasticIncrement y ν 1 δ‖ ^ 2 := by
    rw [hnorm_eq,
      show W1p.gradient W - qTop = (W1p.gradient W - vLp) + eLp by dsimp only [vLp]; abel,
      norm_add_sq_real, inner_sub_left, hinner_W_e, hinner_v_e, sub_self, mul_zero, add_zero,
      hnorm_e_sq]
    linarith [sq_nonneg ‖W1p.gradient W - vLp‖]
  rw [antiPlaneJ0_def, ← displacementUpdate_def]
  change (μ / 4) * volume.real (ball (0 : Plane) δ) ≤
    (μ / 2) * ‖W1p.gradient w - ballPlasticIncrement y ν 1 δ‖ ^ 2
  nlinarith

/-- Two-sided bound on the reduced energy `𝒥₀(1_{B_δ(y)} ν)` for pure Dirichlet boundary
conditions on a bounded open planar domain `Ω`. -/
theorem antiPlaneJ0_pureDirichlet_bounds {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ)
    {ν y : Plane} (hν : ‖ν‖ = 1) (hy : y ∈ omegaDelta Ω δ) :
    (μ / 4) * volume.real (ball (0 : Plane) δ) ≤
        antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ (ballPlasticIncrement y ν 1 δ) ∧
      antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ (ballPlasticIncrement y ν 1 δ) ≤
        (μ / 4) * volume.real (ball (0 : Plane) δ) +
          (μ * δ ^ 2 / (2 * Metric.infDist y (frontier (Ω : Set Plane)) ^ 2)) *
            volume.real (ball (0 : Plane) δ) := by
  refine ⟨antiPlaneJ0_pureDirichlet_ge hΩ hμ hδ hν hy, ?_⟩
  rw [antiPlaneJ0_pureDirichlet_eq hΩ μ hδ hν hy]
  have hcorr := abs_inner_dirichletCorrectorGrad_le hΩ hδ hy.1 hν hν hy.1
  rw [← sq] at hcorr
  have hneg : -⟪dirichletCorrectorGrad Ω hΩ δ hδ ν y y, ν⟫_ℝ ≤
      δ ^ 2 / Metric.infDist y (frontier (Ω : Set Plane)) ^ 2 :=
    (neg_le_abs _).trans hcorr
  have hvol_nn : 0 ≤ volume.real (ball (0 : Plane) δ) := measureReal_nonneg
  have hmul := mul_le_mul_of_nonneg_left hneg
    (show 0 ≤ (μ / 2) * volume.real (ball (0 : Plane) δ) by positivity)
  have halg : (μ / 2) * volume.real (ball (0 : Plane) δ) *
      (δ ^ 2 / Metric.infDist y (frontier (Ω : Set Plane)) ^ 2) =
      (μ * δ ^ 2 / (2 * Metric.infDist y (frontier (Ω : Set Plane)) ^ 2)) *
        volume.real (ball (0 : Plane) δ) := by ring
  linarith

end Lemma61

/-! ### 4. Orthogonal isometry equivariance and `reflX₂`-diagonalization -/

section Symmetry

/-- `eshelbyVec` is equivariant under any linear isometry `R : Plane ≃ₗᵢ[ℝ] Plane`. -/
theorem eshelbyVec_map_isometry (R : Plane ≃ₗᵢ[ℝ] Plane) (δ : ℝ) (z : Plane) :
    eshelbyVec δ (R z) = R (eshelbyVec δ z) := by
  simp only [eshelbyVec_def, R.norm_map]; split_ifs <;> simp

/-- `eshelbyDisp` is invariant under simultaneous linear isometries of direction and position. -/
theorem eshelbyDisp_map_isometry (R : Plane ≃ₗᵢ[ℝ] Plane) (δ : ℝ) (ν z : Plane) :
    eshelbyDisp δ (R ν) (R z) = eshelbyDisp δ ν z := by
  rw [eshelbyDisp_def, eshelbyDisp_def, eshelbyVec_map_isometry, R.inner_map_map]

/-- `eshelbyGrad` is equivariant under any linear isometry `R : Plane ≃ₗᵢ[ℝ] Plane`. -/
theorem eshelbyGrad_map_isometry (R : Plane ≃ₗᵢ[ℝ] Plane) (δ : ℝ) (ν z : Plane) :
    eshelbyGrad δ (R ν) (R z) = R (eshelbyGrad δ ν z) := by
  simp only [eshelbyGrad_def, R.norm_map, R.inner_map_map]; split_ifs <;> simp [map_sub, map_smul]

/-- `eshelbyDispW1p` transforms covariantly under any domain-preserving linear isometry `R`. -/
theorem eshelbyDispW1p_comp_isometry {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    W1p.compAffineIsometryEquivL R.toAffineIsometryEquiv hR (eshelbyDispW1p Ω hΩ δ hδ ν y) =
      eshelbyDispW1p Ω hΩ δ hδ (R.symm ν) (R.symm y) := by
  apply W1p.ext_value; apply Lp.ext
  have hpull := (measurePreserving_restrict_of_preimage R hR).quasiMeasurePreserving.ae
    (eshelbyDispW1p_value_ae Ω hΩ δ hδ ν y)
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae R.toAffineIsometryEquiv hR
      (eshelbyDispW1p Ω hΩ δ hδ ν y),
    hpull, eshelbyDispW1p_value_ae Ω hΩ δ hδ (R.symm ν) (R.symm y)] with x h1 h2 h3
  rw [h1]
  change W1p.value (eshelbyDispW1p Ω hΩ δ hδ ν y) (R x) =
    W1p.value (eshelbyDispW1p Ω hΩ δ hδ (R.symm ν) (R.symm y)) x
  rw [h2, h3, show R x - y = R (x - R.symm y) by rw [map_sub, R.apply_symm_apply]]
  conv_lhs => rw [← R.apply_symm_apply ν]
  exact eshelbyDisp_map_isometry R δ (R.symm ν) (x - R.symm y)

/-- Equivariance of the pure-Dirichlet displacement update under any domain-preserving linear
isometry `R : Plane ≃ₗᵢ[ℝ] Plane`. -/
theorem displacementUpdate_comp_isometry {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane))
    (y ν : Plane) (δ : ℝ) :
    W1p.compAffineIsometryEquivL R.toAffineIsometryEquiv hR
        (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) =
      displacementUpdate (DirichletSubspace.pureDirichlet hΩ) (R.symm y) (R.symm ν) δ := by
  let w := displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ
  let u := W1p.compAffineIsometryEquivL R.toAffineIsometryEquiv hR w
  have hR' : (Ω : Set Plane) = R.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane) := by
    ext x; simpa using (Set.ext_iff.mp hR (R.symm x)).symm
  rw [eq_displacementUpdate_iff]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · exact (mem_pureDirichlet_iff hΩ).mpr
      ((W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff R.toAffineIsometryEquiv hR).mpr
        ((mem_pureDirichlet_iff hΩ).mp
          (displacementUpdate_mem (DirichletSubspace.pureDirichlet hΩ) y ν δ)))
  · let v' := W1p.compAffineIsometryEquivL R.symm.toAffineIsometryEquiv hR' v
    have hv' : v' ∈ (DirichletSubspace.pureDirichlet hΩ).sub :=
      (mem_pureDirichlet_iff hΩ).mpr
        ((W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff R.symm.toAffineIsometryEquiv hR').mpr
          ((mem_pureDirichlet_iff hΩ).mp hv))
    let q : AntiPlanePlasticity Ω := ballPlasticIncrement y ν 1 δ
    let qR : AntiPlanePlasticity Ω := ballPlasticIncrement (R.symm y) (R.symm ν) 1 δ
    have hweak := displacementUpdate_weak (DirichletSubspace.pureDirichlet hΩ) y ν δ v' hv'
    have hqmp := (measurePreserving_restrict_of_preimage R hR).quasiMeasurePreserving
    have hae : (fun x ↦ ⟪(W1p.gradient u - qR : AntiPlanePlasticity Ω) x,
          W1p.gradient v x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set Plane)]
        fun x ↦ ⟪(W1p.gradient w - q : AntiPlanePlasticity Ω) (R x),
          W1p.gradient v' (R x)⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient u) qR,
        W1p.gradient_compAffineIsometryEquivL_ae R.toAffineIsometryEquiv hR w,
        ballPlasticIncrement_coeFn (Ω := Ω) (R.symm y) (R.symm ν) 1 δ,
        hqmp.ae (W1p.gradient_compAffineIsometryEquivL_ae R.symm.toAffineIsometryEquiv hR' v),
        hqmp.ae (ballPlasticIncrement_coeFn (Ω := Ω) y ν 1 δ),
        hqmp.ae (Lp.coeFn_sub (W1p.gradient w) q)] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2]
      change ⟪R.symm (W1p.gradient w (R x)) - qR x, W1p.gradient v x⟫_ℝ = _
      rw [h3, one_smul]
      have hgrad_v' : W1p.gradient v' (R x) = R (W1p.gradient v x) := by simpa [v'] using h4
      have hmem : R x ∈ ball y δ ↔ x ∈ ball (R.symm y) δ := by
        rw [mem_ball, mem_ball, ← R.dist_map x (R.symm y), R.apply_symm_apply]
      have hind : (ball (R.symm y) δ).indicator (fun _ ↦ R.symm ν) x =
          R.symm ((ball y δ).indicator (fun _ ↦ ν) (R x)) := by
        by_cases hx : x ∈ ball (R.symm y) δ
        · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx), map_zero]
      rw [hind, ← map_sub, ← R.inner_map_map, R.apply_symm_apply, ← hgrad_v', h6, Pi.sub_apply,
        show q (R x) = (ball y δ).indicator (fun _ ↦ (1 : ℝ) • ν) (R x) from h5, one_smul]
    change ⟪W1p.gradient u - qR, W1p.gradient v⟫_ℝ = 0
    rw [L2.inner_def] at hweak
    rw [L2.inner_def, integral_congr_ae hae]
    have hpre : ∫ x in (Ω : Set Plane),
        ⟪(W1p.gradient w - q : AntiPlanePlasticity Ω) (R x), W1p.gradient v' (R x)⟫_ℝ =
        ∫ z in (Ω : Set Plane),
          ⟪(W1p.gradient w - q : AntiPlanePlasticity Ω) z, W1p.gradient v' z⟫_ℝ := by
      have heq := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
        (fun z ↦ ⟪(W1p.gradient w - q : AntiPlanePlasticity Ω) z, W1p.gradient v' z⟫_ℝ)
        (Ω : Set Plane)
      rw [show R ⁻¹' (Ω : Set Plane) = (Ω : Set Plane) from hR.symm] at heq
      exact heq
    exact hpre.trans hweak

/-- Equivariance of `dirichletCorrectorW1p` under any domain-preserving linear isometry `R`. -/
theorem dirichletCorrectorW1p_comp_isometry {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    W1p.compAffineIsometryEquivL R.toAffineIsometryEquiv hR
        (dirichletCorrectorW1p Ω hΩ δ hδ ν y) =
      dirichletCorrectorW1p Ω hΩ δ hδ (R.symm ν) (R.symm y) := by
  rw [dirichletCorrectorW1p_def, dirichletCorrectorW1p_def, map_sub,
    displacementUpdate_comp_isometry hΩ R hR y ν δ,
    eshelbyDispW1p_comp_isometry hΩ R hR δ hδ ν y]

/-- Pointwise equivariance of `dirichletCorrector` under any domain-preserving linear isometry `R`:
`dirichletCorrector Ω hΩ δ hδ ν y (R x) = dirichletCorrector Ω hΩ δ hδ (R.symm ν) (R.symm y) x`
for all `x ∈ Ω`. -/
theorem dirichletCorrector_comp_isometry {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrector Ω hΩ δ hδ ν y (R x) =
      dirichletCorrector Ω hΩ δ hδ (R.symm ν) (R.symm y) x := by
  have hpull := (measurePreserving_restrict_of_preimage R hR).quasiMeasurePreserving.ae
    (dirichletCorrector_ae_eq Ω hΩ δ hδ ν y)
  have hval := W1p.value_compAffineIsometryEquivL_ae R.toAffineIsometryEquiv hR
    (dirichletCorrectorW1p Ω hΩ δ hδ ν y)
  rw [dirichletCorrectorW1p_comp_isometry hΩ R hR δ hδ ν y] at hval
  have hae : (fun z ↦ dirichletCorrector Ω hΩ δ hδ ν y (R z))
      =ᵐ[volume.restrict (Ω : Set Plane)]
      dirichletCorrector Ω hΩ δ hδ (R.symm ν) (R.symm y) := by
    filter_upwards [hpull, hval, dirichletCorrector_ae_eq Ω hΩ δ hδ (R.symm ν) (R.symm y)] with
      z h1 h2 h3
    have h2' : W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ (R.symm ν) (R.symm y)) z =
        W1p.value (dirichletCorrectorW1p Ω hΩ δ hδ ν y) (R z) := h2
    rw [← h1, ← h2', h3]
  have hcont₁ := (dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν y).continuousOn.comp
    R.continuous.continuousOn (mapsTo_iff_subset_preimage.mpr hR.subset)
  have hcont₂ := (dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ (R.symm ν) (R.symm y)).continuousOn
  exact Measure.eqOn_of_ae_eq hae hcont₁ hcont₂
    (by rw [Ω.isOpen.interior_eq]; exact subset_closure) hx

/-- Gradient equivariance of `dirichletCorrectorGrad` under any domain-preserving linear isometry
`R`: `∇(ν · V_y)(R x) = R (∇((R⁻¹ ν) · V_{R⁻¹ y})(x))` for all `x ∈ Ω`. -/
theorem dirichletCorrectorGrad_comp_isometry {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : (Ω : Set Plane) = R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ ν y (R x) =
      R (dirichletCorrectorGrad Ω hΩ δ hδ (R.symm ν) (R.symm y) x) := by
  have hRx : R x ∈ (Ω : Set Plane) := show x ∈ R.toAffineIsometryEquiv ⁻¹' (Ω : Set Plane) from
    hR ▸ hx
  have hd_left : DifferentiableAt ℝ (dirichletCorrector Ω hΩ δ hδ ν y) (R x) :=
    ((dirichletCorrector_harmonicOnNhd Ω hΩ δ hδ ν y) (R x) hRx).1.differentiableAt (by norm_num)
  have hd_comp := hd_left.hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt
  have hev : (fun z ↦ dirichletCorrector Ω hΩ δ hδ ν y (R z)) =ᶠ[𝓝 x]
      dirichletCorrector Ω hΩ δ hδ (R.symm ν) (R.symm y) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with z hz
    exact dirichletCorrector_comp_isometry hΩ R hR δ hδ ν y hz
  have hfderiv_eq := (hd_comp.congr_of_eventuallyEq hev.symm).fderiv
  have hsymm_eq : R.symm (dirichletCorrectorGrad Ω hΩ δ hδ ν y (R x)) =
      dirichletCorrectorGrad Ω hΩ δ hδ (R.symm ν) (R.symm y) x := by
    apply ext_inner_right ℝ; intro v
    rw [← R.inner_map_map, R.apply_symm_apply, dirichletCorrectorGrad_def,
      dirichletCorrectorGrad_def, inner_gradient_left, inner_gradient_left, hfderiv_eq]; rfl
  rw [← hsymm_eq, R.apply_symm_apply]

/-- Reflection identity along the `x₁`-axis on a `reflX₂`-symmetric bounded domain `Ω`:
if `y 1 = 0` and `x 1 = 0` (`x ∈ Ω`), then
`∇(ν · V_y)(x) = reflX₂ (∇((reflX₂ ν) · V_y)(x))`. -/
theorem dirichletCorrectorGrad_reflX₂_symm {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    (ν : Plane) {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ ν y x =
      reflX₂ (dirichletCorrectorGrad Ω hΩ δ hδ (reflX₂ ν) y x) := by
  have hRy : reflX₂ y = y := by ext i; fin_cases i <;> simp [hy₁]
  have hRx : reflX₂ x = x := by ext i; fin_cases i <;> simp [hx₁]
  simpa only [reflX₂_symm, hRx, hRy] using
    dirichletCorrectorGrad_comp_isometry hΩ reflX₂ hΩ₂.symm δ hδ ν y hx

/-- Off-diagonal vanishing: on a `reflX₂`-symmetric bounded domain `Ω`, if `y 1 = 0`, `x 1 = 0`,
and `x ∈ Ω`, then `⟪∇(e₂ · V_y)(x), e₁⟫ = 0`. -/
theorem inner_dirichletCorrectorGrad_e₂_e₁_eq_zero {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₁⟫_ℝ = 0 := by
  have hsym := dirichletCorrectorGrad_reflX₂_symm hΩ hΩ₂ hδ e₂ hy₁ hx₁ hx
  rw [reflX₂_e₂, show -e₂ = (-1 : ℝ) • e₂ by module,
    dirichletCorrectorGrad_smul_dir, map_smul] at hsym
  have hin : ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₁⟫_ℝ =
      -⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₁⟫_ℝ := by
    conv_lhs => rw [hsym]
    rw [real_inner_smul_left, inner_reflX₂_left, reflX₂_e₁]; ring
  linarith

/-- Off-diagonal vanishing: on a `reflX₂`-symmetric bounded domain `Ω`, if `y 1 = 0`, `x 1 = 0`,
and `x ∈ Ω`, then `⟪∇(e₁ · V_y)(x), e₂⟫ = 0`. -/
theorem inner_dirichletCorrectorGrad_e₁_e₂_eq_zero {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₂⟫_ℝ = 0 := by
  have hsym := dirichletCorrectorGrad_reflX₂_symm hΩ hΩ₂ hδ e₁ hy₁ hx₁ hx
  rw [reflX₂_e₁] at hsym
  have hin : ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₂⟫_ℝ =
      -⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₂⟫_ℝ := by
    conv_lhs => rw [hsym]
    rw [inner_reflX₂_left, reflX₂_e₂, inner_neg_right]
  linarith

/-- On a `reflX₂`-symmetric bounded domain `Ω`, `∇(e₂ · V_y)(x)` is a scalar multiple of `e₂`
whenever `y 1 = 0`, `x 1 = 0`, and `x ∈ Ω`. -/
theorem dirichletCorrectorGrad_e₂_eq_smul {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x =
      ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₂⟫_ℝ • e₂ := by
  have h0 := inner_dirichletCorrectorGrad_e₂_e₁_eq_zero hΩ hΩ₂ hδ hy₁ hx₁ hx
  rw [inner_e₁_right] at h0; rw [inner_e₂_right]; ext i; fin_cases i <;> simp [h0]

/-- On a `reflX₂`-symmetric bounded domain `Ω`, `∇(e₁ · V_y)(x)` is a scalar multiple of `e₁`
whenever `y 1 = 0`, `x 1 = 0`, and `x ∈ Ω`. -/
theorem dirichletCorrectorGrad_e₁_eq_smul {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x =
      ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₁⟫_ℝ • e₁ := by
  have h0 := inner_dirichletCorrectorGrad_e₁_e₂_eq_zero hΩ hΩ₂ hδ hy₁ hx₁ hx
  rw [inner_e₂_right] at h0; rw [inner_e₁_right]; ext i; fin_cases i <;> simp [h0]

/-- Bilinear diagonalization of `∇V_y(x)` in the `(e₁, e₂)` basis along the `x₁`-axis of a
`reflX₂`-symmetric bounded domain `Ω`. -/
theorem inner_dirichletCorrectorGrad_bilinear_diag {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    (ν η : Plane) {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν y x, η⟫_ℝ =
      (ν 0 * η 0) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₁⟫_ℝ +
        (ν 1 * η 1) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₂⟫_ℝ := by
  rw [dirichletCorrectorGrad_eq_decomp Ω hΩ δ hδ ν y hx]
  conv_lhs => rw [plane_eq_decomp η]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_dirichletCorrectorGrad_e₁_e₂_eq_zero hΩ hΩ₂ hδ hy₁ hx₁ hx,
    inner_dirichletCorrectorGrad_e₂_e₁_eq_zero hΩ hΩ₂ hδ hy₁ hx₁ hx]
  ring

/-- Quadratic diagonalization `⟪∇(ν · V_y)(x), ν⟫ = ν₁² A₁₁ + ν₂² A₂₂` along the `x₁`-axis of a
`reflX₂`-symmetric bounded domain `Ω`. -/
theorem inner_dirichletCorrectorGrad_diag {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    (ν : Plane) {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν y x, ν⟫_ℝ =
      (ν 0) ^ 2 * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₁⟫_ℝ +
        (ν 1) ^ 2 * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₂⟫_ℝ := by
  rw [inner_dirichletCorrectorGrad_bilinear_diag hΩ hΩ₂ hδ ν ν hy₁ hx₁ hx]; ring

/-- Reflected-direction diagonalization `⟪∇((reflX₁ ν) · V_y)(x), ν⟫ = -ν₁² A₁₁ + ν₂² A₂₂` along
the `x₁`-axis of a `reflX₂`-symmetric bounded domain `Ω`. -/
theorem inner_dirichletCorrectorGrad_reflX₁_diag {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ)
    (ν : Plane) {y x : Plane} (hy₁ : y 1 = 0) (hx₁ : x 1 = 0) (hx : x ∈ (Ω : Set Plane)) :
    ⟪dirichletCorrectorGrad Ω hΩ δ hδ (reflX₁ ν) y x, ν⟫_ℝ =
      -((ν 0) ^ 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ y x, e₁⟫_ℝ +
        (ν 1) ^ 2 * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ y x, e₂⟫_ℝ := by
  rw [inner_dirichletCorrectorGrad_bilinear_diag hΩ hΩ₂ hδ (reflX₁ ν) ν hy₁ hx₁ hx,
    reflX₁_apply_zero, reflX₁_apply_one]
  ring

/-- Invariance of boundary distance under any domain-preserving linear isometry `R`. -/
theorem infDist_frontier_comp_isometry {Ω : Opens Plane} (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : R ⁻¹' (Ω : Set Plane) = (Ω : Set Plane)) (x : Plane) :
    Metric.infDist (R x) (frontier (Ω : Set Plane)) =
      Metric.infDist x (frontier (Ω : Set Plane)) := by
  have hfr : R ⁻¹' frontier (Ω : Set Plane) = frontier (Ω : Set Plane) := by
    have hpre := R.toHomeomorph.preimage_frontier (Ω : Set Plane)
    change R ⁻¹' frontier (Ω : Set Plane) = frontier (R ⁻¹' (Ω : Set Plane)) at hpre
    rw [hR] at hpre
    exact hpre
  have himg : R '' frontier (Ω : Set Plane) = frontier (Ω : Set Plane) := by
    conv_lhs => rw [← hfr]
    exact Set.image_preimage_eq _ R.surjective
  conv_lhs => rw [← himg]
  exact Metric.infDist_image R.isometry

end Symmetry

/-! ### 5. Boundary distance triangle-inequality and interior-margin helpers -/

section DistanceHelpers

/-- Triangle inequality for boundary distance: `dist(x₀, ∂Ω) - ‖x - x₀‖ ≤ dist(x, ∂Ω)`. -/
theorem infDist_frontier_sub_le (Ω : Opens Plane) (x₀ x : Plane) :
    Metric.infDist x₀ (frontier (Ω : Set Plane)) - ‖x - x₀‖ ≤
      Metric.infDist x (frontier (Ω : Set Plane)) := by
  have htri := Metric.infDist_le_infDist_add_dist (x := x₀) (y := x)
    (s := frontier (Ω : Set Plane))
  rw [dist_comm, dist_eq_norm] at htri
  linarith

/-- Interior-margin inclusion into `omegaDelta Ω δ`: if `0 < δ`, `x₀ ∈ Ω`, and
`‖x - x₀‖ + δ ≤ dist(x₀, ∂Ω)`, then `x ∈ omegaDelta Ω δ`. -/
theorem mem_omegaDelta_of_dist_lt {Ω : Opens Plane} {δ : ℝ} (hδ : 0 < δ) {x₀ x : Plane}
    (hx₀ : x₀ ∈ (Ω : Set Plane))
    (hdist : ‖x - x₀‖ + δ ≤ Metric.infDist x₀ (frontier (Ω : Set Plane))) :
    x ∈ omegaDelta Ω δ := by
  have hxΩ : x ∈ (Ω : Set Plane) := by
    refine ball_subset_of_mem_omegaDelta ⟨hx₀, le_rfl⟩ ?_
    rw [mem_ball, dist_eq_norm]; linarith
  exact ⟨hxΩ, by linarith [infDist_frontier_sub_le Ω x₀ x]⟩

end DistanceHelpers

end Papers.arxiv_2609_37584.BoundedDomains
