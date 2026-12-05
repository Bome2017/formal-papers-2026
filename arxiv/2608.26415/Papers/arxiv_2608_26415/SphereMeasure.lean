module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.Sphere.LinearIsometry

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Carrier, Surface Measure, and Zonal Integration (`S^d`)

Foundational spherical carrier, surface area measure, orthogonal hyperplane reflections,
colatitude, closed spherical caps, and zonal/hyperspherical integration formulas on the
`d`-dimensional round unit sphere `S^d ⊆ ℝ^(d + 1)`, formalized in Lean under standard Lean
axioms.

## Main declarations

* **Sphere carrier and surface measure**:
  `AmbientSpace`, `UnitSphere`, `northPole`, `sphereMeasure`, `sphereMeasure_def`,
  `sphereMeasure_univ_eq_ofReal_roundSphereVolume`, `sphereMeasure_real_univ`,
  `sphereMeasure_eq_smul_uniformSphereMeasure`, `roundSphereVolume_eq_unitSphereArea`,
  `unitSphereArea_eq_mul_unitBallVolume`, `roundSphereVolume_div_beta_eq_unitSphereArea`.
* **Orthogonal symmetries and hyperplane reflections**:
  `measurePreserving_sphereEquiv`, `reflectOrthogonal`, `reflectOrthogonal_apply`,
  `reflectOrthogonal_symm`, `reflectOrthogonal_apply_self`, `reflectOrthogonal_apply_of_ortho`,
  `reflectOrthogonal_apply_reflectOrthogonal`, `reflectOrthogonal_involutive`,
  `measurePreserving_reflectOrthogonal_sphereEquiv`.
* **Colatitude, spherical caps, and zonal integration**:
  `colatitude`, `closedCap`, `mem_closedCap_iff_cos_le`, `map_inner_sphereMeasure`,
  `sphereMeasure_inner_eq_zero`, `sphereMeasure_colatitude_eq_zero`,
  `lintegral_sphereMeasure_inner`, `lintegral_sphereMeasure_zonal`,
  `integrable_sphereMeasure_inner_iff`, `integrable_sphereMeasure_zonal_iff`,
  `integral_sphereMeasure_inner`, `integral_sphereMeasure_zonal_Ioo`,
  `integral_sphereMeasure_zonal`, `integrableOn_closedCap_zonal_iff`,
  `setIntegral_closedCap_zonal_Ioo`, `setIntegral_closedCap_zonal`,
  `integral_sphereMeasure_coe`, `integral_sphereMeasure_inner_sq`,
  `integral_sphereMeasure_inner_vec_sq`, `closure_lt_inner_eq_le_inner`,
  `sphereMeasure_gt_inner_pos`.

## Source correspondence

* `main.tex`, Sections 1–2 and Appendices A–B:
  - Ambient Euclidean coordinates, surface measure `dS`, and hyperspherical integration in
    colatitude `θ ∈ (0, π)` and slice `z = cos θ ∈ (-1, 1)`.
  - Orthogonal hyperplane reflection symmetries preserving `sphereMeasure d`.

## Formalization Notes

None in the definitions and integration formulas formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Sphere Carrier, Surface Area Measure, and Orthogonal Symmetries -/

/-- Ambient `(d + 1)`-dimensional Euclidean space `ℝ^(d + 1)`. -/
abbrev AmbientSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- The `d`-dimensional round unit sphere `S^d ⊆ ℝ^(d + 1)`. -/
abbrev UnitSphere (d : ℕ) : Type := Metric.sphere (0 : AmbientSpace d) 1

/-- The dimension of `AmbientSpace d` over `ℝ` is `d + 1`. -/
theorem finrank_ambientSpace (d : ℕ) : Module.finrank ℝ (AmbientSpace d) = d + 1 :=
  finrank_euclideanSpace_fin

/-- Every point of `UnitSphere d` has Euclidean norm `1`. -/
@[grind =]
theorem norm_coe_unitSphere {d : ℕ} (x : UnitSphere d) : ‖(x : AmbientSpace d)‖ = 1 :=
  norm_eq_of_mem_sphere x

/-- Self inner product of a unit-sphere vector equals `1`. -/
@[grind =]
theorem inner_self_unitSphere {d : ℕ} (x : UnitSphere d) :
    ⟪(x : AmbientSpace d), (x : AmbientSpace d)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_unitSphere, one_pow]

/-- The absolute value of the inner product of two unit-sphere points is at most `1`. -/
theorem abs_inner_unitSphere_le_one {d : ℕ} (x y : UnitSphere d) :
    |⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫| ≤ 1 := by
  simpa using abs_real_inner_le_norm (x : AmbientSpace d) (y : AmbientSpace d)

/-- The inner product of two unit-sphere points lies in `[-1, 1]`. -/
theorem inner_unitSphere_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_inner_unitSphere_le_one x y)

/-- Squared chordal distance identity `‖x - y‖^2 = 2 - 2 ⟪x, y⟫` on `UnitSphere d`. -/
theorem norm_sub_sq_unitSphere {d : ℕ} (x y : UnitSphere d) :
    ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 =
      2 - 2 * ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ := by
  rw [norm_sub_sq_real, norm_coe_unitSphere, norm_coe_unitSphere]; ring

/-- Canonical basepoint `(1, 0, ..., 0)` on `UnitSphere d`. -/
def northPole (d : ℕ) : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Surface area measure `dS` on `UnitSphere d`, defined via polar cone volume. -/
def sphereMeasure (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (AmbientSpace d)).toSphere

/-- Definitional unfolding of `sphereMeasure`. -/
theorem sphereMeasure_def (d : ℕ) :
    sphereMeasure d = (volume : Measure (AmbientSpace d)).toSphere := (rfl)

/-- Total `ℝ≥0∞`-mass of `sphereMeasure d` equals `ENNReal.ofReal (TauCeti.roundSphereVolume d)`. -/
theorem sphereMeasure_univ_eq_ofReal_roundSphereVolume (d : ℕ) :
    sphereMeasure d univ = ENNReal.ofReal (TauCeti.roundSphereVolume d) := by
  rw [sphereMeasure_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

/-- Surface area measure on `UnitSphere d` is a finite measure. -/
instance instIsFiniteMeasureSphereMeasure (d : ℕ) : IsFiniteMeasure (sphereMeasure d) :=
  ⟨by rw [sphereMeasure_univ_eq_ofReal_roundSphereVolume]; exact ENNReal.ofReal_lt_top⟩

/-- Surface area measure on `UnitSphere d` gives positive measure to every nonempty open set. -/
instance instIsOpenPosMeasureSphereMeasure (d : ℕ) : (sphereMeasure d).IsOpenPosMeasure := by
  rw [sphereMeasure_def]; infer_instance

/-- Total real surface area `(sphereMeasure d).real univ` equals `TauCeti.roundSphereVolume d`. -/
@[simp, grind =]
theorem sphereMeasure_real_univ (d : ℕ) :
    (sphereMeasure d).real univ = TauCeti.roundSphereVolume d := by
  rw [Measure.real_def, sphereMeasure_univ_eq_ofReal_roundSphereVolume,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le]

/-- `sphereMeasure d` equals `|S^d|` times `uniformSphereMeasure (AmbientSpace d)`. -/
theorem sphereMeasure_eq_smul_uniformSphereMeasure (d : ℕ) :
    sphereMeasure d = ENNReal.ofReal (TauCeti.roundSphereVolume d) •
      TauCeti.Probability.uniformSphereMeasure (AmbientSpace d) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, ← sphereMeasure_def, smul_smul,
    sphereMeasure_univ_eq_ofReal_roundSphereVolume,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos d)).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- Relation between `TauCeti.roundSphereVolume d` and `Metric.unitSphereArea (d + 1)`. -/
theorem roundSphereVolume_eq_unitSphereArea (d : ℕ) :
    TauCeti.roundSphereVolume d = Metric.unitSphereArea (d + 1) := by
  have hd2 : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Metric.unitSphereArea_def,
    Metric.unitBallVolume_def, Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hd2.ne']
  field_simp [(Real.Gamma_pos_of_pos hd2).ne']

/-- Relation `Metric.unitSphereArea d = d * Metric.unitBallVolume d`. -/
theorem unitSphereArea_eq_mul_unitBallVolume (d : ℕ) :
    Metric.unitSphereArea d = (d : ℝ) * Metric.unitBallVolume d :=
  Metric.unitSphereArea_def d

/-- Exact normalization ratio `|S^d| / B(1 / 2, d / 2) = |S^(d - 1)| = d ω_d`. -/
theorem roundSphereVolume_div_beta_eq_unitSphereArea (d : ℕ) :
    TauCeti.roundSphereVolume d / ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2) =
      Metric.unitSphereArea d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [ProbabilityTheory.beta, Real.Gamma_zero]
  · have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    have hd1 : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
    have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, ProbabilityTheory.beta,
      show (1 / 2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 by ring, Real.Gamma_one_half_eq,
      Metric.unitSphereArea_def, Metric.unitBallVolume_def, Real.Gamma_add_one hd2.ne', hpi]
    field_simp [(Real.Gamma_pos_of_pos hd2).ne', (Real.Gamma_pos_of_pos hd1).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Measurable embedding of the restricted sphere equivalence `R.sphereEquiv 1`. -/
theorem measurableEmbedding_sphereEquiv {d : ℕ}
    (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) :
    MeasurableEmbedding (R.sphereEquiv 1) := by
  have hfun : (⇑(R.sphereEquiv 1) : UnitSphere d → UnitSphere d) = ⇑(R.sphereHomeomorph 1) := by
    ext x; simp
  rw [hfun]
  exact (R.sphereHomeomorph 1).measurableEmbedding

/-- Every ambient linear isometry equivalence preserves `sphereMeasure d` on `UnitSphere d`. -/
theorem measurePreserving_sphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) :
    MeasurePreserving (R.sphereEquiv 1) (sphereMeasure d) (sphereMeasure d) := by
  have hfun : (⇑(R.sphereEquiv 1) : UnitSphere d → UnitSphere d) =
      Subtype.map R (fun x hx ↦ by simpa using hx) := by
    ext x; simp
  refine ⟨(measurableEmbedding_sphereEquiv R).measurable, ?_⟩
  rw [hfun, sphereMeasure_def, R.map_toSphere, R.measurePreserving.map_eq]

/-- Orthogonal reflection across `uᗮ` (`u ∈ UnitSphere d`), sending `v ↦ v - (2 * ⟪u, v⟫) • u`. -/
def reflectOrthogonal {d : ℕ} (u : UnitSphere d) : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d where
  toFun v := v - (2 * ⟪(u : AmbientSpace d), v⟫) • (u : AmbientSpace d)
  invFun v := v - (2 * ⟪(u : AmbientSpace d), v⟫) • (u : AmbientSpace d)
  map_add' v w := by simp only [inner_add_right, mul_add, add_smul]; abel
  map_smul' c v := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
  left_inv v := by
    simp only [inner_sub_right, real_inner_smul_right, inner_self_unitSphere, mul_one]
    rw [show 2 * (⟪(u : AmbientSpace d), v⟫ - 2 * ⟪(u : AmbientSpace d), v⟫) =
      -(2 * ⟪(u : AmbientSpace d), v⟫) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv v := by
    simp only [inner_sub_right, real_inner_smul_right, inner_self_unitSphere, mul_one]
    rw [show 2 * (⟪(u : AmbientSpace d), v⟫ - 2 * ⟪(u : AmbientSpace d), v⟫) =
      -(2 * ⟪(u : AmbientSpace d), v⟫) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' v := by
    have hsq : ‖v - (2 * ⟪(u : AmbientSpace d), v⟫) • (u : AmbientSpace d)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        norm_coe_unitSphere, mul_one, sq_abs, real_inner_comm]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `reflectOrthogonal u v`. -/
theorem reflectOrthogonal_apply {d : ℕ} (u : UnitSphere d) (v : AmbientSpace d) :
    reflectOrthogonal u v = v - (2 * ⟪(u : AmbientSpace d), v⟫) • (u : AmbientSpace d) := (rfl)

/-- `reflectOrthogonal u` is self-inverse as a linear isometric equivalence. -/
@[simp, grind =]
theorem reflectOrthogonal_symm {d : ℕ} (u : UnitSphere d) :
    (reflectOrthogonal u).symm = reflectOrthogonal u := by
  ext v; rfl

/-- Reflecting `u` across `uᗮ` negates `u`. -/
@[simp, grind =]
theorem reflectOrthogonal_apply_self {d : ℕ} (u : UnitSphere d) :
    reflectOrthogonal u (u : AmbientSpace d) = -(u : AmbientSpace d) := by
  rw [reflectOrthogonal_apply, inner_self_unitSphere, mul_one, two_smul, sub_add_eq_sub_sub,
    sub_self, zero_sub]

/-- Reflecting a vector orthogonal to `u` leaves it fixed. -/
@[simp]
theorem reflectOrthogonal_apply_of_ortho {d : ℕ} (u : UnitSphere d) {v : AmbientSpace d}
    (hv : ⟪(u : AmbientSpace d), v⟫ = 0) :
    reflectOrthogonal u v = v := by
  rw [reflectOrthogonal_apply, hv, mul_zero, zero_smul, sub_zero]

/-- Applying `reflectOrthogonal u` twice returns the original vector. -/
@[simp, grind =]
theorem reflectOrthogonal_apply_reflectOrthogonal {d : ℕ} (u : UnitSphere d)
    (v : AmbientSpace d) :
    reflectOrthogonal u (reflectOrthogonal u v) = v := by
  change (reflectOrthogonal u).symm (reflectOrthogonal u v) = v
  exact (reflectOrthogonal u).symm_apply_apply v

/-- `reflectOrthogonal u` is involutive. -/
@[simp]
theorem reflectOrthogonal_involutive {d : ℕ} (u : UnitSphere d) :
    Function.Involutive (reflectOrthogonal u) :=
  reflectOrthogonal_apply_reflectOrthogonal u

/-- Hyperplane reflection restricts to a measure-preserving equivalence on `UnitSphere d`. -/
theorem measurePreserving_reflectOrthogonal_sphereEquiv {d : ℕ} (u : UnitSphere d) :
    MeasurePreserving ((reflectOrthogonal u).sphereEquiv 1) (sphereMeasure d) (sphereMeasure d) :=
  measurePreserving_sphereEquiv (reflectOrthogonal u)

/-! ### 2. Colatitude, Closed Spherical Caps, and Zonal / Hyperspherical Integration -/

/-- Geodesic colatitude `θ_x = arccos ⟪x₀, x⟫ ∈ [0, π]` from pole `x₀` to `x` on `UnitSphere d`. -/
def colatitude {d : ℕ} (x₀ x : UnitSphere d) : ℝ :=
  Real.arccos ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫

/-- Definitional unfolding of `colatitude`. -/
theorem colatitude_def {d : ℕ} (x₀ x : UnitSphere d) :
    colatitude x₀ x = Real.arccos ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := (rfl)

/-- `colatitude x₀` is continuous on `UnitSphere d`. -/
@[fun_prop]
theorem continuous_colatitude {d : ℕ} (x₀ : UnitSphere d) : Continuous (colatitude x₀) :=
  Real.continuous_arccos.comp (continuous_const.inner continuous_subtype_val)

/-- Colatitude lies in `[0, π]`. -/
theorem colatitude_mem_Icc {d : ℕ} (x₀ x : UnitSphere d) : colatitude x₀ x ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Cosine of `colatitude x₀ x` recovers the inner product `⟪x₀, x⟫`. -/
@[simp, grind =]
theorem cos_colatitude {d : ℕ} (x₀ x : UnitSphere d) :
    Real.cos (colatitude x₀ x) = ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
  Real.cos_arccos (inner_unitSphere_mem_Icc x₀ x).1 (inner_unitSphere_mem_Icc x₀ x).2

/-- Colatitude of `x₀` from itself is `0`. -/
@[simp, grind =]
theorem colatitude_self {d : ℕ} (x₀ : UnitSphere d) : colatitude x₀ x₀ = 0 := by
  rw [colatitude_def, inner_self_unitSphere, Real.arccos_one]

/-- Colatitude of `-x₀` from `x₀` is `π`. -/
@[simp, grind =]
theorem colatitude_neg_right {d : ℕ} (x₀ : UnitSphere d) : colatitude x₀ (-x₀) = Real.pi := by
  rw [colatitude_def, coe_neg_sphere, inner_neg_right, inner_self_unitSphere, Real.arccos_neg_one]

/-- Closed geodesic cap `{x ∈ S^d | colatitude x₀ x ≤ φ}` centered at `x₀` of radius `φ`. -/
def closedCap {d : ℕ} (x₀ : UnitSphere d) (φ : ℝ) : Set (UnitSphere d) :=
  {x | colatitude x₀ x ≤ φ}

/-- Definitional unfolding of `closedCap`. -/
theorem closedCap_def {d : ℕ} (x₀ : UnitSphere d) (φ : ℝ) :
    closedCap x₀ φ = {x | colatitude x₀ x ≤ φ} := (rfl)

/-- Membership in `closedCap x₀ φ` is `colatitude x₀ x ≤ φ`. -/
@[simp, grind =]
theorem mem_closedCap {d : ℕ} {x₀ x : UnitSphere d} {φ : ℝ} :
    x ∈ closedCap x₀ φ ↔ colatitude x₀ x ≤ φ := Iff.rfl

/-- Every closed spherical cap is closed in `UnitSphere d`. -/
theorem isClosed_closedCap {d : ℕ} (x₀ : UnitSphere d) (φ : ℝ) : IsClosed (closedCap x₀ φ) :=
  isClosed_le (continuous_colatitude x₀) continuous_const

/-- Every closed spherical cap is Borel measurable in `UnitSphere d`. -/
theorem measurableSet_closedCap {d : ℕ} (x₀ : UnitSphere d) (φ : ℝ) :
    MeasurableSet (closedCap x₀ φ) :=
  (isClosed_closedCap x₀ φ).measurableSet

/-- For `φ ∈ [0, π]`, membership in `closedCap x₀ φ` is equivalent to `cos φ ≤ ⟪x₀, x⟫`. -/
theorem mem_closedCap_iff_cos_le {d : ℕ} {x₀ x : UnitSphere d} {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    x ∈ closedCap x₀ φ ↔ Real.cos φ ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  rw [mem_closedCap, ← Real.strictAntiOn_cos.le_iff_ge hφ (colatitude_mem_Icc x₀ x),
    cos_colatitude]

private def zonalSliceWeight (d : ℕ) (z : ℝ) : ℝ :=
  Metric.unitSphereArea d * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)

private theorem zonalSliceWeight_nonneg (d : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ zonalSliceWeight d z :=
  mul_nonneg (Metric.unitSphereArea_nonneg d) (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)

private theorem measurable_zonalSliceWeight_indicator (d : ℕ) :
    Measurable ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d)) :=
  ((measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator
    measurableSet_Ioo)

/-- Pushforward of `sphereMeasure d` (`d ≥ 1`) under `x ↦ ⟪x₀, x⟫` onto `ℝ`. -/
theorem map_inner_sphereMeasure {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    (sphereMeasure d).map (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun z ↦
        ENNReal.ofReal (Metric.unitSphereArea d * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
  have hfin : 2 ≤ Module.finrank ℝ (AmbientSpace d) := by rw [finrank_ambientSpace]; omega
  have hm : Measurable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  rw [sphereMeasure_eq_smul_uniformSphereMeasure, Measure.map_smul _ hm.aemeasurable,
    TauCeti.Probability.map_inner_uniformSphereMeasure hfin (x₀ : AmbientSpace d)]
  simp only [finrank_ambientSpace, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    norm_coe_unitSphere, one_mul]
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext z
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [Pi.smul_apply, indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul,
      ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos d).le,
      show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring,
      show TauCeti.roundSphereVolume d *
          ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2) / ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2)) =
        (TauCeti.roundSphereVolume d / ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2)) *
          (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2) by ring,
      roundSphereVolume_div_beta_eq_unitSphereArea]
  · simp [hz]

/-- Parallel circles `{x ∈ S^d | ⟪x₀, x⟫ = c}` have zero surface area measure for `d ≥ 1`. -/
theorem sphereMeasure_inner_eq_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) (c : ℝ) :
    sphereMeasure d {x : UnitSphere d | ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ = c} = 0 := by
  have hm : Measurable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  change (sphereMeasure d)
      ((fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ⁻¹' {c}) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton c), map_inner_sphereMeasure hd x₀]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton c)

/-- Geodesic spheres `{x ∈ S^d | colatitude x₀ x = φ}` are null for `d ≥ 1`. -/
theorem sphereMeasure_colatitude_eq_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) (φ : ℝ) :
    sphereMeasure d {x : UnitSphere d | colatitude x₀ x = φ} = 0 := by
  by_cases hφ : φ ∈ Icc 0 Real.pi
  · refine measure_mono_null (fun x hx ↦ ?_) (sphereMeasure_inner_eq_zero hd x₀ (Real.cos φ))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← cos_colatitude x₀ x, hx]
  · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
    simp only [Set.mem_ofPred_eq] at hx
    exact False.elim (hφ (hx ▸ colatitude_mem_Icc x₀ x))

private theorem cos_jacobian_identity {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |-Real.sin θ| * ((1 - Real.cos θ ^ 2) ^ (((d : ℝ) - 2) / 2)) = Real.sin θ ^ (d - 1) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hexp : ((2 : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) = (d : ℝ) - 2 := by push_cast; ring
  have hd_sub : (d : ℝ) - 2 + 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [abs_neg, abs_of_pos hsin, ← Real.sin_sq, ← Real.rpow_natCast (Real.sin θ) 2,
    ← Real.rpow_mul hsin.le, hexp, mul_comm, ← Real.rpow_add_one hsin.ne', hd_sub,
    Real.rpow_natCast]

private theorem map_inner_eq_withDensity_nnreal {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    (sphereMeasure d).map (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      volume.withDensity (fun z ↦
        (Real.toNNReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z) : ℝ≥0∞)) := by
  rw [map_inner_sphereMeasure hd x₀]
  congr 1; ext z
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [hz, ENNReal.ofReal, zonalSliceWeight]

private theorem aestronglyMeasurable_map_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    AEStronglyMeasurable g ((sphereMeasure d).map
      (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)) := by
  let w : ℝ → ℝ≥0 := fun z ↦ Real.toNNReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z)
  have hw : Measurable w := (measurable_zonalSliceWeight_indicator d).real_toNNReal
  rw [map_inner_eq_withDensity_nnreal hd x₀, aestronglyMeasurable_withDensity_iff hw]
  have h1 : AEStronglyMeasurable ((Ioo (-1 : ℝ) 1).indicator
      (fun z : ℝ ↦ zonalSliceWeight d z * g z)) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (((measurable_const.mul ((measurable_const.sub
        (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable).mul hg)
  refine h1.congr (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · simp [w, hz, Real.coe_toNNReal _ (zonalSliceWeight_nonneg d hz)]
  · simp [w, hz]

private theorem coe_nnreal_zonalSliceWeight_smul {d : ℕ} (g : ℝ → ℝ) :
    (fun z : ℝ ↦ (Real.toNNReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z) : ℝ) • g z) =
      (Ioo (-1 : ℝ) 1).indicator (fun z ↦
        Metric.unitSphereArea d * (g z * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
  ext z
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul,
      Real.coe_toNNReal _ (zonalSliceWeight_nonneg d hz), zonalSliceWeight]; ring
  · simp [hz]

private theorem cos_image_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1 : ℝ) 1 :=
  Real.cosPartialHomeomorph.image_source_eq_target

/-- Lower Lebesgue integral of a zonal function `x ↦ g ⟪x₀, x⟫` over `S^d` (`d ≥ 1`) in the
slice coordinate `z ∈ (-1, 1)`. -/
theorem lintegral_sphereMeasure_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      ENNReal.ofReal (Metric.unitSphereArea d) *
        ∫⁻ z in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)) * g z := by
  have hm : Measurable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hw : Measurable (fun z : ℝ ↦
      ENNReal.ofReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z)) :=
    (measurable_zonalSliceWeight_indicator d).ennreal_ofReal
  have hw_eq : (Ioo (-1 : ℝ) 1).indicator (fun z : ℝ ↦
        ENNReal.ofReal (Metric.unitSphereArea d * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2))) =
      fun z : ℝ ↦ ENNReal.ofReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z) := by
    ext z; by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [hz, zonalSliceWeight]
  rw [← lintegral_map hg hm, map_inner_sphereMeasure hd x₀, hw_eq,
    lintegral_withDensity_eq_lintegral_mul volume hw hg]
  have hind : (fun z : ℝ ↦
        ENNReal.ofReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z) * g z) =
      (Ioo (-1 : ℝ) 1).indicator (fun z ↦ ENNReal.ofReal (Metric.unitSphereArea d) *
        (ENNReal.ofReal ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)) * g z)) := by
    ext z; by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, zonalSliceWeight,
        ENNReal.ofReal_mul (Metric.unitSphereArea_nonneg d), mul_assoc]
    · simp [hz]
  change ∫⁻ z, ENNReal.ofReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z) * g z = _
  rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop)]

/-- Lower Lebesgue integral of a zonal function `x ↦ g ⟪x₀, x⟫` over `S^d` (`d ≥ 1`) in
colatitude `θ ∈ (0, π)`. -/
theorem lintegral_sphereMeasure_zonal {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      ENNReal.ofReal (Metric.unitSphereArea d) *
        ∫⁻ θ in Ioo 0 Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ (d - 1)) := by
  rw [lintegral_sphereMeasure_inner hd x₀ hg]
  congr 1
  rw [← cos_image_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) Real.cosPartialHomeomorph.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), cos_jacobian_identity hd hθ, mul_comm]

/-- Integrability of `x ↦ g ⟪x₀, x⟫` on `UnitSphere d` (`d ≥ 1`) iff
`z ↦ g z * (1 - z^2)^((d-2)/2)` is integrable on `(-1, 1)`. -/
theorem integrable_sphereMeasure_inner_iff {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Integrable (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
        (sphereMeasure d) ↔
      IntegrableOn (fun z : ℝ ↦ g z * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1 : ℝ) 1)
        volume := by
  have hm : Measurable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hw : Measurable (fun z ↦
      Real.toNNReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z)) :=
    (measurable_zonalSliceWeight_indicator d).real_toNNReal
  change Integrable (g ∘ fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
      (sphereMeasure d) ↔ _
  rw [← integrable_map_measure (aestronglyMeasurable_map_inner hd x₀ hg) hm.aemeasurable,
    map_inner_eq_withDensity_nnreal hd x₀, integrable_withDensity_iff_integrable_coe_smul hw,
    coe_nnreal_zonalSliceWeight_smul, integrable_indicator_iff measurableSet_Ioo,
    IntegrableOn, IntegrableOn]
  have hpos : Metric.unitSphereArea d ≠ 0 := (Metric.unitSphereArea_pos hd).ne'
  exact ⟨fun h ↦ by
      simpa [inv_mul_cancel_left₀ hpos] using h.const_mul (Metric.unitSphereArea d)⁻¹,
    fun h ↦ h.const_mul (Metric.unitSphereArea d)⟩

/-- Integrability of `x ↦ g ⟪x₀, x⟫` on `UnitSphere d` (`d ≥ 1`) iff
`θ ↦ g (cos θ) * sin θ ^ (d-1)` is integrable on `(0, π)`. -/
theorem integrable_sphereMeasure_zonal_iff {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Integrable (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
        (sphereMeasure d) ↔
      IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1)) (Ioo 0 Real.pi) volume := by
  rw [integrable_sphereMeasure_inner_iff hd x₀ hg, ← cos_image_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) Real.cosPartialHomeomorph.injOn]
  refine integrableOn_congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul]; rw [← cos_jacobian_identity hd hθ]; ring

/-- Bochner integral of `x ↦ g ⟪x₀, x⟫` over `UnitSphere d` (`d ≥ 1`) on `z ∈ (-1, 1)`. -/
theorem integral_sphereMeasure_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ∫ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d *
        ∫ z in Ioo (-1 : ℝ) 1, g z * (1 - z ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  have hm : Measurable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hw : Measurable (fun z ↦
      Real.toNNReal ((Ioo (-1 : ℝ) 1).indicator (zonalSliceWeight d) z)) :=
    (measurable_zonalSliceWeight_indicator d).real_toNNReal
  rw [← integral_map hm.aemeasurable (aestronglyMeasurable_map_inner hd x₀ hg),
    map_inner_eq_withDensity_nnreal hd x₀, integral_withDensity_eq_integral_smul hw]
  simp_rw [NNReal.smul_def]
  rw [coe_nnreal_zonalSliceWeight_smul, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- Zonal Bochner integration over `UnitSphere d` (`d ≥ 1`) on `(0, π)`. -/
theorem integral_sphereMeasure_zonal_Ioo {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ∫ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d *
        ∫ θ in Ioo 0 Real.pi, g (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  rw [integral_sphereMeasure_inner hd x₀ hg]
  congr 1
  rw [← cos_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) Real.cosPartialHomeomorph.injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  simp only [smul_eq_mul]; rw [← cos_jacobian_identity hd hθ]; ring

/-- Zonal Bochner integration over `UnitSphere d` (`d ≥ 1`) as an interval integral on `0..π`. -/
theorem integral_sphereMeasure_zonal {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ∫ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  rw [integral_sphereMeasure_zonal_Ioo hd x₀ hg, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]

private theorem aestronglyMeasurable_indicator_Ici_of_Ioo {a : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a 1))) :
    AEStronglyMeasurable ((Ici a).indicator g) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hg_vol : AEStronglyMeasurable ((Ioo a 1).indicator g) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hg
  refine hg_vol.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a))] with z hz hza
  rw [mem_singleton_iff] at hza
  by_cases hle : a ≤ z
  · rw [indicator_of_mem (⟨lt_of_le_of_ne hle (Ne.symm hza), hz.2⟩ : z ∈ Ioo a 1),
      indicator_of_mem (hle : z ∈ Ici a)]
  · rw [indicator_of_notMem (fun h : z ∈ Ioo a 1 ↦ hle h.1.le),
      indicator_of_notMem (hle : z ∉ Ici a)]

private theorem Ioo_pi_inter_Iic_ae_eq_Ioo {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    (Ioo 0 Real.pi ∩ Iic φ : Set ℝ) =ᵐ[volume] Ioo 0 φ := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun θ hθ ↦ ?_) (measure_singleton φ)
    rcases hθ with ⟨⟨h1, h2⟩, hnot⟩
    exact mem_singleton_iff.mpr (le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1.1, hlt⟩))
  · refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
    rcases hθ with ⟨⟨h1, h2⟩, hnot⟩
    exact False.elim (hnot ⟨⟨h1, lt_of_lt_of_le h2 hφ.2⟩, h2.le⟩)

private theorem closedCap_indicator_zonal_eq {d : ℕ} (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) (g : ℝ → ℝ) :
    (closedCap x₀ φ).indicator
        (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      fun x : UnitSphere d ↦
        (Ici (Real.cos φ)).indicator g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  ext x
  by_cases hx : x ∈ closedCap x₀ φ
  · rw [indicator_of_mem hx, indicator_of_mem ((mem_closedCap_iff_cos_le hφ).mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_closedCap_iff_cos_le hφ).mpr hx)]

private theorem cos_Ici_indicator_eqOn_Iic {d : ℕ} {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) (g : ℝ → ℝ) :
    EqOn (fun θ : ℝ ↦ (Ici (Real.cos φ)).indicator g (Real.cos θ) * Real.sin θ ^ (d - 1))
      ((Iic φ).indicator fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1)) (Ioo 0 Real.pi) := by
  intro θ hθ
  have hiff : Real.cos θ ∈ Ici (Real.cos φ) ↔ θ ∈ Iic φ :=
    Real.strictAntiOn_cos.le_iff_ge hφ ⟨hθ.1.le, hθ.2.le⟩
  dsimp only
  by_cases hle : θ ∈ Iic φ
  · rw [indicator_of_mem (hiff.mpr hle), indicator_of_mem hle]
  · rw [indicator_of_notMem (mt hiff.mp hle), indicator_of_notMem hle, zero_mul]

/-- Integrability of `x ↦ g ⟪x₀, x⟫` on `closedCap x₀ φ` (`d ≥ 1`, `φ ∈ [0, π]`) iff
`θ ↦ g (cos θ) * sin θ ^ (d - 1)` is integrable on `(0, φ)`. -/
theorem integrableOn_closedCap_zonal_iff {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (Real.cos φ) 1))) :
    IntegrableOn (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
        (closedCap x₀ φ) (sphereMeasure d) ↔
      IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1)) (Ioo 0 φ) volume := by
  rw [← integrable_indicator_iff (measurableSet_closedCap x₀ φ),
    closedCap_indicator_zonal_eq x₀ hφ g,
    integrable_sphereMeasure_zonal_iff hd x₀ (aestronglyMeasurable_indicator_Ici_of_Ioo hg),
    integrableOn_congr_fun (cos_Ici_indicator_eqOn_Iic hφ g) measurableSet_Ioo, IntegrableOn,
    integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, inter_comm]
  exact integrableOn_congr_set_ae (Ioo_pi_inter_Iic_ae_eq_Ioo hφ)

/-- Cap-restricted zonal Bochner integration on `closedCap x₀ φ` (`d ≥ 1`, `φ ∈ [0, π]`) in
`(0, φ)` set-integral form. -/
theorem setIntegral_closedCap_zonal_Ioo {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (Real.cos φ) 1))) :
    ∫ x in closedCap x₀ φ, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d * ∫ θ in Ioo 0 φ, g (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  rw [← integral_indicator (measurableSet_closedCap x₀ φ), closedCap_indicator_zonal_eq x₀ hφ g,
    integral_sphereMeasure_zonal_Ioo hd x₀ (aestronglyMeasurable_indicator_Ici_of_Ioo hg)]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioo (cos_Ici_indicator_eqOn_Iic hφ g),
    setIntegral_indicator measurableSet_Iic,
    setIntegral_congr_set (Ioo_pi_inter_Iic_ae_eq_Ioo hφ)]

/-- Cap-restricted zonal Bochner integration on `closedCap x₀ φ` (`d ≥ 1`, `φ ∈ [0, π]`) in
`0..φ` interval-integral form. -/
theorem setIntegral_closedCap_zonal {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (Real.cos φ) 1))) :
    ∫ x in closedCap x₀ φ, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..φ, g (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  rw [setIntegral_closedCap_zonal_Ioo hd x₀ hφ hg, intervalIntegral.integral_of_le hφ.1,
    integral_Ioc_eq_integral_Ioo]

/-- Embedded vector mean of `sphereMeasure d` vanishes. -/
@[simp, grind =]
theorem integral_sphereMeasure_coe (d : ℕ) :
    ∫ x : UnitSphere d, (x : AmbientSpace d) ∂sphereMeasure d = 0 := by
  rw [sphereMeasure_eq_smul_uniformSphereMeasure, integral_smul_measure,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]

/-- Spherical second moment `∫ ⟪x₀, x⟫^2 dS(x) = |S^d| / (d + 1)` for every `d : ℕ`. -/
theorem integral_sphereMeasure_inner_sq (d : ℕ) (x₀ : UnitSphere d) :
    ∫ x : UnitSphere d, ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
      TauCeti.roundSphereVolume d / ((d : ℝ) + 1) := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have heq (i : Fin (d + 1)) :
      ∫ x : UnitSphere d, ⟪b i, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
        ∫ x : UnitSphere d, ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d := by
    have hbi : b i ∈ sphere (0 : AmbientSpace d) 1 := by simp [b.norm_eq_one i]
    obtain ⟨R, hR⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
      (𝕜 := ℝ) x₀.2 hbi
    rw [← (measurePreserving_sphereEquiv R).integral_comp (measurableEmbedding_sphereEquiv R)
      (fun y : UnitSphere d ↦ ⟪b i, (y : AmbientSpace d)⟫ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : ⟪b i, (R.sphereEquiv 1 x : AmbientSpace d)⟫ =
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← hR, R.inner_map_map]
    change ⟪b i, (R.sphereEquiv 1 x : AmbientSpace d)⟫ ^ 2 = _
    rw [hinner]
  have hsum : ∑ i : Fin (d + 1),
        ∫ x : UnitSphere d, ⟪b i, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
      TauCeti.roundSphereVolume d := by
    rw [← integral_finsetSum _ fun i _ ↦
      (((continuous_const.inner continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hparseval : ∀ x : UnitSphere d, ∑ i : Fin (d + 1), ⟪b i, (x : AmbientSpace d)⟫ ^ 2 = 1 :=
      fun x ↦ by simpa [real_inner_comm, norm_coe_unitSphere] using
        b.sum_sq_inner_right (x : AmbientSpace d)
    simp_rw [hparseval]
    rw [integral_const, smul_eq_mul, mul_one, sphereMeasure_real_univ]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  exact eq_div_of_mul_eq (by positivity) (by linarith)

/-- Spherical second moment for an arbitrary ambient vector `v : AmbientSpace d`. -/
theorem integral_sphereMeasure_inner_vec_sq (d : ℕ) (v : AmbientSpace d) :
    ∫ x : UnitSphere d, ⟪v, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
      ‖v‖ ^ 2 * TauCeti.roundSphereVolume d / ((d : ℝ) + 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : UnitSphere d := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
        inv_mul_cancel₀ hn.ne']⟩
    have hfun : (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫ ^ 2) =
        fun x : UnitSphere d ↦ ‖v‖ ^ 2 * ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 := by
      ext x
      have hv_eq : v = ‖v‖ • (u : AmbientSpace d) := by simp [u, smul_inv_smul₀ hn.ne']
      conv_lhs => rw [hv_eq]
      rw [real_inner_smul_left]; ring
    rw [hfun, integral_const_mul, integral_sphereMeasure_inner_sq, mul_div_assoc]

/-- On `UnitSphere d` (`d ≥ 1`), for `t < 1` and `u ∈ S^d`, the open cap `{x | t < ⟪u, x⟫}` has
closure equal to the closed cap `{x | t ≤ ⟪u, x⟫}`. -/
theorem closure_lt_inner_eq_le_inner {d : ℕ} (hd : 1 ≤ d) (u : UnitSphere d) {t : ℝ} (ht : t < 1) :
    closure {x : UnitSphere d | t < ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫} =
      {x : UnitSphere d | t ≤ ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫} := by
  refine Subset.antisymm
    (closure_minimal (fun x (hx : t < _) ↦ (le_of_lt hx : t ≤ _))
      (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val))) ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact subset_closure hlt
  · have ht_ge : -1 ≤ t := heq ▸ (inner_unitSphere_mem_Icc u x).1
    let φ₀ : ℝ := Real.arccos t
    have hφ₀_pos : 0 < φ₀ := Real.arccos_pos.mpr ht
    have hφ₀_le : φ₀ ≤ Real.pi := Real.arccos_le_pi t
    have hex : ∃ e : AmbientSpace d, ‖e‖ = 1 ∧ ⟪(u : AmbientSpace d), e⟫ = 0 ∧
        (x : AmbientSpace d) = Real.cos φ₀ • (u : AmbientSpace d) + Real.sin φ₀ • e := by
      rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
      · have hdim : 0 < Module.finrank ℝ (ℝ ∙ (u : AmbientSpace d))ᗮ := by
          have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : AmbientSpace d))
          have hu0 : (u : AmbientSpace d) ≠ 0 := fun h0 ↦ by
            simpa [h0] using norm_coe_unitSphere u
          rw [finrank_span_singleton hu0, finrank_ambientSpace] at hadd; omega
        have : Nontrivial (ℝ ∙ (u : AmbientSpace d))ᗮ := Module.nontrivial_of_finrank_pos hdim
        obtain ⟨e₀, he₀⟩ := exists_norm_eq (ℝ ∙ (u : AmbientSpace d))ᗮ zero_le_one
        have hx_neg : (x : AmbientSpace d) = -(u : AmbientSpace d) := by
          have hsq : ‖(x : AmbientSpace d) + (u : AmbientSpace d)‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, norm_coe_unitSphere, norm_coe_unitSphere, real_inner_comm, ← heq]
            ring
          exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        refine ⟨(e₀ : AmbientSpace d), by simpa using he₀,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp e₀.2, ?_⟩
        simp [φ₀, hx_neg]
      · have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht, ht_gt]
        have hsin₀ : Real.sin φ₀ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
        have hsin_pos : 0 < Real.sin φ₀ := hsin₀ ▸ Real.sqrt_pos.mpr h1t
        let w : AmbientSpace d := (x : AmbientSpace d) - t • (u : AmbientSpace d)
        have hw_orth : ⟪(u : AmbientSpace d), w⟫ = 0 := by
          simp [w, inner_sub_right, real_inner_smul_right, ← heq]
        have hw_norm : ‖w‖ = Real.sin φ₀ := by
          have hsq : ‖w‖ ^ 2 = 1 - t ^ 2 := by
            rw [norm_sub_sq_real, norm_coe_unitSphere, norm_smul, Real.norm_eq_abs,
              norm_coe_unitSphere, mul_one, sq_abs, real_inner_smul_right, real_inner_comm, ← heq]
            ring
          rw [hsin₀, ← Real.sqrt_sq (norm_nonneg w), hsq]
        refine ⟨(Real.sin φ₀)⁻¹ • w, ?_, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin_pos.le, hw_norm,
            inv_mul_cancel₀ hsin_pos.ne']
        · rw [real_inner_smul_right, hw_orth, mul_zero]
        · rw [Real.cos_arccos ht_ge ht.le, smul_inv_smul₀ hsin_pos.ne']; simp [w]
    obtain ⟨e, he_norm, he_orth, hx_eq⟩ := hex
    let γ : ℝ → UnitSphere d := fun θ ↦ ⟨Real.cos θ • (u : AmbientSpace d) + Real.sin θ • e, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos θ • (u : AmbientSpace d) + Real.sin θ • e‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_coe_unitSphere, he_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero, add_zero,
          Real.cos_sq_add_sin_sq]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by
        linarith [norm_nonneg (Real.cos θ • (u : AmbientSpace d) + Real.sin θ • e)])⟩
    have hγ_cont : Continuous γ := Continuous.subtype_mk
      ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)) _
    have hγ_φ₀ : γ φ₀ = x := Subtype.ext hx_eq.symm
    have : (𝓝[<] φ₀).NeBot := nhdsLT_neBot φ₀
    refine mem_closure_iff_nhdsWithin_neBot.mpr ?_
    have hlim : Tendsto γ (𝓝[<] φ₀) (𝓝 x) :=
      hγ_φ₀ ▸ (hγ_cont.tendsto φ₀).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ θ in 𝓝[<] φ₀,
        γ θ ∈ {y : UnitSphere d | t < ⟪(u : AmbientSpace d), (y : AmbientSpace d)⟫} := by
      filter_upwards [Ioo_mem_nhdsLT hφ₀_pos] with θ hθ
      simp only [γ, inner_add_right, real_inner_smul_right,
        inner_self_unitSphere, he_orth, mul_one, mul_zero, add_zero]
      rw [← Real.cos_arccos ht_ge ht.le]
      exact Real.strictAntiOn_cos ⟨hθ.1.le, (hθ.2.trans_le hφ₀_le).le⟩ ⟨hφ₀_pos.le, hφ₀_le⟩ hθ.2
    exact neBot_of_le (le_inf hlim (le_principal_iff.mpr hmem))

/-- For every `x₀ ∈ UnitSphere d` and `t < 1`, the open spherical cap `{x | t < ⟪x₀, x⟫}` has
strictly positive surface area measure. -/
theorem sphereMeasure_gt_inner_pos {d : ℕ} (x₀ : UnitSphere d) {t : ℝ} (ht : t < 1) :
    0 < sphereMeasure d {x : UnitSphere d | t < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫} :=
  IsOpen.measure_pos (sphereMeasure d)
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val))
    ⟨x₀, by simp [ht]⟩

end Papers.arxiv_2608_26415
