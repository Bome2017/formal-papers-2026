module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2606_02299.CircleProblem
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Polar Measures and Latitude Disintegration on the Unit Sphere

Formalization of the geodesic metric on `S^d`, pole stabilizer subgroup `SO_v(d + 1)`, polar
Borel measures, and their latitude-equator disintegration, following Section 1.4.1 and the Notation
section of Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials*
(`arXiv:2606.02299v1`).

## Main declarations

* `sphereNorthPole`, `sphereGeodesicDist`, `IsEventuallyNonnegOnSphere`,
  `sphereLastSignChangeRadius`: north pole, geodesic distance `Real.arccos ⟪x, y⟫`, eventual
  nonnegativity on `S^d`, and geodesic radius of last sign change.
* `poleStabilizerSubgroup`, `isClosedOrthogonalSubgroup_poleStabilizerSubgroup`,
  `IsPolarSphereMeasure`, `spherePolarAngle`, `spherePolarUpperHalf`, `spherePolarMeasure`,
  `circleUpperHalfMeasure_spherePolarMeasure`: stabilizer `SO_v(d + 1)`, polar measures, and
  upper-half and symmetric polar parts.
* `poleEquatorEquiv`, `sphereLatitudeLift`, `polarMeasure_eq_map_prod_sphereLatitudeLift`,
  `integral_eq_integral_spherePolarUpperHalf`, `sphereLatitudeAvgCircle`,
  `integral_eq_half_integral_spherePolarMeasure`: latitude parametrization and Proposition
  `prop:decomposition-for-polar-measures`.

## Source correspondence

* Section 1.4.1 (`\label{subsec:polar-measures}`): `poleStabilizerSubgroup`,
  `IsPolarSphereMeasure`, `spherePolarUpperHalf`, `spherePolarMeasure`.
* Notation section (lines 522–526): `circleUpperHalfMeasure_spherePolarMeasure`.
* Proposition `\ref{prop:decomposition-for-polar-measures}` (lines 536–577):
  `polarMeasure_eq_map_prod_sphereLatitudeLift`, `integral_eq_integral_spherePolarUpperHalf`,
  `integral_eq_half_integral_spherePolarMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Metric MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal Pointwise Polynomial RealInnerProductSpace Convex

/-! ### Sphere setup, north pole, and geodesic distance -/

section GeodesicMetric

/-- The canonical north pole `(0, ..., 0, 1)` on `S^d`. -/
def sphereNorthPole (d : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last d) 1, by simp⟩

@[simp, grind =]
theorem coe_sphereNorthPole (d : ℕ) :
    (sphereNorthPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single (Fin.last d) 1 := rfl

theorem inner_sphereNorthPole_right (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪x, (sphereNorthPole d : EuclideanSpace ℝ (Fin (d + 1)))⟫ = x (Fin.last d) := by
  simp [sphereNorthPole, EuclideanSpace.inner_single_right]

theorem inner_sphereNorthPole_left (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin (d + 1))), x⟫ = x (Fin.last d) := by
  simp [sphereNorthPole, EuclideanSpace.inner_single_left]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geodesic distance `Real.arccos ⟪x, y⟫` on the unit sphere `Metric.sphere (0 : E) 1`. -/
def sphereGeodesicDist (x y : sphere (0 : E) 1) : ℝ := Real.arccos ⟪(x : E), (y : E)⟫

theorem sphereGeodesicDist_def (x y : sphere (0 : E) 1) :
    sphereGeodesicDist x y = Real.arccos ⟪(x : E), (y : E)⟫ := rfl

private lemma inner_unitSphere_mem_Icc (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)

theorem sphereGeodesicDist_nonneg (x y : sphere (0 : E) 1) : 0 ≤ sphereGeodesicDist x y :=
  Real.arccos_nonneg _

theorem sphereGeodesicDist_le_pi (x y : sphere (0 : E) 1) : sphereGeodesicDist x y ≤ Real.pi :=
  Real.arccos_le_pi _

@[simp, grind =]
theorem cos_sphereGeodesicDist (x y : sphere (0 : E) 1) :
    Real.cos (sphereGeodesicDist x y) = ⟪(x : E), (y : E)⟫ :=
  Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2

@[simp]
theorem sphereGeodesicDist_self (x : sphere (0 : E) 1) : sphereGeodesicDist x x = 0 := by
  rw [sphereGeodesicDist_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    Real.arccos_one]

theorem sphereGeodesicDist_symm (x y : sphere (0 : E) 1) :
    sphereGeodesicDist x y = sphereGeodesicDist y x := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, real_inner_comm]

@[simp, grind =]
theorem sphereGeodesicDist_eq_zero_iff {x y : sphere (0 : E) 1} :
    sphereGeodesicDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sphereGeodesicDist_self x⟩
  have hcos : ⟪(x : E), (y : E)⟫ = 1 := by rw [← cos_sphereGeodesicDist x y, h, Real.cos_zero]
  exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
    (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).mp hcos)

@[simp]
theorem sphereGeodesicDist_neg_self (x : sphere (0 : E) 1) :
    sphereGeodesicDist x (-x) = Real.pi := by
  rw [sphereGeodesicDist_def, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, Real.arccos_neg_one]

theorem sphereGeodesicDist_northPole_eq (d : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereGeodesicDist (sphereNorthPole d) x =
      Real.arccos ((x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) := by
  rw [sphereGeodesicDist_def, inner_sphereNorthPole_left]

theorem sphereGeodesicDist_lt_iff_cos_lt {x y : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    sphereGeodesicDist x y < r ↔ Real.cos r < ⟪(x : E), (y : E)⟫ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcos := Real.strictAntiOn_cos
      ⟨sphereGeodesicDist_nonneg x y, sphereGeodesicDist_le_pi x y⟩ ⟨hr0, hrpi⟩ h
    rwa [cos_sphereGeodesicDist] at hcos
  · have hacos := Real.strictAntiOn_arccos
      ⟨Real.neg_one_le_cos r, Real.cos_le_one r⟩ (inner_unitSphere_mem_Icc x y) h
    rwa [Real.arccos_cos hr0 hrpi] at hacos

theorem le_sphereGeodesicDist_iff_cos_le {x y : sphere (0 : E) 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    r ≤ sphereGeodesicDist x y ↔ ⟪(x : E), (y : E)⟫ ≤ Real.cos r := by
  rw [← not_lt, ← not_lt, sphereGeodesicDist_lt_iff_cos_lt hr0 hrpi]

@[simp]
theorem sphereGeodesicDist_toHomeomorphSphere (g : E ≃ₗᵢ[ℝ] E) (x y : sphere (0 : E) 1) :
    sphereGeodesicDist (Convex.toHomeomorphSphere g x) (Convex.toHomeomorphSphere g y) =
      sphereGeodesicDist x y := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, Convex.toHomeomorphSphere_apply,
    Convex.toHomeomorphSphere_apply, g.inner_map_map]

/-- Eventual nonnegativity on the unit sphere around `v` with respect to geodesic distance. -/
def IsEventuallyNonnegOnSphere (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) : Prop :=
  IsEventuallyNonnegWith sphereGeodesicDist v f

@[simp, grind =]
theorem isEventuallyNonnegOnSphere_iff {v : sphere (0 : E) 1} {f : sphere (0 : E) 1 → ℝ} :
    IsEventuallyNonnegOnSphere v f ↔
      ∃ r > 0, ∀ x : sphere (0 : E) 1, r ≤ sphereGeodesicDist v x → 0 ≤ f x := Iff.rfl

theorem isEventuallyNonnegOnSphere_always (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    IsEventuallyNonnegOnSphere v f :=
  isEventuallyNonnegWith_of_bounded Real.pi_pos.le (sphereGeodesicDist_le_pi v) f

/-- Geodesic radius of last sign change of `f` on `Metric.sphere (0 : E) 1` around `v`. -/
def sphereLastSignChangeRadius (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) : ℝ :=
  lastSignChangeRadiusWith sphereGeodesicDist v f

theorem sphereLastSignChangeRadius_nonneg (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    0 ≤ sphereLastSignChangeRadius v f := lastSignChangeRadiusWith_nonneg sphereGeodesicDist v f

theorem sphereLastSignChangeRadius_le_pi (v : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    sphereLastSignChangeRadius v f ≤ Real.pi :=
  lastSignChangeRadiusWith_le_of_bounded Real.pi_pos.le (sphereGeodesicDist_le_pi v) f

theorem nonneg_of_sphereLastSignChangeRadius_lt {v : sphere (0 : E) 1}
    {f : sphere (0 : E) 1 → ℝ} {x : sphere (0 : E) 1}
    (h : sphereLastSignChangeRadius v f < sphereGeodesicDist v x) : 0 ≤ f x :=
  nonneg_of_lastSignChangeRadiusWith_lt (isEventuallyNonnegOnSphere_always v f) h

theorem sphereLastSignChangeRadius_le_of_lt {v : sphere (0 : E) 1}
    {f : sphere (0 : E) 1 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x : sphere (0 : E) 1, r < sphereGeodesicDist v x → 0 ≤ f x) :
    sphereLastSignChangeRadius v f ≤ r := lastSignChangeRadiusWith_le_of_lt hr hf

end GeodesicMetric

/-! ### Stabilizer subgroup `SO_v(d + 1)`, polar measures, and disintegration -/

section PolarMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The special orthogonal stabilizer subgroup `SO_v(E)` of rotations fixing `v`. -/
def poleStabilizerSubgroup (v : sphere (0 : E) 1) :
    Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g | g (v : E) = (v : E) ∧ LinearMap.det (g : E →ₗ[ℝ] E) = 1}
  one_mem' := ⟨rfl, LinearMap.det_id⟩
  mul_mem' {g h} hg hh := ⟨by simp [hg.1, hh.1], by
    change LinearMap.det ((g : E →ₗ[ℝ] E).comp (h : E →ₗ[ℝ] E)) = 1
    rw [LinearMap.det_comp, hg.2, hh.2, mul_one]⟩
  inv_mem' {g} hg := ⟨by simpa using (congrArg (g⁻¹ : E ≃ₗᵢ[ℝ] E) hg.1).symm, by
    have hcomp : ((g⁻¹ : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E).comp (g : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id, hg.2, mul_one] at h1; exact h1⟩

@[simp, grind =]
theorem mem_poleStabilizerSubgroup_iff
    {v : sphere (0 : E) 1} {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ poleStabilizerSubgroup v ↔ g (v : E) = (v : E) ∧ LinearMap.det (g : E →ₗ[ℝ] E) = 1 :=
  Iff.rfl

@[simp]
theorem toHomeomorphSphere_poleStabilizer_self
    {v : sphere (0 : E) 1} {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ poleStabilizerSubgroup v) :
    Convex.toHomeomorphSphere g v = v := Subtype.ext hg.1

/-- `SO_v(E)` is a closed subgroup of the orthogonal group `O(E)`. -/
theorem isClosedOrthogonalSubgroup_poleStabilizerSubgroup
    (v : sphere (0 : E) 1) : Convex.IsClosedOrthogonalSubgroup (poleStabilizerSubgroup v) := by
  rw [Convex.isClosedOrthogonalSubgroup_iff]
  have hfix : IsClosed {g : E ≃ₗᵢ[ℝ] E | g (v : E) = (v : E)} :=
    isClosed_eq (Convex.continuous_linearIsometryEquiv_apply_prod.comp
      (continuous_id.prodMk continuous_const)) continuous_const
  have hcont : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ LinearMap.det (g : E →ₗ[ℝ] E)) :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_induced_dom : Continuous fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E))
  exact hfix.inter (isClosed_eq hcont continuous_const)

/-- A Borel measure on `Metric.sphere (0 : E) 1` is a polar measure with pole `v` if it is
invariant under `SO_v(E)`. -/
def IsPolarSphereMeasure [MeasurableSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) : Prop :=
  Convex.IsGroupInvariantMeasure (poleStabilizerSubgroup v) μ

/-- Normalized uniform sphere measure is polar with respect to every pole `v`. -/
theorem isPolarSphereMeasure_uniformSphereMeasure [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : sphere (0 : E) 1) :
    IsPolarSphereMeasure v (uniformSphereMeasure E) := by
  rw [IsPolarSphereMeasure, Convex.isGroupInvariantMeasure_iff, uniformSphereMeasure_def]
  intro g hg
  rw [Measure.map_smul _ (Convex.measurable_toHomeomorphSphere g).aemeasurable,
    Convex.toSphere_volume_isGroupInvariantMeasure (poleStabilizerSubgroup v) g hg]

private lemma reflection_orth_singleton_det [FiniteDimensional ℝ E] {w : E} (hw : w ≠ 0) :
    LinearMap.det ((ℝ ∙ w)ᗮ.reflection : E →ₗ[ℝ] E) = -1 := by
  change LinearMap.det (ℝ ∙ w)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hw, pow_one]

/-- Transitivity of `SO_v(E)` on latitudes `{x | ⟪x, v⟫ = c}` whenever `3 ≤ finrank ℝ E`. -/
theorem exists_mem_poleStabilizerSubgroup_toHomeomorphSphere_eq [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) (v x y : sphere (0 : E) 1)
    (hxy : ⟪(x : E), (v : E)⟫ = ⟪(y : E), (v : E)⟫) :
    ∃ g ∈ poleStabilizerSubgroup v, Convex.toHomeomorphSphere g x = y := by
  set c : ℝ := ⟪(x : E), (v : E)⟫
  let ux : E := (x : E) - c • (v : E)
  let uy : E := (y : E) - c • (v : E)
  have hv_norm : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hux_orth : ⟪(v : E), ux⟫ = 0 := by
    simp [ux, inner_sub_right, inner_smul_right, hv_norm, real_inner_comm (v : E) (x : E), c]
  have huy_orth : ⟪(v : E), uy⟫ = 0 := by
    simp [uy, inner_sub_right, inner_smul_right, hv_norm, real_inner_comm (v : E) (y : E), c, hxy]
  have hx_eq : (x : E) = c • (v : E) + ux := by simp [ux]
  have hy_eq : (y : E) = c • (v : E) + uy := by simp [uy]
  have hnorm_ux : ‖ux‖ = ‖uy‖ := by
    have hsq (z : sphere (0 : E) 1) (uz : E) (hz : (z : E) = c • (v : E) + uz)
        (horth : ⟪(v : E), uz⟫ = 0) : 1 = c ^ 2 + ‖uz‖ ^ 2 := by
      have h1 : ‖(z : E)‖ ^ 2 = c ^ 2 + ‖uz‖ ^ 2 := by
        rw [hz, norm_add_sq_real, inner_smul_left, horth]; simp [norm_smul, hv_norm]
      rwa [norm_eq_of_mem_sphere z, one_pow] at h1
    exact (sq_eq_sq₀ (norm_nonneg ux) (norm_nonneg uy)).mp
      (by linarith [hsq x ux hx_eq hux_orth, hsq y uy hy_eq huy_orth])
  by_cases huxy : ux = uy
  · exact ⟨1, Subgroup.one_mem _, Subtype.ext (by simp [hx_eq, hy_eq, huxy])⟩
  · let R₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (ux - uy))ᗮ.reflection
    have hR₁_v : R₁ (v : E) = (v : E) := Submodule.reflection_mem_subspace_eq_self <|
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (by rw [inner_sub_right, hux_orth, huy_orth, sub_zero])
    have hR₁_x : R₁ (x : E) = (y : E) := by
      rw [hx_eq, map_add, map_smul, hR₁_v, Submodule.reflection_sub hnorm_ux, ← hy_eq]
    let W : Submodule ℝ E := (ℝ ∙ (v : E)) ⊔ (ℝ ∙ uy)
    have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (v : E)) (ℝ ∙ uy)
      have hv1 := finrank_span_singleton (K := ℝ) (show (v : E) ≠ 0 by intro h; simp [h] at hv_norm)
      have huy1 : Module.finrank ℝ (ℝ ∙ uy) ≤ 1 := by
        by_cases huy0 : uy = 0
        · rw [huy0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
        · exact (finrank_span_singleton huy0).le
      dsimp only [W]; omega
    have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [hbot, finrank_bot, add_zero] at hsum; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
    let R₂ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
    have hR₂_v : R₂ (v : E) = (v : E) := Submodule.reflection_mem_subspace_eq_self <|
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.mem_orthogonal W w).mp hw_mem (v : E)
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hR₂_y : R₂ (y : E) = (y : E) := by
      have hR₂_uy : R₂ uy = uy := Submodule.reflection_mem_subspace_eq_self <|
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          ((Submodule.mem_orthogonal W w).mp hw_mem uy
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      rw [hy_eq, map_add, map_smul, hR₂_v, hR₂_uy]
    refine ⟨R₂ * R₁, ⟨by simp [hR₁_v, hR₂_v], ?_⟩, Subtype.ext (by simp [hR₁_x, hR₂_y])⟩
    change LinearMap.det ((R₂ : E →ₗ[ℝ] E).comp (R₁ : E →ₗ[ℝ] E)) = 1
    rw [LinearMap.det_comp, reflection_orth_singleton_det hw_ne,
      reflection_orth_singleton_det (sub_ne_zero.mpr huxy)]; norm_num

/-- Every `SO_v(E)`-invariant sphere function takes equal values on equal latitudes
(`3 ≤ finrank ℝ E`). -/
theorem eq_of_isGroupInvariantSphereFun_of_inner_eq [FiniteDimensional ℝ E] {α : Type*}
    (hdim : 3 ≤ Module.finrank ℝ E) {v : sphere (0 : E) 1} {f : sphere (0 : E) 1 → α}
    (hf : Convex.IsGroupInvariantSphereFun (poleStabilizerSubgroup v) f)
    {x y : sphere (0 : E) 1} (hxy : ⟪(x : E), (v : E)⟫ = ⟪(y : E), (v : E)⟫) : f x = f y := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_poleStabilizerSubgroup_toHomeomorphSphere_eq hdim v x y hxy
  rw [← hgx, hf g hg x]

/-- Polar angle `arccos ⟪x, v⟫ / (2π) ∈ [0, 1 / 2]` on the unit sphere relative to pole `v`. -/
def spherePolarAngle (v x : sphere (0 : E) 1) : ℝ := Real.arccos ⟪(x : E), (v : E)⟫ / (2 * Real.pi)

theorem spherePolarAngle_def (v x : sphere (0 : E) 1) :
    spherePolarAngle v x = Real.arccos ⟪(x : E), (v : E)⟫ / (2 * Real.pi) := rfl

theorem spherePolarAngle_nonneg (v x : sphere (0 : E) 1) : 0 ≤ spherePolarAngle v x :=
  div_nonneg (Real.arccos_nonneg _) (by positivity)

theorem spherePolarAngle_le_half (v x : sphere (0 : E) 1) :
    spherePolarAngle v x ≤ 1 / 2 := by
  rw [spherePolarAngle_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.arccos_le_pi ⟪(x : E), (v : E)⟫]

theorem spherePolarAngle_mem_Icc (v x : sphere (0 : E) 1) :
    spherePolarAngle v x ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨spherePolarAngle_nonneg v x, spherePolarAngle_le_half v x⟩

@[simp]
theorem cos_two_pi_mul_spherePolarAngle (v x : sphere (0 : E) 1) :
    Real.cos (2 * Real.pi * spherePolarAngle v x) = ⟪(x : E), (v : E)⟫ := by
  rw [spherePolarAngle_def, mul_div_cancel₀ _ (by positivity)]
  exact Real.cos_arccos (inner_unitSphere_mem_Icc x v).1 (inner_unitSphere_mem_Icc x v).2

theorem continuous_spherePolarAngle (v : sphere (0 : E) 1) : Continuous (spherePolarAngle v) := by
  unfold spherePolarAngle; fun_prop

theorem measurable_spherePolarAngle [MeasurableSpace E] [BorelSpace E] (v : sphere (0 : E) 1) :
    Measurable (spherePolarAngle v) := (continuous_spherePolarAngle v).measurable

/-- Upper-half polar measure on `ℝ` (supported on `[0, 1 / 2]`) associated to `μ`. -/
def spherePolarUpperHalf [MeasurableSpace E] (v : sphere (0 : E) 1)
    (μ : Measure (sphere (0 : E) 1)) : Measure ℝ := μ.map (spherePolarAngle v)

theorem spherePolarUpperHalf_compl_Icc [MeasurableSpace E] [BorelSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) :
    spherePolarUpperHalf v μ (Icc (0 : ℝ) (1 / 2))ᶜ = 0 := by
  have hpre : spherePolarAngle v ⁻¹' (Icc (0 : ℝ) (1 / 2))ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ hx (spherePolarAngle_mem_Icc v x)
  rw [spherePolarUpperHalf,
    Measure.map_apply (measurable_spherePolarAngle v) measurableSet_Icc.compl, hpre, measure_empty]

instance instIsFiniteMeasureSpherePolarUpperHalf [MeasurableSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (spherePolarUpperHalf v μ) := Measure.isFiniteMeasure_map μ (spherePolarAngle v)

/-- The symmetric polar part `μ_p` on `AddCircle (1 : ℝ)` associated to `μ` with pole `v`. -/
def spherePolarMeasure [MeasurableSpace E] (v : sphere (0 : E) 1)
    (μ : Measure (sphere (0 : E) 1)) : Measure (AddCircle (1 : ℝ)) :=
  (spherePolarUpperHalf v μ).map ((↑) : ℝ → AddCircle (1 : ℝ)) +
    ((spherePolarUpperHalf v μ).map ((↑) : ℝ → AddCircle (1 : ℝ))).map Neg.neg

theorem isSymmetricCircleMeasure_spherePolarMeasure [MeasurableSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) :
    IsSymmetricCircleMeasure (spherePolarMeasure v μ) := by
  rw [isSymmetricCircleMeasure_iff_map_neg, spherePolarMeasure,
    Measure.map_add _ _ measurable_neg, Measure.map_map measurable_neg measurable_neg,
    show Neg.neg ∘ (Neg.neg : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) = id from funext neg_neg,
    Measure.map_id, add_comm]

instance instIsFiniteMeasureSpherePolarMeasure [MeasurableSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (spherePolarMeasure v μ) := by unfold spherePolarMeasure; infer_instance

theorem circleUpperHalfMeasure_spherePolarMeasure [MeasurableSpace E] [BorelSpace E]
    (v : sphere (0 : E) 1) (μ : Measure (sphere (0 : E) 1)) :
    circleUpperHalfMeasure (spherePolarMeasure v μ) = spherePolarUpperHalf v μ := by
  let muHalf : Measure ℝ := spherePolarUpperHalf v μ
  rw [(isSymmetricCircleMeasure_spherePolarMeasure v μ).circleUpperHalfMeasure_eq,
    spherePolarMeasure, Measure.map_add _ _ continuous_norm.measurable]
  have hnorm_ae : (fun t : ℝ ↦ ‖(t : AddCircle (1 : ℝ))‖) =ᵐ[muHalf] id := by
    filter_upwards [ae_iff.mpr (spherePolarUpperHalf_compl_Icc v μ)] with t ht
    rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩),
      abs_of_nonneg ht.1, id_eq]
  have h1 : ((muHalf.map ((↑) : ℝ → AddCircle (1 : ℝ))).map (fun x ↦ ‖x‖)) = muHalf := by
    rw [Measure.map_map continuous_norm.measurable AddCircle.measurable_mk']
    exact (Measure.map_congr hnorm_ae).trans Measure.map_id
  have h2 : (((muHalf.map ((↑) : ℝ → AddCircle (1 : ℝ))).map Neg.neg).map (fun x ↦ ‖x‖)) =
      muHalf := by
    rw [Measure.map_map continuous_norm.measurable measurable_neg,
      show ((fun x : AddCircle (1 : ℝ) ↦ ‖x‖) ∘ Neg.neg) = fun x ↦ ‖x‖ from funext norm_neg, h1]
  rw [h1, h2, ← two_smul ℝ≥0∞, smul_smul, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

end PolarMeasures

/-! ### Latitude lift and Proposition `prop:decomposition-for-polar-measures` -/

section LatitudeDisintegration

private def liftAddCircleOne (f : ℝ → ℝ) (hf : ∀ (k : ℤ) (t : ℝ), f (t + k) = f t) :
    AddCircle (1 : ℝ) → ℝ :=
  Quotient.lift f fun a b hab ↦ by
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa using hk
      linarith
    rw [hb, hf]

theorem finrank_orthogonal_pole {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Module.finrank ℝ (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ = d := by
  have hv0 : (v : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    intro h; have := norm_eq_of_mem_sphere v; simp [h] at this
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))
  rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hsum; omega

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin d)` and `(ℝ ∙ v)ᗮ`. -/
def poleEquatorEquiv {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ :=
  (EuclideanSpace.basisFun (Fin d) ℝ).repr.trans
    ((stdOrthonormalBasis ℝ (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ).reindex
      (finCongr (finrank_orthogonal_pole v))).repr.symm

theorem inner_poleEquatorEquiv_eq_zero {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(v : EuclideanSpace ℝ (Fin (d + 1))),
      (((poleEquatorEquiv v).sphereToEquatorIsometryEquiv x' :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rw [real_inner_comm]
  exact mem_sphereEquator.mp ((poleEquatorEquiv v).sphereToEquatorIsometryEquiv x').2

/-- Latitude parametrization `(θ, x') ↦ cos(2πθ) v + sin(2πθ) e(x')` on `S^d` with pole `v`. -/
def sphereLatitudeLift {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  greatCircle v ((poleEquatorEquiv v).sphereToEquatorIsometryEquiv x' :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (inner_poleEquatorEquiv_eq_zero v x') (2 * Real.pi * θ)

@[simp, grind =]
theorem coe_sphereLatitudeLift {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphereLatitudeLift v θ x' : EuclideanSpace ℝ (Fin (d + 1))) =
      Real.cos (2 * Real.pi * θ) • (v : EuclideanSpace ℝ (Fin (d + 1))) +
        Real.sin (2 * Real.pi * θ) •
          ((poleEquatorEquiv v) (x' : EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [sphereLatitudeLift, coe_greatCircle_apply,
    LinearIsometryEquiv.coe_sphereToEquatorIsometryEquiv_apply]

theorem inner_sphereLatitudeLift_pole {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(sphereLatitudeLift v θ x' : EuclideanSpace ℝ (Fin (d + 1))),
      (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ = Real.cos (2 * Real.pi * θ) :=
  inner_greatCircle_left v _ (inner_poleEquatorEquiv_eq_zero v x') (2 * Real.pi * θ)

theorem spherePolarAngle_sphereLatitudeLift {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    spherePolarAngle v (sphereLatitudeLift v θ x') = θ := by
  rw [spherePolarAngle_def, inner_sphereLatitudeLift_pole,
    Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos]),
    mul_div_cancel_left₀ _ (by positivity)]

private lemma greatCircle_two_pi_mul_add_int {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (m : ℤ) (θ : ℝ) :
    greatCircle p q hpq (2 * Real.pi * (θ + m)) = greatCircle p q hpq (2 * Real.pi * θ) := by
  apply Subtype.ext
  have h2pi : 2 * Real.pi * (θ + m) = 2 * Real.pi * θ + (m : ℝ) * (2 * Real.pi) := by ring
  rw [coe_greatCircle_apply, coe_greatCircle_apply, h2pi,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem sphereLatitudeLift_add_int {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (m : ℤ) (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLatitudeLift v (θ + m) x' = sphereLatitudeLift v θ x' :=
  greatCircle_two_pi_mul_add_int v _ (inner_poleEquatorEquiv_eq_zero v x') m θ

theorem sphereLatitudeLift_neg_neg {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLatitudeLift v (-θ) (-x') = sphereLatitudeLift v θ x' := by
  apply Subtype.ext
  have h2pi : 2 * Real.pi * (-θ) = -(2 * Real.pi * θ) := by ring
  have hneg_x' : ((-x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      EuclideanSpace ℝ (Fin d)) = -(x' : EuclideanSpace ℝ (Fin d)) := rfl
  rw [coe_sphereLatitudeLift, coe_sphereLatitudeLift, h2pi, Real.cos_neg, Real.sin_neg, hneg_x',
    map_neg, Submodule.coe_neg, smul_neg, neg_smul, neg_neg]

theorem continuous_sphereLatitudeLift {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Continuous (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      sphereLatitudeLift v p.1 p.2) := by
  have hcont_val : Continuous (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (sphereLatitudeLift v p.1 p.2 : EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp_rw [coe_sphereLatitudeLift]; fun_prop
  exact Continuous.subtype_mk hcont_val _

private lemma isPolarSphereMeasure_map_prod_latitudeLift {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (muHalf : Measure ℝ) :
    IsPolarSphereMeasure v
      ((muHalf.prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).map
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          sphereLatitudeLift v p.1 p.2)) := by
  rw [IsPolarSphereMeasure, Convex.isGroupInvariantMeasure_iff]
  intro g hg
  let e := poleEquatorEquiv v
  have hinv : ∀ h ∈ poleStabilizerSubgroup v,
      ∀ x ∈ (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1)))),
        h x ∈ (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1)))) := fun h hh x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hh.1]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let g_orth : (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ ≃ₗᵢ[ℝ]
      (ℝ ∙ (v : EuclideanSpace ℝ (Fin (d + 1))))ᗮ :=
    { toFun := fun w ↦ ⟨g (w : EuclideanSpace ℝ (Fin (d + 1))),
        Submodule.orthogonal_invariant_of_invariant hinv g hg _ w.2⟩
      invFun := fun w ↦ ⟨g.symm (w : EuclideanSpace ℝ (Fin (d + 1))),
        Submodule.orthogonal_invariant_of_invariant hinv g⁻¹ (Subgroup.inv_mem _ hg) _ w.2⟩
      left_inv := fun w ↦ Subtype.ext (g.symm_apply_apply _)
      right_inv := fun w ↦ Subtype.ext (g.apply_symm_apply _)
      map_add' := fun w₁ w₂ ↦ Subtype.ext (g.map_add _ _)
      map_smul' := fun c w ↦ Subtype.ext (g.map_smul _ _)
      norm_map' := fun w ↦ g.norm_map _ }
  let g' : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (e.trans g_orth).trans e.symm
  have hcomm : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Convex.toHomeomorphSphere g (sphereLatitudeLift v p.1 p.2) =
        sphereLatitudeLift v p.1 (Convex.toHomeomorphSphere g' p.2) := fun ⟨θ, x'⟩ ↦ by
    apply Subtype.ext
    simp only [Convex.toHomeomorphSphere_apply, coe_sphereLatitudeLift, map_add, map_smul, hg.1]
    congr 2
    exact congrArg Subtype.val
      (show e (Convex.toHomeomorphSphere g' x' : EuclideanSpace ℝ (Fin d)) =
        g_orth (e (x' : EuclideanSpace ℝ (Fin d))) by simp [g', e]).symm
  have hmap_u : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (Convex.toHomeomorphSphere g') = uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    have hsub : (Convex.toHomeomorphSphere g' :
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
        Subtype.map g' fun x hx ↦ by simpa using hx := funext fun u ↦ Subtype.ext rfl
    rw [hsub]; exact g'.map_uniformSphereMeasure
  have hprod_map : (muHalf.prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).map
      (Prod.map id (Convex.toHomeomorphSphere g')) =
        muHalf.prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (Convex.measurable_toHomeomorphSphere g'),
      Measure.map_id, hmap_u]
  rw [Measure.map_map (Convex.measurable_toHomeomorphSphere g)
    (continuous_sphereLatitudeLift v).measurable,
    show Convex.toHomeomorphSphere g ∘
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ sphereLatitudeLift v p.1 p.2) =
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ sphereLatitudeLift v p.1 p.2) ∘
        Prod.map id (Convex.toHomeomorphSphere g') from funext hcomm,
    ← Measure.map_map (continuous_sphereLatitudeLift v).measurable
      (measurable_id.prodMap (Convex.measurable_toHomeomorphSphere g')), hprod_map]

/-- Characterization of any finite polar measure `μ` on `S^d` (`d ≥ 2`) as the pushforward of
`(spherePolarUpperHalf v μ).prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))` under
`sphereLatitudeLift v` (`Proposition prop:decomposition-for-polar-measures`). -/
theorem polarMeasure_eq_map_prod_sphereLatitudeLift {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ) :
    μ = ((spherePolarUpperHalf v μ).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        sphereLatitudeLift v p.1 p.2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let muHalf : Measure ℝ := spherePolarUpperHalf v μ
  let L : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun p ↦ sphereLatitudeLift v p.1 p.2
  let ν := (muHalf.prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).map L
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ L
  have hν_polar : IsPolarSphereMeasure v ν := isPolarSphereMeasure_map_prod_latitudeLift v muHalf
  have hν_map : ν.map (spherePolarAngle v) = muHalf := by
    rw [Measure.map_map (measurable_spherePolarAngle v)
      (continuous_sphereLatitudeLift v).measurable]
    have hae : (spherePolarAngle v ∘ L) =ᵐ[muHalf.prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))] Prod.fst := by
      have hfst : ∀ᵐ p ∂(muHalf.prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))),
          p.1 ∈ Icc (0 : ℝ) (1 / 2) := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
        filter_upwards [ae_iff.mpr (spherePolarUpperHalf_compl_Icc v μ)] with θ hθ
        exact ae_of_all _ fun _ ↦ hθ
      filter_upwards [hfst] with ⟨θ, x'⟩ hθ
      exact spherePolarAngle_sphereLatitudeLift v hθ.1 hθ.2 x'
    rw [Measure.map_congr hae, Measure.map_fst_prod, measure_univ, one_smul]
  refine ((isClosedOrthogonalSubgroup_poleStabilizerSubgroup
    v).measure_eq_iff_forall_isGroupInvariantSphereFun hμ hν_polar).mpr fun f hf ↦ ?_
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let φ : ℝ → ℝ := fun θ ↦ f (sphereLatitudeLift v θ x₀)
  have hφ_cont : Continuous φ := f.continuous.comp
    ((continuous_sphereLatitudeLift v).comp (continuous_id.prodMk continuous_const))
  have hf_eq : ∀ x, f x = φ (spherePolarAngle v x) := fun x ↦
    eq_of_isGroupInvariantSphereFun_of_inner_eq (by rw [finrank_euclideanSpace_fin]; omega) hf
      (by rw [inner_sphereLatitudeLift_pole, cos_two_pi_mul_spherePolarAngle])
  have hint (ρ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
      (hρ : ρ.map (spherePolarAngle v) = muHalf) : ∫ x, f x ∂ρ = ∫ θ, φ θ ∂muHalf := by
    simp_rw [hf_eq]
    rw [← integral_map (measurable_spherePolarAngle v).aemeasurable hφ_cont.aestronglyMeasurable,
      hρ]
  rw [hint μ rfl, hint ν hν_map]

/-- **Proposition `prop:decomposition-for-polar-measures` (upper-half form)**: integration against a
finite polar measure `μ` decomposes over `spherePolarUpperHalf v μ` and the equator `S^{d-1}`. -/
theorem integral_eq_integral_spherePolarUpperHalf {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂μ =
      ∫ θ : ℝ, (∫ x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (sphereLatitudeLift v θ x') ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        ∂(spherePolarUpperHalf v μ) := by
  let L : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun p ↦ sphereLatitudeLift v p.1 p.2
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  conv_lhs => rw [polarMeasure_eq_map_prod_sphereLatitudeLift hd v μ hμ]
  rw [integral_map (continuous_sphereLatitudeLift v).aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (f ∘ L) (Integrable.of_bound
    (hf.comp (continuous_sphereLatitudeLift v)).aestronglyMeasurable C
    (ae_of_all _ fun p ↦ hC (L p) (mem_univ _)))

/-- Equator-averaged profile on `AddCircle (1 : ℝ)` associated to `f : S^d → ℝ` and pole `v`. -/
def sphereLatitudeAvgCircle {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) : AddCircle (1 : ℝ) → ℝ :=
  Quotient.lift (fun θ : ℝ ↦ ∫ x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      f (sphereLatitudeLift v θ x') ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    fun a b hab ↦ by
      obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
      have hb : b = a + (k : ℝ) := by
        have hk' : (k : ℝ) = -a + b := by simpa using hk
        linarith
      rw [hb]; congr 1; ext x'
      rw [add_comm a (k : ℝ), add_comm (k : ℝ) a, sphereLatitudeLift_add_int]

@[simp]
theorem sphereLatitudeAvgCircle_coe {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) (θ : ℝ) :
    sphereLatitudeAvgCircle v f (θ : AddCircle (1 : ℝ)) =
      ∫ x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (sphereLatitudeLift v θ x') ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := rfl

/-- **Proposition `prop:decomposition-for-polar-measures` (circle form)**: integration against a
finite polar measure `μ` equals `1 / 2` times the iterated integral over `AddCircle (1 : ℝ)` against
`spherePolarMeasure v μ` and `S^{d-1}` against `uniformSphereMeasure`. -/
theorem integral_eq_half_integral_spherePolarMeasure {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂μ =
      (1 / 2 : ℝ) * ∫ t : AddCircle (1 : ℝ),
        sphereLatitudeAvgCircle v f t ∂(spherePolarMeasure v μ) := by
  have hg_even : ∀ t : AddCircle (1 : ℝ),
      sphereLatitudeAvgCircle v f (-t) = sphereLatitudeAvgCircle v f t := by
    intro t; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← AddCircle.coe_neg, sphereLatitudeAvgCircle_coe, sphereLatitudeAvgCircle_coe]
    let negS : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
    have hcont_f : Continuous (fun x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        f (sphereLatitudeLift v (-θ) x')) :=
      hf.comp ((continuous_sphereLatitudeLift v).comp (continuous_const.prodMk continuous_id))
    conv_lhs => rw [← (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure]
    rw [integral_map ((LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _).aemeasurable
      hcont_f.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
    have hneg_eq : negS x' = -x' := Subtype.ext rfl
    change f (sphereLatitudeLift v (-θ) (negS x')) = _
    rw [hneg_eq, sphereLatitudeLift_neg_neg]
  have hg_cont : Continuous (sphereLatitudeAvgCircle v f) := by
    unfold sphereLatitudeAvgCircle
    refine Continuous.quotient_lift ?_ _
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact continuous_of_dominated (bound := fun _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ C)
      (fun θ ↦ (hf.comp ((continuous_sphereLatitudeLift v).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun θ ↦ ae_of_all _ fun x' ↦ hC _ (mem_univ _)) (integrable_const C)
      (ae_of_all _ fun x' ↦ hf.comp ((continuous_sphereLatitudeLift v).comp
        (continuous_id.prodMk continuous_const)))
  have hint_eq := (isSymmetricCircleMeasure_spherePolarMeasure
    v μ).integral_eq_two_mul_integral_circleUpperHalfMeasure_of_continuous hg_even hg_cont
  rw [circleUpperHalfMeasure_spherePolarMeasure] at hint_eq
  simp_rw [sphereLatitudeAvgCircle_coe] at hint_eq
  rw [integral_eq_integral_spherePolarUpperHalf hd v μ hμ hf]
  linarith

end LatitudeDisintegration

end Papers.arxiv_2606_02299
