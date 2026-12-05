module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Definitions and Core Comparison Machinery for Sliced and Max-Sliced Wasserstein Distances

Core definitions and comparison machinery for sliced, `k`-sliced, and max-sliced Wasserstein
distances on `EuclideanSpace ℝ (Fin d)`:

1. Euclidean `1`-dimensional slicing maps (`euclideanSliceMap`), the `1`-dimensional CDF formula
   for canonical `MeasureTheory.sphericalSlicedWassersteinEDist`
   (`sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf`), the sphere formula for the max-sliced
   Wasserstein distance (`maxSlicedWassersteinEDist_eq_iSup_sphere`), and
   `SW_{p,1} ≤ W̃_{p,1} ≤ W_p` (`sphericalSlicedWassersteinEDist_le_maxSliced_and_wasserstein`).
2. Stiefel frame projections (`stiefelProjMap`) on
   `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`, Haar probability measure on `O(d)`
   (`orthogonalGroupProbMeasure`), right `O(d)`-equivariance
   (`orthToStiefel`, `stiefelRightAction`), invariant Stiefel measure
   (`stiefelUniformMeasure`), `k`-sliced Wasserstein distance
   (`slicedWassersteinKEDist`), and `k = 1` agreement with
   `MeasureTheory.sphericalSlicedWassersteinEDist`.
3. Voronoi condition (`VoronoiCondition`), nearest-point attainment
   (`exists_dist_eq_infDist`), and Voronoi complexity parameters
   (`voronoiComplexityAt`, `voronoiComplexityK`, `voronoiComplexity`), with lower bound `1` and
   upper bound `|\mathrm{supp}(\nu)|^{1/k}`.
4. Kantorovich–Rubinstein norm (`krNorm`) on signed measures, homogeneity,
   duality identifications with `TauCeti.wassersteinEDist 1`, subadditivity, and pushforward
   contraction.

## Main declarations

- `euclideanSliceMap`, `sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf`,
  `maxSlicedWassersteinEDist_eq_iSup_sphere`,
  `sphericalSlicedWassersteinEDist_le_maxSliced_and_wasserstein`.
- `stiefelProjMap`, `orthogonalGroupProbMeasure`,
  `orthToStiefel`, `stiefelRightAction`,
  `stiefelUniformMeasure`, `slicedWassersteinKEDist`,
  `slicedWassersteinKEDist_one_eq_sphericalSlicedWassersteinEDist`.
- `VoronoiCondition`, `exists_dist_eq_infDist`,
  `voronoiComplexityAt`, `voronoiComplexityK`, `voronoiComplexity`,
  `one_le_voronoiComplexityK`, `voronoiComplexityK_le_encard_rpow`.
- `krNorm`, `krNorm_smul`, `krNorm_eq_wassersteinEDist_one`,
  `wassersteinEDist_one_inv_smul_posPart_negPart`,
  `krNorm_toSignedMeasure_sub_eq_wassersteinEDist_one`,
  `krNorm_add_le`, `krNorm_sum_le`.

## Source correspondence (`arXiv:2608.13374v1`)

- Section 1, Equations (1.2)–(1.3) and `\label{eq:trivial_direction}`:
  `euclideanSliceMap`, `MeasureTheory.sphericalSlicedWassersteinEDist`,
  `sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf`,
  `maxSlicedWassersteinEDist_eq_iSup_sphere`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_le_maxSlicedWassersteinEDist`,
  `MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist`,
  `sphericalSlicedWassersteinEDist_le_maxSliced_and_wasserstein`.
- Section 1, `\label{cond:voronoi}` and `\label{eq:voronoi}`:
  `VoronoiCondition`, `voronoiCondition_def`, `exists_dist_eq_infDist`,
  `exists_edist_eq_infEDist`, `exists_mem_support_dist_eq_infDist`.
- Section 1, `\label{eq:k_def}` and `\label{eq:kk_def}`:
  `voronoiComplexityAt`, `voronoiComplexityK`, `voronoiComplexity`,
  `voronoiComplexity_eq_voronoiComplexityK_one`, `one_le_voronoiComplexityK`,
  `voronoiComplexityK_le_encard_rpow`, `voronoiComplexity_le_encard`.
- Section 1, `\label{eq:swk_def}`:
  `stiefelProjMap`, `orthogonalGroupProbMeasure`, `orthToStiefel`, `stiefelRightAction`,
  `stiefelUniformMeasure`, `slicedWassersteinKEDist`,
  `slicedWassersteinKEDist_one_eq_sphericalSlicedWassersteinEDist`.
- Section 2.2, `\label{def: 1 homg}`:
  `krNorm`, `krNorm_zero`, `krNorm_neg`, `krNorm_smul`, `krNorm_eq_wassersteinEDist_one`,
  `wassersteinEDist_one_inv_smul_posPart_negPart`,
  `krNorm_toSignedMeasure_sub_eq_wassersteinEDist_one`, `krNorm_add_le`, `krNorm_sum_le`,
  `krNorm_map_le`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_13374

/-! ### 1. Euclidean `1`-sliced and max-sliced Wasserstein distances -/

section OneSliced

/-- Directional projection `x ↦ ⟪θ, x⟫_ℝ` onto a unit vector
`θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
def euclideanSliceMap (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ

/-- Definitional unfolding of `euclideanSliceMap`. -/
theorem euclideanSliceMap_def (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSliceMap d θ x = ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by rw [euclideanSliceMap]

@[simp, grind =] theorem euclideanSliceMap_apply (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSliceMap d θ x = ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by rw [euclideanSliceMap]

theorem euclideanSliceMap_zero (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    euclideanSliceMap d θ 0 = 0 := by rw [euclideanSliceMap_apply, inner_zero_right]

/-- Additivity of `euclideanSliceMap` in the vector argument. -/
theorem euclideanSliceMap_add (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanSliceMap d θ (x + y) = euclideanSliceMap d θ x + euclideanSliceMap d θ y := by
  simp only [euclideanSliceMap_apply, inner_add_right]

/-- Subtraction linearity of `euclideanSliceMap` in the vector argument. -/
theorem euclideanSliceMap_sub (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanSliceMap d θ (x - y) = euclideanSliceMap d θ x - euclideanSliceMap d θ y := by
  simp only [euclideanSliceMap_apply, inner_sub_right]

/-- Scalar homogeneity of `euclideanSliceMap` in the vector argument. -/
theorem euclideanSliceMap_smul (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSliceMap d θ (c • x) = c * euclideanSliceMap d θ x := by
  simp only [euclideanSliceMap_apply, real_inner_smul_right]

/-- Joint continuity of `(θ, x) ↦ euclideanSliceMap d θ x` on `𝕊^{d-1} × ℝ^d`. -/
theorem continuous_uncurry_euclideanSliceMap (d : ℕ) :
    Continuous (Function.uncurry (euclideanSliceMap d)) :=
  (continuous_subtype_val.comp continuous_fst).inner continuous_snd

/-- Joint measurability of `(θ, x) ↦ euclideanSliceMap d θ x` on `𝕊^{d-1} × ℝ^d`. -/
theorem measurable_uncurry_euclideanSliceMap (d : ℕ) :
    Measurable (Function.uncurry (euclideanSliceMap d)) :=
  (continuous_uncurry_euclideanSliceMap d).measurable

/-- Measurability of `euclideanSliceMap d θ` for a fixed unit vector `θ`. -/
theorem measurable_euclideanSliceMap (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Measurable (euclideanSliceMap d θ) :=
  (measurable_uncurry_euclideanSliceMap d).of_uncurry_left

/-- Each directional projection `euclideanSliceMap d θ` is `1`-Lipschitz. -/
theorem lipschitzWith_euclideanSliceMap (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    LipschitzWith 1 (euclideanSliceMap d θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← euclideanSliceMap_sub, euclideanSliceMap_apply,
    dist_eq_norm]
  calc |⟪(θ : EuclideanSpace ℝ (Fin d)), x - y⟫_ℝ|
      ≤ ‖(θ : EuclideanSpace ℝ (Fin d))‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    _ = ‖x - y‖ := by rw [norm_eq_of_mem_sphere θ, one_mul]

/-- Cumulative-distribution-function representation of
`MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν` for probability measures `μ, ν` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf (d : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist 1 μ ν =
      ∫⁻ θ, (∫⁻ s, ‖cdf (μ.map (euclideanSliceMap d θ)) s -
          cdf (ν.map (euclideanSliceMap d θ)) s‖ₑ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hslice :
      (fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
        euclideanSliceMap d :=
    funext fun u ↦ funext fun x ↦ (euclideanSliceMap_apply d u x).symm
  rw [sphericalSlicedWassersteinEDist_def, hslice]
  exact slicedWassersteinEDist_one_eq_lintegral_cdf (measurable_uncurry_euclideanSliceMap d) _ μ ν

private theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; inferInstance

/-- On `EuclideanSpace ℝ (Fin d)`, the max-sliced `p`-Wasserstein extended distance of two
probability measures equals the supremum over unit vectors `θ ∈ 𝕊^{d-1}` of the `1`-dimensional
projected `p`-Wasserstein distances. -/
theorem maxSlicedWassersteinEDist_eq_iSup_sphere {d : ℕ} (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    maxSlicedWassersteinEDist p μ ν =
      ⨆ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        TauCeti.wassersteinEDist p (μ.map (euclideanSliceMap d θ))
          (ν.map (euclideanSliceMap d θ)) := by
  rw [maxSlicedWassersteinEDist_eq_iSup_inner]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup_le fun θ ↦ ?_)
  · by_cases hu0 : u = 0
    · subst hu0
      have hconst : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
          fun _ ↦ (0 : ℝ) := funext fun _ ↦ inner_zero_left _
      rw [hconst, Measure.map_const, Measure.map_const, measure_univ, measure_univ,
        TauCeti.wassersteinEDist_self]; exact bot_le
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨‖u‖⁻¹ • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hdecomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ) =
          (fun t : ℝ ↦ ‖u‖ * t) ∘ euclideanSliceMap d θ := by
        ext x; simp only [Function.comp_apply, euclideanSliceMap_apply, θ, real_inner_smul_left]
        rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
      have hm_scale : Measurable (fun t : ℝ ↦ ‖u‖ * t) := by fun_prop
      have hlip_scale : LipschitzWith ‖u‖₊ (fun t : ℝ ↦ ‖u‖ * t) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          rw [coe_nnNorm, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_norm]
      have : IsProbabilityMeasure (μ.map (euclideanSliceMap d θ)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_euclideanSliceMap d θ).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (ν.map (euclideanSliceMap d θ)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_euclideanSliceMap d θ).aemeasurable).2 inferInstance
      rw [hdecomp, ← Measure.map_map hm_scale (measurable_euclideanSliceMap d θ),
        ← Measure.map_map hm_scale (measurable_euclideanSliceMap d θ)]
      refine (TauCeti.wassersteinEDist_map_le_mul measurable_edist hm_scale hlip_scale _ _).trans ?_
      have hu_coe : (‖u‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hu
      refine (mul_le_mul' hu_coe le_rfl).trans ?_; rw [one_mul]
      exact le_iSup (fun θ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        TauCeti.wassersteinEDist p (μ.map (euclideanSliceMap d θ'))
          (ν.map (euclideanSliceMap d θ'))) θ
  · have hslice : euclideanSliceMap d θ = fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ :=
      funext (euclideanSliceMap_apply d θ)
    rw [hslice]
    exact le_iSup₂ (f := fun (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ ≤ 1) ↦
        TauCeti.wassersteinEDist p (μ.map fun x ↦ ⟪u, x⟫_ℝ) (ν.map fun x ↦ ⟪u, x⟫_ℝ))
      (θ : EuclideanSpace ℝ (Fin d)) (norm_eq_of_mem_sphere θ).le

/-- Comparison chain `SW_{p,1}(μ, ν) ≤ W̃_{p,1}(μ, ν) ≤ W_p(μ, ν)` for probability measures `μ, ν`
on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
theorem sphericalSlicedWassersteinEDist_le_maxSliced_and_wasserstein {d : ℕ} (hd : 1 ≤ d)
    (p : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤ maxSlicedWassersteinEDist p μ ν ∧
      maxSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  exact ⟨sphericalSlicedWassersteinEDist_le_maxSlicedWassersteinEDist p μ ν,
    maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure p μ ν⟩

end OneSliced

/-! ### 2. Stiefel projections, invariant uniform measure, and `k`-sliced Wasserstein distance -/

section StiefelSliced

/-- Projection `x ↦ (⟪U_i, x⟫_ℝ)_{i : Fin k}` from `EuclideanSpace ℝ (Fin d)` onto
`EuclideanSpace ℝ (Fin k)` along an orthonormal `k`-frame
`U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`. -/
def stiefelProjMap (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ ⟪U.1 i, x⟫_ℝ)

/-- Definitional equation for `stiefelProjMap`. -/
theorem stiefelProjMap_def (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x : EuclideanSpace ℝ (Fin d)) :
    stiefelProjMap d k U x = WithLp.toLp 2 (fun i : Fin k ↦ ⟪U.1 i, x⟫_ℝ) := by rw [stiefelProjMap]

@[simp, grind =] theorem stiefelProjMap_apply_ofLp (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin k) : (stiefelProjMap d k U x).ofLp i = ⟪U.1 i, x⟫_ℝ := by rw [stiefelProjMap]

@[simp, grind =] theorem stiefelProjMap_zero (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    stiefelProjMap d k U 0 = 0 := by ext i; simp [stiefelProjMap_apply_ofLp]

/-- Additivity of `stiefelProjMap` in the vector argument. -/
theorem stiefelProjMap_add (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stiefelProjMap d k U (x + y) = stiefelProjMap d k U x + stiefelProjMap d k U y := by
  ext i; simp [inner_add_right]

/-- Subtraction linearity of `stiefelProjMap` in the vector argument. -/
theorem stiefelProjMap_sub (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stiefelProjMap d k U (x - y) = stiefelProjMap d k U x - stiefelProjMap d k U y := by
  ext i; simp [inner_sub_right]

/-- Negation linearity of `stiefelProjMap` in the vector argument. -/
theorem stiefelProjMap_neg (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x : EuclideanSpace ℝ (Fin d)) : stiefelProjMap d k U (-x) = -stiefelProjMap d k U x := by
  ext i; simp [inner_neg_right]

/-- Scalar homogeneity of `stiefelProjMap` in the vector argument. -/
theorem stiefelProjMap_smul (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stiefelProjMap d k U (c • x) = c • stiefelProjMap d k U x := by
  ext i; simp [real_inner_smul_right]

/-- Joint continuity of `(U, x) ↦ stiefelProjMap d k U x`. -/
theorem continuous_uncurry_stiefelProjMap (d k : ℕ) :
    Continuous (Function.uncurry (stiefelProjMap d k)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).inner continuous_snd

/-- Joint measurability of `(U, x) ↦ stiefelProjMap d k U x`. -/
theorem measurable_uncurry_stiefelProjMap (d k : ℕ) :
    Measurable (Function.uncurry (stiefelProjMap d k)) :=
  (continuous_uncurry_stiefelProjMap d k).measurable

/-- Measurability of `stiefelProjMap d k U` for a fixed frame `U`. -/
theorem measurable_stiefelProjMap (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) : Measurable (stiefelProjMap d k U) :=
  (measurable_uncurry_stiefelProjMap d k).of_uncurry_left

/-- Continuous linear map packaging `stiefelProjMap d k U`. -/
def stiefelProjCLM (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun := stiefelProjMap d k U
  map_add' := stiefelProjMap_add d k U
  map_smul' := stiefelProjMap_smul d k U
  cont := (continuous_uncurry_stiefelProjMap d k).comp (Continuous.prodMk_right U)

@[simp, grind =] theorem stiefelProjCLM_apply (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) (x : EuclideanSpace ℝ (Fin d)) :
    stiefelProjCLM d k U x = stiefelProjMap d k U x := by rw [stiefelProjCLM]; rfl

/-- Squared Euclidean norm of `stiefelProjMap d k U x` as the sum of squared inner products. -/
theorem norm_stiefelProjMap_sq (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖stiefelProjMap d k U x‖ ^ 2 = ∑ i : Fin k, ⟪U.1 i, x⟫_ℝ ^ 2 := by
  rw [stiefelProjMap_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Bessel contraction `‖stiefelProjMap d k U x‖ ≤ ‖x‖` for every orthonormal `k`-frame `U`. -/
theorem norm_stiefelProjMap_le (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (x : EuclideanSpace ℝ (Fin d)) : ‖stiefelProjMap d k U x‖ ≤ ‖x‖ := by
  have hU : Orthonormal ℝ U.1 := TauCeti.mem_stiefel_iff.mp U.2
  have hsq : ‖stiefelProjMap d k U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_stiefelProjMap_sq]
    simpa [Real.norm_eq_abs, sq_abs] using hU.sum_inner_products_le x
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq)

/-- Every Stiefel projection `stiefelProjMap d k U` is `1`-Lipschitz. -/
theorem lipschitzWith_stiefelProjMap (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    LipschitzWith 1 (stiefelProjMap d k U) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← stiefelProjMap_sub]
  exact norm_stiefelProjMap_le d k U (x - y)

/-- The normalized Haar probability measure on the orthogonal group `O(d)`, obtained by normalizing
`TauCeti.orthogonalGroupMeasure d`. -/
def orthogonalGroupProbMeasure (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  (TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure d

/-- Definitional equation for `orthogonalGroupProbMeasure`. -/
theorem orthogonalGroupProbMeasure_def (d : ℕ) :
    orthogonalGroupProbMeasure d =
      (TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure d := by
  rw [orthogonalGroupProbMeasure]

private theorem orthogonalGroupMeasure_univ_ne_zero (d : ℕ) :
    TauCeti.orthogonalGroupMeasure d Set.univ ≠ 0 := fun h0 ↦ by
  have hpos := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `orthogonalGroupProbMeasure d` is a probability measure for every `d : ℕ`. -/
instance instIsProbabilityMeasureOrthogonalGroupProbMeasure (d : ℕ) :
    IsProbabilityMeasure (orthogonalGroupProbMeasure d) where
  measure_univ := by
    rw [orthogonalGroupProbMeasure_def, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero d) (measure_ne_top _ _)

/-- `orthogonalGroupProbMeasure d` is left-invariant on `O(d)`. -/
instance instIsMulLeftInvariantOrthogonalGroupProbMeasure (d : ℕ) :
    (orthogonalGroupProbMeasure d).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    rw [orthogonalGroupProbMeasure_def, Measure.map_smul, map_mul_left_eq_self]
    exact (measurable_const_mul g).aemeasurable

/-- `orthogonalGroupProbMeasure d` is a Haar measure on `O(d)`. -/
instance instIsHaarMeasureOrthogonalGroupProbMeasure (d : ℕ) :
    (orthogonalGroupProbMeasure d).IsHaarMeasure where
  toIsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact univ isCompact_univ
    (IsProbabilityMeasure.ne_zero (orthogonalGroupProbMeasure d) ∘ Measure.measure_univ_eq_zero.mp)

/-- `orthogonalGroupProbMeasure d` is right-invariant on the compact group `O(d)`. -/
instance instIsMulRightInvariantOrthogonalGroupProbMeasure (d : ℕ) :
    (orthogonalGroupProbMeasure d).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalGroupProbMeasure d)

/-- `orthogonalGroupProbMeasure d` is inversion-invariant on `O(d)`. -/
instance instIsInvInvariantOrthogonalGroupProbMeasure (d : ℕ) :
    (orthogonalGroupProbMeasure d).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalGroupProbMeasure d)

/-- Restriction of an orthogonal matrix `g ∈ O(d)` to the orthonormal `k`-frame of its first `k`
rows (`k ≤ d`). -/
def orthToStiefel (d k : ℕ) (hkd : k ≤ d) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k :=
  ⟨fun i : Fin k ↦ WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hkd i)), by
    classical
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]; intro i j
    have horth : (g : Matrix (Fin d) (Fin d) ℝ) * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp g.2
    have hentry := congr_fun (congr_fun horth (Fin.castLE hkd i)) (Fin.castLE hkd j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa [dotProduct, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hkd).eq_iff] using
      hentry⟩

/-- Definitional equation for the underlying `k`-frame of `orthToStiefel`. -/
theorem orthToStiefel_def (d k : ℕ) (hkd : k ≤ d) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (orthToStiefel d k hkd g).1 =
      fun i : Fin k ↦ WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hkd i)) := by
  rw [orthToStiefel]

@[simp, grind =] theorem orthToStiefel_apply_ofLp (d k : ℕ) (hkd : k ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin k) (j : Fin d) :
    ((orthToStiefel d k hkd g).1 i).ofLp j =
      (g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hkd i) j := by rw [orthToStiefel]

/-- Continuity of `orthToStiefel d k hkd`. -/
theorem continuous_orthToStiefel (d k : ℕ) (hkd : k ≤ d) : Continuous (orthToStiefel d k hkd) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_apply (Fin.castLE hkd i)).comp
    continuous_subtype_val)

/-- Measurability of `orthToStiefel d k hkd`. -/
theorem measurable_orthToStiefel (d k : ℕ) (hkd : k ≤ d) : Measurable (orthToStiefel d k hkd) :=
  (continuous_orthToStiefel d k hkd).measurable

/-- Right action of `h ∈ O(d)` on `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`, corresponding to
right matrix multiplication `U ↦ U h` on `k × d` row-orthonormal matrices. -/
def stiefelRightAction (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (h : Matrix.orthogonalGroup (Fin d) ℝ) : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k :=
  ⟨fun i : Fin k ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv h⁻¹ (U.1 i), by
    rw [TauCeti.mem_stiefel_iff]
    exact (Matrix.UnitaryGroup.toLinearIsometryEquiv h⁻¹).toLinearIsometry.orthonormal_comp_iff.mpr
      (TauCeti.mem_stiefel_iff.mp U.2)⟩

/-- Definitional equation for `stiefelRightAction`. -/
theorem stiefelRightAction_def (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (h : Matrix.orthogonalGroup (Fin d) ℝ) :
    (stiefelRightAction d k U h).1 =
      fun i : Fin k ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv h⁻¹ (U.1 i) := by
  rw [stiefelRightAction]

@[simp, grind =] theorem stiefelRightAction_apply (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (h : Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin k) :
    (stiefelRightAction d k U h).1 i = Matrix.UnitaryGroup.toLinearIsometryEquiv h⁻¹ (U.1 i) := by
  rw [stiefelRightAction]

@[simp, grind =] theorem stiefelRightAction_one (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    stiefelRightAction d k U 1 = U := by
  apply Subtype.ext; funext i; simp [stiefelRightAction_apply]

/-- Right-action associativity for `stiefelRightAction`. -/
theorem stiefelRightAction_mul (d k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (h₁ h₂ : Matrix.orthogonalGroup (Fin d) ℝ) :
    stiefelRightAction d k (stiefelRightAction d k U h₁) h₂ =
      stiefelRightAction d k U (h₁ * h₂) := by
  apply Subtype.ext; funext i; simp [stiefelRightAction_apply, mul_inv_rev]

/-- Continuity of `U ↦ stiefelRightAction d k U h` for fixed `h ∈ O(d)`. -/
theorem continuous_stiefelRightAction (d k : ℕ) (h : Matrix.orthogonalGroup (Fin d) ℝ) :
    Continuous (fun U ↦ stiefelRightAction d k U h) :=
  Continuous.subtype_mk (continuous_pi fun i ↦
    (Matrix.UnitaryGroup.toLinearIsometryEquiv h⁻¹).continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)) _

/-- Measurability of `U ↦ stiefelRightAction d k U h` for fixed `h ∈ O(d)`. -/
theorem measurable_stiefelRightAction (d k : ℕ) (h : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measurable (fun U ↦ stiefelRightAction d k U h) :=
  (continuous_stiefelRightAction d k h).measurable

/-- Compatibility of `stiefelProjMap` with `stiefelRightAction`: `(U h) x = U (h x)`. -/
@[simp, grind =] theorem stiefelProjMap_stiefelRightAction (d k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (h : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stiefelProjMap d k (stiefelRightAction d k U h) x =
      stiefelProjMap d k U (Matrix.UnitaryGroup.toLinearIsometryEquiv h x) := by
  ext i
  simp only [stiefelProjMap_apply_ofLp, stiefelRightAction_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply]
  exact LinearIsometryEquiv.inner_map_eq_flip
    (Matrix.UnitaryGroup.toLinearIsometryEquiv h).symm (U.1 i) x

/-- Right `O(d)`-equivariance of `orthToStiefel`:
`orthToStiefel d k hkd (g * h) = stiefelRightAction d k (orthToStiefel d k hkd g) h`. -/
theorem orthToStiefel_mul (d k : ℕ) (hkd : k ≤ d) (g h : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthToStiefel d k hkd (g * h) = stiefelRightAction d k (orthToStiefel d k hkd g) h := by
  apply Subtype.ext; funext i; ext j
  have hinv : ((h⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (h : Matrix (Fin d) (Fin d) ℝ)ᵀ := rfl
  have hlhs : ((orthToStiefel d k hkd (g * h)).1 i).ofLp j =
      ∑ m : Fin d, (g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hkd i) m *
        (h : Matrix (Fin d) (Fin d) ℝ) m j := by
    rw [orthToStiefel_apply_ofLp, Submonoid.coe_mul, Matrix.mul_apply]
  have hrhs : ((stiefelRightAction d k (orthToStiefel d k hkd g) h).1 i).ofLp j =
      ∑ m : Fin d, (g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hkd i) m *
        (h : Matrix (Fin d) (Fin d) ℝ) m j := by
    rw [stiefelRightAction_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    simp [orthToStiefel_apply_ofLp, hinv, Matrix.mulVec, dotProduct, mul_comm]
  exact hlhs.trans hrhs.symm

/-- The orthogonally invariant uniform probability measure `σ_{d,k}` on the Stiefel manifold
`TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k` (`k ≤ d`), defined as the pushforward of
`orthogonalGroupProbMeasure d` along `orthToStiefel d k hkd`. -/
def stiefelUniformMeasure (d k : ℕ) (hkd : k ≤ d) :
    Measure (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :=
  (orthogonalGroupProbMeasure d).map (orthToStiefel d k hkd)

/-- Definitional equation for `stiefelUniformMeasure`. -/
theorem stiefelUniformMeasure_def (d k : ℕ) (hkd : k ≤ d) :
    stiefelUniformMeasure d k hkd =
      (orthogonalGroupProbMeasure d).map (orthToStiefel d k hkd) := by rw [stiefelUniformMeasure]

/-- `stiefelUniformMeasure d k hkd` is a probability measure whenever `k ≤ d`. -/
instance instIsProbabilityMeasureStiefelUniformMeasure (d k : ℕ) (hkd : k ≤ d) :
    IsProbabilityMeasure (stiefelUniformMeasure d k hkd) := by
  rw [stiefelUniformMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_orthToStiefel d k hkd).aemeasurable).2
    inferInstance

/-- Right `O(d)`-invariance of `stiefelUniformMeasure`. -/
theorem map_stiefelRightAction_stiefelUniformMeasure (d k : ℕ) (hkd : k ≤ d)
    (h : Matrix.orthogonalGroup (Fin d) ℝ) :
    (stiefelUniformMeasure d k hkd).map (fun U ↦ stiefelRightAction d k U h) =
      stiefelUniformMeasure d k hkd := by
  rw [stiefelUniformMeasure_def,
    Measure.map_map (measurable_stiefelRightAction d k h) (measurable_orthToStiefel d k hkd)]
  have hcomp : (fun U ↦ stiefelRightAction d k U h) ∘ orthToStiefel d k hkd =
      orthToStiefel d k hkd ∘ (· * h) := funext fun g ↦ (orthToStiefel_mul d k hkd g h).symm
  rw [hcomp, ← Measure.map_map (measurable_orthToStiefel d k hkd) (measurable_mul_const h),
    map_mul_right_eq_self]

/-- The `k`-sliced `p`-Wasserstein extended distance `SW_{p,k}(μ, ν)` (`k ≤ d`) on
`EuclideanSpace ℝ (Fin d)`. -/
def slicedWassersteinKEDist (d k : ℕ) (hkd : k ≤ d) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  slicedWassersteinEDist p (stiefelProjMap d k) (stiefelUniformMeasure d k hkd) μ ν

/-- Definitional equation for `slicedWassersteinKEDist`. -/
theorem slicedWassersteinKEDist_def (d k : ℕ) (hkd : k ≤ d) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    slicedWassersteinKEDist d k hkd p μ ν =
      slicedWassersteinEDist p (stiefelProjMap d k) (stiefelUniformMeasure d k hkd) μ ν := by
  rw [slicedWassersteinKEDist]

@[simp, grind =] theorem slicedWassersteinKEDist_self (d k : ℕ) (hkd : k ≤ d) (p : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : slicedWassersteinKEDist d k hkd p μ μ = 0 := by
  rw [slicedWassersteinKEDist_def, slicedWassersteinEDist_self]

/-- Symmetry of `slicedWassersteinKEDist`. -/
theorem slicedWassersteinKEDist_comm (d k : ℕ) (hkd : k ≤ d) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    slicedWassersteinKEDist d k hkd p μ ν = slicedWassersteinKEDist d k hkd p ν μ := by
  rw [slicedWassersteinKEDist_def, slicedWassersteinKEDist_def]
  exact slicedWassersteinEDist_comm measurable_edist p _ _ μ ν

/-- Integral representation of `slicedWassersteinKEDist` for `0 < p < ∞` and
probability measures `μ, ν`. -/
theorem slicedWassersteinKEDist_eq_lintegral_rpow {d k : ℕ} (hkd : k ≤ d) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinKEDist d k hkd p μ ν =
      (∫⁻ U, TauCeti.wassersteinEDist p (μ.map (stiefelProjMap d k U))
          (ν.map (stiefelProjMap d k U)) ^ p.toReal
        ∂stiefelUniformMeasure d k hkd) ^ (1 / p.toReal) := by
  rw [slicedWassersteinKEDist_def, slicedWassersteinEDist_eq_lintegral_rpow hp0 hp_top
    (measurable_projectedWassersteinEDist (measurable_uncurry_stiefelProjMap d k) p μ ν
      ).aestronglyMeasurable]
  simp_rw [projectedWassersteinEDist_def]

/-- For probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`, `slicedWassersteinKEDist` is at
most `TauCeti.wassersteinEDist`. -/
theorem slicedWassersteinKEDist_le_wassersteinEDist {d k : ℕ} (hkd : k ≤ d) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinKEDist d k hkd p μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  by_cases hp : p = 0
  · subst hp
    rw [slicedWassersteinKEDist_def,
      slicedWassersteinEDist_exponent_zero_of_uncurry (measurable_uncurry_stiefelProjMap d k)]
    exact bot_le
  · rw [slicedWassersteinKEDist_def, slicedWassersteinEDist_def]
    have hconst : eLpNorm (fun _ : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ↦
        TauCeti.wassersteinEDist p μ ν) p (stiefelUniformMeasure d k hkd) =
        TauCeti.wassersteinEDist p μ ν := by
      rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
        eNorm_eq_self, mul_one]
    rw [← hconst]
    refine eLpNorm_mono_eNorm
      (measurable_projectedWassersteinEDist (measurable_uncurry_stiefelProjMap d k) p μ ν
        ).aestronglyMeasurable fun U ↦ ?_
    simpa only [eNorm_eq_self, projectedWassersteinEDist_def, ENNReal.coe_one, one_mul] using
      TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_stiefelProjMap d k U)
        (lipschitzWith_stiefelProjMap d k U) μ ν

private theorem map_orthogonalGroupLastColumn_orthogonalGroupProbMeasure (m : ℕ) :
    (orthogonalGroupProbMeasure (m + 1)).map (TauCeti.orthogonalGroupLastColumn m) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [orthogonalGroupProbMeasure_def, Measure.map_smul,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure,
    TauCeti.orthogonalGroupMeasure_univ_succ, TauCeti.Probability.uniformSphereMeasure_def,
    smul_smul, ENNReal.mul_inv (Or.inl (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero
      _))) (Or.inl (measure_ne_top _ _)), mul_assoc,
    ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero m) (measure_ne_top _ _), mul_one]
  exact (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable

/-- Pushing `stiefelUniformMeasure d 1 h1d` forward to the `0`th frame vector recovers the uniform
probability measure on the unit sphere `𝕊^{d-1}`. -/
theorem map_stiefelProj_stiefelUniformMeasure_one {d : ℕ} (h1d : 1 ≤ d) :
    (stiefelUniformMeasure d 1 h1d).map
        (TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) 1 0) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1d
  have hm_proj : Measurable (TauCeti.stiefelProj (EuclideanSpace ℝ (Fin (m + 1))) 1 0) :=
    (TauCeti.continuous_stiefelProj 0).measurable
  have hm_orth : Measurable (orthToStiefel (m + 1) 1 h1d) :=
    measurable_orthToStiefel (m + 1) 1 h1d
  rw [stiefelUniformMeasure_def, Measure.map_map hm_proj hm_orth]
  let P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    ⟨(Equiv.swap (0 : Fin (m + 1)) (Fin.last m)).permMatrix ℝ,
      Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  have hm_inv : Measurable (Inv.inv : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → _) :=
    continuous_inv.measurable
  have hm_mul : Measurable (· * P) := measurable_mul_const P
  have hpres : ((orthogonalGroupProbMeasure (m + 1)).map (· * P)).map Inv.inv =
      orthogonalGroupProbMeasure (m + 1) := by
    rw [map_mul_right_eq_self, Measure.map_inv_eq_self]
  rw [← hpres, Measure.map_map (hm_proj.comp hm_orth) hm_inv,
    Measure.map_map ((hm_proj.comp hm_orth).comp hm_inv) hm_mul]
  have hcomp : ((TauCeti.stiefelProj (EuclideanSpace ℝ (Fin (m + 1))) 1 0 ∘
      orthToStiefel (m + 1) 1 h1d) ∘ Inv.inv) ∘ (· * P) =
      TauCeti.orthogonalGroupLastColumn m := by
    funext g; apply Subtype.ext; ext j
    have hinv : (((g * P)⁻¹ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
        ((g * P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ := rfl
    simp only [Function.comp_apply, TauCeti.coe_stiefelProj, orthToStiefel_apply_ofLp, hinv,
      Matrix.transpose_apply, Submonoid.coe_mul, Matrix.mul_apply, P, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    simp [Matrix.mulVec, dotProduct, Fin.castLE, Equiv.swap_apply_eq_iff]
  rw [hcomp]
  exact map_orthogonalGroupLastColumn_orthogonalGroupProbMeasure m

private def euclideanSpaceFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun y := y.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv y := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' y := by
    change ‖y.ofLp 0‖ = ‖y‖; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

@[simp] private theorem euclideanSpaceFinOneEquiv_apply (y : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFinOneEquiv y = y.ofLp 0 := rfl

/-- Agreement at `k = 1`: for `1 ≤ d` and probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`,
the `k`-sliced Wasserstein distance `SW_{p,1}` over the Stiefel manifold `G_{d,1}` agrees with the
canonical sphere-averaged `1`-sliced Wasserstein distance
`MeasureTheory.sphericalSlicedWassersteinEDist`. -/
theorem slicedWassersteinKEDist_one_eq_sphericalSlicedWassersteinEDist {d : ℕ} (h1d : 1 ≤ d)
    (p : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinKEDist d 1 h1d p μ ν = sphericalSlicedWassersteinEDist p μ ν := by
  let π₀ := TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) 1 0
  have hslice :
      (fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
        euclideanSliceMap d :=
    funext fun u ↦ funext fun x ↦ (euclideanSliceMap_apply d u x).symm
  have hproj : ∀ U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 1,
      projectedWassersteinEDist p (stiefelProjMap d 1 U) μ ν =
        projectedWassersteinEDist p (euclideanSliceMap d (π₀ U)) μ ν := fun U ↦ by
    have heq : euclideanSpaceFinOneEquiv ∘ stiefelProjMap d 1 U = euclideanSliceMap d (π₀ U) := by
      funext x; simp [π₀]
    have hemb : MeasurableEmbedding euclideanSpaceFinOneEquiv :=
      euclideanSpaceFinOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [projectedWassersteinEDist_def, projectedWassersteinEDist_def, ← heq,
      ← Measure.map_map hemb.measurable (measurable_stiefelProjMap d 1 U),
      ← Measure.map_map hemb.measurable (measurable_stiefelProjMap d 1 U),
      TauCeti.wassersteinEDist_map_eq hemb euclideanSpaceFinOneEquiv.isometry]
  rw [slicedWassersteinKEDist_def, sphericalSlicedWassersteinEDist_def, hslice,
    slicedWassersteinEDist_def, slicedWassersteinEDist_def,
    ← map_stiefelProj_stiefelUniformMeasure_one h1d,
    eLpNorm_map_measure (measurable_projectedWassersteinEDist
      (measurable_uncurry_euclideanSliceMap d) p μ ν).aestronglyMeasurable
      (TauCeti.continuous_stiefelProj 0).measurable.aemeasurable]
  exact eLpNorm_congr_ae (.of_forall hproj)

end StiefelSliced

/-! ### 3. Voronoi condition and Voronoi complexity parameters -/

section Voronoi

/-- Voronoi nearest-neighbor coupling condition on `EuclideanSpace ℝ (Fin d)`: there exists a
coupling `γ` of `μ` and `ν` under which `dist p.1 p.2 = Metric.infDist p.1 ν.support` holds
`γ`-almost everywhere. -/
def VoronoiCondition {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    TauCeti.IsCoupling γ μ ν ∧ ∀ᵐ p ∂γ, dist p.1 p.2 = Metric.infDist p.1 ν.support

/-- Definitional characterization of `VoronoiCondition`. -/
theorem voronoiCondition_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    VoronoiCondition μ ν ↔
      ∃ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        TauCeti.IsCoupling γ μ ν ∧ ∀ᵐ p ∂γ, dist p.1 p.2 = Metric.infDist p.1 ν.support := by
  rw [VoronoiCondition]

/-- Reflexivity of `VoronoiCondition` for any measure `μ` on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem voronoiCondition_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    VoronoiCondition μ μ := by
  rw [voronoiCondition_def]
  refine ⟨TauCeti.graphPlan id μ, TauCeti.isCoupling_graphPlan_id μ, ?_⟩
  have hdiag : ∀ᵐ p ∂TauCeti.graphPlan id μ, p.2 = p.1 :=
    TauCeti.ae_snd_eq_graphPlan aemeasurable_id
  have hsupp : ∀ᵐ p ∂TauCeti.graphPlan id μ, p.1 ∈ μ.support :=
    (TauCeti.isCoupling_graphPlan_id μ).measurePreserving_fst.quasiMeasurePreserving.ae
      (Filter.eventually_mem_set.mpr μ.support_mem_ae)
  filter_upwards [hdiag, hsupp] with p hp hps
  rw [hp, dist_self, eq_comm]; exact Metric.infDist_zero_of_mem hps

/-- On `EuclideanSpace ℝ (Fin d)`, `Metric.infDist x Y` is attained on any closed nonempty set
`Y`. -/
theorem exists_dist_eq_infDist {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : IsClosed Y) (hne : Y.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Y, dist x y = Metric.infDist x Y := by
  obtain ⟨y, hy, hdist⟩ := hY.exists_infDist_eq_dist hne x; exact ⟨y, hy, hdist.symm⟩

/-- Extended-distance form of nearest-point attainment on closed nonempty subsets of
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_edist_eq_infEDist {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : IsClosed Y) (hne : Y.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Y, edist x y = Metric.infEDist x Y := by
  obtain ⟨y, hy, hdist⟩ := exists_dist_eq_infDist hY hne x
  refine ⟨y, hy, ?_⟩; rw [edist_dist, hdist, Metric.infDist]
  exact ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)

/-- For any measure `ν` on `EuclideanSpace ℝ (Fin d)` with nonempty support, every `x` admits a
nearest point `y ∈ ν.support` realizing `Metric.infDist x ν.support`. -/
theorem exists_mem_support_dist_eq_infDist {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hne : ν.support.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ y ∈ ν.support, dist x y = Metric.infDist x ν.support :=
  exists_dist_eq_infDist ν.isClosed_support hne x

/-- Pointwise `k`-dimensional Voronoi complexity profile
`d(x, Y) * (∑_{y ∈ Y} d(x, y)⁻¹ ^ k) ^ (1 / k)` in `ℝ≥0∞`. -/
def voronoiComplexityAt {d : ℕ} (k : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  Metric.infEDist x Y * (∑' y : Y, (edist x (y : EuclideanSpace ℝ (Fin d)))⁻¹ ^ k) ^ (1 / (k : ℝ))

/-- Definitional equation for `voronoiComplexityAt`. -/
theorem voronoiComplexityAt_def {d : ℕ} (k : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    voronoiComplexityAt k Y x =
      Metric.infEDist x Y *
        (∑' y : Y, (edist x (y : EuclideanSpace ℝ (Fin d)))⁻¹ ^ k) ^ (1 / (k : ℝ)) := by
  rw [voronoiComplexityAt]

/-- The `k`-dimensional Voronoi complexity parameter `K^{(k)}_{\mu,\nu}` in `ℝ≥0∞`, equal to `1`
when `μ ν.supportᶜ = 0` and otherwise the `μ.restrict ν.supportᶜ`-essential supremum of
`voronoiComplexityAt k ν.support`. -/
def voronoiComplexityK {d : ℕ} (k : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  if μ ν.supportᶜ = 0 then 1 else essSup (voronoiComplexityAt k ν.support) (μ.restrict ν.supportᶜ)

/-- Definitional equation for `voronoiComplexityK`. -/
theorem voronoiComplexityK_def {d : ℕ} (k : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    voronoiComplexityK k μ ν =
      if μ ν.supportᶜ = 0 then 1
      else essSup (voronoiComplexityAt k ν.support) (μ.restrict ν.supportᶜ) := by
  rw [voronoiComplexityK]

/-- The `1`-dimensional Voronoi complexity parameter `K_{\mu,\nu} := K^{(1)}_{\mu,\nu}`. -/
def voronoiComplexity {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  voronoiComplexityK 1 μ ν

/-- Definitional equation for `voronoiComplexity`. -/
theorem voronoiComplexity_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    voronoiComplexity μ ν = voronoiComplexityK 1 μ ν := by rw [voronoiComplexity]

/-- `voronoiComplexity` agrees with `voronoiComplexityK` at `k = 1`. -/
@[simp, grind =] theorem voronoiComplexity_eq_voronoiComplexityK_one {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    voronoiComplexity μ ν = voronoiComplexityK 1 μ ν := by rw [voronoiComplexity]

/-- If `μ` assigns full probability mass `1` to `ν.support`, then `voronoiComplexityK k μ ν = 1`. -/
theorem voronoiComplexityK_eq_one_of_measure_support_eq_one {d : ℕ} (k : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ν.support = 1) :
    voronoiComplexityK k μ ν = 1 := by
  have hcompl : μ ν.supportᶜ = 0 := by
    rw [prob_compl_eq_one_sub ν.isClosed_support.measurableSet, hμ, tsub_self]
  rw [voronoiComplexityK_def, ite_eq_left hcompl]

/-- Pointwise lower bound `1 ≤ voronoiComplexityAt k Y x` for `1 ≤ k`, closed nonempty `Y`, and
`x ∉ Y`, witnessed by a nearest point of `Y` to `x`. -/
theorem one_le_voronoiComplexityAt_of_notMem {d k : ℕ} (hk : 1 ≤ k)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsClosed Y) (hne : Y.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Y) : 1 ≤ voronoiComplexityAt k Y x := by
  obtain ⟨y, hy, hed⟩ := exists_edist_eq_infEDist hY hne x
  have hd0 : Metric.infEDist x Y ≠ 0 := by rwa [Ne, ← Metric.mem_iff_infEDist_zero_of_closed hY]
  have hdtop : Metric.infEDist x Y ≠ ∞ := Metric.infEDist_ne_top hne
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ((Metric.infEDist x Y)⁻¹ ^ k) ^ (1 / (k : ℝ)) = (Metric.infEDist x Y)⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hk_pos.ne',
      ENNReal.rpow_one]
  rw [voronoiComplexityAt_def, ← ENNReal.mul_inv_cancel hd0 hdtop]; gcongr; rw [← hterm, ← hed]
  exact ENNReal.rpow_le_rpow
    (le_tsum (fun z : Y ↦ (edist x (z : EuclideanSpace ℝ (Fin d)))⁻¹ ^ k) ⟨y, hy⟩) (by positivity)

/-- Lower bound `1 ≤ voronoiComplexityK k μ ν` for `1 ≤ k` and `ν.support.Nonempty`. -/
theorem one_le_voronoiComplexityK {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.support.Nonempty) : 1 ≤ voronoiComplexityK k μ ν := by
  rw [voronoiComplexityK_def]; split_ifs with h0
  · exact le_rfl
  · by_contra! hlt
    have hae_false : ∀ᵐ _ ∂μ.restrict ν.supportᶜ, False := by
      filter_upwards
        [ae_le_essSup (μ := μ.restrict ν.supportᶜ) (f := voronoiComplexityAt k ν.support),
          ae_restrict_mem ν.isClosed_support.measurableSet.compl] with x hx_le hx_mem
      exact not_le_of_gt (hx_le.trans_lt hlt)
        (one_le_voronoiComplexityAt_of_notMem hk ν.isClosed_support hν hx_mem)
    rw [ae_iff] at hae_false; simp only [not_false_eq_true, Set.ofPred_true] at hae_false
    exact h0 (Measure.restrict_apply_univ _ ▸ hae_false)

/-- Lower bound `1 ≤ voronoiComplexity μ ν` when `ν.support.Nonempty`. -/
theorem one_le_voronoiComplexity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.support.Nonempty) :
    1 ≤ voronoiComplexity μ ν := one_le_voronoiComplexityK le_rfl μ hν

/-- Pointwise cardinality upper bound
`voronoiComplexityAt k Y x ≤ (Y.encard : ℝ≥0∞) ^ (1 / k)` for `1 ≤ k`. -/
theorem voronoiComplexityAt_le_encard_rpow {d k : ℕ} (hk : 1 ≤ k)
    (Y : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    voronoiComplexityAt k Y x ≤ (Y.encard : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
  by_cases hd0 : Metric.infEDist x Y = 0
  · simp [voronoiComplexityAt_def, hd0]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hd_rpow : Metric.infEDist x Y = (Metric.infEDist x Y ^ k) ^ (1 / (k : ℝ)) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hk_pos.ne',
        ENNReal.rpow_one]
    rw [voronoiComplexityAt_def]; conv_lhs => rw [hd_rpow]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.tsum_mul_left]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← ENNReal.tsum_set_one Y]; refine tsum_le_tsum fun y ↦ ?_
    rw [← mul_pow]; refine pow_le_one' ?_ k
    have hle : Metric.infEDist x Y ≤ edist x y.1 := Metric.infEDist_le_edist_of_mem y.2
    have hy0 : edist x y.1 ≠ 0 := fun h ↦ hd0 (nonpos_iff_eq_zero.mp (hle.trans_eq h))
    calc Metric.infEDist x Y * (edist x y.1)⁻¹ ≤ edist x y.1 * (edist x y.1)⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel hy0 (edist_ne_top x y.1)

/-- Cardinality upper bound `voronoiComplexityK k μ ν ≤ (ν.support.encard : ℝ≥0∞) ^ (1 / k)` for
`1 ≤ k` and `ν.support.Nonempty`. -/
theorem voronoiComplexityK_le_encard_rpow {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.support.Nonempty) :
    voronoiComplexityK k μ ν ≤ (ν.support.encard : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
  rw [voronoiComplexityK_def]; split_ifs with h0
  · have hcard : (1 : ℝ≥0∞) ≤ (ν.support.encard : ℝ≥0∞) := by
      exact_mod_cast Set.one_le_encard_iff_nonempty.mpr hν
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hcard (by positivity)
  · exact essSup_le_of_ae_le _ (.of_forall fun x ↦ voronoiComplexityAt_le_encard_rpow hk _ x)

/-- Cardinality upper bound `voronoiComplexity μ ν ≤ (ν.support.encard : ℝ≥0∞)` when
`ν.support.Nonempty`. -/
theorem voronoiComplexity_le_encard {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.support.Nonempty) :
    voronoiComplexity μ ν ≤ (ν.support.encard : ℝ≥0∞) := by
  simpa using voronoiComplexityK_le_encard_rpow le_rfl μ hν

end Voronoi

/-! ### 4. Kantorovich–Rubinstein norm on signed measures -/

section KantorovichRubinsteinBasic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Kantorovich–Rubinstein extended norm of a signed measure `σ` on a pseudometric measurable
space `X`, defined as the supremum over `1`-Lipschitz real functions `f` of
`ENNReal.ofReal (∫ x, f x ∂σ⁺ - ∫ x, f x ∂σ⁻)`. -/
def krNorm (σ : SignedMeasure X) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
    ENNReal.ofReal
      (∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart)

/-- Definitional equation for `krNorm`. -/
theorem krNorm_def (σ : SignedMeasure X) :
    krNorm σ =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal
          (∫ x, f x ∂σ.toJordanDecomposition.posPart -
            ∫ x, f x ∂σ.toJordanDecomposition.negPart) := by rw [krNorm]

/-- Every `1`-Lipschitz test function bounds `krNorm` from below. -/
theorem le_krNorm (σ : SignedMeasure X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ENNReal.ofReal
      (∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart) ≤
      krNorm σ := by
  rw [krNorm_def]
  exact le_iSup₂ (f := fun (f : X → ℝ) (_ : LipschitzWith 1 f) ↦
    ENNReal.ofReal
      (∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart)) f hf

@[simp, grind =] theorem krNorm_zero : krNorm (0 : SignedMeasure X) = 0 := by
  simp [krNorm_def, SignedMeasure.toJordanDecomposition_zero]

@[simp, grind =] theorem krNorm_neg (σ : SignedMeasure X) : krNorm (-σ) = krNorm σ := by
  rw [krNorm_def, krNorm_def, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun f hf ↦ ?_) <;>
    refine le_iSup₂_of_le (-f) hf.neg (le_of_eq ?_) <;>
    simp [integral_neg, sub_eq_add_neg, add_comm]

/-- Positive `ℝ≥0`-homogeneity of `krNorm`. -/
@[simp, grind =] theorem krNorm_nnreal_smul (c : ℝ≥0) (σ : SignedMeasure X) :
    krNorm (c • σ) = (c : ℝ≥0∞) * krNorm σ := by
  rw [krNorm_def, krNorm_def, SignedMeasure.toJordanDecomposition_smul,
    JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    gcongr
    exact le_iSup₂ (f := fun (f : X → ℝ) (_ : LipschitzWith 1 f) ↦
      ENNReal.ofReal (∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart)) f hf
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · rw [ENNReal.mul_iSup]; refine iSup_le fun f ↦ ?_
      by_cases hf : LipschitzWith 1 f
      · rw [iSup_pos hf, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
        refine le_iSup₂_of_le f hf (le_of_eq ?_)
        rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
          NNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_sub]
      · simp [hf]

/-- Positive real homogeneity of `krNorm` (`0 ≤ c`). -/
theorem krNorm_smul {c : ℝ} (hc : 0 ≤ c) (σ : SignedMeasure X) :
    krNorm (c • σ) = ENNReal.ofReal c * krNorm σ := by
  lift c to ℝ≥0 using hc; rw [← NNReal.smul_def, krNorm_nnreal_smul, ENNReal.ofReal_coe_nnreal]

end KantorovichRubinsteinBasic

section KantorovichRubinsteinHelpers

private theorem integral_posPart_sub_negPart_eq_of_eq_toSignedMeasure_sub
    {X : Type*} [MeasurableSpace X] {σ : SignedMeasure X} {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hσ : σ = μ.toSignedMeasure - ν.toSignedMeasure) {f : X → ℝ}
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart =
      ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  subst hσ
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have hsub := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν)
  have hadd_sm : ((μ - ν) + ν).toSignedMeasure = ((ν - μ) + μ).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_comm (ν - μ).toSignedMeasure]
    exact (sub_eq_sub_iff_add_eq_add.mp hsub).symm
  have hadd : (μ - ν) + ν = (ν - μ) + μ := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hadd_sm
  have hf_sub₁ : Integrable f (μ - ν) := hfμ.mono_measure Measure.sub_le
  have hf_sub₂ : Integrable f (ν - μ) := hfν.mono_measure Measure.sub_le
  have hint := congr_arg (fun ρ : Measure X ↦ ∫ x, f x ∂ρ) hadd
  rw [integral_add_measure hf_sub₁ hfν, integral_add_measure hf_sub₂ hfμ] at hint
  linarith

private theorem posPart_univ_eq_negPart_univ_of_apply_univ_eq_zero
    {X : Type*} [MeasurableSpace X] {σ : SignedMeasure X} (hσ : σ Set.univ = 0) :
    σ.toJordanDecomposition.posPart Set.univ = σ.toJordanDecomposition.negPart Set.univ := by
  have hreal := σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  rw [hσ, eq_comm, sub_eq_zero, measureReal_eq_measureReal_iff] at hreal; exact hreal

private theorem toSignedMeasure_add_jordan {X : Type*} [MeasurableSpace X]
    (σ₁ σ₂ : SignedMeasure X) :
    σ₁ + σ₂ =
      (σ₁.toJordanDecomposition.posPart + σ₂.toJordanDecomposition.posPart).toSignedMeasure -
        (σ₁.toJordanDecomposition.negPart + σ₂.toJordanDecomposition.negPart).toSignedMeasure := by
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_sub_add_comm]
  exact congr_arg₂ (· + ·) σ₁.toSignedMeasure_toJordanDecomposition.symm
    σ₂.toSignedMeasure_toJordanDecomposition.symm

end KantorovichRubinsteinHelpers

section KantorovichRubinsteinDuality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

private theorem wassersteinEDist_one_eq_iSup_of_measure_univ_eq
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  by_cases hM0 : μ Set.univ = 0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hM0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hM0)
    subst hμ0 hν0; rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]; simp
  · set M := μ Set.univ
    have hMtop : M ≠ ∞ := measure_ne_top μ Set.univ
    let μ' : Measure X := M⁻¹ • μ; let ν' : Measure X := M⁻¹ • ν
    have : IsProbabilityMeasure μ' :=
      ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hMtop]⟩
    have : IsProbabilityMeasure ν' :=
      ⟨by rw [_root_.smul_apply, smul_eq_mul, ← hmass, ENNReal.inv_mul_cancel hM0 hMtop]⟩
    have hμ'_mom : TauCeti.HasFiniteMoment 1 μ' := hμ.smul_measure (ENNReal.inv_ne_top.mpr hM0)
    have hν'_mom : TauCeti.HasFiniteMoment 1 ν' := hν.smul_measure (ENNReal.inv_ne_top.mpr hM0)
    have hscale_μ : M • μ' = μ := by rw [smul_smul, ENNReal.mul_inv_cancel hM0 hMtop, one_smul]
    have hscale_ν : M • ν' = ν := by rw [smul_smul, ENNReal.mul_inv_cancel hM0 hMtop, one_smul]
    have hW : TauCeti.wassersteinEDist 1 μ ν = M * TauCeti.wassersteinEDist 1 μ' ν' := by
      conv_lhs => rw [← hscale_μ, ← hscale_ν]
      simpa using TauCeti.wassersteinEDist_smul (p := 1) hM0 hMtop (μ := μ') (ν := ν')
    rw [hW, TauCeti.wassersteinEDist_one_eq_iSup hμ'_mom hν'_mom, ENNReal.mul_iSup]
    refine iSup_congr fun f ↦ ?_
    by_cases hf : LipschitzWith 1 f
    · rw [iSup_pos hf, iSup_pos hf]
      have hint_μ : ∫ x, f x ∂μ = M.toReal * ∫ x, f x ∂μ' := by
        conv_lhs => rw [← hscale_μ]; rw [integral_smul_measure, smul_eq_mul]
      have hint_ν : ∫ x, f x ∂ν = M.toReal * ∫ x, f x ∂ν' := by
        conv_lhs => rw [← hscale_ν]; rw [integral_smul_measure, smul_eq_mul]
      rw [hint_μ, hint_ν, ← mul_sub, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hMtop]
    · simp [hf]

/-- **Kantorovich–Rubinstein duality for zero-mass signed measures.** For a signed measure `σ` with
`σ Set.univ = 0` on a second-countable standard Borel pseudometric space whose Jordan parts have
finite first moments, `krNorm σ` equals `TauCeti.wassersteinEDist 1 σ⁺ σ⁻`. -/
theorem krNorm_eq_wassersteinEDist_one {σ : SignedMeasure X} (hσ : σ Set.univ = 0)
    (hpos : TauCeti.HasFiniteMoment 1 σ.toJordanDecomposition.posPart)
    (hneg : TauCeti.HasFiniteMoment 1 σ.toJordanDecomposition.negPart) :
    krNorm σ =
      TauCeti.wassersteinEDist 1 σ.toJordanDecomposition.posPart
        σ.toJordanDecomposition.negPart := by
  rw [krNorm_def,
    wassersteinEDist_one_eq_iSup_of_measure_univ_eq
      (posPart_univ_eq_negPart_univ_of_apply_univ_eq_zero hσ) hpos hneg]

/-- Normalized Kantorovich–Rubinstein identity: when `σ Set.univ = 0` and
`M := σ.toJordanDecomposition.posPart Set.univ ≠ 0`, normalizing `σ⁺` and `σ⁻` by `M⁻¹` scales
`krNorm σ` by `M⁻¹`. -/
theorem wassersteinEDist_one_inv_smul_posPart_negPart {σ : SignedMeasure X}
    (hσ : σ Set.univ = 0) (hM : σ.toJordanDecomposition.posPart Set.univ ≠ 0)
    (hpos : TauCeti.HasFiniteMoment 1 σ.toJordanDecomposition.posPart)
    (hneg : TauCeti.HasFiniteMoment 1 σ.toJordanDecomposition.negPart) :
    TauCeti.wassersteinEDist 1
        ((σ.toJordanDecomposition.posPart Set.univ)⁻¹ • σ.toJordanDecomposition.posPart)
        ((σ.toJordanDecomposition.posPart Set.univ)⁻¹ • σ.toJordanDecomposition.negPart) =
      (σ.toJordanDecomposition.posPart Set.univ)⁻¹ * krNorm σ := by
  have hMtop : σ.toJordanDecomposition.posPart Set.univ ≠ ∞ := measure_ne_top _ _
  rw [krNorm_eq_wassersteinEDist_one hσ hpos hneg]
  simpa using TauCeti.wassersteinEDist_smul (p := 1)
    (ENNReal.inv_ne_zero.mpr hMtop) (ENNReal.inv_ne_top.mpr hM)

/-- **Kantorovich–Rubinstein norm of a difference of equal-mass finite measures.** For finite
measures `μ, ν` of equal total mass with finite first moments on a second-countable standard Borel
pseudometric space, `krNorm (μ.toSignedMeasure - ν.toSignedMeasure)` equals
`TauCeti.wassersteinEDist 1 μ ν` even when `μ` and `ν` are not mutually singular. -/
theorem krNorm_toSignedMeasure_sub_eq_wassersteinEDist_one
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    krNorm (μ.toSignedMeasure - ν.toSignedMeasure) = TauCeti.wassersteinEDist 1 μ ν := by
  rw [krNorm_def, wassersteinEDist_one_eq_iSup_of_measure_univ_eq hmass hμ hν]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  rw [integral_posPart_sub_negPart_eq_of_eq_toSignedMeasure_sub rfl
    (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf)]

end KantorovichRubinsteinDuality

section KantorovichRubinsteinTriangle

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The total variation of a signed measure has finite `p`-moment iff both its positive and
negative Jordan parts have finite `p`-moment. -/
theorem hasFiniteMoment_totalVariation_iff (p : ℝ≥0∞) (σ : SignedMeasure X) :
    TauCeti.HasFiniteMoment p σ.totalVariation ↔
      TauCeti.HasFiniteMoment p σ.toJordanDecomposition.posPart ∧
        TauCeti.HasFiniteMoment p σ.toJordanDecomposition.negPart := by
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hneg⟩ ↦ hpos.add_measure hneg⟩
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp h
  exact ⟨TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_measure (Measure.le_add_right le_rfl)⟩,
    TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_measure (Measure.le_add_left le_rfl)⟩⟩

private theorem hasFiniteMoment_totalVariation_add {p : ℝ≥0∞} {σ₁ σ₂ : SignedMeasure X}
    (h₁ : TauCeti.HasFiniteMoment p σ₁.totalVariation)
    (h₂ : TauCeti.HasFiniteMoment p σ₂.totalVariation) :
    TauCeti.HasFiniteMoment p (σ₁ + σ₂).totalVariation := by
  obtain ⟨h₁pos, h₁neg⟩ := (hasFiniteMoment_totalVariation_iff p σ₁).mp h₁
  obtain ⟨h₂pos, h₂neg⟩ := (hasFiniteMoment_totalVariation_iff p σ₂).mp h₂
  rw [hasFiniteMoment_totalVariation_iff, toSignedMeasure_add_jordan σ₁ σ₂,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp (h₁pos.add_measure h₂pos)
  obtain ⟨y₀, hy₀⟩ := TauCeti.hasFiniteMoment_def.mp (h₁neg.add_measure h₂neg)
  exact ⟨TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_measure Measure.sub_le⟩,
    TauCeti.hasFiniteMoment_def.mpr ⟨y₀, hy₀.mono_measure Measure.sub_le⟩⟩

/-- Triangle inequality for `krNorm` across signed measures whose total variations
have finite first moment. -/
theorem krNorm_add_le {σ₁ σ₂ : SignedMeasure X}
    (h₁ : TauCeti.HasFiniteMoment 1 σ₁.totalVariation)
    (h₂ : TauCeti.HasFiniteMoment 1 σ₂.totalVariation) :
    krNorm (σ₁ + σ₂) ≤ krNorm σ₁ + krNorm σ₂ := by
  obtain ⟨h₁pos, h₁neg⟩ := (hasFiniteMoment_totalVariation_iff 1 σ₁).mp h₁
  obtain ⟨h₂pos, h₂neg⟩ := (hasFiniteMoment_totalVariation_iff 1 σ₂).mp h₂
  rw [krNorm_def]; refine iSup₂_le fun f hf ↦ ?_
  have hi₁pos := h₁pos.integrable_of_lipschitzWith hf
  have hi₁neg := h₁neg.integrable_of_lipschitzWith hf
  have hi₂pos := h₂pos.integrable_of_lipschitzWith hf
  have hi₂neg := h₂neg.integrable_of_lipschitzWith hf
  rw [integral_posPart_sub_negPart_eq_of_eq_toSignedMeasure_sub (toSignedMeasure_add_jordan σ₁ σ₂)
      (hi₁pos.add_measure hi₂pos) (hi₁neg.add_measure hi₂neg),
    integral_add_measure hi₁pos hi₂pos, integral_add_measure hi₁neg hi₂neg]
  have hsplit : (∫ x, f x ∂σ₁.toJordanDecomposition.posPart +
        ∫ x, f x ∂σ₂.toJordanDecomposition.posPart) -
      (∫ x, f x ∂σ₁.toJordanDecomposition.negPart +
        ∫ x, f x ∂σ₂.toJordanDecomposition.negPart) =
      (∫ x, f x ∂σ₁.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ₁.toJordanDecomposition.negPart) +
      (∫ x, f x ∂σ₂.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ₂.toJordanDecomposition.negPart) := by ring
  rw [hsplit]; exact ENNReal.ofReal_add_le.trans (add_le_add (le_krNorm σ₁ hf) (le_krNorm σ₂ hf))

private theorem hasFiniteMoment_and_krNorm_sum_le_of_nonempty {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (σ : ι → SignedMeasure X)
    (h : ∀ i ∈ s, TauCeti.HasFiniteMoment 1 (σ i).totalVariation) :
    TauCeti.HasFiniteMoment 1 (∑ i ∈ s, σ i).totalVariation ∧
      krNorm (∑ i ∈ s, σ i) ≤ ∑ i ∈ s, krNorm (σ i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    have ha_mom := h a (Finset.mem_cons_self a t)
    obtain ⟨ht_mom, ht_le⟩ := ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨hasFiniteMoment_totalVariation_add ha_mom ht_mom,
      (krNorm_add_le ha_mom ht_mom).trans (add_le_add le_rfl ht_le)⟩

/-- Finite-sum triangle inequality for `krNorm`. -/
theorem krNorm_sum_le {ι : Type*} (s : Finset ι) (σ : ι → SignedMeasure X)
    (h : ∀ i ∈ s, TauCeti.HasFiniteMoment 1 (σ i).totalVariation) :
    krNorm (∑ i ∈ s, σ i) ≤ ∑ i ∈ s, krNorm (σ i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact (hasFiniteMoment_and_krNorm_sum_le_of_nonempty hs σ h).2

/-- Pushforward contraction for `krNorm` along a `1`-Lipschitz measurable map. -/
theorem krNorm_map_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {σ : SignedMeasure X} (hσ : TauCeti.HasFiniteMoment 1 σ.totalVariation)
    {g : X → Y} (hg : Measurable g) (hlip : LipschitzWith 1 g) :
    krNorm (σ.map g) ≤ krNorm σ := by
  obtain ⟨hpos, hneg⟩ := (hasFiniteMoment_totalVariation_iff 1 σ).mp hσ
  have hmap_measure : ∀ (μ : Measure X) [IsFiniteMeasure μ],
      μ.toSignedMeasure.map g = (μ.map g).toSignedMeasure := fun μ _ ↦ by
    ext s hs
    rw [VectorMeasure.map_apply _ hg hs, Measure.toSignedMeasure_apply_measurable (hg hs),
      Measure.toSignedMeasure_apply_measurable hs, Measure.real, Measure.real,
      Measure.map_apply hg hs]
  have hmap_sub : ∀ (v w : SignedMeasure X), (v - w).map g = v.map g - w.map g := fun v w ↦ by
    ext s hs; simp [VectorMeasure.map_apply _ hg hs]
  have hdecomp : σ.map g =
      (σ.toJordanDecomposition.posPart.map g).toSignedMeasure -
        (σ.toJordanDecomposition.negPart.map g).toSignedMeasure := by
    conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
    change (σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure).map g = _
    rw [hmap_sub, hmap_measure, hmap_measure]
  have hpos_map := hpos.map (fun _ ↦ measurable_edist_right) hg hlip
  have hneg_map := hneg.map (fun _ ↦ measurable_edist_right) hg hlip
  rw [krNorm_def]; refine iSup₂_le fun f hf ↦ ?_
  rw [integral_posPart_sub_negPart_eq_of_eq_toSignedMeasure_sub hdecomp
      (hpos_map.integrable_of_lipschitzWith hf) (hneg_map.integrable_of_lipschitzWith hf),
    integral_map hg.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map hg.aemeasurable hf.continuous.aestronglyMeasurable]
  have hcomp : LipschitzWith 1 (f ∘ g) := by
    simpa only [mul_one] using hf.comp hlip
  exact le_krNorm σ hcomp

end KantorovichRubinsteinTriangle

end Papers.arxiv_2608_13374
