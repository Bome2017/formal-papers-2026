module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2601_16041.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2601_16041.LargeNoise
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# General Geometric Criterion for Diverging-Noise Risk Reversal

Formalization of Section 2.2.1 of Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints*
(`arXiv:2601.16041v2`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `exposedFaceDist`, `exposedFaceDist_eq_infDist`,
  `limitingRisk_sub_eq_integral_exposedFaceDist_sq`, `eventually_lseRisk_lt_of_limitingRisk_lt`:
  exposed-face distance `ρ_Θ(u; θ⋆) = dist(θ⋆, F_Θ(u))` and spherical integral gap formula.
- `exposedFace_closedBall`, `limitingRisk_closedBall`, `limitingRisk_closedBall_lt`:
  diverging-noise risk `‖x₀ - θ‖² + r²` on nested Euclidean balls.
- `ellipse`, `zero_mem_interior_ellipse`, `ellipse_ssubset_ellipse`, `ellipseExposedPoint`,
  `exposedFace_ellipse`, `limitingRisk_ellipse_zero`, `limitingRisk_ellipse_reversal`,
  `eventually_lseRisk_ellipse_reversal`:
  explicit diverging-noise risk `a² + b² - a b` on centered axis-aligned ellipses and
  interior-point, full-dimensional risk reversal.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2601_16041

/-! ### 1. Exposed-face distance and general geometric criterion -/

/-- Exposed-face distance functional `ρ_Θ(u; θ) = ‖Π_{F_Θ(u)}(θ) - θ‖`, measuring the distance
from `θ` to the exposed face `F_Θ(u)` of `Θ` in direction `u`. -/
def exposedFaceDist {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (u θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖Optimization.metricProj (exposedFace Θ u) θ - θ‖

/-- Definitional unfolding of `exposedFaceDist`. -/
theorem exposedFaceDist_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (u θ : EuclideanSpace ℝ (Fin d)) :
    exposedFaceDist Θ u θ = ‖Optimization.metricProj (exposedFace Θ u) θ - θ‖ := by
  rw [exposedFaceDist]

/-- The exposed-face distance `exposedFaceDist Θ u θ` is always nonnegative. -/
theorem exposedFaceDist_nonneg {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (u θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ exposedFaceDist Θ u θ := by
  rw [exposedFaceDist_def]
  exact norm_nonneg _

/-- For a nonempty compact convex set `Θ`, `exposedFaceDist Θ u θ` equals `Metric.infDist θ
(exposedFace Θ u)`. -/
theorem exposedFaceDist_eq_infDist {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (u θ : EuclideanSpace ℝ (Fin d)) :
    exposedFaceDist Θ u θ = Metric.infDist θ (exposedFace Θ u) := by
  have hFne : (exposedFace Θ u).Nonempty := exposedFace_nonempty hΘcmp hΘne u
  have hFcl : IsClosed (exposedFace Θ u) := (isCompact_exposedFace hΘcmp u).isClosed
  have hFconv : Convex ℝ (exposedFace Θ u) := convex_exposedFace hΘconv u
  rw [exposedFaceDist_def, norm_sub_rev, ← dist_eq_norm]
  refine le_antisymm ?_
    (Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hFne hFcl hFconv θ))
  refine (Metric.le_infDist hFne).mpr fun y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hpyth := Optimization.norm_metricProj_sub_sq_add_le hFcl hFconv θ hy
  have hsq : ‖θ - Optimization.metricProj (exposedFace Θ u) θ‖ ^ 2 ≤ ‖θ - y‖ ^ 2 := by
    linarith [sq_nonneg ‖Optimization.metricProj (exposedFace Θ u) θ - y‖]
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (θ - Optimization.metricProj (exposedFace Θ u) θ), norm_nonneg (θ - y)]

private lemma integrable_exposedFaceDist_sq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      exposedFaceDist Θ (u : EuclideanSpace ℝ (Fin d)) θ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hproj_cont := Optimization.continuous_metricProj Θ
  have hmeas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      exposedFaceDist Θ (u : EuclideanSpace ℝ (Fin d)) θ ^ 2 := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) - θ‖ ^ 2)
      (fun n ↦ (by fun_prop : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) -
          θ‖ ^ 2).measurable)
      (tendsto_pi_nhds.mpr fun u ↦ ?_)
    have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
    have hu_unit : ‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (u : EuclideanSpace ℝ (Fin d)) =
        (u : EuclideanSpace ℝ (Fin d)) := by
      have : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      rw [this, inv_one, one_smul]
    have htend := (tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv (θ := θ) hu_ne).comp
      tendsto_natCast_atTop_atTop
    rw [hu_unit] at htend
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - θ‖ ^ 2 := by fun_prop
    rw [exposedFaceDist_def]
    exact hcont.continuousAt.tendsto.comp htend
  have ⟨y₀, hy₀⟩ := hΘne
  refine Integrable.mono' (integrable_const ((Metric.diam Θ + ‖y₀ - θ‖) ^ 2))
    hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hp_mem : Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ ∈ Θ :=
    exposedFace_subset Θ _ (Optimization.metricProj_mem (exposedFace_nonempty hΘcmp hΘne _)
      (isCompact_exposedFace hΘcmp _).isClosed (convex_exposedFace hΘconv _) θ)
  have htri := norm_add_le
    (Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ - y₀) (y₀ - θ)
  rw [sub_add_sub_cancel] at htri
  have hdiam : ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ - y₀‖ ≤
      Metric.diam Θ := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hp_mem hy₀
  rw [Real.norm_of_nonneg (sq_nonneg _), exposedFaceDist_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- General geometric criterion for diverging-noise risk comparison: for `d ≥ 1` and nonempty
compact convex sets `Θ_S, Θ_L ⊆ ℝ^d`, the limiting risk gap `R_∞(θ; Θ_S) - R_∞(θ; Θ_L)` equals
the spherical expectation of `ρ_{Θ_S}(U; θ)² - ρ_{Θ_L}(U; θ)²`. -/
theorem limitingRisk_sub_eq_integral_exposedFaceDist_sq {d : ℕ} (hd : 0 < d)
    {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hSne : Θ_S.Nonempty) (hScmp : IsCompact Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLne : Θ_L.Nonempty) (hLcmp : IsCompact Θ_L) (hLconv : Convex ℝ Θ_L)
    (θ : EuclideanSpace ℝ (Fin d)) :
    limitingRisk θ Θ_S - limitingRisk θ Θ_L =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (exposedFaceDist Θ_S (u : EuclideanSpace ℝ (Fin d)) θ ^ 2 -
          exposedFaceDist Θ_L (u : EuclideanSpace ℝ (Fin d)) θ ^ 2)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  rw [limitingRisk_eq_integral_uniformSphere hd hSne hScmp hSconv θ,
    limitingRisk_eq_integral_uniformSphere hd hLne hLcmp hLconv θ]
  simp_rw [← exposedFaceDist_def]
  exact (integral_sub (integrable_exposedFaceDist_sq hSne hScmp hSconv θ)
    (integrable_exposedFaceDist_sq hLne hLcmp hLconv θ)).symm

/-- Whenever the diverging-noise limiting risk gap is strictly positive, finite-noise risk reversal
`lseRisk σ θ Θ_L < lseRisk σ θ Θ_S` holds for all sufficiently large `σ`. -/
theorem eventually_lseRisk_lt_of_limitingRisk_lt {d : ℕ}
    {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hSne : Θ_S.Nonempty) (hScmp : IsCompact Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLne : Θ_L.Nonempty) (hLcmp : IsCompact Θ_L) (hLconv : Convex ℝ Θ_L)
    {θ : EuclideanSpace ℝ (Fin d)} (hlt : limitingRisk θ Θ_L < limitingRisk θ Θ_S) :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ θ Θ_L < lseRisk σ θ Θ_S := by
  have htend := (tendsto_lseRisk_atTop hSne hScmp hSconv θ).sub
    (tendsto_lseRisk_atTop hLne hLcmp hLconv θ)
  obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (sub_pos.mpr hlt)))
  exact ⟨σ₁, fun σ hσ ↦ sub_pos.mp (hσ₁ σ hσ.le)⟩

/-! ### 2. Nested Euclidean balls (`cor:balls`) -/

/-- For `r > 0` and any unit vector `‖u‖ = 1`, the exposed face of the closed Euclidean ball
`Metric.closedBall x₀ r` in direction `u` is the singleton `{x₀ + r • u}`. -/
theorem exposedFace_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    exposedFace (Metric.closedBall x₀ r) u = {x₀ + r • u} := by
  have hmem0 : x₀ + r • u ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, hu, mul_one]
  have hinner_pt : ⟪x₀ + r • u, u⟫ = ⟪x₀, u⟫ + r := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hmax : ∀ y ∈ Metric.closedBall x₀ r, ⟪y, u⟫ ≤ ⟪x₀ + r • u, u⟫ := by
    intro y hy
    have hnorm : ‖y - x₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcs := real_inner_le_norm (y - x₀) u
    rw [hu, mul_one] at hcs
    calc ⟪y, u⟫ = ⟪x₀ + (y - x₀), u⟫ := by rw [add_sub_cancel]
      _ = ⟪x₀, u⟫ + ⟪y - x₀, u⟫ := inner_add_left _ _ _
      _ ≤ ⟪x₀, u⟫ + r := by linarith
      _ = ⟪x₀ + r • u, u⟫ := hinner_pt.symm
  ext y
  rw [mem_exposedFace_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hymax⟩
    have hnorm : ‖y - x₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    have hyu : r ≤ ⟪y - x₀, u⟫ := by
      rw [inner_sub_left]
      linarith [hinner_pt, hymax _ hmem0]
    have hdiff_sq : ‖(y - x₀) - r • u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one,
        real_inner_smul_right]
      nlinarith [norm_nonneg (y - x₀)]
    have hdiff0 : (y - x₀) - r • u = 0 := norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg ((y - x₀) - r • u)]) (norm_nonneg _))
    exact sub_eq_zero.mp (by simpa [sub_sub] using hdiff0)
  · rintro rfl
    exact ⟨hmem0, hmax⟩

/-- Diverging-noise limiting risk for a closed Euclidean ball `Metric.closedBall x₀ r` (`r > 0`,
`d ≥ 1`): `R_∞(θ; B(x₀, r)) = ‖x₀ - θ‖² + r²`. -/
theorem limitingRisk_closedBall {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (θ : EuclideanSpace ℝ (Fin d)) :
    limitingRisk θ (Metric.closedBall x₀ r) = ‖x₀ - θ‖ ^ 2 + r ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  rw [limitingRisk_eq_integral_uniformSphere hd (Metric.nonempty_closedBall.mpr hr.le)
    (isCompact_closedBall x₀ r) (convex_closedBall x₀ r) θ]
  have hintegrand : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖Optimization.metricProj (exposedFace (Metric.closedBall x₀ r)
          (u : EuclideanSpace ℝ (Fin d))) θ - θ‖ ^ 2 =
        (‖x₀ - θ‖ ^ 2 + r ^ 2) + 2 * r * ⟪x₀ - θ, (u : EuclideanSpace ℝ (Fin d))⟫ := by
    intro u
    have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [exposedFace_closedBall x₀ hr hu]
    have hproj : Optimization.metricProj ({x₀ + r • (u : EuclideanSpace ℝ (Fin d))} :
        Set (EuclideanSpace ℝ (Fin d))) θ = x₀ + r • (u : EuclideanSpace ℝ (Fin d)) :=
      mem_singleton_iff.mp (Optimization.metricProj_mem (singleton_nonempty _) isClosed_singleton
        (convex_singleton _) θ)
    rw [hproj, show (x₀ + r • (u : EuclideanSpace ℝ (Fin d))) - θ =
        (x₀ - θ) + r • (u : EuclideanSpace ℝ (Fin d)) by abel,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one, real_inner_smul_right]
    ring
  simp_rw [hintegrand]
  have hint_u : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (u : EuclideanSpace ℝ (Fin d))) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      continuous_subtype_val.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [mem_sphere_zero_iff_norm.mp u.2]
  have hlin_int : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      2 * r * ⟪x₀ - θ, (u : EuclideanSpace ℝ (Fin d))⟫) μ :=
    ((innerSL ℝ (x₀ - θ)).integrable_comp hint_u).const_mul (2 * r)
  have hlin_zero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      2 * r * ⟪x₀ - θ, (u : EuclideanSpace ℝ (Fin d))⟫ ∂μ = 0 := by
    have h := (innerSL ℝ (x₀ - θ)).integral_comp_comm hint_u
    rw [TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero] at h
    rw [integral_const_mul, show ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪x₀ - θ, (u : EuclideanSpace ℝ (Fin d))⟫ ∂μ = 0 from h, mul_zero]
  rw [integral_add (integrable_const _) hlin_int, hlin_zero, add_zero]
  simp

/-- Corollary `cor:balls` (`risk-reversal-combined.tex:1774–1783`): nested Euclidean balls with a
common center satisfy `B(x₀, r_S) ⊂ B(x₀, r_L)` and `R_∞(θ; B(x₀, r_S)) < R_∞(θ; B(x₀, r_L))` for
every `θ ∈ B(x₀, r_S)`, so no diverging-noise risk reversal occurs. -/
theorem limitingRisk_closedBall_lt {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {rS rL : ℝ} (hrS : 0 < rS) (hSL : rS < rL) :
    Metric.closedBall x₀ rS ⊂ Metric.closedBall x₀ rL ∧
      ∀ θ ∈ Metric.closedBall x₀ rS,
        limitingRisk θ (Metric.closedBall x₀ rS) < limitingRisk θ (Metric.closedBall x₀ rL) := by
  have hrL : 0 < rL := hrS.trans hSL
  refine ⟨⟨Metric.closedBall_subset_closedBall hSL.le, fun hsub ↦ ?_⟩, fun θ _ ↦ ?_⟩
  · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hmemL : x₀ + rL • e ∈ Metric.closedBall x₀ rL := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hrL.le, he, mul_one]
    have hmemS := hsub hmemL
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hrL.le, he, mul_one] at hmemS
    linarith
  · rw [limitingRisk_closedBall hd x₀ hrS θ, limitingRisk_closedBall hd x₀ hrL θ]
    nlinarith

/-! ### 3. Axis-aligned ellipses and interior-point risk reversal (`cor:ellipse`) -/

/-- Centered axis-aligned ellipse `E(a, b) = {y ∈ ℝ² | y₀² / a² + y₁² / b² ≤ 1}`. -/
def ellipse (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (y 0) ^ 2 / a ^ 2 + (y 1) ^ 2 / b ^ 2 ≤ 1}

/-- Definitional unfolding of `ellipse`. -/
theorem ellipse_def (a b : ℝ) :
    ellipse a b = {y : EuclideanSpace ℝ (Fin 2) | (y 0) ^ 2 / a ^ 2 + (y 1) ^ 2 / b ^ 2 ≤ 1} := by
  rw [ellipse]

/-- Coordinate membership characterization of `ellipse`. -/
@[simp]
theorem mem_ellipse_iff (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ ellipse a b ↔ (y 0) ^ 2 / a ^ 2 + (y 1) ^ 2 / b ^ 2 ≤ 1 := by
  rw [ellipse_def]; rfl

/-- Every `ellipse a b` is nonempty (contains the origin). -/
theorem nonempty_ellipse (a b : ℝ) : (ellipse a b).Nonempty :=
  ⟨0, by simp [mem_ellipse_iff]⟩

/-- For `a > 0` and `b > 0`, `ellipse a b` is compact. -/
theorem isCompact_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsCompact (ellipse a b) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      (y 0) ^ 2 / a ^ 2 + (y 1) ^ 2 / b ^ 2 := by
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop
  have hcl : IsClosed (ellipse a b) := by rw [ellipse_def]; exact isClosed_le hcont continuous_const
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (a + b)).of_isClosed_subset hcl ?_
  intro y hy
  rw [mem_ellipse_iff] at hy
  have hy0 : (y 0) ^ 2 ≤ a ^ 2 :=
    (div_le_one (sq_pos_of_pos ha)).mp (by linarith [div_nonneg (sq_nonneg (y 1)) (sq_nonneg b)])
  have hy1 : (y 1) ^ 2 ≤ b ^ 2 :=
    (div_le_one (sq_pos_of_pos hb)).mp (by linarith [div_nonneg (sq_nonneg (y 0)) (sq_nonneg a)])
  have hnorm_sq : ‖y‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg y]

/-- Every `ellipse a b` is convex. -/
theorem convex_ellipse (a b : ℝ) : Convex ℝ (ellipse a b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_ellipse_iff] at hx hy ⊢
  have hsq : ∀ p q : ℝ, (s * p + t * q) ^ 2 ≤ s * p ^ 2 + t * q ^ 2 := fun p q ↦ by
    have hid : s * p ^ 2 + t * q ^ 2 - (s * p + t * q) ^ 2 = s * t * (p - q) ^ 2 := by
      conv_lhs => rw [← one_mul (s * p ^ 2 + t * q ^ 2), ← hst]
      ring
    linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p - q))]
  have h0 := div_le_div_of_nonneg_right (hsq (x 0) (y 0)) (sq_nonneg a)
  have h1 := div_le_div_of_nonneg_right (hsq (x 1) (y 1)) (sq_nonneg b)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc (s * x 0 + t * y 0) ^ 2 / a ^ 2 + (s * x 1 + t * y 1) ^ 2 / b ^ 2
      ≤ (s * x 0 ^ 2 + t * y 0 ^ 2) / a ^ 2 + (s * x 1 ^ 2 + t * y 1 ^ 2) / b ^ 2 :=
        add_le_add h0 h1
    _ = s * (x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2) +
          t * (y 0 ^ 2 / a ^ 2 + y 1 ^ 2 / b ^ 2) := by ring
    _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hx hs)
        (mul_le_mul_of_nonneg_left hy ht)
    _ = 1 := by linarith

/-- For `a > 0` and `b > 0`, the origin `0` lies in the interior of `ellipse a b`. -/
theorem zero_mem_interior_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (ellipse a b) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| < a / 2 ∧ |y 1| < b / 2}
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hU_open : IsOpen U :=
    (isOpen_lt h0.abs continuous_const).inter (isOpen_lt h1.abs continuous_const)
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
    simp [U, half_pos ha, half_pos hb]
  refine mem_interior.mpr ⟨U, fun y hy ↦ ?_, hU_open, h0U⟩
  rw [mem_ellipse_iff]
  have hy0 : (y 0) ^ 2 < a ^ 2 / 4 := by
    have : (y 0) ^ 2 < (a / 2) ^ 2 := by nlinarith [hy.1, abs_nonneg (y 0), sq_abs (y 0)]
    linarith
  have hy1 : (y 1) ^ 2 < b ^ 2 / 4 := by
    have : (y 1) ^ 2 < (b / 2) ^ 2 := by nlinarith [hy.2, abs_nonneg (y 1), sq_abs (y 1)]
    linarith
  have hd0 : (y 0) ^ 2 / a ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos ha) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hd1 : (y 1) ^ 2 / b ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hb) (by norm_num : (0 : ℝ) < 4)]; linarith
  linarith

/-- Strict nesting `ellipse a bS ⊂ ellipse a bL` whenever `0 < a` and `0 < bS < bL`. -/
theorem ellipse_ssubset_ellipse {a bS bL : ℝ} (ha : 0 < a) (hbS : 0 < bS) (hSL : bS < bL) :
    ellipse a bS ⊂ ellipse a bL := by
  have hbL : 0 < bL := hbS.trans hSL
  refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_ellipse_iff] at hy ⊢
    have hdiv : (y 1) ^ 2 / bL ^ 2 ≤ (y 1) ^ 2 / bS ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg (y 1)) (sq_pos_of_pos hbS) (by nlinarith)
    linarith
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5 * a, 4 / 5 * bL]
    have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    have hb2 : bL ^ 2 ≠ 0 := (sq_pos_of_pos hbL).ne'
    have hwL : w ∈ ellipse a bL := by
      rw [mem_ellipse_iff]
      change (3 / 5 * a) ^ 2 / a ^ 2 + (4 / 5 * bL) ^ 2 / bL ^ 2 ≤ 1
      field_simp [ha2, hb2]
      norm_num
    have hwS := hsub hwL
    rw [mem_ellipse_iff] at hwS
    change (3 / 5 * a) ^ 2 / a ^ 2 + (4 / 5 * bL) ^ 2 / bS ^ 2 ≤ 1 at hwS
    have h0 : (3 / 5 * a) ^ 2 / a ^ 2 = 9 / 25 := by field_simp [ha2]; norm_num
    have h1 : 16 / 25 < (4 / 5 * bL) ^ 2 / bS ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hbS)]; nlinarith
    linarith

/-- The unique exposed point `(a² u₀, b² u₁) / √(a² u₀² + b² u₁²)` of `ellipse a b` in
direction `u`. -/
def ellipseExposedPoint (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![a ^ 2 * u 0 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2),
      b ^ 2 * u 1 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2)]

/-- Definitional unfolding of `ellipseExposedPoint`. -/
theorem ellipseExposedPoint_def (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseExposedPoint a b u =
      WithLp.toLp 2
        ![a ^ 2 * u 0 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2),
          b ^ 2 * u 1 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2)] := by
  rw [ellipseExposedPoint]

@[simp]
theorem ellipseExposedPoint_apply_zero (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseExposedPoint a b u 0 =
      a ^ 2 * u 0 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) := by
  rw [ellipseExposedPoint_def]; rfl

@[simp]
theorem ellipseExposedPoint_apply_one (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ellipseExposedPoint a b u 1 =
      b ^ 2 * u 1 / Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) := by
  rw [ellipseExposedPoint_def]; rfl

private lemma ellipse_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    0 < a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2 := by
  have husq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hge : min (a ^ 2) (b ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) ≤
      a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (u 0), sq_nonneg (u 1)]
  rw [husq, mul_one] at hge
  linarith

private lemma norm_ellipseExposedPoint_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖ellipseExposedPoint a b u‖ ^ 2 =
      (a ^ 4 * (u 0) ^ 2 + b ^ 4 * (u 1) ^ 2) / (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) := by
  have hden := ellipse_denom_pos ha hb hu
  have hsq : Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) ^ 2 =
      a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2 := Real.sq_sqrt hden.le
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [ellipseExposedPoint_apply_zero, ellipseExposedPoint_apply_one,
    Real.norm_eq_abs, sq_abs, div_pow, hsq]
  field_simp [hden.ne']

/-- For `a > 0`, `b > 0`, and `‖u‖ = 1`, the exposed face `F_{E(a, b)}(u)` is the singleton
`{ellipseExposedPoint a b u}`. -/
theorem exposedFace_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    exposedFace (ellipse a b) u = {ellipseExposedPoint a b u} := by
  set den : ℝ := a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2
  have hden_pos : 0 < den := ellipse_denom_pos ha hb hu
  set D : ℝ := Real.sqrt den
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hden_pos
  have hD_sq : D ^ 2 = den := Real.sq_sqrt hden_pos.le
  let p := ellipseExposedPoint a b u
  have hp_mem : p ∈ ellipse a b := by
    rw [mem_ellipse_iff]
    simp only [p, ellipseExposedPoint_apply_zero, ellipseExposedPoint_apply_one]
    change (a ^ 2 * u 0 / D) ^ 2 / a ^ 2 + (b ^ 2 * u 1 / D) ^ 2 / b ^ 2 ≤ 1
    have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos hb).ne'
    have hD2 : D ^ 2 ≠ 0 := (sq_pos_of_pos hD_pos).ne'
    rw [show (a ^ 2 * u 0 / D) ^ 2 / a ^ 2 + (b ^ 2 * u 1 / D) ^ 2 / b ^ 2 =
        (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) / D ^ 2 by field_simp [ha2, hb2, hD2],
      show a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2 = den from rfl, ← hD_sq, div_self hD2]
  have hp_inner : ⟪p, u⟫ = D := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [p, ellipseExposedPoint_apply_zero, ellipseExposedPoint_apply_one, star_trivial]
    change u 0 * (a ^ 2 * u 0 / D) + u 1 * (b ^ 2 * u 1 / D) = D
    have hD0 : D ≠ 0 := hD_pos.ne'
    calc u 0 * (a ^ 2 * u 0 / D) + u 1 * (b ^ 2 * u 1 / D)
        = den / D := by dsimp only [den]; ring
      _ = D ^ 2 / D := by rw [hD_sq]
      _ = D := by field_simp [hD0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a * u 0, b * u 1]
  have hv_norm_sq : ‖v‖ ^ 2 = D ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_sq]
    simp only [v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [den]; ring
  have hv_norm : ‖v‖ = D := (sq_eq_sq₀ (norm_nonneg v) hD_pos.le).mp hv_norm_sq
  have hscaled : ∀ y : EuclideanSpace ℝ (Fin 2),
      let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 / a, y 1 / b]
      ⟪y', v⟫ = ⟪y, u⟫ ∧ ‖y'‖ ^ 2 = (y 0) ^ 2 / a ^ 2 + (y 1) ^ 2 / b ^ 2 := by
    intro y y'
    refine ⟨?_, ?_⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [y', v, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha.ne', hb.ne']
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y', Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  have hmax : ∀ y ∈ ellipse a b, ⟪y, u⟫ ≤ ⟪p, u⟫ := by
    intro y hy
    rw [mem_ellipse_iff] at hy
    let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 / a, y 1 / b]
    obtain ⟨hinn, hnorm_sq⟩ := hscaled y
    have hy'_norm : ‖y'‖ ≤ 1 := by
      have : ‖y'‖ ^ 2 ≤ 1 := hnorm_sq.le.trans hy
      nlinarith [norm_nonneg y']
    calc ⟪y, u⟫ = ⟪y', v⟫ := hinn.symm
      _ ≤ ‖y'‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ 1 * D := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hy'_norm hD_pos.le
      _ = ⟪p, u⟫ := by rw [one_mul, hp_inner]
  ext y
  rw [mem_exposedFace_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hymax⟩
    rw [mem_ellipse_iff] at hy
    let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 / a, y 1 / b]
    obtain ⟨hinn, hnorm_sq⟩ := hscaled y
    have hle : D ≤ ⟪y', v⟫ := by rw [hinn, ← hp_inner]; exact hymax p hp_mem
    have hdiff_sq : ‖D • y' - v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hD_pos.le, real_inner_smul_left,
        hv_norm_sq]
      nlinarith [hnorm_sq.le.trans hy]
    have heq : D • y' = v := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (D • y' - v)]) (norm_nonneg _)))
    ext i
    fin_cases i
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      simp only [PiLp.smul_apply, smul_eq_mul, y', v, Matrix.cons_val_zero] at hc
      change D * (y 0 / a) = a * u 0 at hc
      change y 0 = ellipseExposedPoint a b u 0
      rw [ellipseExposedPoint_apply_zero,
        show Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) = D from rfl, sq, mul_assoc, ← hc]
      field_simp [ha.ne', hD_pos.ne']
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
      simp only [PiLp.smul_apply, smul_eq_mul, y', v, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hc
      change D * (y 1 / b) = b * u 1 at hc
      change y 1 = ellipseExposedPoint a b u 1
      rw [ellipseExposedPoint_apply_one,
        show Real.sqrt (a ^ 2 * (u 0) ^ 2 + b ^ 2 * (u 1) ^ 2) = D from rfl, sq, mul_assoc, ← hc]
      field_simp [hb.ne', hD_pos.ne']
  · rintro rfl
    exact ⟨hp_mem, hmax⟩

private lemma ellipse_trig_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    0 < a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 := by
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hge : min (a ^ 2) (b ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) ≤
      a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
  rw [h1, mul_one] at hge
  linarith

private lemma integral_inv_ellipse_denom_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ φ in -(Real.pi / 2)..(Real.pi / 2),
      (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)⁻¹ = Real.pi / (a * b) := by
  let F : ℝ → ℝ := fun φ ↦ (a * b)⁻¹ * Real.arctan ((b / a) * Real.tan φ)
  let f' : ℝ → ℝ := fun φ ↦ (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)⁻¹
  have hab : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt F (f' φ) φ := by
    intro φ hφ
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    have htan := (Real.hasDerivAt_tan_of_mem_Ioo hφ).const_mul (b / a)
    have hF := ((Real.hasDerivAt_arctan ((b / a) * Real.tan φ)).comp φ htan).const_mul (a * b)⁻¹
    convert hF using 1
    · rfl
    · have hden_pos := ellipse_trig_denom_pos ha hb φ
      have h1 : 1 + (b / a * (Real.sin φ / Real.cos φ)) ^ 2 ≠ 0 := by positivity
      dsimp only [f']
      rw [Real.tan_eq_sin_div_cos]
      field_simp [ha.ne', hb.ne', hcos_pos.ne', hden_pos.ne', h1]
  have hf'_cont : Continuous f' :=
    Continuous.inv₀ (by fun_prop) fun φ ↦ (ellipse_trig_denom_pos ha hb φ).ne'
  have hba : 0 < b / a := div_pos hb ha
  have hbot : Tendsto F (𝓝[>] (-(Real.pi / 2))) (𝓝 ((a * b)⁻¹ * -(Real.pi / 2))) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_neg_pi_div_two.const_mul_atBot hba)).const_mul (a * b)⁻¹
  have htop : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 ((a * b)⁻¹ * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_pi_div_two.const_mul_atTop hba)).const_mul (a * b)⁻¹
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (hf'_cont.intervalIntegrable _ _) hbot htop]
  field_simp [ha.ne', hb.ne']
  ring

/-- Diverging-noise limiting risk of `0` on `ellipse a b` (`a > 0`, `b > 0`):
`R_∞(0; E(a, b)) = a² + b² - a b`. -/
theorem limitingRisk_ellipse_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    limitingRisk 0 (ellipse a b) = a ^ 2 + b ^ 2 - a * b := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
    (a ^ 4 * ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      b ^ 4 * ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) /
    (a ^ 2 * ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      b ^ 2 * ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2)
  have hg_cont : Continuous g := by
    have h0 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 2)) 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have h1 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 2)) 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val
    refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦
      (ellipse_denom_pos ha hb (mem_sphere_zero_iff_norm.mp u.2)).ne'
  rw [limitingRisk_eq_integral_uniformSphere (by decide : 0 < 2) (nonempty_ellipse a b)
    (isCompact_ellipse ha hb) (convex_ellipse a b) 0]
  have hsphere_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖Optimization.metricProj (exposedFace (ellipse a b) (u : EuclideanSpace ℝ (Fin 2))) 0 -
          0‖ ^ 2 = g u := by
    intro u
    have hu : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [exposedFace_ellipse ha hb hu]
    have hproj : Optimization.metricProj ({ellipseExposedPoint a b (u : EuclideanSpace ℝ (Fin 2))} :
        Set (EuclideanSpace ℝ (Fin 2))) 0 =
        ellipseExposedPoint a b (u : EuclideanSpace ℝ (Fin 2)) :=
      mem_singleton_iff.mp (Optimization.metricProj_mem (singleton_nonempty _) isClosed_singleton
        (convex_singleton _) 0)
    rw [hproj, sub_zero, norm_ellipseExposedPoint_sq ha hb hu]
  simp_rw [hsphere_eq]
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable
      hg_cont.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-(Real.pi / 2))]
  let f' : ℝ → ℝ := fun φ ↦ (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)⁻¹
  have hf'_cont : Continuous f' :=
    Continuous.inv₀ (by fun_prop) fun φ ↦ (ellipse_trig_denom_pos ha hb φ).ne'
  have hg_trig : ∀ φ : ℝ,
      g (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * Real.pi))) =
        (a ^ 2 + b ^ 2) - (a ^ 2 * b ^ 2) * f' φ := by
    intro φ
    have hcoe := TauCeti.circleSphereHomeomorph_coe φ
    have hden := ellipse_trig_denom_pos ha hb φ
    have hnum : a ^ 4 * Real.cos φ ^ 2 + b ^ 4 * Real.sin φ ^ 2 =
        (a ^ 2 + b ^ 2) * (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) - a ^ 2 * b ^ 2 := by
      conv_rhs => rw [← mul_one (a ^ 2 * b ^ 2), ← Real.cos_sq_add_sin_sq φ]
      ring
    dsimp only [g, f']
    simp only [hcoe, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden.ne']
    linarith [hnum]
  rw [intervalIntegral.integral_congr fun φ _ ↦ hg_trig φ,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((hf'_cont.intervalIntegrable _ _).const_mul (a ^ 2 * b ^ 2)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hf_period : ∫ φ in -(Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), f' φ =
      2 * Real.pi / (a * b) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf'_cont.intervalIntegrable (μ := volume) (-(Real.pi / 2)) (Real.pi / 2))
      (hf'_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (-(Real.pi / 2) + 2 * Real.pi))
    have hshift : ∫ φ in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), f' φ =
        ∫ φ in -(Real.pi / 2)..(Real.pi / 2), f' φ := by
      calc ∫ φ in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), f' φ
          = ∫ φ in (-(Real.pi / 2) + Real.pi)..(Real.pi / 2 + Real.pi), f' φ := by
            congr 1 <;> ring
        _ = ∫ φ in -(Real.pi / 2)..(Real.pi / 2), f' (φ + Real.pi) :=
            (intervalIntegral.integral_comp_add_right f' Real.pi).symm
        _ = ∫ φ in -(Real.pi / 2)..(Real.pi / 2), f' φ :=
            intervalIntegral.integral_congr fun φ _ ↦ by
              simp [f', Real.cos_add_pi, Real.sin_add_pi]
    rw [← h1, hshift, integral_inv_ellipse_denom_half ha hb]
    ring
  rw [hf_period, show -(Real.pi / 2) + 2 * Real.pi - -(Real.pi / 2) = 2 * Real.pi by ring,
    smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, ha.ne', hb.ne']

/-- Corollary `cor:ellipse` (`risk-reversal-combined.tex:1786–1816`): for `0 < a` and
`0 < bS < bL < a / 2`, `ellipse a bS ⊂ ellipse a bL`, the signal `0` lies in the interior of both
full-dimensional ellipses, and `R_∞(0; E(a, bL)) < R_∞(0; E(a, bS))`. -/
theorem limitingRisk_ellipse_reversal {a bS bL : ℝ}
    (ha : 0 < a) (hbS : 0 < bS) (hSL : bS < bL) (hLa : bL < a / 2) :
    ellipse a bS ⊂ ellipse a bL ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (ellipse a bS) ∩ interior (ellipse a bL) ∧
      limitingRisk 0 (ellipse a bL) < limitingRisk 0 (ellipse a bS) := by
  have hbL : 0 < bL := hbS.trans hSL
  refine ⟨ellipse_ssubset_ellipse ha hbS hSL,
    ⟨zero_mem_interior_ellipse ha hbS, zero_mem_interior_ellipse ha hbL⟩, ?_⟩
  rw [limitingRisk_ellipse_zero ha hbL, limitingRisk_ellipse_zero ha hbS]
  have hdiff : (a ^ 2 + bS ^ 2 - a * bS) - (a ^ 2 + bL ^ 2 - a * bL) =
      (bL - bS) * (a - (bS + bL)) := by ring
  have hpos : 0 < (bL - bS) * (a - (bS + bL)) := mul_pos (sub_pos.mpr hSL) (by linarith)
  linarith

/-- Finite-noise strict risk reversal on nested ellipses: under `0 < a` and `0 < bS < bL < a / 2`,
`lseRisk σ 0 (ellipse a bL) < lseRisk σ 0 (ellipse a bS)` for all sufficiently large `σ`. -/
theorem eventually_lseRisk_ellipse_reversal {a bS bL : ℝ}
    (ha : 0 < a) (hbS : 0 < bS) (hSL : bS < bL) (hLa : bL < a / 2) :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ 0 (ellipse a bL) < lseRisk σ 0 (ellipse a bS) :=
  eventually_lseRisk_lt_of_limitingRisk_lt
    (nonempty_ellipse a bS) (isCompact_ellipse ha hbS) (convex_ellipse a bS)
    (nonempty_ellipse a bL) (isCompact_ellipse ha (hbS.trans hSL)) (convex_ellipse a bL)
    (limitingRisk_ellipse_reversal ha hbS hSL hLa).2.2

end Papers.arxiv_2601_16041
