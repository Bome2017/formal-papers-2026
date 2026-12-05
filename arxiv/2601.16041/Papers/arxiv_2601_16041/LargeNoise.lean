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
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2601_16041.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.CauchyTangent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Diverging-Noise Asymptotics, Polytope Selection, Uniform Sphere Ratios, and Worst-Case Reversal

Diverging-noise (`σ → ∞`) theory for the constrained least squares estimator in the Gaussian
sequence model, formalized from Omar Al-Ghattas, *Risk reversal for least squares estimators under
nested convex constraints* (`arXiv:2601.16041v2`).

## Main declarations

- `Papers.arxiv_2601_16041.tendsto_convexProj_large_noise_of_ne_zero`,
  `Papers.arxiv_2601_16041.large_sigma_projection_ae`,
  `Papers.arxiv_2601_16041.large_sigma_projection_ae_of_hasLaw`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_atTop`,
  `Papers.arxiv_2601_16041.limitingRisk_le_diam_sq`,
  `Papers.arxiv_2601_16041.limitingRisk_eq_integral_uniformSphere`:
  almost sure convergence of the LSE to the projection onto the exposed face `F_Θ(U)`, convergence
  of `lseRisk` to `limitingRisk`, and uniform-sphere integral representation.
- `Papers.arxiv_2601_16041.uniformSphereMeasure_hyperplane_eq_zero`,
  `Papers.arxiv_2601_16041.uniformSphereMeasure_halfSpace_eq_half`,
  `Papers.arxiv_2601_16041.uniformSphereMeasure_real_eq_toSphere_div`,
  `Papers.arxiv_2601_16041.polytopeArgmax`,
  `Papers.arxiv_2601_16041.mem_normalCone_polytope_vertex_iff`,
  `Papers.arxiv_2601_16041.polytope_supportFaceSet_ae_singleton`,
  `Papers.arxiv_2601_16041.polytope_lse_tendsto_vertex_ae`,
  `Papers.arxiv_2601_16041.polytope_argmax_prob_eq_normalCone`,
  `Papers.arxiv_2601_16041.polytope_sum_normalCone_prob_eq_one`,
  `Papers.arxiv_2601_16041.polytope_limitingRisk_eq_sum`:
  almost sure unique vertex selection on convex polytopes and explicit vertex-sum risk formula.
- `Papers.arxiv_2601_16041.uniformSphere_fin2_coord_zero_eq_zero`,
  `Papers.arxiv_2601_16041.uniformSphere_fin2_coord_one_eq_zero`,
  `Papers.arxiv_2601_16041.hasLaw_ratio_uniformSphere_fin2`,
  `Papers.arxiv_2601_16041.hasLaw_ratio_uniformSphere_fin2_cond_pos_snd`,
  `Papers.arxiv_2601_16041.hasLaw_ratio_uniformSphere_fin2_cond_pos_fst`,
  `Papers.arxiv_2601_16041.hasLaw_ratio_uniformSphere_fin2_cond_nonneg_fst`,
  `Papers.arxiv_2601_16041.hasLaw_ratio_uniformSphere_fin2_cond_nonpos_fst`,
  `Papers.arxiv_2601_16041.uniformSphere_fin2_real_nonneg_fst_and_linear_nonneg`,
  `Papers.arxiv_2601_16041.uniformSphere_fin2_real_nonpos_fst_and_linear_nonneg`:
  standard Cauchy laws for unconditional and half-circle conditioned coordinate ratios on `S¹` and
  closed-form spherical half-plane probabilities.
- `Papers.arxiv_2601_16041.lseRisk_lipschitz`,
  `Papers.arxiv_2601_16041.limitingRisk_lipschitz`,
  `Papers.arxiv_2601_16041.tendsto_sSup_abs_lseRisk_sub_limitingRisk`,
  `Papers.arxiv_2601_16041.tendsto_sSup_lseRisk_atTop`,
  `Papers.arxiv_2601_16041.finite_sigma_worst_case_reversal`:
  uniform risk convergence over compact convex sets and worst-case risk reversal at large finite
  noise levels.

## Source correspondence

- `risk-reversal-combined.tex` Section 2.2
  (`thm:large-sigma-projection`, `eq:large-sigma-a.s`, `eq:large-sigma-risk`):
  `tendsto_convexProj_large_noise_of_ne_zero`, `large_sigma_projection_ae`,
  `large_sigma_projection_ae_of_hasLaw`, `tendsto_lseRisk_atTop`,
  `limitingRisk_eq_integral_uniformSphere`.
- `risk-reversal-combined.tex` Section 2.2.2
  (`lem:polytopeMaxAtVertex`):
  `polytopeArgmax`, `polytope_supportFaceSet_ae_singleton`, `polytope_lse_tendsto_vertex_ae`,
  `polytope_argmax_prob_eq_normalCone`, `polytope_limitingRisk_eq_sum`,
  `uniformSphereMeasure_real_eq_toSphere_div`.
- `risk-reversal-combined.tex` Appendix B (`lem:ratioUnifSphere`,
  `lem:ratioUnifSphereConditionalOnSignU1`):
  `uniformSphere_fin2_coord_zero_eq_zero`, `hasLaw_ratio_uniformSphere_fin2`,
  `hasLaw_ratio_uniformSphere_fin2_cond_pos_snd`,
  `hasLaw_ratio_uniformSphere_fin2_cond_pos_fst`,
  `hasLaw_ratio_uniformSphere_fin2_cond_nonneg_fst`,
  `hasLaw_ratio_uniformSphere_fin2_cond_nonpos_fst`.
- `risk-reversal-combined.tex` Section 2.2.3
  (`lem:uniform-large-sigma`, `thm:finite-sigma-reversal`):
  `lseRisk_lipschitz`, `limitingRisk_lipschitz`, `tendsto_sSup_abs_lseRisk_sub_limitingRisk`,
  `tendsto_sSup_lseRisk_atTop`, `finite_sigma_worst_case_reversal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology RealInnerProductSpace ENNReal ProbabilityTheory

namespace Papers.arxiv_2601_16041

/-! ### 1. Diverging-noise convergence of the LSE and its risk -/

/-- Deterministic diverging-noise convergence of the convex projection: for nonempty compact convex
`Θ ⊆ ℝ^d`, any `θ ∈ ℝ^d`, and any nonzero direction `z ≠ 0`, `Π_Θ(θ + σ z)` converges as `σ → ∞`
to `Π_{F_Θ(z / ‖z‖)}(θ)`. -/
theorem tendsto_convexProj_large_noise_of_ne_zero {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    Tendsto (fun σ : ℝ ↦ Optimization.metricProj Θ (θ + σ • z)) atTop
      (𝓝 (Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ)) := by
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  let u : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  let F : Set (EuclideanSpace ℝ (Fin d)) := exposedFace Θ u
  have hFne : F.Nonempty := exposedFace_nonempty hΘcmp hΘne u
  have hFcl : IsClosed F := (isCompact_exposedFace hΘcmp u).isClosed
  have hFconv : Convex ℝ F := convex_exposedFace hΘconv u
  let θdag : EuclideanSpace ℝ (Fin d) := Optimization.metricProj F θ
  have hθdag_memF : θdag ∈ F := Optimization.metricProj_mem hFne hFcl hFconv θ
  have hθdag_memΘ : θdag ∈ Θ := exposedFace_subset Θ u hθdag_memF
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzu : z = ‖z‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hznorm_pos.ne', one_smul]
  have hunorm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hznorm_pos.ne']
  set f : ℝ → EuclideanSpace ℝ (Fin d) := fun σ ↦ Optimization.metricProj Θ (θ + σ • z)
  have hf_mem : ∀ σ : ℝ, f σ ∈ Θ := fun σ ↦ Optimization.metricProj_mem hΘne hΘcl hΘconv _
  have hopt : ∀ {σ : ℝ}, 0 < σ → ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ Θ →
      ‖f σ - θ‖ ^ 2 + 2 * σ * ‖z‖ * (⟪y, u⟫ - ⟪f σ, u⟫) ≤ ‖y - θ‖ ^ 2 := by
    intro σ _hσ y hy
    have hpyth := Optimization.norm_metricProj_sub_sq_add_le hΘcl hΘconv (θ + σ • z) hy
    have hmin : ‖f σ - (θ + σ • z)‖ ^ 2 ≤ ‖y - (θ + σ • z)‖ ^ 2 := by
      rw [norm_sub_rev (θ + σ • z) (f σ), norm_sub_rev (θ + σ • z) y] at hpyth
      linarith [sq_nonneg ‖f σ - y‖]
    have hexp : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖w - (θ + σ • z)‖ ^ 2 =
          ‖w - θ‖ ^ 2 - 2 * σ * ‖z‖ * ⟪w - θ, u⟫ + (σ * ‖z‖) ^ 2 := by
      intro w
      have hrew : w - (θ + σ • z) = (w - θ) - (σ * ‖z‖) • u := by
        calc w - (θ + σ • z) = w - (θ + σ • (‖z‖ • u)) := by rw [← hzu]
          _ = (w - θ) - (σ * ‖z‖) • u := by rw [smul_smul]; abel
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        hunorm, mul_one, mul_pow, sq_abs]
      ring
    rw [hexp (f σ), hexp y] at hmin
    have hdiff : 2 * σ * ‖z‖ * (⟪y, u⟫ - ⟪f σ, u⟫) =
        2 * σ * ‖z‖ * ⟪y - θ, u⟫ - 2 * σ * ‖z‖ * ⟪f σ - θ, u⟫ := by
      rw [inner_sub_left, inner_sub_left]; ring
    linarith
  have hnorm_le : ∀ {σ : ℝ}, 0 < σ → ‖f σ - θ‖ ^ 2 ≤ ‖θdag - θ‖ ^ 2 := by
    intro σ hσ
    have h1 := hopt hσ hθdag_memΘ
    have h2 : 0 ≤ ⟪θdag, u⟫ - ⟪f σ, u⟫ :=
      sub_nonneg.mpr ((mem_exposedFace_iff.mp hθdag_memF).2 (f σ) (hf_mem σ))
    have h3 : 0 ≤ 2 * σ * ‖z‖ * (⟪θdag, u⟫ - ⟪f σ, u⟫) := mul_nonneg (by positivity) h2
    linarith
  refine hΘcmp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hf_mem) ?_
  intro θbar hθbarΘ hcl
  have hθbar_memF : θbar ∈ F := by
    refine mem_exposedFace_iff.mpr ⟨hθbarΘ, fun y hyΘ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hcl_inner : MapClusterPt ⟪θbar, u⟫ atTop (fun σ ↦ ⟪f σ, u⟫) :=
      hcl.map (continuous_id.inner continuous_const).continuousAt tendsto_map
    have hev : ∀ᶠ σ : ℝ in atTop, ⟪y, u⟫ - ε ≤ ⟪f σ, u⟫ := by
      filter_upwards [eventually_ge_atTop (max 1 (‖y - θ‖ ^ 2 / (2 * ‖z‖ * ε)))] with σ hσ
      have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hσ)
      have h1 := hopt hσ_pos hyΘ
      have h2 : 2 * σ * ‖z‖ * (⟪y, u⟫ - ⟪f σ, u⟫) ≤ ‖y - θ‖ ^ 2 := by
        linarith [sq_nonneg ‖f σ - θ‖]
      have h3 : ‖y - θ‖ ^ 2 ≤ 2 * σ * ‖z‖ * ε := by
        have hmul := (div_le_iff₀ (by positivity : 0 < 2 * ‖z‖ * ε)).mp
          (le_trans (le_max_right _ _) hσ)
        linarith
      have h4 : ⟪y, u⟫ - ⟪f σ, u⟫ ≤ ε :=
        le_of_mul_le_mul_left (h2.trans h3) (by positivity : 0 < 2 * σ * ‖z‖)
      linarith
    have hmem : ⟪θbar, u⟫ ∈ Ici (⟪y, u⟫ - ε) := isClosed_Ici.mem_of_mapClusterPt hcl_inner hev
    simp only [mem_Ici] at hmem
    linarith
  have hbar_norm : ‖θbar - θ‖ ^ 2 ≤ ‖θdag - θ‖ ^ 2 := by
    have hcl_norm : MapClusterPt (‖θbar - θ‖ ^ 2) atTop (fun σ ↦ ‖f σ - θ‖ ^ 2) :=
      hcl.map (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - θ‖ ^ 2).continuousAt
        tendsto_map
    have hev : ∀ᶠ σ : ℝ in atTop, ‖f σ - θ‖ ^ 2 ≤ ‖θdag - θ‖ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      exact hnorm_le hσ
    exact isClosed_Iic.mem_of_mapClusterPt hcl_norm hev
  have hpythF := Optimization.norm_metricProj_sub_sq_add_le hFcl hFconv θ hθbar_memF
  rw [norm_sub_rev θ θdag, norm_sub_rev θ θbar] at hpythF
  have hnorm0 : ‖θdag - θbar‖ = 0 := by nlinarith [norm_nonneg (θdag - θbar)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- Almost sure diverging-noise convergence of the LSE under the standard Gaussian measure
`stdGaussian (EuclideanSpace ℝ (Fin d))`. Holds in every dimension `d : ℕ`. -/
theorem large_sigma_projection_ae {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun σ : ℝ ↦ Optimization.metricProj Θ (θ + σ • z)) atTop
        (𝓝 (Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ae_of_all _ fun z ↦ ?_
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    simp only [smul_zero, add_zero, exposedFace_zero]
    exact tendsto_const_nhds
  · filter_upwards [stdGaussian_ae_ne_zero hd] with z hz
    exact tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv hz

/-- Almost sure diverging-noise convergence of the LSE for any random vector `Z` with standard
Gaussian law `HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P`. -/
theorem large_sigma_projection_ae_of_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun σ : ℝ ↦ Optimization.metricProj Θ (θ + σ • Z ω)) atTop
        (𝓝 (Optimization.metricProj (exposedFace Θ (‖Z ω‖⁻¹ • Z ω)) θ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ae_of_all _ fun ω ↦ ?_
    have hz : Z ω = 0 := Subsingleton.elim (Z ω) 0
    simp only [hz, smul_zero, add_zero, exposedFace_zero]
    exact tendsto_const_nhds
  · have hne : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
      rw [ae_iff]
      have hset : {ω | ¬ Z ω ≠ 0} = Z ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
        ext ω; simp
      rw [hset, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0),
        hZ.map_eq]
      exact stdGaussian_singleton_zero hd
    filter_upwards [hne] with ω hω
    exact tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv hω

private lemma exists_sq_norm_sub_bound {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℝ, ∀ y ∈ Θ, ‖y - θ‖ ^ 2 ≤ B := by
  obtain ⟨y₀, hy₀⟩ := hΘne
  refine ⟨(Metric.diam Θ + ‖y₀ - θ‖) ^ 2, fun y hy ↦ ?_⟩
  have h1 : ‖y - θ‖ ≤ ‖y - y₀‖ + ‖y₀ - θ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - y₀) (y₀ - θ)
  have h2 : ‖y - y₀‖ ≤ Metric.diam Θ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hy hy₀
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- Convergence of the LSE squared-error risk `lseRisk σ θ Θ` to `limitingRisk θ Θ` as `σ → ∞`
for any nonempty compact convex set `Θ` and any `θ ∈ ℝ^d`. -/
theorem tendsto_lseRisk_atTop {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ θ Θ) atTop (𝓝 (limitingRisk θ Θ)) := by
  simp_rw [lseRisk_def]
  rw [limitingRisk_def]
  obtain ⟨B, hB⟩ := exists_sq_norm_sub_bound hΘne hΘcmp θ
  have hproj_cont := Optimization.continuous_metricProj Θ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
    (integrable_const B) ?_
  · exact Eventually.of_forall fun σ ↦ (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2).aestronglyMeasurable
  · refine Eventually.of_forall fun σ ↦ ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB _ (Optimization.metricProj_mem hΘne hΘcmp.isClosed hΘconv _)
  · filter_upwards [large_sigma_projection_ae hΘne hΘcmp hΘconv θ] with z hz
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - θ‖ ^ 2 := by fun_prop
    exact hcont.continuousAt.tendsto.comp hz

/-- For any compact convex set `Θ` and `θ ∈ Θ`, `limitingRisk θ Θ ≤ (Metric.diam Θ) ^ 2`. -/
theorem limitingRisk_le_diam_sq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    limitingRisk θ Θ ≤ Metric.diam Θ ^ 2 :=
  le_of_tendsto (tendsto_lseRisk_atTop ⟨θ, hθ⟩ hΘcmp hΘconv θ)
    (Eventually.of_forall fun σ ↦ lseRisk_le_diam_sq σ hΘcmp hΘconv hθ)

private lemma measurable_limitingRisk_sphere_integrand {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ -
        θ‖ ^ 2 := by
  have hproj_cont := Optimization.continuous_metricProj Θ
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) - θ‖ ^ 2)
    (fun n ↦ (by fun_prop : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖Optimization.metricProj Θ (θ + (n : ℝ) • (u : EuclideanSpace ℝ (Fin d))) -
        θ‖ ^ 2).measurable)
    (tendsto_pi_nhds.mpr fun u ↦ ?_)
  have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
  have hu_unit : ‖(u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (u : EuclideanSpace ℝ (Fin d)) =
      (u : EuclideanSpace ℝ (Fin d)) := by
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [hu_norm, inv_one, one_smul]
  have htend := (tendsto_convexProj_large_noise_of_ne_zero hΘne hΘcmp hΘconv (θ := θ) hu_ne).comp
    tendsto_natCast_atTop_atTop
  rw [hu_unit] at htend
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - θ‖ ^ 2 := by fun_prop
  exact hcont.continuousAt.tendsto.comp htend

/-- Sphere-measure representation of `limitingRisk`: for `d ≥ 1` and nonempty compact convex `Θ`,
`limitingRisk θ Θ` equals the expectation of `‖Π_{F_Θ(U)}(θ) - θ‖²` under the uniform probability
measure on the unit sphere `S^{d-1}`. -/
theorem limitingRisk_eq_integral_uniformSphere {d : ℕ} (hd : 0 < d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    limitingRisk θ Θ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ -
          θ‖ ^ 2 ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    ‖Optimization.metricProj (exposedFace Θ (u : EuclideanSpace ℝ (Fin d))) θ - θ‖ ^ 2
  have hg_meas : Measurable g := measurable_limitingRisk_sphere_integrand hΘne hΘcmp hΘconv θ
  rw [limitingRisk_def, ← TauCeti.Probability.stdGaussian_map_sphereDirection e,
    integral_map (TauCeti.measurable_sphereDirection e).aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [stdGaussian_ae_ne_zero hd] with z hz
  simp only [g, TauCeti.coe_sphereDirection_of_ne_zero e hz, NormedSpace.normalize]

/-! ### 2. Discrete vertex selection on convex polytopes -/

/-- Any hyperplane `{u ∈ S^{d-1} | ⟪a, u⟫ = 0}` with `a ≠ 0` has uniform sphere measure zero. -/
theorem uniformSphereMeasure_hyperplane_eq_zero {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫ = 0} = 0 := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  have hmeas : MeasurableSet
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫ = 0} :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e,
    Measure.map_apply (TauCeti.measurable_sphereDirection e) hmeas]
  refine measure_mono_null (t := ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪
      {z : EuclideanSpace ℝ (Fin d) | ⟪a, z⟫ = 0}) ?_
    (measure_union_null (stdGaussian_singleton_zero hd) (stdGaussian_hyperplane_eq_zero ha))
  intro z hz
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · refine Or.inr ?_
    simp only [mem_preimage, mem_ofPred_eq, TauCeti.coe_sphereDirection_of_ne_zero e hz0,
      NormedSpace.normalize, real_inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero] at hz
    exact hz.resolve_left hz0

/-- For `d ≥ 1` and any nonzero normal `a ≠ 0`, the closed hemisphere `{u ∈ S^{d-1} | ⟪a, u⟫ ≥ 0}`
has uniform sphere probability `1 / 2`. -/
theorem uniformSphereMeasure_halfSpace_eq_half {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        0 ≤ ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫} = 1 / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨a, 0, ha⟩⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {u | 0 ≤ ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫}
  let B : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {u | ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫ ≤ 0}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hB_meas : MeasurableSet B :=
    (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hsym : μ B = μ A := by
    let f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Subtype.map f fun x hx ↦ by simpa [f] using hx
    have hpre : g ⁻¹' A = B := by
      ext u
      change 0 ≤ ⟪a, (g u : EuclideanSpace ℝ (Fin d))⟫ ↔ ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫ ≤ 0
      rw [show (g u : EuclideanSpace ℝ (Fin d)) = -(u : EuclideanSpace ℝ (Fin d)) from rfl,
        inner_neg_right, Left.nonneg_neg_iff]
    rw [← hpre, ← Measure.map_apply (f.continuous.measurable.subtype_map _) hA_meas,
      f.map_uniformSphereMeasure]
  have hunion : A ∪ B = Set.univ := by
    ext u; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, A, B]
    exact le_total 0 ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫
  have hinter : A ∩ B =
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫ = 0} := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, A, B]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hadd := measure_union_add_inter A hB_meas (μ := μ)
  rw [hunion, hinter, measure_univ, uniformSphereMeasure_hyperplane_eq_zero hd ha, add_zero,
    hsym] at hadd
  have hreal : μ.real A + μ.real A = 1 := by
    have h1 := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ A)] at h1
    exact h1.symm
  linarith

/-- Surface-measure ratio identity for `TauCeti.Probability.uniformSphereMeasure`:
the uniform spherical probability of `A ∩ S^{d-1}` equals the ratio of `volume.toSphere` measures.
-/
theorem uniformSphereMeasure_real_eq_toSphere_div {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | (u : EuclideanSpace ℝ (Fin d)) ∈ A} =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | (u : EuclideanSpace ℝ (Fin d)) ∈ A} /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal := by
  simp only [Measure.real, TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply,
    smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- Measurable vertex selector for a polytope `conv {v₁, ..., v_K}`: returns the smallest index
`i : Fin K` maximizing `⟪v i, u⟫`. -/
def polytopeArgmax {d K : ℕ} (hK : 0 < K) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : Fin K := by
  classical
  exact (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, ⟪v j, u⟫ ≤ ⟪v i, u⟫).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin K ↦ ⟪v j, u⟫)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi j (Finset.mem_univ _)⟩⟩)

/-- The selected index `polytopeArgmax hK v u` maximizes `j ↦ ⟪v j, u⟫` over all `j : Fin K`. -/
theorem polytopeArgmax_max {d K : ℕ} (hK : 0 < K) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin K) :
    ⟪v j, u⟫ ≤ ⟪v (polytopeArgmax hK v u), u⟫ := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin K ↦ ∀ k : Fin K, ⟪v k, u⟫ ≤ ⟪v i, u⟫)
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin K ↦ ⟪v k, u⟫)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hi k (Finset.mem_univ _)⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Characterization of `polytopeArgmax hK v u = i`: `i` maximizes `⟪v ·, u⟫` and no strictly
smaller index `j < i` attains the maximum. -/
theorem polytopeArgmax_eq_iff {d K : ℕ} (hK : 0 < K) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    polytopeArgmax hK v u = i ↔
      (∀ j : Fin K, ⟪v j, u⟫ ≤ ⟪v i, u⟫) ∧
        ∀ j : Fin K, j < i → ∃ k : Fin K, ⟪v j, u⟫ < ⟪v k, u⟫ := by
  classical
  set S := Finset.univ.filter fun m : Fin K ↦ ∀ j : Fin K, ⟪v j, u⟫ ≤ ⟪v m, u⟫
  have hSne : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j : Fin K ↦ ⟪v j, u⟫)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm j (Finset.mem_univ _)⟩⟩
  change S.min' hSne = i ↔ _
  constructor
  · rintro rfl
    refine ⟨(Finset.mem_filter.mp (S.min'_mem hSne)).2, fun j hj ↦ ?_⟩
    by_contra h
    push Not at h
    exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · rintro ⟨hmax, hlt⟩
    refine le_antisymm (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩)) ?_
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := hlt (S.min' hSne) h
    linarith [(Finset.mem_filter.mp (S.min'_mem hSne)).2 k]

/-- `polytopeArgmax hK v` is Borel measurable. -/
theorem measurable_polytopeArgmax {d K : ℕ} (hK : 0 < K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Measurable (polytopeArgmax hK v) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : polytopeArgmax hK v ⁻¹' {i} =
      (⋂ j : Fin K, {u | ⟪v j, u⟫ ≤ ⟪v i, u⟫}) ∩
        ⋂ (j : Fin K), ⋂ (_ : j < i), ⋃ k : Fin K, {u | ⟪v j, u⟫ < ⟪v k, u⟫} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_iUnion,
      mem_ofPred_eq]
    exact polytopeArgmax_eq_iff hK v u i
  rw [hpre]
  exact (MeasurableSet.iInter fun _ ↦ (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)).measurableSet).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (isOpen_lt (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)).measurableSet)

/-- Positive scaling of the direction preserves `polytopeArgmax`. -/
theorem polytopeArgmax_smul_pos {d K : ℕ} (hK : 0 < K) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    polytopeArgmax hK v (r • u) = polytopeArgmax hK v u := by
  rw [polytopeArgmax_eq_iff]
  have hiff := (polytopeArgmax_eq_iff hK v u (polytopeArgmax hK v u)).mp rfl
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hiff.1 j) hr.le
  · obtain ⟨k, hk⟩ := hiff.2 j hj
    refine ⟨k, ?_⟩
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_lt_mul_of_pos_left hk hr

/-- Vertex normal cone characterization for a polytope `Θ = conv {v₁, ..., v_K}`:
`u ∈ N_Θ(v_i)` if and only if `⟪v_j, u⟫ ≤ ⟪v_i, u⟫` for all `j : Fin K`. -/
theorem mem_normalCone_polytope_vertex_iff {d K : ℕ} (v : Fin K → EuclideanSpace ℝ (Fin d))
    (i : Fin K) (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v i) ↔
      ∀ j : Fin K, ⟪v j, u⟫ ≤ ⟪v i, u⟫ := by
  have hvi : v i ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨i, rfl⟩
  rw [Optimization.mem_normalCone_iff]
  constructor
  · intro h j
    have hj := h.2 (v j) (subset_convexHull ℝ _ ⟨j, rfl⟩)
    rw [inner_sub_right, real_inner_comm (v j) u, real_inner_comm (v i) u] at hj
    linarith
  · intro h
    refine ⟨hvi, fun y hy ↦ ?_⟩
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ⟪z, u⟫ ≤ ⟪v i, u⟫} := by
      intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha hs
      have h2 := mul_le_mul_of_nonneg_left hb ht
      have hsum : s * ⟪v i, u⟫ + t * ⟪v i, u⟫ = ⟪v i, u⟫ := by rw [← add_mul, hst, one_mul]
      linarith
    have hy_le : ⟪y, u⟫ ≤ ⟪v i, u⟫ :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; exact h j) hconv hy
    rw [inner_sub_right, real_inner_comm y u, real_inner_comm (v i) u]
    linarith

private lemma polytope_supportFaceSet_eq_singleton_of_no_tie {d K : ℕ} (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hnotie : ∀ i j : Fin K, i ≠ j → ⟪v i - v j, u⟫ ≠ 0) :
    exposedFace (convexHull ℝ (Set.range v)) u = {v (polytopeArgmax hK v u)} := by
  let i := polytopeArgmax hK v u
  have hmax : ∀ j : Fin K, ⟪v j, u⟫ ≤ ⟪v i, u⟫ := polytopeArgmax_max hK v u
  have hstrict : ∀ j : Fin K, j ≠ i → ⟪v j, u⟫ < ⟪v i, u⟫ := fun j hji ↦
    lt_of_le_of_ne (hmax j) fun heq ↦ hnotie j i hji (by rw [inner_sub_left, heq, sub_self])
  have hmem_face : v i ∈ exposedFace (convexHull ℝ (Set.range v)) u := by
    have hnc :=
      Optimization.mem_normalCone_iff.mp ((mem_normalCone_polytope_vertex_iff v i u).mpr hmax)
    refine mem_exposedFace_iff.mpr ⟨hnc.1, fun y hy ↦ ?_⟩
    have hle := hnc.2 y hy
    rw [inner_sub_right, real_inner_comm y u, real_inner_comm (v i) u] at hle
    linarith
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    obtain ⟨hyΘ, hy_max⟩ := mem_exposedFace_iff.mp hy
    have hyeq : ⟪y, u⟫ = ⟪v i, u⟫ :=
      le_antisymm ((mem_exposedFace_iff.mp hmem_face).2 y hyΘ)
        (hy_max (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩))
    rw [convexHull_range_eq_exists_affineCombination] at hyΘ
    obtain ⟨s, w, hw_nonneg, hw_sum, hy_comb⟩ := hyΘ
    rw [Finset.affineCombination_eq_linear_combination s v w hw_sum] at hy_comb
    have hsum_zero : ∑ j ∈ s, w j * (⟪v i, u⟫ - ⟪v j, u⟫) = 0 := by
      have h1 : ∑ j ∈ s, w j * ⟪v i, u⟫ = ⟪v i, u⟫ := by rw [← Finset.sum_mul, hw_sum, one_mul]
      have h2 : ∑ j ∈ s, w j * ⟪v j, u⟫ = ⟪y, u⟫ := by
        rw [← hy_comb, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (v j) u (w j)).symm
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [h1, h2, hyeq, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hw_nonneg j hj) (sub_nonneg.mpr (hmax j))).mp hsum_zero
    have hw_zero_ne : ∀ j ∈ s, j ≠ i → w j = 0 := fun j hj hji ↦
      (mul_eq_zero.mp (hterm_zero j hj)).resolve_right (sub_pos.mpr (hstrict j hji)).ne'
    have hy_single : y = (∑ j ∈ s, w j) • v i := by
      rw [← hy_comb, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji; rfl
      · rw [hw_zero_ne j hj hji, zero_smul, zero_smul]
    rwa [hw_sum, one_smul] at hy_single
  · rintro rfl; exact hmem_face

private lemma polytopeArgmax_eq_iff_mem_normalCone_of_no_tie {d K : ℕ} (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hnotie : ∀ i j : Fin K, i ≠ j → ⟪v i - v j, u⟫ ≠ 0) (i : Fin K) :
    polytopeArgmax hK v u = i ↔
      u ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v i) := by
  rw [mem_normalCone_polytope_vertex_iff]
  constructor
  · rintro rfl; exact polytopeArgmax_max hK v u
  · intro h
    by_contra hne
    exact hnotie (polytopeArgmax hK v u) i hne
      (by rw [inner_sub_left]; linarith [h (polytopeArgmax hK v u), polytopeArgmax_max hK v u i])

private def vertexTieSet {d K : ℕ} (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (i : Fin K), ⋃ (j : Fin K), ⋃ (_ : i ≠ j), {z | ⟪v i - v j, z⟫ = 0}

private lemma measurableSet_vertexTieSet {d K : ℕ} (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (vertexTieSet v) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet

private lemma stdGaussian_vertexTieSet_eq_zero {d K : ℕ} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hv : Function.Injective v) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (vertexTieSet v) = 0 :=
  measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hij ↦
    stdGaussian_hyperplane_eq_zero (sub_ne_zero.mpr (hv.ne hij))

private lemma not_mem_vertexTieSet_iff {d K : ℕ} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∉ vertexTieSet v ↔ ∀ i j : Fin K, i ≠ j → ⟪v i - v j, z⟫ ≠ 0 := by
  simp [vertexTieSet]

private lemma uniformSphereMeasure_ae_no_vertex_tie {d K : ℕ} (hd : 0 < d)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin K, i ≠ j → ⟪v i - v j, (u : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
  rw [ae_iff]
  have hsub : {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ¬ ∀ i j : Fin K, i ≠ j → ⟪v i - v j, (u : EuclideanSpace ℝ (Fin d))⟫ ≠ 0} ⊆
      ⋃ (i : Fin K), ⋃ (j : Fin K), ⋃ (_ : i ≠ j),
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ⟪v i - v j, (u : EuclideanSpace ℝ (Fin d))⟫ = 0} := by
    intro u hu
    simp only [mem_ofPred_eq, not_forall, not_not] at hu
    obtain ⟨i, j, hij, heq⟩ := hu
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, heq⟩⟩⟩
  refine measure_mono_null hsub
    (measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hij ↦ ?_)
  exact uniformSphereMeasure_hyperplane_eq_zero hd (sub_ne_zero.mpr (hv.ne hij))

/-- Almost surely, the exposed face `F_Θ(Z / ‖Z‖)` of a convex polytope `Θ = conv {v₁, ..., v_K}`
with distinct vertices is the singleton `{v_I}` where `I = polytopeArgmax hK v Z`. -/
theorem polytope_supportFaceSet_ae_singleton {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      exposedFace (convexHull ℝ (Set.range v)) (‖Z ω‖⁻¹ • Z ω) =
        {v (polytopeArgmax hK v (Z ω))} := by
  have hne : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
    rw [ae_iff]
    have hset : {ω | ¬ Z ω ≠ 0} = Z ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) := by ext ω; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0),
      hZ.map_eq]
    exact stdGaussian_singleton_zero hd
  have hnotie : ∀ᵐ ω ∂P, Z ω ∉ vertexTieSet v := by
    rw [ae_iff]
    have hset : {ω | ¬ Z ω ∉ vertexTieSet v} = Z ⁻¹' vertexTieSet v := by ext ω; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_vertexTieSet v),
      hZ.map_eq]
    exact stdGaussian_vertexTieSet_eq_zero hv
  filter_upwards [hne, hnotie] with ω hω0 hω_nt
  have hnorm_pos : 0 < ‖Z ω‖ := norm_pos_iff.mpr hω0
  have hnt_u : ∀ i j : Fin K, i ≠ j → ⟪v i - v j, ‖Z ω‖⁻¹ • Z ω⟫ ≠ 0 := fun i j hij ↦ by
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero hnorm_pos.ne') (not_mem_vertexTieSet_iff.mp hω_nt i j hij)
  rw [polytope_supportFaceSet_eq_singleton_of_no_tie hK hnt_u,
    polytopeArgmax_smul_pos hK v (Z ω) (inv_pos.mpr hnorm_pos)]

/-- Almost sure convergence of the LSE over a convex polytope `Θ = conv {v₁, ..., v_K}` to the
selected random vertex `v_I` as `σ → ∞`. -/
theorem polytope_lse_tendsto_vertex_ae {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    (θ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun σ : ℝ ↦ Optimization.metricProj (convexHull ℝ (Set.range v)) (θ + σ • Z ω))
        atTop (𝓝 (v (polytopeArgmax hK v (Z ω)))) := by
  have hΘne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v ⟨0, hK⟩, subset_convexHull ℝ _ ⟨⟨0, hK⟩, rfl⟩⟩
  have hΘcmp : IsCompact (convexHull ℝ (Set.range v)) :=
    (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hΘconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  filter_upwards [large_sigma_projection_ae_of_hasLaw hZ hΘne hΘcmp hΘconv θ,
    polytope_supportFaceSet_ae_singleton hd hK hv hZ] with ω htend hface
  rw [hface] at htend
  have hproj : Optimization.metricProj ({v (polytopeArgmax hK v (Z ω))} :
      Set (EuclideanSpace ℝ (Fin d))) θ = v (polytopeArgmax hK v (Z ω)) :=
    mem_singleton_iff.mp (Optimization.metricProj_mem (singleton_nonempty _) isClosed_singleton
      (convex_singleton _) θ)
  rwa [hproj] at htend

/-- The selection probability `P(I = i)` of vertex `v_i` equals the uniform spherical probability
of its normal cone `N_Θ(v_i) ∩ S^{d-1}`. -/
theorem polytope_argmax_prob_eq_normalCone {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (i : Fin K) :
    P.real {ω | polytopeArgmax hK v (Z ω) = i} =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (u : EuclideanSpace ℝ (Fin d)) ∈
            Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)} := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  let A : Set (EuclideanSpace ℝ (Fin d)) := {z | polytopeArgmax hK v z = i}
  let N : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin d)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)}
  have hA_meas : MeasurableSet A := measurable_polytopeArgmax hK v (measurableSet_singleton i)
  have hN_meas : MeasurableSet N :=
    ((Optimization.isClosed_normalCone _ _).preimage continuous_subtype_val).measurableSet
  have hP_eq : P {ω | polytopeArgmax hK v (Z ω) = i} =
      stdGaussian (EuclideanSpace ℝ (Fin d)) A := by
    change P (Z ⁻¹' A) = _
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hA_meas, hZ.map_eq]
  have hU_eq : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) N =
      stdGaussian (EuclideanSpace ℝ (Fin d)) (TauCeti.sphereDirection e ⁻¹' N) := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e,
      Measure.map_apply (TauCeti.measurable_sphereDirection e) hN_meas]
  have hnt_ae : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), z ∉ vertexTieSet v := by
    rw [ae_iff]; simpa using stdGaussian_vertexTieSet_eq_zero hv
  have hae : A =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] (TauCeti.sphereDirection e ⁻¹' N) := by
    filter_upwards [stdGaussian_ae_ne_zero hd, hnt_ae] with z hz0 hnt
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnt_u : ∀ j k : Fin K, j ≠ k → ⟪v j - v k, ‖z‖⁻¹ • z⟫ ≠ 0 := fun j k hjk ↦ by
      rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero hnorm_pos.ne') (not_mem_vertexTieSet_iff.mp hnt j k hjk)
    simp only [mem_ofPred_eq, mem_preimage, A, N,
      TauCeti.coe_sphereDirection_of_ne_zero e hz0, NormedSpace.normalize]
    rw [← polytopeArgmax_smul_pos hK v z (inv_pos.mpr hnorm_pos)]
    exact polytopeArgmax_eq_iff_mem_normalCone_of_no_tie hK hnt_u i
  change (P {ω | polytopeArgmax hK v (Z ω) = i}).toReal =
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) N).toReal
  rw [hP_eq, hU_eq, measure_congr hae]

/-- The uniform spherical probabilities of the vertex normal cones of a polytope with distinct
vertices sum to `1`. -/
theorem polytope_sum_normalCone_prob_eq_one {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    ∑ i : Fin K,
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (u : EuclideanSpace ℝ (Fin d)) ∈
            Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)} = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let N : Fin K → Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun i ↦
    {u | (u : EuclideanSpace ℝ (Fin d)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)}
  have hN_meas : ∀ i : Fin K, MeasurableSet (N i) := fun i ↦
    ((Optimization.isClosed_normalCone _ _).preimage continuous_subtype_val).measurableSet
  have hae : (fun _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (1 : ℝ)) =ᵐ[μ]
      fun u ↦ ∑ i : Fin K, (N i).indicator (fun _ ↦ (1 : ℝ)) u := by
    filter_upwards [uniformSphereMeasure_ae_no_vertex_tie hd hv] with u hnt
    let i₀ := polytopeArgmax hK v (u : EuclideanSpace ℝ (Fin d))
    symm
    rw [Finset.sum_eq_single i₀]
    · exact indicator_of_mem (s := N i₀)
        ((polytopeArgmax_eq_iff_mem_normalCone_of_no_tie hK hnt i₀).mp rfl) _
    · intro i _ hi
      exact indicator_of_notMem (s := N i)
        (fun hmem ↦ hi ((polytopeArgmax_eq_iff_mem_normalCone_of_no_tie hK hnt i).mpr hmem).symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ i : Fin K, μ.real (N i)
      = ∑ i : Fin K, ∫ u, (N i).indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator_const _ (hN_meas i), smul_eq_mul, mul_one]
    _ = ∫ u, ∑ i : Fin K, (N i).indicator (fun _ ↦ (1 : ℝ)) u ∂μ :=
          (integral_finsetSum Finset.univ
            fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hN_meas i)).symm
    _ = ∫ _u, (1 : ℝ) ∂μ := integral_congr_ae hae.symm
    _ = 1 := by simp

/-- Explicit vertex-sum representation of the limiting diverging-noise risk for any convex polytope
`Θ = conv {v₁, ..., v_K}` with distinct vertices (`d ≥ 1`, `K ≥ 1`) and any `θ ∈ ℝ^d`. -/
theorem polytope_limitingRisk_eq_sum {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v : Fin K → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    (θ : EuclideanSpace ℝ (Fin d)) :
    limitingRisk θ (convexHull ℝ (Set.range v)) =
      ∑ i : Fin K,
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            (u : EuclideanSpace ℝ (Fin d)) ∈
              Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)} *
          ‖v i - θ‖ ^ 2 := by
  have hΘne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v ⟨0, hK⟩, subset_convexHull ℝ _ ⟨⟨0, hK⟩, rfl⟩⟩
  have hΘcmp : IsCompact (convexHull ℝ (Set.range v)) :=
    (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hΘconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  rw [limitingRisk_eq_integral_uniformSphere hd hΘne hΘcmp hΘconv θ]
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let N : Fin K → Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun i ↦
    {u | (u : EuclideanSpace ℝ (Fin d)) ∈
      Optimization.normalCone (convexHull ℝ (Set.range v)) (v i)}
  have hN_meas : ∀ i : Fin K, MeasurableSet (N i) := fun i ↦
    ((Optimization.isClosed_normalCone _ _).preimage continuous_subtype_val).measurableSet
  have hae : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖Optimization.metricProj
          (exposedFace (convexHull ℝ (Set.range v)) (u : EuclideanSpace ℝ (Fin d))) θ -
          θ‖ ^ 2) =ᵐ[μ]
      fun u ↦ ∑ i : Fin K, (N i).indicator (fun _ ↦ ‖v i - θ‖ ^ 2) u := by
    filter_upwards [uniformSphereMeasure_ae_no_vertex_tie hd hv] with u hnt
    let i₀ := polytopeArgmax hK v (u : EuclideanSpace ℝ (Fin d))
    have hface := polytope_supportFaceSet_eq_singleton_of_no_tie hK hnt
    have hproj : Optimization.metricProj ({v i₀} : Set (EuclideanSpace ℝ (Fin d))) θ = v i₀ :=
      mem_singleton_iff.mp (Optimization.metricProj_mem (singleton_nonempty _) isClosed_singleton
        (convex_singleton _) θ)
    rw [hface, hproj]
    symm
    rw [Finset.sum_eq_single i₀]
    · exact indicator_of_mem (s := N i₀)
        ((polytopeArgmax_eq_iff_mem_normalCone_of_no_tie hK hnt i₀).mp rfl) _
    · intro i _ hi
      exact indicator_of_notMem (s := N i)
        (fun hmem ↦ hi ((polytopeArgmax_eq_iff_mem_normalCone_of_no_tie hK hnt i).mpr hmem).symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_const _).indicator (hN_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hN_meas i), smul_eq_mul]

/-! ### 3. Coordinate ratios of a uniform random vector on `S¹` -/

/-- Under the uniform measure on `S¹ ⊆ ℝ²`, the first coordinate vanishes with probability zero. -/
theorem uniformSphere_fin2_coord_zero_eq_zero :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 0 = 0} = 0 := by
  have h := uniformSphereMeasure_hyperplane_eq_zero (d := 2) (by decide)
    (a := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)
  convert h using 2
  ext u
  simp [EuclideanSpace.inner_single_left]

/-- Under the uniform measure on `S¹ ⊆ ℝ²`, the second coordinate vanishes with probability zero.
-/
theorem uniformSphere_fin2_coord_one_eq_zero :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 1 = 0} = 0 := by
  have h := uniformSphereMeasure_hyperplane_eq_zero (d := 2) (by decide)
    (a := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)
  convert h using 2
  ext u
  simp [EuclideanSpace.inner_single_left]

private def fin2Ratio (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (u : EuclideanSpace ℝ (Fin 2)) 1 / (u : EuclideanSpace ℝ (Fin 2)) 0

private lemma measurable_fin2Ratio : Measurable fin2Ratio :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_subtype_coe).div
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_subtype_coe)

private def circleAngleMap (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi))

private lemma measurable_circleAngleMap : Measurable circleAngleMap :=
  TauCeti.circleSphereHomeomorph.measurable.comp AddCircle.measurable_mk'

private lemma fin2Ratio_comp_circleAngleMap : fin2Ratio ∘ circleAngleMap = Real.tan := by
  ext t
  simp [fin2Ratio, circleAngleMap, Real.tan_eq_sin_div_cos]

private lemma measurable_real_tan : Measurable Real.tan := by
  rw [show Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private lemma map_circleAngleMap_uniformMeasure (a : ℝ) :
    (TauCeti.Probability.uniformMeasure a (a + 2 * Real.pi)).map circleAngleMap =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change (TauCeti.Probability.uniformMeasure a (a + 2 * Real.pi)).map
      (TauCeti.circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) = _
  rw [← Measure.map_map TauCeti.circleSphereHomeomorph.measurable AddCircle.measurable_mk',
    TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) a,
    TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]

private lemma map_tan_uniformMeasure_shift (c : ℝ) :
    (TauCeti.Probability.uniformMeasure c (c + Real.pi)).map Real.tan = cauchyMeasure 0 1 := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let ι : AddCircle Real.pi → ℝ := fun θ ↦ (AddCircle.equivIco Real.pi (-(Real.pi / 2)) θ : ℝ)
  have hι_meas : Measurable ι :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco Real.pi (-(Real.pi / 2))).measurable
  have htan_lift : ∀ x : ℝ, Real.tan (ι (x : AddCircle Real.pi)) = Real.tan x := by
    intro x
    let y : ℝ := ι (x : AddCircle Real.pi)
    have hcoe : (y : AddCircle Real.pi) = (x : AddCircle Real.pi) := AddCircle.coe_equivIco
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hcoe
    have hx : x = y + k * Real.pi := by
      change k • Real.pi = -y + x at hk
      rw [zsmul_eq_mul] at hk
      linarith
    conv_rhs => rw [hx, Real.tan_add_int_mul_pi]
  have hfun : Real.tan = (Real.tan ∘ ι) ∘ ((↑) : ℝ → AddCircle Real.pi) := by
    ext x; exact (htan_lift x).symm
  have hpi_sum : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  have hmap_ι : (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)).map ι =
      TauCeti.Probability.uniformMeasure (-(Real.pi / 2)) (Real.pi / 2) := by
    have h := TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := Real.pi) (-(Real.pi / 2))
    conv_rhs at h => rw [hpi_sum]
    exact h
  rw [hfun, ← Measure.map_map (measurable_real_tan.comp hι_meas) AddCircle.measurable_mk',
    TauCeti.Probability.map_coe_uniformMeasure (T := Real.pi) c,
    ← Measure.map_map measurable_real_tan hι_meas, hmap_ι, ProbabilityTheory.map_tan_uniformMeasure]

private lemma cond_uniformMeasure_half (a : ℝ) :
    (TauCeti.Probability.uniformMeasure a (a + 2 * Real.pi))[|Ioo a (a + Real.pi)] =
      TauCeti.Probability.uniformMeasure a (a + Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hsub : Ioo a (a + Real.pi) ⊆ Ioc a (a + 2 * Real.pi) := fun t ht ↦
    ⟨ht.1, le_of_lt (by linarith [ht.2, Real.pi_pos])⟩
  have hdiff1 : a + 2 * Real.pi - a = 2 * Real.pi := by ring
  have hdiff2 : a + Real.pi - a = Real.pi := by ring
  have hmeas_half : TauCeti.Probability.uniformMeasure a (a + 2 * Real.pi) (Ioo a (a + Real.pi)) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal Real.pi := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioo,
      hdiff1, hdiff2]
  rw [ProbabilityTheory.cond, hmeas_half, TauCeti.Probability.uniformMeasure_eq_smul,
    TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hsub, smul_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, hdiff1, hdiff2]
  congr 1
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
    (Or.inr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'), inv_inv,
    mul_comm (ENNReal.ofReal (2 * Real.pi)), mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, mul_one]

private lemma map_cond_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) :
    (P[|X ⁻¹' s]).map X = μ[|s] := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ hX.aemeasurable.restrict,
    ← Measure.restrict_map_of_aemeasurable hX.aemeasurable hs,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hs, hX.map_eq, ProbabilityTheory.cond]

private lemma hasLaw_fin2Ratio_cond_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)} (hs : MeasurableSet s)
    (hmap : ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))[|s]).map
      fin2Ratio = cauchyMeasure 0 1) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P[|U ⁻¹' s] := by
  have hU_cond : AEMeasurable U P[|U ⁻¹' s] := hU.aemeasurable.restrict.smul_measure _
  refine ⟨measurable_fin2Ratio.comp_aemeasurable hU_cond, ?_⟩
  change (P[|U ⁻¹' s]).map (fin2Ratio ∘ U) = cauchyMeasure 0 1
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_fin2Ratio.aemeasurable hU_cond,
    map_cond_of_hasLaw hU hs, hmap]

private lemma map_fin2Ratio_cond_of_half (a : ℝ)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)} (hs : MeasurableSet s)
    (hiff : ∀ t ∈ Ioo a (a + 2 * Real.pi), circleAngleMap t ∈ s ↔ t ∈ Ioo a (a + Real.pi)) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))[|s]).map fin2Ratio =
      cauchyMeasure 0 1 := by
  let μ := TauCeti.Probability.uniformMeasure a (a + 2 * Real.pi)
  have hlaw : HasLaw circleAngleMap
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) μ :=
    ⟨measurable_circleAngleMap.aemeasurable, map_circleAngleMap_uniformMeasure a⟩
  have hae_dom : ∀ᵐ t ∂μ, t ∈ Ioo a (a + 2 * Real.pi) := by
    dsimp only [μ]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  have hpre_ae : circleAngleMap ⁻¹' s =ᵐ[μ] Ioo a (a + Real.pi) := by
    filter_upwards [hae_dom] with t ht
    exact hiff t ht
  have hcond_eq : μ[|circleAngleMap ⁻¹' s] =
      TauCeti.Probability.uniformMeasure a (a + Real.pi) := by
    rw [ProbabilityTheory.cond, measure_congr hpre_ae, Measure.restrict_congr_set hpre_ae,
      ← ProbabilityTheory.cond]
    exact cond_uniformMeasure_half a
  rw [← map_cond_of_hasLaw hlaw hs, hcond_eq,
    Measure.map_map measurable_fin2Ratio measurable_circleAngleMap,
    fin2Ratio_comp_circleAngleMap]
  exact map_tan_uniformMeasure_shift a

private lemma map_fin2Ratio_uniformSphere_fin2 :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map fin2Ratio =
      cauchyMeasure 0 1 := by
  rw [← map_circleAngleMap_uniformMeasure 0,
    Measure.map_map measurable_fin2Ratio measurable_circleAngleMap, fin2Ratio_comp_circleAngleMap]
  have hsplit : TauCeti.Probability.uniformMeasure 0 (0 + 2 * Real.pi) =
      (2 : ℝ≥0∞)⁻¹ • TauCeti.Probability.uniformMeasure 0 (0 + Real.pi) +
      (2 : ℝ≥0∞)⁻¹ • TauCeti.Probability.uniformMeasure Real.pi (Real.pi + Real.pi) := by
    have hunion : Ioc (0 : ℝ) (0 + 2 * Real.pi) =
        Ioc 0 (0 + Real.pi) ∪ Ioc Real.pi (Real.pi + Real.pi) := by
      ext t; simp only [mem_Ioc, mem_union, zero_add]
      constructor
      · intro ht
        rcases le_or_gt t Real.pi with h | h
        · exact Or.inl ⟨ht.1, h⟩
        · exact Or.inr ⟨h, by linarith [ht.2]⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) (0 + Real.pi)) (Ioc Real.pi (Real.pi + Real.pi)) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; simp only [mem_Ioc, zero_add] at ht1 ht2; linarith
    have hcoeff : (ENNReal.ofReal (2 * Real.pi))⁻¹ =
        (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Real.pi)⁻¹ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
      TauCeti.Probability.uniformMeasure_eq_smul, hunion,
      Measure.restrict_union hdisj measurableSet_Ioc]
    have h1 : (0 + 2 * Real.pi - 0 : ℝ) = 2 * Real.pi := by ring
    have h2 : (0 + Real.pi - 0 : ℝ) = Real.pi := by ring
    have h3 : (Real.pi + Real.pi - Real.pi : ℝ) = Real.pi := by ring
    rw [h1, h2, h3, hcoeff, smul_add, smul_smul, smul_smul]
  rw [hsplit, Measure.map_add _ _ measurable_real_tan,
    Measure.map_smul _ measurable_real_tan.aemeasurable,
    Measure.map_smul _ measurable_real_tan.aemeasurable,
    map_tan_uniformMeasure_shift 0, map_tan_uniformMeasure_shift Real.pi, ← add_smul]
  have hhalf : ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hhalf, one_smul]

/-- For `U ~ Unif(S¹)`, the coordinate ratio `U₁ / U₀` follows the standard Cauchy law
`cauchyMeasure 0 1`. -/
theorem hasLaw_ratio_uniformSphere_fin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P :=
  (HasLaw.mk measurable_fin2Ratio.aemeasurable map_fin2Ratio_uniformSphere_fin2).comp hU

private lemma map_fin2Ratio_cond_pos_snd :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))[|
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 < (u : EuclideanSpace ℝ (Fin 2)) 1}]).map fin2Ratio = cauchyMeasure 0 1 := by
  refine map_fin2Ratio_cond_of_half 0
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)).measurableSet
    fun t ht ↦ ?_
  simp only [mem_ofPred_eq, circleAngleMap, TauCeti.circleSphereHomeomorph_coe, mem_Ioo, zero_add,
    WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at ht ⊢
  constructor
  · intro hsin
    refine ⟨ht.1, ?_⟩
    by_contra hge
    push Not at hge
    have h2 : 0 ≤ Real.sin (t - Real.pi) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
    rw [Real.sin_sub_pi] at h2
    linarith
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2

/-- For `U ~ Unif(S¹)`, the conditional distribution of `U₁ / U₀` given `U₁ > 0` is
`cauchyMeasure 0 1`. -/
theorem hasLaw_ratio_uniformSphere_fin2_cond_pos_snd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P[|{ω | 0 < (U ω : EuclideanSpace ℝ (Fin 2)) 1}] :=
  hasLaw_fin2Ratio_cond_of_map_eq hU
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)).measurableSet
    map_fin2Ratio_cond_pos_snd

private lemma map_fin2Ratio_cond_pos_fst :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))[|
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 < (u : EuclideanSpace ℝ (Fin 2)) 0}]).map fin2Ratio = cauchyMeasure 0 1 := by
  refine map_fin2Ratio_cond_of_half (-(Real.pi / 2))
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).measurableSet
    fun t ht ↦ ?_
  simp only [mem_ofPred_eq, circleAngleMap, TauCeti.circleSphereHomeomorph_coe, mem_Ioo,
    WithLp.ofLp_toLp, Matrix.cons_val_zero] at ht ⊢
  constructor
  · intro hcos
    refine ⟨ht.1, ?_⟩
    by_contra hge
    push Not at hge
    have h2 : 0 ≤ Real.cos (t - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
    rw [Real.cos_sub_pi] at h2
    linarith
  · intro h; exact Real.cos_pos_of_mem_Ioo ⟨h.1, by linarith [h.2]⟩

private lemma map_fin2Ratio_cond_neg_fst :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))[|
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) 0 < 0}]).map fin2Ratio = cauchyMeasure 0 1 := by
  refine map_fin2Ratio_cond_of_half (Real.pi / 2)
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)
      continuous_const).measurableSet
    fun t ht ↦ ?_
  simp only [mem_ofPred_eq, circleAngleMap, TauCeti.circleSphereHomeomorph_coe, mem_Ioo,
    WithLp.ofLp_toLp, Matrix.cons_val_zero] at ht ⊢
  constructor
  · intro hcos
    refine ⟨ht.1, ?_⟩
    by_contra hge
    push Not at hge
    have h2 : 0 ≤ Real.cos (t - 2 * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
    rw [Real.cos_sub_two_pi] at h2
    linarith
  · intro h
    have hpos : 0 < Real.cos (t - Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Real.cos_sub_pi] at hpos
    linarith

/-- For `U ~ Unif(S¹)`, the conditional distribution of `U₁ / U₀` given `U₀ > 0` is
`cauchyMeasure 0 1`. -/
theorem hasLaw_ratio_uniformSphere_fin2_cond_pos_fst {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P[|{ω | 0 < (U ω : EuclideanSpace ℝ (Fin 2)) 0}] :=
  hasLaw_fin2Ratio_cond_of_map_eq hU
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).measurableSet
    map_fin2Ratio_cond_pos_fst

private lemma ae_ne_zero_uniformSphere_fin2_fst :
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))),
      (u : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  rw [ae_iff]
  simpa using uniformSphere_fin2_coord_zero_eq_zero

/-- For `U ~ Unif(S¹)`, the conditional distribution of `U₁ / U₀` given `U₀ ≥ 0` is
`cauchyMeasure 0 1`. -/
theorem hasLaw_ratio_uniformSphere_fin2_cond_nonneg_fst {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P[|{ω | 0 ≤ (U ω : EuclideanSpace ℝ (Fin 2)) 0}] := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hae : ({u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0} : Set _) =ᵐ[μ]
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 < (u : EuclideanSpace ℝ (Fin 2)) 0} := by
    filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
    exact ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hu), le_of_lt⟩
  have hmap : (μ[|{u | 0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0}]).map fin2Ratio =
      cauchyMeasure 0 1 := by
    rw [ProbabilityTheory.cond, measure_congr hae, Measure.restrict_congr_set hae,
      ← ProbabilityTheory.cond]
    exact map_fin2Ratio_cond_pos_fst
  exact hasLaw_fin2Ratio_cond_of_map_eq hU
    (isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).measurableSet
    hmap

/-- For `U ~ Unif(S¹)`, the conditional distribution of `U₁ / U₀` given `U₀ ≤ 0` is
`cauchyMeasure 0 1`. -/
theorem hasLaw_ratio_uniformSphere_fin2_cond_nonpos_fst {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ (U ω : EuclideanSpace ℝ (Fin 2)) 1 / (U ω : EuclideanSpace ℝ (Fin 2)) 0)
      (cauchyMeasure 0 1) P[|{ω | (U ω : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0}] := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hae : ({u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} : Set _) =ᵐ[μ]
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 0 < 0} := by
    filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
    exact ⟨fun h ↦ lt_of_le_of_ne h hu, le_of_lt⟩
  have hmap : (μ[|{u | (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0}]).map fin2Ratio =
      cauchyMeasure 0 1 := by
    rw [ProbabilityTheory.cond, measure_congr hae, Measure.restrict_congr_set hae,
      ← ProbabilityTheory.cond]
    exact map_fin2Ratio_cond_neg_fst
  exact hasLaw_fin2Ratio_cond_of_map_eq hU
    (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)
      continuous_const).measurableSet
    hmap

private lemma cauchyMeasure_real_Ici (x : ℝ) :
    (cauchyMeasure 0 1).real (Ici x) = 1 / 2 - Real.arctan x / Real.pi := by
  have hzero : cauchyMeasure 0 1 {x} = 0 := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have hae : (Ici x : Set ℝ) =ᵐ[cauchyMeasure 0 1] Ioi x := by
    have hdiff : (Ici x \ Ioi x : Set ℝ) = {x} := by
      ext y; simp only [Set.mem_sdiff, mem_Ici, mem_Ioi, not_lt, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    exact ae_eq_set.mpr ⟨by rw [hdiff]; exact hzero,
      by simp [Set.sdiff_eq_empty.mpr Ioi_subset_Ici_self]⟩
  have hcompl : (Ioi x : Set ℝ) = (Iic x)ᶜ := by ext y; simp
  rw [Measure.real, measure_congr hae, hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  change 1 - (cauchyMeasure 0 1).real (Iic x) = _
  rw [← cdf_eq_real, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x]
  simp only [NNReal.coe_one, sub_zero, div_one]
  ring

/-- Uniform spherical probability on `S¹` of the angular sector `{u₀ ≥ 0 ∧ a u₀ + u₁ ≥ 0}`:
equals `1 / 4 + arctan a / (2 π)` for every `a : ℝ`. -/
theorem uniformSphere_fin2_real_nonneg_fst_and_linear_nonneg (a : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
        0 ≤ a * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} =
      1 / 4 + Real.arctan a / (2 * Real.pi) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let s : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | 0 < (u : EuclideanSpace ℝ (Fin 2)) 0}
  have hs_meas : MeasurableSet s :=
    (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).measurableSet
  have hae : ({u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
        0 ≤ a * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} : Set _) =ᵐ[μ]
      (s ∩ fin2Ratio ⁻¹' Ici (-a)) := by
    filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, s, fin2Ratio]
    constructor
    · rintro ⟨h0, hlin⟩
      have hpos : 0 < (u : EuclideanSpace ℝ (Fin 2)) 0 := lt_of_le_of_ne h0 (Ne.symm hu)
      exact ⟨hpos, (le_div_iff₀ hpos).mpr (by linarith)⟩
    · rintro ⟨hpos, hdiv⟩
      exact ⟨hpos.le, by linarith [(le_div_iff₀ hpos).mp hdiv]⟩
  have hμs_real : μ.real s = 1 / 2 := by
    have hae_s : s =ᵐ[μ] {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 ≤ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (u : EuclideanSpace ℝ (Fin 2))⟫} := by
      filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
      simp only [mem_ofPred_eq, s, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm hu)⟩
    rw [Measure.real, measure_congr hae_s]
    exact uniformSphereMeasure_halfSpace_eq_half (d := 2) (by decide)
      (a := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)
  have hμs_ne0 : μ s ≠ 0 := by intro h0; simp [Measure.real, h0] at hμs_real
  have hmul_eq : μ (s ∩ fin2Ratio ⁻¹' Ici (-a)) = μ s * (cauchyMeasure 0 1) (Ici (-a)) := by
    rw [← map_fin2Ratio_cond_pos_fst, Measure.map_apply measurable_fin2Ratio measurableSet_Ici,
      cond_apply hs_meas, ← mul_assoc, ENNReal.mul_inv_cancel hμs_ne0 (measure_ne_top μ s), one_mul]
  rw [Measure.real, measure_congr hae, hmul_eq, ENNReal.toReal_mul]
  change μ.real s * (cauchyMeasure 0 1).real (Ici (-a)) = _
  rw [hμs_real, cauchyMeasure_real_Ici (-a), Real.arctan_neg]
  ring

/-- Uniform spherical probability on `S¹` of the angular sector `{u₀ ≤ 0 ∧ x u₀ + u₁ ≥ 0}`:
equals `1 / 4 - arctan x / (2 π)` for every `x : ℝ`. -/
theorem uniformSphere_fin2_real_nonpos_fst_and_linear_nonneg (x : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 ∧
        0 ≤ x * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} =
      1 / 4 - Real.arctan x / (2 * Real.pi) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let s : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin 2)) 0 < 0}
  have hs_meas : MeasurableSet s :=
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)
      continuous_const).measurableSet
  have hae : ({u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 ∧
        0 ≤ x * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} : Set _) =ᵐ[μ]
      (s ∩ fin2Ratio ⁻¹' Iic (-x)) := by
    filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, s, fin2Ratio]
    constructor
    · rintro ⟨h0, hlin⟩
      have hneg : (u : EuclideanSpace ℝ (Fin 2)) 0 < 0 := lt_of_le_of_ne h0 hu
      exact ⟨hneg, (div_le_iff_of_neg hneg).mpr (by linarith)⟩
    · rintro ⟨hneg, hdiv⟩
      exact ⟨hneg.le, by linarith [(div_le_iff_of_neg hneg).mp hdiv]⟩
  have hμs_real : μ.real s = 1 / 2 := by
    have hae_s : s =ᵐ[μ] {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 ≤ ⟪-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (u : EuclideanSpace ℝ (Fin 2))⟫} := by
      filter_upwards [ae_ne_zero_uniformSphere_fin2_fst] with u hu
      simp only [mem_ofPred_eq, s, inner_neg_left, EuclideanSpace.inner_single_left,
        map_one, one_mul, Left.nonneg_neg_iff]
      exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hu⟩
    rw [Measure.real, measure_congr hae_s]
    exact uniformSphereMeasure_halfSpace_eq_half (d := 2) (by decide)
      (a := -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)
  have hμs_ne0 : μ s ≠ 0 := by intro h0; simp [Measure.real, h0] at hμs_real
  have hmul_eq : μ (s ∩ fin2Ratio ⁻¹' Iic (-x)) = μ s * (cauchyMeasure 0 1) (Iic (-x)) := by
    rw [← map_fin2Ratio_cond_neg_fst, Measure.map_apply measurable_fin2Ratio measurableSet_Iic,
      cond_apply hs_meas, ← mul_assoc, ENNReal.mul_inv_cancel hμs_ne0 (measure_ne_top μ s), one_mul]
  rw [Measure.real, measure_congr hae, hmul_eq, ENNReal.toReal_mul]
  change μ.real s * (cauchyMeasure 0 1).real (Iic (-x)) = _
  rw [hμs_real, ← cdf_eq_real,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-x)]
  simp only [NNReal.coe_one, sub_zero, div_one, Real.arctan_neg]
  ring

/-! ### 4. Uniform diverging-noise risk convergence and finite-noise worst-case reversal -/

/-- Uniform Lipschitz regularity of the finite-noise risk `θ ↦ lseRisk σ θ Θ` on a compact convex
set `Θ`, with constant `4 * Metric.diam Θ` independent of `σ`. -/
theorem lseRisk_lipschitz {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (σ : ℝ)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |lseRisk σ θ Θ - lseRisk σ θ' Θ| ≤ 4 * Metric.diam Θ * ‖θ - θ'‖ := by
  have hΘne : Θ.Nonempty := ⟨θ, hθ⟩
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  have hΘbdd : Bornology.IsBounded Θ := hΘcmp.isBounded
  have hlip := Optimization.lipschitzWith_one_metricProj Θ
  have hproj_cont := Optimization.continuous_metricProj Θ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ‖Optimization.metricProj Θ (θ' + σ • z) - θ'‖ ^ 2
  have hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.mono' (integrable_const (Metric.diam Θ ^ 2))
      (by fun_prop : Continuous f).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd : ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΘbdd (Optimization.metricProj_mem hΘne hΘcl hΘconv _) hθ
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hg_int : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.mono' (integrable_const (Metric.diam Θ ^ 2))
      (by fun_prop : Continuous g).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd : ‖Optimization.metricProj Θ (θ' + σ • z) - θ'‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΘbdd (Optimization.metricProj_mem hΘne hΘcl hΘconv _) hθ'
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d), |f z - g z| ≤ 4 * Metric.diam Θ * ‖θ - θ'‖ := by
    intro z
    set a := Optimization.metricProj Θ (θ + σ • z) - θ
    set b := Optimization.metricProj Θ (θ' + σ • z) - θ'
    have ha : ‖a‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΘbdd (Optimization.metricProj_mem hΘne hΘcl hΘconv _) hθ
    have hb : ‖b‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΘbdd (Optimization.metricProj_mem hΘne hΘcl hΘconv _) hθ'
    have hproj_dist : ‖Optimization.metricProj Θ (θ + σ • z) -
        Optimization.metricProj Θ (θ' + σ • z)‖ ≤ ‖θ - θ'‖ := by
      have h1 := hlip.dist_le_mul (θ + σ • z) (θ' + σ • z)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_right_eq_sub] at h1
      exact h1
    have hab : ‖a - b‖ ≤ 2 * ‖θ - θ'‖ := by
      have hrew : a - b = (Optimization.metricProj Θ (θ + σ • z) -
          Optimization.metricProj Θ (θ' + σ • z)) - (θ - θ') := by simp only [a, b]; abel
      rw [hrew]
      linarith [norm_sub_le (Optimization.metricProj Θ (θ + σ • z) -
        Optimization.metricProj Θ (θ' + σ • z)) (θ - θ')]
    have hsq : |‖a‖ ^ 2 - ‖b‖ ^ 2| = (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| := by
      rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |f z - g z|
        = (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| := hsq
      _ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (2 * Metric.diam Θ) * (2 * ‖θ - θ'‖) :=
          mul_le_mul (by linarith) hab (norm_nonneg _) (by positivity)
      _ = 4 * Metric.diam Θ * ‖θ - θ'‖ := by ring
  rw [lseRisk_def, lseRisk_def, ← integral_sub hf_int hg_int]
  calc |∫ z, (f z - g z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))|
      ≤ ∫ z, |f z - g z| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _z, 4 * Metric.diam Θ * ‖θ - θ'‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        integral_mono (hf_int.sub hg_int).abs (integrable_const _) hpt
    _ = 4 * Metric.diam Θ * ‖θ - θ'‖ := by simp

/-- Lipschitz regularity of the limiting risk `θ ↦ limitingRisk θ Θ` on a compact convex set `Θ`,
with constant `4 * Metric.diam Θ`. -/
theorem limitingRisk_lipschitz {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |limitingRisk θ Θ - limitingRisk θ' Θ| ≤ 4 * Metric.diam Θ * ‖θ - θ'‖ := by
  have htend : Tendsto (fun σ : ℝ ↦ |lseRisk σ θ Θ - lseRisk σ θ' Θ|) atTop
      (𝓝 |limitingRisk θ Θ - limitingRisk θ' Θ|) :=
    ((tendsto_lseRisk_atTop ⟨θ, hθ⟩ hΘcmp hΘconv θ).sub
      (tendsto_lseRisk_atTop ⟨θ', hθ'⟩ hΘcmp hΘconv θ')).abs
  exact le_of_tendsto htend (Eventually.of_forall fun σ ↦ lseRisk_lipschitz hΘcmp hΘconv σ hθ hθ')

/-- Uniform convergence of `lseRisk σ · Θ` to `limitingRisk · Θ` over any nonempty compact convex
set `Θ` as `σ → ∞`. -/
theorem tendsto_sSup_abs_lseRisk_sub_limitingRisk {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) :
    Tendsto (fun σ : ℝ ↦ sSup ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := 8 * Metric.diam Θ + 1
  have hL_pos : 0 < L := by have := Metric.diam_nonneg (s := Θ); dsimp [L]; linarith
  let δ : ℝ := ε / (3 * L)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨F, hFΘ, hFfin, hcover⟩ := hΘcmp.elim_finite_subcover_image
    (fun (y : EuclideanSpace ℝ (Fin d)) _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hδ_pos))
  have hpt : ∀ y ∈ hFfin.toFinset,
      ∀ᶠ σ : ℝ in atTop, |lseRisk σ y Θ - limitingRisk y Θ| < ε / 3 := by
    intro y _hy
    obtain ⟨σ₀, hσ₀⟩ := Metric.tendsto_atTop.mp (tendsto_lseRisk_atTop hΘne hΘcmp hΘconv y)
      (ε / 3) (by positivity)
    exact eventually_atTop.mpr ⟨σ₀, fun σ hσ ↦ by simpa [Real.dist_eq] using hσ₀ σ hσ⟩
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp ((Filter.eventually_all_finset hFfin.toFinset).mpr hpt)
  refine ⟨σ₀, fun σ hσ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hbdd : BddAbove ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) := by
    refine ⟨Metric.diam Θ ^ 2, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [abs_le]
    exact ⟨by linarith [lseRisk_nonneg σ θ Θ, limitingRisk_le_diam_sq hΘcmp hΘconv hθ],
      by linarith [lseRisk_le_diam_sq σ hΘcmp hΘconv hθ, limitingRisk_nonneg θ Θ]⟩
  have hnonneg : 0 ≤ sSup ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) := by
    obtain ⟨θ₀, hθ₀⟩ := hΘne
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
  have hle : sSup ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) ≤ 2 * ε / 3 := by
    refine csSup_le (hΘne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨y, hyF, hθball⟩ := mem_iUnion₂.mp (hcover hθ)
    have hyΘ : y ∈ Θ := hFΘ hyF
    have hdist : ‖θ - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hθball
    have h1 := lseRisk_lipschitz hΘcmp hΘconv σ hθ hyΘ
    have h2 : |lseRisk σ y Θ - limitingRisk y Θ| < ε / 3 :=
      hσ₀ σ hσ y ((Set.Finite.mem_toFinset hFfin).mpr hyF)
    have h3 := limitingRisk_lipschitz hΘcmp hΘconv hyΘ hθ
    rw [norm_sub_rev] at h3
    have htri : |lseRisk σ θ Θ - limitingRisk θ Θ| ≤
        |lseRisk σ θ Θ - lseRisk σ y Θ| + |lseRisk σ y Θ - limitingRisk y Θ| +
          |limitingRisk y Θ - limitingRisk θ Θ| := by
      have ha := abs_add_le (lseRisk σ θ Θ - lseRisk σ y Θ) (lseRisk σ y Θ - limitingRisk θ Θ)
      have hb := abs_add_le (lseRisk σ y Θ - limitingRisk y Θ)
        (limitingRisk y Θ - limitingRisk θ Θ)
      have heq1 : (lseRisk σ θ Θ - lseRisk σ y Θ) + (lseRisk σ y Θ - limitingRisk θ Θ) =
          lseRisk σ θ Θ - limitingRisk θ Θ := by ring
      have heq2 : (lseRisk σ y Θ - limitingRisk y Θ) + (limitingRisk y Θ - limitingRisk θ Θ) =
          lseRisk σ y Θ - limitingRisk θ Θ := by ring
      rw [heq1] at ha; rw [heq2] at hb; linarith
    have h8 : 8 * Metric.diam Θ * ‖θ - y‖ ≤ ε / 3 := by
      calc 8 * Metric.diam Θ * ‖θ - y‖
          ≤ L * δ := mul_le_mul (by dsimp [L]; linarith) hdist.le (norm_nonneg _) hL_pos.le
        _ = ε / 3 := by dsimp [δ]; field_simp [hL_pos.ne']
    linarith
  rw [abs_of_nonneg hnonneg]
  linarith

/-- Convergence of the worst-case LSE risk over a nonempty compact convex set `Θ` to the
worst-case limiting risk as `σ → ∞`. -/
theorem tendsto_sSup_lseRisk_atTop {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) :
    Tendsto (fun σ : ℝ ↦ sSup ((fun θ ↦ lseRisk σ θ Θ) '' Θ)) atTop
      (𝓝 (sSup ((fun θ ↦ limitingRisk θ Θ) '' Θ))) := by
  have hbdd_inf : BddAbove ((fun θ ↦ limitingRisk θ Θ) '' Θ) :=
    ⟨Metric.diam Θ ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact limitingRisk_le_diam_sq hΘcmp hΘconv hθ⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun σ ↦ ?_)
    (tendsto_sSup_abs_lseRisk_sub_limitingRisk hΘne hΘcmp hΘconv)
  have hbdd_σ : BddAbove ((fun θ ↦ lseRisk σ θ Θ) '' Θ) :=
    ⟨Metric.diam Θ ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact lseRisk_le_diam_sq σ hΘcmp hΘconv hθ⟩
  have hbdd_diff : BddAbove ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) := by
    refine ⟨Metric.diam Θ ^ 2, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [abs_le]
    exact ⟨by linarith [lseRisk_nonneg σ θ Θ, limitingRisk_le_diam_sq hΘcmp hΘconv hθ],
      by linarith [lseRisk_le_diam_sq σ hΘcmp hΘconv hθ, limitingRisk_nonneg θ Θ]⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hsub : sSup ((fun θ ↦ limitingRisk θ Θ) '' Θ) ≤
        sSup ((fun θ ↦ lseRisk σ θ Θ) '' Θ) +
          sSup ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) := by
      refine csSup_le (hΘne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      linarith [le_csSup hbdd_σ ⟨θ, hθ, rfl⟩, le_csSup hbdd_diff ⟨θ, hθ, rfl⟩,
        neg_abs_le (lseRisk σ θ Θ - limitingRisk θ Θ)]
    linarith
  · have hsub : sSup ((fun θ ↦ lseRisk σ θ Θ) '' Θ) ≤
        sSup ((fun θ ↦ limitingRisk θ Θ) '' Θ) +
          sSup ((fun θ ↦ |lseRisk σ θ Θ - limitingRisk θ Θ|) '' Θ) := by
      refine csSup_le (hΘne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      linarith [le_csSup hbdd_inf ⟨θ, hθ, rfl⟩, le_csSup hbdd_diff ⟨θ, hθ, rfl⟩,
        le_abs_self (lseRisk σ θ Θ - limitingRisk θ Θ)]
    linarith

/-- Strict separation of worst-case limiting risks implies strict worst-case risk reversal at all
sufficiently large finite noise levels `σ ≥ σ₀`. -/
theorem finite_sigma_worst_case_reversal {d : ℕ}
    {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hSne : Θ_S.Nonempty) (hScmp : IsCompact Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLne : Θ_L.Nonempty) (hLcmp : IsCompact Θ_L) (hLconv : Convex ℝ Θ_L)
    (hsep : sSup ((fun θ ↦ limitingRisk θ Θ_L) '' Θ_L) <
      sSup ((fun θ ↦ limitingRisk θ Θ_S) '' Θ_S)) :
    ∃ σ₀ : ℝ, ∀ σ ≥ σ₀,
      sSup ((fun θ ↦ lseRisk σ θ Θ_L) '' Θ_L) <
        sSup ((fun θ ↦ lseRisk σ θ Θ_S) '' Θ_S) := by
  have htend := (tendsto_sSup_lseRisk_atTop hSne hScmp hSconv).sub
    (tendsto_sSup_lseRisk_atTop hLne hLcmp hLconv)
  have hev : ∀ᶠ σ : ℝ in atTop,
      0 < sSup ((fun θ ↦ lseRisk σ θ Θ_S) '' Θ_S) -
        sSup ((fun θ ↦ lseRisk σ θ Θ_L) '' Θ_L) :=
    htend.eventually (Ioi_mem_nhds (sub_pos.mpr hsep))
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp hev
  exact ⟨σ₀, fun σ hσ ↦ sub_pos.mp (hσ₀ σ hσ)⟩

end Papers.arxiv_2601_16041
