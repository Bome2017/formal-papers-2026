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
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2601_16041.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2601_16041.LargeNoise

/-!
# Quantitative Large-Noise Bounds for Compact Convex Polytopes

Formalization of Appendix D of Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints*
(`arXiv:2601.16041v2`), establishing an explicit `O(σ⁻¹)` convergence rate for
`R_∞(θ⋆; Θ) - R_σ(θ⋆; Θ)` on compact convex polytopes, proving sharpness of the `σ⁻¹` rate on the
hypercube `[-1, 1]^d`, and deducing an explicit finite-noise threshold for risk reversal.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_16041.quantPolytopeConst`,
  `Papers.arxiv_2601_16041.vertexMinSep`: quantitative polytope constant `√(2 / π)` and minimum
  pairwise vertex separation `δ_Θ = min_{i ≠ j} ‖v_i - v_j‖`.
- `Papers.arxiv_2601_16041.norm_metricProj_sub_sq_le_exposedFace`,
  `Papers.arxiv_2601_16041.lseRisk_le_limitingRisk`,
  `Papers.arxiv_2601_16041.metricProj_eq_exposedFaceProj_of_margin`: deterministic upper bound
  and margin criterion for exact equality between finite-noise and exposed-face projections.
- `Papers.arxiv_2601_16041.stdGaussian_real_abs_inner_le`: Gaussian inner-product
  anti-concentration bound.
- `Papers.arxiv_2601_16041.quant_diverging_noise_polytope`,
  `Papers.arxiv_2601_16041.exists_quant_diverging_noise_polytope`: quantitative `O(σ⁻¹)` bound
  for `R_∞(θ⋆; Θ) - R_σ(θ⋆; Θ)` on compact convex polytopes.
- `Papers.arxiv_2601_16041.unitCube`, `Papers.arxiv_2601_16041.metricProj_unitCube`,
  `Papers.arxiv_2601_16041.lseRisk_unitCube_zero`,
  `Papers.arxiv_2601_16041.limitingRisk_unitCube_zero`,
  `Papers.arxiv_2601_16041.tendsto_mul_unitCube_risk_gap`,
  `Papers.arxiv_2601_16041.unitCube_risk_gap_isEquivalent`: exact `σ⁻¹` sharpness remark on
  `[-1, 1]^d`.
- `Papers.arxiv_2601_16041.quant_threshold_polytope`: explicit finite-noise threshold for
  polytope risk reversal.

## Source correspondence

- `risk-reversal-combined.tex` Appendix D
  (`prop:quant-diverging-noise-polytope`): `quantPolytopeConst`, `vertexMinSep`,
  `norm_metricProj_sub_sq_le_exposedFace`, `lseRisk_le_limitingRisk`,
  `metricProj_eq_exposedFaceProj_of_margin`, `stdGaussian_real_abs_inner_le`,
  `quant_diverging_noise_polytope`, `exists_quant_diverging_noise_polytope`.
- `risk-reversal-combined.tex` Appendix D (Remark on sharpness of
  the `σ⁻¹` dependence): `unitCube`, `metricProj_unitCube`, `lseRisk_unitCube_zero`,
  `limitingRisk_unitCube_zero`, `tendsto_mul_unitCube_risk_gap`,
  `unitCube_risk_gap_isEquivalent`.
- `risk-reversal-combined.tex` Appendix D
  (`cor:quant-threshold-polytope`): `quant_threshold_polytope`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology RealInnerProductSpace ENNReal Asymptotics

namespace Papers.arxiv_2601_16041

/-! ### 1. Quantitative constant and minimum vertex separation -/

/-- Explicit positive constant `C_d = √(2 / π)` in the quantitative polytope convergence bound. -/
def quantPolytopeConst (_d : ℕ) : ℝ :=
  Real.sqrt (2 / Real.pi)

/-- Definitional unfolding of `quantPolytopeConst`. -/
theorem quantPolytopeConst_def (d : ℕ) :
    quantPolytopeConst d = Real.sqrt (2 / Real.pi) := by
  rw [quantPolytopeConst]

/-- `quantPolytopeConst d` is strictly positive for every `d`. -/
theorem quantPolytopeConst_pos (d : ℕ) : 0 < quantPolytopeConst d := by
  rw [quantPolytopeConst_def]
  exact Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)

/-- Minimum pairwise Euclidean separation `δ_Θ = min_{i ≠ j} ‖v_i - v_j‖` among indexed vertices. -/
def vertexMinSep {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ i j : Fin m, i ≠ j ∧ r = ‖v i - v j‖}

/-- Definitional unfolding of `vertexMinSep`. -/
theorem vertexMinSep_def {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    vertexMinSep v = sInf {r : ℝ | ∃ i j : Fin m, i ≠ j ∧ r = ‖v i - v j‖} := by
  rw [vertexMinSep]

/-- For every pair of distinct indices `i ≠ j`, `vertexMinSep v ≤ ‖v i - v j‖`. -/
theorem vertexMinSep_le {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d))
    {i j : Fin m} (hij : i ≠ j) :
    vertexMinSep v ≤ ‖v i - v j‖ := by
  rw [vertexMinSep_def]
  refine csInf_le ⟨0, ?_⟩ ⟨i, j, hij, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

/-- If `m ≥ 2` and `v : Fin m → ℝ^d` is injective, then `vertexMinSep v > 0`. -/
theorem vertexMinSep_pos {d m : ℕ} (hm : 2 ≤ m) {v : Fin m → EuclideanSpace ℝ (Fin d)}
    (hv : Function.Injective v) :
    0 < vertexMinSep v := by
  rw [vertexMinSep_def]
  let S : Set ℝ := {r : ℝ | ∃ i j : Fin m, i ≠ j ∧ r = ‖v i - v j‖}
  have hS_fin : S.Finite := by
    refine ((Set.toFinite (Set.univ : Set (Fin m × Fin m))).image
      (fun p : Fin m × Fin m ↦ ‖v p.1 - v p.2‖)).subset ?_
    rintro _ ⟨i, j, _, rfl⟩
    exact ⟨(i, j), mem_univ _, rfl⟩
  have hS_ne : S.Nonempty := by
    refine ⟨‖v ⟨0, by omega⟩ - v ⟨1, by omega⟩‖, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
    intro h
    have := congrArg Fin.val h
    norm_num at this
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact norm_nonneg _
  obtain ⟨i, j, hij, hmem⟩ := hS_fin.isClosed.csInf_mem hS_ne hS_bdd
  rw [hmem]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne hij))

/-! ### 2. Deterministic projection bounds -/

/-- Pointwise monotonicity of squared projection error toward the exposed face: for nonempty
compact convex `Θ`, `σ > 0`, and `z ≠ 0`,
`‖Π_Θ(θ + σ z) - θ‖² ≤ ‖Π_{F_Θ(z / ‖z‖)}(θ) - θ‖²`. -/
theorem norm_metricProj_sub_sq_le_exposedFace {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 ≤
      ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2 := by
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  let u : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  let F : Set (EuclideanSpace ℝ (Fin d)) := exposedFace Θ u
  have hFne : F.Nonempty := exposedFace_nonempty hΘcmp hΘne u
  have hFcl : IsClosed F := (isCompact_exposedFace hΘcmp u).isClosed
  have hFconv : Convex ℝ F := convex_exposedFace hΘconv u
  set p : EuclideanSpace ℝ (Fin d) := Optimization.metricProj Θ (θ + σ • z)
  set q : EuclideanSpace ℝ (Fin d) := Optimization.metricProj F θ
  have hp_mem : p ∈ Θ := Optimization.metricProj_mem hΘne hΘcl hΘconv _
  have hq_memF : q ∈ F := Optimization.metricProj_mem hFne hFcl hFconv θ
  have hq_memΘ : q ∈ Θ := exposedFace_subset Θ u hq_memF
  have hpyth := Optimization.norm_metricProj_sub_sq_add_le hΘcl hΘconv (θ + σ • z) hq_memΘ
  have hmin : ‖p - (θ + σ • z)‖ ^ 2 ≤ ‖q - (θ + σ • z)‖ ^ 2 := by
    rw [norm_sub_rev (θ + σ • z) p, norm_sub_rev (θ + σ • z) q] at hpyth
    linarith [sq_nonneg ‖p - q‖]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖w - (θ + σ • z)‖ ^ 2 = ‖w - θ‖ ^ 2 - 2 * σ * ⟪w - θ, z⟫ + ‖σ • z‖ ^ 2 := by
    intro w
    have hrew : w - (θ + σ • z) = (w - θ) - σ • z := by abel
    rw [hrew, norm_sub_sq_real, real_inner_smul_right]
    ring
  rw [hexp p, hexp q] at hmin
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinner : 0 ≤ ⟪q - θ, z⟫ - ⟪p - θ, z⟫ := by
    have hsub : ⟪q - θ, z⟫ - ⟪p - θ, z⟫ = ‖z‖ * (⟪q, u⟫ - ⟪p, u⟫) := by
      simp only [u, inner_sub_left, real_inner_smul_right]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hznorm.ne', one_mul]
      ring
    rw [hsub]
    exact mul_nonneg hznorm.le (sub_nonneg.mpr ((mem_exposedFace_iff.mp hq_memF).2 p hp_mem))
  have hterm : 0 ≤ 2 * σ * (⟪q - θ, z⟫ - ⟪p - θ, z⟫) :=
    mul_nonneg (by positivity) hinner
  linarith

private lemma integrable_lseRisk_integrand {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have ⟨y₀, hy₀⟩ := hΘne
  have hproj_cont := Optimization.continuous_metricProj Θ
  refine Integrable.mono' (integrable_const ((Metric.diam Θ + ‖y₀ - θ‖) ^ 2))
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hp : Optimization.metricProj Θ (θ + σ • z) ∈ Θ :=
    Optimization.metricProj_mem hΘne hΘcmp.isClosed hΘconv _
  have h1 : ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ≤
      ‖Optimization.metricProj Θ (θ + σ • z) - y₀‖ + ‖y₀ - θ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (Optimization.metricProj Θ (θ + σ • z) - y₀) (y₀ - θ)
  have h2 : ‖Optimization.metricProj Θ (θ + σ • z) - y₀‖ ≤ Metric.diam Θ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hp hy₀
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

private lemma integrable_limitingRisk_integrand {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have ⟨y₀, hy₀⟩ := hΘne
  have hproj_cont := Optimization.continuous_metricProj Θ
  have haes : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) ↦
        ‖Optimization.metricProj Θ (θ + (n : ℝ) • z) - θ‖ ^ 2)
      (fun n ↦ (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖Optimization.metricProj Θ (θ + (n : ℝ) • z) - θ‖ ^ 2).aestronglyMeasurable) ?_
    filter_upwards [large_sigma_projection_ae hΘne hΘcmp hΘconv θ] with z hz
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - θ‖ ^ 2 := by fun_prop
    exact hcont.continuousAt.tendsto.comp (hz.comp tendsto_natCast_atTop_atTop)
  refine Integrable.mono' (integrable_const ((Metric.diam Θ + ‖y₀ - θ‖) ^ 2)) haes
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hFne : (exposedFace Θ (‖z‖⁻¹ • z)).Nonempty :=
    exposedFace_nonempty hΘcmp hΘne _
  have hFcl : IsClosed (exposedFace Θ (‖z‖⁻¹ • z)) :=
    (isCompact_exposedFace hΘcmp _).isClosed
  have hFconv : Convex ℝ (exposedFace Θ (‖z‖⁻¹ • z)) :=
    convex_exposedFace hΘconv _
  have hq : Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ ∈ Θ :=
    exposedFace_subset Θ _ (Optimization.metricProj_mem hFne hFcl hFconv θ)
  have h1 : ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ≤
      ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - y₀‖ + ‖y₀ - θ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - y₀) (y₀ - θ)
  have h2 : ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - y₀‖ ≤
      Metric.diam Θ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hq hy₀
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- For every nonempty compact convex set `Θ ⊆ ℝ^d` (`d ≥ 1`) and `σ > 0`, the finite-noise risk is
bounded above by the diverging-noise limiting risk: `lseRisk σ θ Θ ≤ limitingRisk θ Θ`. -/
theorem lseRisk_le_limitingRisk {d : ℕ} (hd : 0 < d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘne : Θ.Nonempty) (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    lseRisk σ θ Θ ≤ limitingRisk θ Θ := by
  rw [lseRisk_def, limitingRisk_def]
  refine integral_mono_ae (integrable_lseRisk_integrand hΘne hΘcmp hΘconv σ θ)
    (integrable_limitingRisk_integrand hΘne hΘcmp hΘconv θ) ?_
  filter_upwards [stdGaussian_ae_ne_zero hd] with z hz
  exact norm_metricProj_sub_sq_le_exposedFace hΘne hΘcmp hΘconv θ hσ hz

/-- Deterministic margin criterion for polytopes: if `Θ = conv {v_1, ..., v_m}`, `θ ∈ Θ`, `σ > 0`,
`z ≠ 0`, and every vertex `v_i ∈ F_Θ(z / ‖z‖)` beats every off-face vertex `v_j ∉ F_Θ(z / ‖z‖)` by
`σ ⟪z, v_i - v_j⟫ ≥ diam(Θ)²`, then `Π_Θ(θ + σ z) = Π_{F_Θ(z / ‖z‖)}(θ)`. -/
theorem metricProj_eq_exposedFaceProj_of_margin {d m : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ convexHull ℝ (Set.range v))
    {σ : ℝ} (_hσ : 0 < σ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (hmargin : ∀ i j : Fin m,
      v i ∈ exposedFace (convexHull ℝ (Set.range v)) (‖z‖⁻¹ • z) →
      v j ∉ exposedFace (convexHull ℝ (Set.range v)) (‖z‖⁻¹ • z) →
      Metric.diam (convexHull ℝ (Set.range v)) ^ 2 ≤ σ * ⟪z, v i - v j⟫) :
    Optimization.metricProj (convexHull ℝ (Set.range v)) (θ + σ • z) =
      Optimization.metricProj
        (exposedFace (convexHull ℝ (Set.range v)) (‖z‖⁻¹ • z)) θ := by
  set Θ : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range v)
  have hΘne : Θ.Nonempty := ⟨θ, hθ⟩
  have hΘcmp : IsCompact Θ := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  have hΘconv : Convex ℝ Θ := convex_convexHull ℝ _
  let u : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  let F : Set (EuclideanSpace ℝ (Fin d)) := exposedFace Θ u
  have hFne : F.Nonempty := exposedFace_nonempty hΘcmp hΘne u
  have hFcl : IsClosed F := (isCompact_exposedFace hΘcmp u).isClosed
  have hFconv : Convex ℝ F := convex_exposedFace hΘconv u
  set q : EuclideanSpace ℝ (Fin d) := Optimization.metricProj F θ
  have hq_memF : q ∈ F := Optimization.metricProj_mem hFne hFcl hFconv θ
  have hq_memΘ : q ∈ Θ := exposedFace_subset Θ u hq_memF
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  symm
  refine (Optimization.eq_metricProj_iff hΘne hΘcl hΘconv).mpr ⟨hq_memΘ, ?_⟩
  have hS_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ⟪(θ + σ • z) - q, x - q⟫ ≤ 0} := by
    intro a ha b hb s t hs ht hst
    simp only [mem_ofPred_eq] at ha hb ⊢
    have hrew : (s • a + t • b) - q = s • (a - q) + t • (b - q) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ha) (mul_nonpos_of_nonneg_of_nonpos ht hb)
  have hsub : Θ ⊆ {x : EuclideanSpace ℝ (Fin d) | ⟪(θ + σ • z) - q, x - q⟫ ≤ 0} := by
    refine convexHull_min ?_ hS_conv
    rintro _ ⟨k, rfl⟩
    simp only [mem_ofPred_eq]
    have hsplit : ⟪(θ + σ • z) - q, v k - q⟫ = ⟪θ - q, v k - q⟫ + σ * ⟪z, v k - q⟫ := by
      rw [show (θ + σ • z) - q = (θ - q) + σ • z by abel, inner_add_left, real_inner_smul_left]
    rw [hsplit]
    by_cases hkF : v k ∈ F
    · have h1 : ⟪θ - q, v k - q⟫ ≤ 0 :=
        Optimization.inner_sub_metricProj_le_zero hFne hFcl hFconv θ hkF
      have h2 : ⟪v k, u⟫ = ⟪q, u⟫ :=
        le_antisymm ((mem_exposedFace_iff.mp hq_memF).2 (v k) (subset_convexHull ℝ _ ⟨k, rfl⟩))
          ((mem_exposedFace_iff.mp hkF).2 q hq_memΘ)
      have h3 : ⟪z, v k - q⟫ = 0 := by
        have hvk : ⟪v k, u⟫ = ‖z‖⁻¹ * ⟪v k, z⟫ := by simp [u, real_inner_smul_right]
        have hq' : ⟪q, u⟫ = ‖z‖⁻¹ * ⟪q, z⟫ := by simp [u, real_inner_smul_right]
        have hzq : ⟪v k, z⟫ = ⟪q, z⟫ :=
          mul_left_cancel₀ (inv_ne_zero hznorm.ne') (by rw [← hvk, ← hq', h2])
        rw [inner_sub_right, real_inner_comm (v k) z, real_inner_comm q z, hzq, sub_self]
      rw [h3, mul_zero, add_zero]
      exact h1
    · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ ⟪v j, u⟫)
        ⟨k, Finset.mem_univ k⟩
      have hiF : v i ∈ F := by
        have hnc := Optimization.mem_normalCone_iff.mp
          ((mem_normalCone_polytope_vertex_iff v i u).mpr fun j ↦ hi j (Finset.mem_univ j))
        exact mem_exposedFace_iff.mpr ⟨hnc.1, fun y hy ↦ by
          have hle := hnc.2 y hy
          rw [inner_sub_right, real_inner_comm y u, real_inner_comm (v i) u] at hle
          linarith⟩
      have h1 : ⟪θ - q, v k - q⟫ ≤ Metric.diam Θ ^ 2 := by
        have hcs : ⟪θ - q, v k - q⟫ ≤ ‖θ - q‖ * ‖v k - q‖ := real_inner_le_norm _ _
        have hd1 : ‖θ - q‖ ≤ Metric.diam Θ := by
          rw [← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hθ hq_memΘ
        have hd2 : ‖v k - q‖ ≤ Metric.diam Θ := by
          rw [← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem hΘcmp.isBounded
            (subset_convexHull ℝ _ ⟨k, rfl⟩) hq_memΘ
        calc ⟪θ - q, v k - q⟫ ≤ ‖θ - q‖ * ‖v k - q‖ := hcs
          _ ≤ Metric.diam Θ * Metric.diam Θ :=
              mul_le_mul hd1 hd2 (norm_nonneg _) (Metric.diam_nonneg)
          _ = Metric.diam Θ ^ 2 := (sq _).symm
      have heq_iq : ⟪v i, u⟫ = ⟪q, u⟫ :=
        le_antisymm ((mem_exposedFace_iff.mp hq_memF).2 (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩))
          ((mem_exposedFace_iff.mp hiF).2 q hq_memΘ)
      have h2 : ⟪z, v k - q⟫ = -⟪z, v i - v k⟫ := by
        have hvi : ⟪v i, u⟫ = ‖z‖⁻¹ * ⟪v i, z⟫ := by simp [u, real_inner_smul_right]
        have hq' : ⟪q, u⟫ = ‖z‖⁻¹ * ⟪q, z⟫ := by simp [u, real_inner_smul_right]
        have hzq : ⟪v i, z⟫ = ⟪q, z⟫ :=
          mul_left_cancel₀ (inv_ne_zero hznorm.ne') (by rw [← hvi, ← hq', heq_iq])
        rw [inner_sub_right, inner_sub_right, real_inner_comm q z, real_inner_comm (v i) z, hzq]
        ring
      have h3 : Metric.diam Θ ^ 2 ≤ σ * ⟪z, v i - v k⟫ := hmargin i k hiF hkF
      rw [h2]
      linarith
  exact fun x hx ↦ hsub hx

/-! ### 3. Gaussian inner-product anti-concentration -/

private lemma map_inner_stdGaussian_unit {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ⟪u, z⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu,
    one_pow, Real.toNNReal_one] at h
  have hcoe : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) = ⇑(innerSL ℝ u) := by
    funext z
    exact (innerSL_apply_apply ℝ u z).symm
  rwa [hcoe]

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    ext x
    rw [gaussianPDFReal_def]
    simp
  rw [h]
  fun_prop

private lemma gaussianPDFReal_zero_one_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) zero_le_two
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

/-- Anti-concentration of a 1D standard Gaussian linear functional: for `a ≠ 0` and `s ≥ 0`,
`P(|⟪Z, a⟫| ≤ s) ≤ √(2 / π) * (s / ‖a‖)`. -/
theorem stdGaussian_real_abs_inner_le {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | |⟪z, a⟫| ≤ s} ≤
      Real.sqrt (2 / Real.pi) * (s / ‖a‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : EuclideanSpace ℝ (Fin d) := ‖a‖⁻¹ • a
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
  set t : ℝ := s / ‖a‖
  have ht : 0 ≤ t := div_nonneg hs ha_pos.le
  have hpre : {z : EuclideanSpace ℝ (Fin d) | |⟪z, a⟫| ≤ s} =
      (fun z ↦ ⟪u, z⟫) ⁻¹' Set.Icc (-t) t := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    have hin : ⟪z, a⟫ = ‖a‖ * ⟪u, z⟫ := by
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_comm a z, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne',
        one_mul]
    have ht_eq : t = s / ‖a‖ := rfl
    rw [hin, ht_eq, ← neg_div]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ ha_pos).mpr (by linarith), (le_div_iff₀ ha_pos).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_le_iff₀ ha_pos).mp h1
      have h2' := (le_div_iff₀ ha_pos).mp h2
      exact ⟨by linarith, by linarith⟩
  have hmeas_inner : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hmap_real : (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | |⟪z, a⟫| ≤ s} =
      (gaussianReal 0 1).real (Set.Icc (-t) t) := by
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply hmeas_inner measurableSet_Icc,
      map_inner_stdGaussian_unit hu_norm]
  rw [hmap_real]
  have hprob_eq : (gaussianReal 0 1).real (Set.Icc (-t) t) =
      ∫ x in Set.Icc (-t) t, gaussianPDFReal 0 1 x := by
    rw [← integral_indicator_one measurableSet_Icc,
      integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_indicator measurableSet_Icc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Icc (-t) t <;> simp [hx]
  rw [hprob_eq]
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc (-t) t) volume :=
    continuous_gaussianPDFReal_zero_one.integrableOn_Icc
  have hle : ∫ x in Set.Icc (-t) t, gaussianPDFReal 0 1 x ≤
      ∫ _x in Set.Icc (-t) t, (Real.sqrt (2 * Real.pi))⁻¹ :=
    setIntegral_mono_on hint_pdf (integrableOn_const (by simp)) measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_zero_one_le x
  have hconst : ∫ _x in Set.Icc (-t) t, (Real.sqrt (2 * Real.pi))⁻¹ =
      (2 * t) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hsqrt_eq : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = 2 / Real.pi := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp [hpi.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹), h1]
  calc ∫ x in Set.Icc (-t) t, gaussianPDFReal 0 1 x
      ≤ (2 * t) * (Real.sqrt (2 * Real.pi))⁻¹ := hle.trans_eq hconst
    _ = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * t := by ring
    _ = Real.sqrt (2 / Real.pi) * t := by rw [hsqrt_eq]

/-! ### 4. Proposition: Quantitative diverging-noise convergence for polytopes -/

private lemma card_fin_lt_pairs (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card = Nat.choose m 2 := by
  let P := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  let Q := Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 < p.1
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : P ∪ Q = (Finset.univ : Finset (Fin m)).offDiag := by
    ext ⟨i, j⟩
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hcard_eq : P.card = Q.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨Prod.swap q, ?_, Prod.swap_swap q⟩
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hoff : (Finset.univ : Finset (Fin m)).offDiag.card = m * (m - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases m with
    | zero => simp
    | succ k => rw [Nat.mul_sub_left_distrib, mul_one]
  have h2P : 2 * P.card = m * (m - 1) := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hoff, ← hcard_eq] at hsum
    omega
  rw [Nat.choose_two_right, ← h2P, Nat.mul_div_cancel_left _ two_pos]

/-- Quantitative diverging-noise risk bound for compact convex polytopes
(`prop:quant-diverging-noise-polytope`): for `d ≥ 2`, `m ≥ 2`, distinct vertices
`v : Fin m → ℝ^d`, `Θ = conv(range v)`, `θ ∈ Θ`, and `σ > 0`,
`0 ≤ R_∞(θ; Θ) - R_σ(θ; Θ) ≤ C_d * C(m, 2) * diam(Θ)⁴ / (δ_Θ * σ)`. -/
theorem quant_diverging_noise_polytope {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ convexHull ℝ (Set.range v))
    {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ limitingRisk θ (convexHull ℝ (Set.range v)) -
        lseRisk σ θ (convexHull ℝ (Set.range v)) ∧
      limitingRisk θ (convexHull ℝ (Set.range v)) -
        lseRisk σ θ (convexHull ℝ (Set.range v)) ≤
        quantPolytopeConst d * (Nat.choose m 2 : ℝ) *
          Metric.diam (convexHull ℝ (Set.range v)) ^ 4 / (vertexMinSep v * σ) := by
  have hd0 : 0 < d := by omega
  set Θ : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range v)
  have hΘne : Θ.Nonempty := ⟨θ, hθ⟩
  have hΘcmp : IsCompact Θ := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hΘconv : Convex ℝ Θ := convex_convexHull ℝ _
  refine ⟨sub_nonneg.mpr (lseRisk_le_limitingRisk hd0 hΘne hΘcmp hΘconv θ hσ), ?_⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let D : ℝ := Metric.diam Θ
  let δ : ℝ := vertexMinSep v
  have hδ : 0 < δ := vertexMinSep_pos hm hv
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  let E : Fin m × Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ {z | |⟪z, v p.1 - v p.2⟫| ≤ D ^ 2 / σ}
  let B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ p ∈ P, E p
  have hE_meas : ∀ p : Fin m × Fin m, MeasurableSet (E p) := fun p ↦
    (isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const))
      continuous_const).measurableSet
  have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion P fun p _ ↦ hE_meas p
  have hdiff_le : ∀ᵐ z ∂μ,
      ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2 -
        ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 ≤
      B.indicator (fun _ ↦ D ^ 2) z := by
    filter_upwards [stdGaussian_ae_ne_zero hd0] with z hz
    by_cases hzB : z ∈ B
    · rw [Set.indicator_of_mem hzB]
      have hFne : (exposedFace Θ (‖z‖⁻¹ • z)).Nonempty :=
        exposedFace_nonempty hΘcmp hΘne _
      have hFcl : IsClosed (exposedFace Θ (‖z‖⁻¹ • z)) :=
        (isCompact_exposedFace hΘcmp _).isClosed
      have hFconv : Convex ℝ (exposedFace Θ (‖z‖⁻¹ • z)) :=
        convex_exposedFace hΘconv _
      have hq : Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ ∈ Θ :=
        exposedFace_subset Θ _ (Optimization.metricProj_mem hFne hFcl hFconv θ)
      have hdq : ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hΘcmp.isBounded hq hθ
      have hq_sq : ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2 ≤
          D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdq 2
      linarith [sq_nonneg ‖Optimization.metricProj Θ (θ + σ • z) - θ‖]
    · rw [Set.indicator_of_notMem hzB]
      have heq : Optimization.metricProj Θ (θ + σ • z) =
          Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ := by
        refine metricProj_eq_exposedFaceProj_of_margin hθ hσ hz fun i j hiF hjF ↦ ?_
        have hij : i ≠ j := fun h ↦ hjF (h ▸ hiF)
        have hnonneg : 0 ≤ ⟪z, v i - v j⟫ := by
          have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
          have hmax : ⟪v j, ‖z‖⁻¹ • z⟫ ≤ ⟪v i, ‖z‖⁻¹ • z⟫ :=
            (mem_exposedFace_iff.mp hiF).2 (v j) (subset_convexHull ℝ _ ⟨j, rfl⟩)
          rw [real_inner_smul_right, real_inner_smul_right] at hmax
          have hle : ⟪v j, z⟫ ≤ ⟪v i, z⟫ :=
            le_of_mul_le_mul_left hmax (inv_pos.mpr hznorm)
          rw [inner_sub_right, real_inner_comm (v i) z, real_inner_comm (v j) z]
          linarith
        have hgt : D ^ 2 / σ < |⟪z, v i - v j⟫| := by
          rcases lt_or_gt_of_ne hij with hlt | hgt'
          · have hnot : z ∉ E (i, j) := fun hmem ↦
              hzB (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hmem)
            simpa [E] using hnot
          · have hnot : z ∉ E (j, i) := fun hmem ↦
              hzB (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩) hmem)
            have habs : |⟪z, v j - v i⟫| = |⟪z, v i - v j⟫| := by
              rw [show v j - v i = -(v i - v j) by abel, inner_neg_right, abs_neg]
            rw [← habs]
            simpa [E] using hnot
        rw [abs_of_nonneg hnonneg] at hgt
        exact ((div_lt_iff₀ hσ).mp hgt).le.trans_eq (mul_comm _ _)
      rw [heq, sub_self]
  have hint_lim := integrable_limitingRisk_integrand hΘne hΘcmp hΘconv θ
  have hint_lse := integrable_lseRisk_integrand hΘne hΘcmp hΘconv σ θ
  have hgap_le : limitingRisk θ Θ - lseRisk σ θ Θ ≤ D ^ 2 * μ.real B := by
    rw [limitingRisk_def, lseRisk_def, ← integral_sub hint_lim hint_lse]
    calc ∫ z, (‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2 -
            ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2) ∂μ
        ≤ ∫ z, B.indicator (fun _ ↦ D ^ 2) z ∂μ :=
          integral_mono_ae (hint_lim.sub hint_lse)
            ((integrable_const (D ^ 2)).indicator hB_meas) hdiff_le
      _ = D ^ 2 * μ.real B := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
  have hB_bound : μ.real B ≤
      (Nat.choose m 2 : ℝ) * (Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ))) := by
    have hunion : μ.real B ≤ ∑ p ∈ P, μ.real (E p) :=
      measureReal_biUnion_finset_le P E
    have hterm : ∀ p ∈ P, μ.real (E p) ≤ Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ)) := by
      intro p hp
      have hij : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      have hne : v p.1 - v p.2 ≠ 0 := sub_ne_zero.mpr (hv.ne hij)
      have hsep : δ ≤ ‖v p.1 - v p.2‖ := vertexMinSep_le v hij
      have h1 := stdGaussian_real_abs_inner_le hne (div_nonneg (sq_nonneg D) hσ.le)
      have h2 : (D ^ 2 / σ) / ‖v p.1 - v p.2‖ ≤ D ^ 2 / (δ * σ) := by
        rw [div_div, mul_comm σ]
        exact div_le_div_of_nonneg_left (sq_nonneg D) (mul_pos hδ hσ)
          (mul_le_mul_of_nonneg_right hsep hσ.le)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    calc μ.real B ≤ ∑ p ∈ P, μ.real (E p) := hunion
      _ ≤ ∑ _p ∈ P, Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ)) := Finset.sum_le_sum hterm
      _ = (P.card : ℝ) * (Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.choose m 2 : ℝ) * (Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ))) := by
          rw [card_fin_lt_pairs m]
  calc limitingRisk θ Θ - lseRisk σ θ Θ
      ≤ D ^ 2 * μ.real B := hgap_le
    _ ≤ D ^ 2 * ((Nat.choose m 2 : ℝ) * (Real.sqrt (2 / Real.pi) * (D ^ 2 / (δ * σ)))) :=
        mul_le_mul_of_nonneg_left hB_bound (sq_nonneg D)
    _ = quantPolytopeConst d * (Nat.choose m 2 : ℝ) * D ^ 4 / (δ * σ) := by
        rw [quantPolytopeConst_def]
        ring

/-- Existential form of Proposition `prop:quant-diverging-noise-polytope`: for every `d ≥ 2`, there
exists a dimension-dependent constant `C_d > 0` bounding `R_∞(θ; Θ) - R_σ(θ; Θ)` uniformly over all
compact convex polytopes `Θ = conv(range v)` with `m ≥ 2` distinct vertices, all `θ ∈ Θ`, and all
`σ > 0`. -/
theorem exists_quant_diverging_noise_polytope (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 2 ≤ m) (v : Fin m → EuclideanSpace ℝ (Fin d))
        (_hv : Function.Injective v) (θ : EuclideanSpace ℝ (Fin d))
        (_hθ : θ ∈ convexHull ℝ (Set.range v)) (σ : ℝ) (_hσ : 0 < σ),
        0 ≤ limitingRisk θ (convexHull ℝ (Set.range v)) -
            lseRisk σ θ (convexHull ℝ (Set.range v)) ∧
          limitingRisk θ (convexHull ℝ (Set.range v)) -
            lseRisk σ θ (convexHull ℝ (Set.range v)) ≤
            C * (Nat.choose m 2 : ℝ) * Metric.diam (convexHull ℝ (Set.range v)) ^ 4 /
              (vertexMinSep v * σ) :=
  ⟨quantPolytopeConst d, quantPolytopeConst_pos d,
    fun _ hm _ hv _ hθ _ hσ ↦ quant_diverging_noise_polytope hd hm hv hθ hσ⟩

/-! ### 5. Sharpness of the `σ⁻¹` rate on the hypercube `[-1, 1]^d` -/

/-- The `d`-dimensional unit hypercube `[-1, 1]^d ⊆ ℝ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rw [unitCube]

@[simp]
theorem mem_unitCube_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [unitCube_def]; rfl

/-- `0 ∈ [-1, 1]^d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro i
  simp

/-- `[-1, 1]^d` is nonempty. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- `[-1, 1]^d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [mem_unitCube_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx
      exact ⟨EuclideanSpace.equiv (Fin d) ℝ x, hx, by simp⟩
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- `[-1, 1]^d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube_iff] at hx hy ⊢
  intro i
  exact (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab

/-- Coordinatewise projection onto the unit hypercube `[-1, 1]^d` is coordinatewise clipping
`y_i ↦ max (-1) (min 1 (y_i))`. -/
theorem metricProj_unitCube {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Optimization.metricProj (unitCube d) y) i = max (-1) (min 1 (y i)) := by
  have hcube : unitCube d = Optimization.productSet (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [unitCube_def, Optimization.mem_productSet_iff]
  have hprod := Optimization.metricProj_productSet (E := fun _ : Fin d ↦ ℝ)
    (Ω := fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
    (fun _ ↦ ⟨0, by norm_num⟩) (fun _ ↦ isClosed_Icc) (fun _ ↦ convex_Icc (-1 : ℝ) 1) y i
  rw [hcube]
  change (Optimization.metricProj
    (Optimization.productSet (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)) y) i = _
  rw [hprod]
  symm
  refine (Optimization.eq_metricProj_iff (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    isClosed_Icc (convex_Icc (-1 : ℝ) 1)).mpr
    ⟨Set.mem_Icc.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩, fun x hx ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total (y i) (-1) with hle1 | hge1
  · have hmax : max (-1 : ℝ) (min 1 (y i)) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left hle1]
    rw [hmax]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith)
  · rcases le_total (y i) 1 with hle2 | hge2
    · have hmax : max (-1 : ℝ) (min 1 (y i)) = y i := by
        rw [min_eq_right hle2, max_eq_right hge1]
      rw [hmax, sub_self, mul_zero]
    · have hmax : max (-1 : ℝ) (min 1 (y i)) = 1 := by
        rw [min_eq_left hge2, max_eq_right (by norm_num)]
      rw [hmax]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith)

/-- Exact finite-noise risk at `θ = 0` on the unit hypercube `[-1, 1]^d`:
`R_σ(0; [-1, 1]^d) = d * E[min(σ² g², 1)]` with `g ~ N(0, 1)`. -/
theorem lseRisk_unitCube_zero {d : ℕ} {σ : ℝ} (_hσ : 0 < σ) :
    lseRisk σ 0 (unitCube d) =
      (d : ℝ) * ∫ g : ℝ, min (σ ^ 2 * g ^ 2) 1 ∂(gaussianReal 0 1) := by
  have hclip_sq : ∀ t : ℝ, (max (-1 : ℝ) (min 1 t)) ^ 2 = min (t ^ 2) 1 := by
    intro t
    rcases le_total t (-1) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, min_eq_right (by nlinarith)]
      norm_num
    · rcases le_total t 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, min_eq_left (by nlinarith)]
      · rw [min_eq_left h2, max_eq_right (by norm_num), min_eq_right (by nlinarith)]
        norm_num
  have hpoint : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖Optimization.metricProj (unitCube d) (0 + σ • z) - 0‖ ^ 2 =
        ∑ i : Fin d, min (σ ^ 2 * (z i) ^ 2) 1 := by
    intro z
    rw [sub_zero, zero_add, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, metricProj_unitCube, PiLp.smul_apply, smul_eq_mul, hclip_sq,
      mul_pow]
  rw [lseRisk_def]
  simp_rw [hpoint]
  have hint_coord : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ min (σ ^ 2 * (z i) ^ 2) 1)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro i
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
        min (σ ^ 2 * (z i) ^ 2) 1).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    exact min_le_right _ _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  have heach : ∀ i : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), min (σ ^ 2 * (z i) ^ 2) 1
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ g : ℝ, min (σ ^ 2 * g ^ 2) 1 ∂(gaussianReal 0 1) := by
    intro i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hzi : ∀ z : EuclideanSpace ℝ (Fin d), z i = ⟪e, z⟫ := by
      intro z
      simp [e, EuclideanSpace.inner_single_left]
    simp_rw [hzi]
    rw [← map_inner_stdGaussian_unit he_norm]
    symm
    exact integral_map (continuous_const.inner continuous_id).measurable.aemeasurable
      (by fun_prop : Continuous fun g : ℝ ↦ min (σ ^ 2 * g ^ 2) 1).aestronglyMeasurable
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Limiting diverging-noise risk at `θ = 0` on the unit hypercube `[-1, 1]^d` equals `d`. -/
theorem limitingRisk_unitCube_zero {d : ℕ} (hd : 0 < d) :
    limitingRisk 0 (unitCube d) = (d : ℝ) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hae_coords : ∀ᵐ z ∂μ, ∀ i : Fin d, z i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by simp
    have hnull := stdGaussian_hyperplane_eq_zero hne
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro z hz
    simp only [mem_ofPred_eq, not_not] at hz ⊢
    simpa [EuclideanSpace.inner_single_left] using hz
  rw [limitingRisk_def]
  have hae_val : ∀ᵐ z ∂μ,
      ‖Optimization.metricProj (exposedFace (unitCube d) (‖z‖⁻¹ • z)) 0 - 0‖ ^ 2 =
        (d : ℝ) := by
    filter_upwards [stdGaussian_ae_ne_zero hd, hae_coords] with z hz hzc
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if 0 < z i then (1 : ℝ) else -1
    have hs_mem : s ∈ unitCube d := by
      rw [mem_unitCube_iff]
      intro i
      change (if 0 < z i then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
      split_ifs <;> norm_num
    have hs_face : exposedFace (unitCube d) (‖z‖⁻¹ • z) = {s} := by
      ext x
      rw [mem_exposedFace_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, hmax⟩
        rw [mem_unitCube_iff] at hx
        have hle : ⟪s, ‖z‖⁻¹ • z⟫ ≤ ⟪x, ‖z‖⁻¹ • z⟫ := hmax s hs_mem
        rw [real_inner_smul_right, real_inner_smul_right] at hle
        have hle' : ⟪s, z⟫ ≤ ⟪x, z⟫ := le_of_mul_le_mul_left hle (inv_pos.mpr hznorm)
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hle'
        have hterm_le : ∀ i : Fin d, z i * x i ≤ z i * s i := by
          intro i
          change z i * x i ≤ z i * (if 0 < z i then (1 : ℝ) else -1)
          split_ifs with hpos
          · nlinarith [(hx i).2]
          · nlinarith [(hx i).1]
        have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)), z i * x i = z i * s i :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hterm_le i)).mp
            (le_antisymm (Finset.sum_le_sum fun i _ ↦ hterm_le i) hle')
        ext i
        exact mul_left_cancel₀ (hzc i) (hterm_eq i (Finset.mem_univ i))
      · rintro rfl
        refine ⟨hs_mem, fun y hy ↦ ?_⟩
        rw [mem_unitCube_iff] at hy
        rw [real_inner_smul_right, real_inner_smul_right]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hznorm.le)
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change z i * y i ≤ z i * (if 0 < z i then (1 : ℝ) else -1)
        split_ifs with hpos
        · nlinarith [(hy i).2]
        · nlinarith [(hy i).1]
    rw [hs_face, Optimization.metricProj_mem (singleton_nonempty s) isClosed_singleton
      (convex_singleton s) 0 |> mem_singleton_iff.mp, sub_zero, EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin d, ‖s i‖ ^ 2 = 1 := by
      intro i
      change ‖if 0 < z i then (1 : ℝ) else -1‖ ^ 2 = 1
      split_ifs <;> norm_num
    simp_rw [hsq]
    simp
  rw [integral_congr_ae hae_val, integral_const]
  simp

private lemma unitCube_risk_gap_formula {d : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) :
    σ * (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d)) =
      (d : ℝ) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x) := by
  rw [limitingRisk_unitCube_zero hd, lseRisk_unitCube_zero hσ]
  have hint_min : Integrable (fun g : ℝ ↦ min (σ ^ 2 * g ^ 2) 1) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (by fun_prop : Continuous fun g : ℝ ↦ min (σ ^ 2 * g ^ 2) 1).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    exact min_le_right _ _
  have h1 : (d : ℝ) - (d : ℝ) * ∫ g : ℝ, min (σ ^ 2 * g ^ 2) 1 ∂(gaussianReal 0 1) =
      (d : ℝ) * ∫ g : ℝ, (1 - min (σ ^ 2 * g ^ 2) 1) ∂(gaussianReal 0 1) := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_min, integral_const]
    simp [Measure.real]
    ring
  rw [h1]
  have hind : ∀ g : ℝ, 1 - min (σ ^ 2 * g ^ 2) 1 =
      (Set.Icc (-σ⁻¹) σ⁻¹).indicator (fun g : ℝ ↦ 1 - σ ^ 2 * g ^ 2) g := by
    intro g
    by_cases hg : g ∈ Set.Icc (-σ⁻¹) σ⁻¹
    · rw [Set.indicator_of_mem hg]
      have habs : |g| ≤ σ⁻¹ := abs_le.mpr hg
      have hsq : σ ^ 2 * g ^ 2 ≤ 1 := by
        have hmul : σ * |g| ≤ 1 := by
          calc σ * |g| ≤ σ * σ⁻¹ := mul_le_mul_of_nonneg_left habs hσ.le
            _ = 1 := mul_inv_cancel₀ hσ.ne'
        have hsq' : (σ * |g|) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
        rwa [mul_pow, sq_abs, one_pow] at hsq'
      rw [min_eq_left hsq]
    · rw [Set.indicator_of_notMem hg]
      have hgt : σ⁻¹ < |g| := not_le.mp fun h ↦ hg (abs_le.mp h)
      have hsq : 1 ≤ σ ^ 2 * g ^ 2 := by
        have hmul : 1 < σ * |g| := by
          calc 1 = σ * σ⁻¹ := (mul_inv_cancel₀ hσ.ne').symm
            _ < σ * |g| := mul_lt_mul_of_pos_left hgt hσ
        have hsq' : 1 ^ 2 ≤ (σ * |g|) ^ 2 :=
          pow_le_pow_left₀ zero_le_one hmul.le 2
        rwa [mul_pow, sq_abs, one_pow] at hsq'
      rw [min_eq_right hsq, sub_self]
  have h2 : ∫ g : ℝ, (1 - min (σ ^ 2 * g ^ 2) 1) ∂(gaussianReal 0 1) =
      ∫ g in (-σ⁻¹)..σ⁻¹, (1 - σ ^ 2 * g ^ 2) * gaussianPDFReal 0 1 g := by
    simp_rw [hind]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hrew : (fun g : ℝ ↦ gaussianPDFReal 0 1 g •
        (Set.Icc (-σ⁻¹) σ⁻¹).indicator (fun g : ℝ ↦ 1 - σ ^ 2 * g ^ 2) g) =
        (Set.Icc (-σ⁻¹) σ⁻¹).indicator (fun g : ℝ ↦ (1 -
          σ ^ 2 * g ^ 2) * gaussianPDFReal 0 1 g) := by
      ext g
      by_cases hg : g ∈ Set.Icc (-σ⁻¹) σ⁻¹ <;> simp [hg, smul_eq_mul, mul_comm]
    rw [hrew, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [inv_nonneg.mpr hσ.le])]
  rw [h2]
  have hchg := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ (1 - σ ^ 2 * u ^ 2) * gaussianPDFReal 0 1 u)
    (a := (-1 : ℝ)) (b := 1) (c := σ⁻¹) (inv_ne_zero hσ.ne')
  simp only [inv_inv, mul_neg, mul_one, smul_eq_mul] at hchg
  have hsimp : (fun x : ℝ ↦ (1 - σ ^ 2 * (σ⁻¹ * x) ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x)) =
      (fun x : ℝ ↦ (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x)) := by
    ext x
    have hmul : σ ^ 2 * (σ⁻¹ * x) ^ 2 = x ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow, one_mul]
    rw [hmul]
  rw [hsimp] at hchg
  calc σ * ((d : ℝ) * ∫ g in (-σ⁻¹)..σ⁻¹, (1 - σ ^ 2 * g ^ 2) * gaussianPDFReal 0 1 g)
      = (d : ℝ) * (σ * ∫ g in (-σ⁻¹)..σ⁻¹, (1 - σ ^ 2 * g ^ 2) * gaussianPDFReal 0 1 g) := by
        ring
    _ = (d : ℝ) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x) := by
        rw [hchg]

/-- Exact asymptotic constant of the `σ⁻¹` risk gap on `[-1, 1]^d` at `θ = 0`:
`σ * (R_∞(0; [-1, 1]^d) - R_σ(0; [-1, 1]^d)) → 4 d / (3 √(2 π))` as `σ → ∞`. -/
theorem tendsto_mul_unitCube_risk_gap {d : ℕ} (hd : 0 < d) :
    Tendsto
      (fun σ : ℝ ↦ σ * (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d)))
      atTop (𝓝 (4 * (d : ℝ) / (3 * Real.sqrt (2 * Real.pi)))) := by
  have hev : (fun σ : ℝ ↦ σ * (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d))) =ᶠ[atTop]
      (fun σ : ℝ ↦
        (d : ℝ) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact unitCube_risk_gap_formula hd hσ
  rw [tendsto_congr' hev]
  have hint_lim :
      Tendsto
        (fun σ : ℝ ↦ ∫ x in Set.Ioc (-1 : ℝ) 1, (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x))
        atTop
        (𝓝 (∫ x in Set.Ioc (-1 : ℝ) 1, (1 - x ^ 2) * gaussianPDFReal 0 1 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      have hcont : Continuous fun x : ℝ ↦ (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x) :=
        (continuous_const.sub (continuous_pow 2)).mul
          (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id))
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun σ ↦ ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun x hx ↦ ?_
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1x_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have hpdf_nonneg : 0 ≤ gaussianPDFReal 0 1 (σ⁻¹ * x) := gaussianPDFReal_nonneg 0 1 _
      rw [Real.norm_of_nonneg (mul_nonneg h1x hpdf_nonneg)]
      calc (1 - x ^ 2) * gaussianPDFReal 0 1 (σ⁻¹ * x)
          ≤ 1 * (Real.sqrt (2 * Real.pi))⁻¹ :=
            mul_le_mul h1x_le (gaussianPDFReal_zero_one_le _) hpdf_nonneg zero_le_one
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := one_mul _
    · refine ae_of_all _ fun x ↦ ?_
      have harg : Tendsto (fun σ : ℝ ↦ σ⁻¹ * x) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.mul_const x)
      exact tendsto_const_nhds.mul
        ((continuous_gaussianPDFReal_zero_one.tendsto 0).comp harg)
  have hval : ∫ x in Set.Ioc (-1 : ℝ) 1, (1 - x ^ 2) * gaussianPDFReal 0 1 0 =
      4 / (3 * Real.sqrt (2 * Real.pi)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    have hpdf0 : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]
      simp
    rw [hpdf0]
    norm_num
    ring
  have hmul := hint_lim.const_mul (d : ℝ)
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmul
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hval] at hmul
  have htarget : (d : ℝ) * (4 / (3 * Real.sqrt (2 * Real.pi))) =
      4 * (d : ℝ) / (3 * Real.sqrt (2 * Real.pi)) := by ring
  rwa [htarget] at hmul

/-- Asymptotic equivalence `R_∞(0; [-1, 1]^d) - R_σ(0; [-1, 1]^d) ~ (4 d / (3 √(2 π))) σ⁻¹` as
`σ → ∞`, proving sharpness of the `σ⁻¹` dependence in `quant_diverging_noise_polytope`. -/
theorem unitCube_risk_gap_isEquivalent {d : ℕ} (hd : 0 < d) :
    (fun σ : ℝ ↦ limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d)) ~[atTop]
      (fun σ : ℝ ↦ (4 * (d : ℝ) / (3 * Real.sqrt (2 * Real.pi))) * σ⁻¹) := by
  let c : ℝ := 4 * (d : ℝ) / (3 * Real.sqrt (2 * Real.pi))
  have hc : 0 < c := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto
        (fun σ : ℝ ↦ (σ * (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d))) / c)
        atTop (𝓝 1) := by
      have hlim := (tendsto_mul_unitCube_risk_gap hd).div_const c
      rwa [show (4 * (d : ℝ) / (3 * Real.sqrt (2 * Real.pi))) / c = 1 from div_self hc.ne']
        at hlim
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    change σ * (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d)) / c =
      (limitingRisk 0 (unitCube d) - lseRisk σ 0 (unitCube d)) / (c * σ⁻¹)
    field_simp [hσ.ne', hc.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact mul_ne_zero hc.ne' (inv_ne_zero hσ.ne')

/-! ### 6. Corollary: Explicit finite-noise risk-reversal threshold for polytopes -/

private lemma two_le_of_limitingRisk_pos {d m : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ convexHull ℝ (Set.range v))
    (hpos : 0 < limitingRisk θ (convexHull ℝ (Set.range v))) :
    2 ≤ m := by
  by_contra hm
  have hm1 : m = 0 ∨ m = 1 := by omega
  rcases hm1 with rfl | rfl
  · simp only [Set.range_eq_empty, convexHull_empty, mem_empty_iff_false] at hθ
  · have hrange : Set.range v = {v 0} := by
      ext x
      simp only [mem_range, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Fin.eq_zero i]
      · rintro rfl
        exact ⟨0, rfl⟩
    have hconv : convexHull ℝ (Set.range v) = {v 0} := by
      rw [hrange, convexHull_singleton]
    have hθeq : θ = v 0 := by rwa [hconv, mem_singleton_iff] at hθ
    have hzero : limitingRisk θ (convexHull ℝ (Set.range v)) = 0 := by
      rw [limitingRisk_def, hconv, hθeq]
      have hconst : ∀ z : EuclideanSpace ℝ (Fin d),
          ‖Optimization.metricProj (exposedFace ({v 0} : Set (EuclideanSpace ℝ (Fin d)))
            (‖z‖⁻¹ • z)) (v 0) - v 0‖ ^ 2 = 0 := by
        intro z
        have hF : exposedFace ({v 0} : Set (EuclideanSpace ℝ (Fin d))) (‖z‖⁻¹ • z) =
            {v 0} := by
          ext x
          rw [mem_exposedFace_iff, mem_singleton_iff]
          constructor
          · exact fun h ↦ mem_singleton_iff.mp h.1
          · rintro rfl
            exact ⟨rfl, fun y hy ↦ by rw [mem_singleton_iff.mp hy]⟩
        rw [hF, Optimization.metricProj_eq_self (rfl : v 0 ∈ ({v 0} : Set _)), sub_self,
          norm_zero, zero_pow two_ne_zero]
      simp_rw [hconst]
      simp
    linarith

private lemma two_le_of_subset_convexHull {d mS mL : ℕ}
    (hmS : 2 ≤ mS) {v : Fin mS → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {w : Fin mL → EuclideanSpace ℝ (Fin d)}
    (hsub : convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range w)) :
    2 ≤ mL := by
  have hv0 : v ⟨0, by omega⟩ ∈ convexHull ℝ (Set.range w) :=
    hsub (subset_convexHull ℝ _ ⟨⟨0, by omega⟩, rfl⟩)
  have hv1 : v ⟨1, by omega⟩ ∈ convexHull ℝ (Set.range w) :=
    hsub (subset_convexHull ℝ _ ⟨⟨1, by omega⟩, rfl⟩)
  have hne : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := by
    refine hv.ne ?_
    intro h
    have := congrArg Fin.val h
    norm_num at this
  by_contra hmL
  have hmL1 : mL = 0 ∨ mL = 1 := by omega
  rcases hmL1 with rfl | rfl
  · simp only [Set.range_eq_empty, convexHull_empty, mem_empty_iff_false] at hv0
  · have hrange : Set.range w = {w 0} := by
      ext x
      simp only [mem_range, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Fin.eq_zero i]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hrange, convexHull_singleton, mem_singleton_iff] at hv0 hv1
    exact hne (hv0.trans hv1.symm)

/-- Explicit finite-noise risk-reversal threshold for nested compact convex polytopes
(`cor:quant-threshold-polytope`): if `Θ_S ⊂ Θ_L`, `θ ∈ Θ_S`, `Δ_∞ = R_∞(θ; Θ_S) - R_∞(θ; Θ_L) > 0`,
and `σ > C_d * C(m_S, 2) * diam(Θ_S)⁴ / (δ_{Θ_S} * Δ_∞)`, then `R_σ(θ; Θ_L) < R_σ(θ; Θ_S)`. -/
theorem quant_threshold_polytope {d mS mL : ℕ} (hd : 2 ≤ d)
    {v : Fin mS → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {w : Fin mL → EuclideanSpace ℝ (Fin d)} (hw : Function.Injective w)
    (hsub : convexHull ℝ (Set.range v) ⊂ convexHull ℝ (Set.range w))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ convexHull ℝ (Set.range v))
    (hΔ : 0 < limitingRisk θ (convexHull ℝ (Set.range v)) -
      limitingRisk θ (convexHull ℝ (Set.range w)))
    {σ : ℝ}
    (hσ : quantPolytopeConst d * (Nat.choose mS 2 : ℝ) *
      Metric.diam (convexHull ℝ (Set.range v)) ^ 4 /
      (vertexMinSep v *
        (limitingRisk θ (convexHull ℝ (Set.range v)) -
          limitingRisk θ (convexHull ℝ (Set.range w)))) < σ) :
    lseRisk σ θ (convexHull ℝ (Set.range w)) < lseRisk σ θ (convexHull ℝ (Set.range v)) := by
  set ΘS : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range v)
  set ΘL : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range w)
  set Δ : ℝ := limitingRisk θ ΘS - limitingRisk θ ΘL
  have hlimS_pos : 0 < limitingRisk θ ΘS := by
    linarith [limitingRisk_nonneg θ ΘL]
  have hmS : 2 ≤ mS := two_le_of_limitingRisk_pos hθ hlimS_pos
  have hmL : 2 ≤ mL := two_le_of_subset_convexHull hmS hv hsub.subset
  have hθL : θ ∈ ΘL := hsub.subset hθ
  have hδ : 0 < vertexMinSep v := vertexMinSep_pos hmS hv
  have hthresh_nonneg :
      0 ≤ quantPolytopeConst d * (Nat.choose mS 2 : ℝ) * Metric.diam ΘS ^ 4 /
        (vertexMinSep v * Δ) := by
    have hC := quantPolytopeConst_pos d
    positivity
  have hσ_pos : 0 < σ := lt_of_le_of_lt hthresh_nonneg hσ
  have hS := quant_diverging_noise_polytope hd hmS hv hθ hσ_pos
  have hL := quant_diverging_noise_polytope hd hmL hw hθL hσ_pos
  have hbound_lt :
      quantPolytopeConst d * (Nat.choose mS 2 : ℝ) * Metric.diam ΘS ^ 4 /
        (vertexMinSep v * σ) < Δ := by
    have hmul := (div_lt_iff₀ (mul_pos hδ hΔ)).mp hσ
    rw [div_lt_iff₀ (mul_pos hδ hσ_pos)]
    linarith
  linarith [hS.2, hL.1]

end Papers.arxiv_2601_16041
