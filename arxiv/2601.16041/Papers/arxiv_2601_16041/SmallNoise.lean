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

public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2601_16041.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Vanishing-Noise Asymptotics for Constrained Least Squares

Formalization of the vanishing-noise regime (`σ → 0⁺`) from Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints*
(`arXiv:2601.16041v2`).

## Main declarations

- **Directional differentiability of metric projections**:
  `Papers.arxiv_2601_16041.convex_posTangentConeAt_of_convex`,
  `Papers.arxiv_2601_16041.tendsto_convexProj_dirDeriv`.
- **General small-noise `L²` convergence and risk asymptotics**:
  `Papers.arxiv_2601_16041.posTangentConeAt_eq_univ_of_mem_interior`,
  `Papers.arxiv_2601_16041.statDim_univ`,
  `Papers.arxiv_2601_16041.tendsto_scaled_lse_L2`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_div_sq`,
  `Papers.arxiv_2601_16041.lseRisk_smallNoise_isLittleO`,
  `Papers.arxiv_2601_16041.smallSigmaGeneral_boundary`,
  `Papers.arxiv_2601_16041.lseRisk_interior_isLittleO`,
  `Papers.arxiv_2601_16041.smallSigmaGeneral_interior`.
- **Statistical dimension monotonicity and absence of small-noise risk reversal**:
  `Papers.arxiv_2601_16041.norm_convexProj_sq_eq_sub_infDist_sq`,
  `Papers.arxiv_2601_16041.statDim_mono_of_cone`,
  `Papers.arxiv_2601_16041.statDim_posTangentConeAt_mono`,
  `Papers.arxiv_2601_16041.no_risk_reversal_small_noise`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_sub_div_sq_nonpos`,
  `Papers.arxiv_2601_16041.eventually_lseRisk_lt_of_statDim_lt`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_div_sq_of_mem_interior`,
  `Papers.arxiv_2601_16041.isEquivalent_lseRisk_of_mem_interior`.
- **Running-example vanishing-noise risks**:
  `Papers.arxiv_2601_16041.posTangentConeAt_thetaS_v1`,
  `Papers.arxiv_2601_16041.posTangentConeAt_thetaL_v1`,
  `Papers.arxiv_2601_16041.statDim_posTangentConeAt_thetaS`,
  `Papers.arxiv_2601_16041.statDim_posTangentConeAt_thetaL`,
  `Papers.arxiv_2601_16041.statDim_posTangentConeAt_thetaL_mem_Ioo`,
  `Papers.arxiv_2601_16041.statDim_posTangentConeAt_thetaS_lt_thetaL`,
  `Papers.arxiv_2601_16041.vanishingNoise_thetaS_risk`,
  `Papers.arxiv_2601_16041.vanishingNoise_thetaL_risk`,
  `Papers.arxiv_2601_16041.eventually_lseRisk_thetaS_lt_thetaL`.

## Source correspondence

- `risk-reversal-combined.tex` Section 2.1:
  `lseRisk_smallNoise_isLittleO`, `no_risk_reversal_small_noise`,
  interior-point remark (`posTangentConeAt_eq_univ_of_mem_interior`, `statDim_univ`,
  `tendsto_lseRisk_div_sq_of_mem_interior`, `isEquivalent_lseRisk_of_mem_interior`), and
  `vanishingNoise_thetaS_risk`, `vanishingNoise_thetaL_risk`, `eventually_lseRisk_thetaS_lt_thetaL`.
- `risk-reversal-combined.tex` Section 3.2:
  `tendsto_convexProj_dirDeriv`, `tendsto_scaled_lse_L2`, `smallSigmaGeneral_boundary`,
  `smallSigmaGeneral_interior`, `statDim_mono_of_cone`, `posTangentConeAt_thetaS_v1`,
  `posTangentConeAt_thetaL_v1`, `statDim_posTangentConeAt_thetaS`,
  `statDim_posTangentConeAt_thetaL`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2601_16041

/-! ### 1. Convexity of the tangent cone and directional differentiability of convex projection -/

/-- The positive tangent cone of a convex set at any of its points is convex. -/
theorem convex_posTangentConeAt_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {Θ : Set E} (hΘ : Convex ℝ Θ) {θ : E} (hθ : θ ∈ Θ) :
    Convex ℝ (posTangentConeAt Θ θ) := by
  rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hΘ hθ]
  refine Convex.closure ?_
  rintro _ ⟨s, hs, x, hx, rfl⟩ _ ⟨t, ht, y, hy, rfl⟩ a b ha hb _
  set w : ℝ := a * s + b * t
  have hw : 0 ≤ w := by positivity
  rcases eq_or_lt_of_le hw with hw0 | hwpos
  · have has : a * s = 0 := by nlinarith [mul_nonneg ha hs, mul_nonneg hb ht]
    have hbt : b * t = 0 := by nlinarith [mul_nonneg ha hs, mul_nonneg hb ht]
    refine ⟨0, le_rfl, θ, hθ, ?_⟩
    simp [smul_smul, has, hbt]
  · refine ⟨w, hw, ((a * s) / w) • x + ((b * t) / w) • y,
      hΘ hx hy (div_nonneg (mul_nonneg ha hs) hw) (div_nonneg (mul_nonneg hb ht) hw)
        (by rw [← add_div, div_self hwpos.ne']), ?_⟩
    have h1 : w * ((a * s) / w) = a * s := mul_div_cancel₀ _ hwpos.ne'
    have h2 : w * ((b * t) / w) = b * t := mul_div_cancel₀ _ hwpos.ne'
    have hsum : w • (((a * s) / w) • x + ((b * t) / w) • y - θ) =
        (a * s) • (x - θ) + (b * t) • (y - θ) := by
      calc w • (((a * s) / w) • x + ((b * t) / w) • y - θ)
          = (w * ((a * s) / w)) • x + (w * ((b * t) / w)) • y - (a * s + b * t) • θ := by
              rw [smul_sub, smul_add, smul_smul, smul_smul]
        _ = (a * s) • x + (b * t) • y - ((a * s) • θ + (b * t) • θ) := by
              rw [h1, h2, add_smul]
        _ = (a * s) • (x - θ) + (b * t) • (y - θ) := by
              rw [smul_sub, smul_sub]; abel
    rw [hsum, smul_smul, smul_smul]

private lemma convex_preimage_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Θ : Set E} (hΘconv : Convex ℝ Θ) (θ : E) (t : ℝ) :
    Convex ℝ {w : E | θ + t • w ∈ Θ} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change θ + t • (a • w₁ + b • w₂) ∈ Θ
  have hcomb : θ + t • (a • w₁ + b • w₂) = a • (θ + t • w₁) + b • (θ + t • w₂) := by
    calc θ + t • (a • w₁ + b • w₂)
        = (a + b) • θ + (a • (t • w₁) + b • (t • w₂)) := by
            rw [hab, one_smul, smul_add, smul_comm t a, smul_comm t b]
      _ = a • (θ + t • w₁) + b • (θ + t • w₂) := by
            rw [add_smul, smul_add, smul_add]; abel
  rw [hcomb]
  exact hΘconv hw₁ hw₂ ha hb hab

private lemma scaled_metricProj_eq_metricProj_preimage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) {θ : E} (hθ : θ ∈ Θ) {t : ℝ} (ht : 0 < t) (u : E) :
    t⁻¹ • (Optimization.metricProj Θ (θ + t • u) - θ) =
      Optimization.metricProj {w : E | θ + t • w ∈ Θ} u := by
  let K : Set E := {w : E | θ + t • w ∈ Θ}
  have hKne : K.Nonempty := ⟨0, by simpa [K] using hθ⟩
  have hKcl : IsClosed K :=
    hΘcl.preimage (continuous_const.add (continuous_const.smul continuous_id))
  have hKconv : Convex ℝ K := convex_preimage_add_smul hΘconv θ t
  set q := Optimization.metricProj Θ (θ + t • u)
  set p := t⁻¹ • (q - θ)
  have hq_mem : q ∈ Θ := Optimization.metricProj_mem ⟨θ, hθ⟩ hΘcl hΘconv _
  refine (Optimization.eq_metricProj_iff hKne hKcl hKconv).mpr ⟨?_, ?_⟩
  · change θ + t • p ∈ Θ
    have htp : θ + t • p = q := by
      simp only [p, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    rwa [htp]
  · intro w hw
    have hvi : ⟪(θ + t • u) - q, (θ + t • w) - q⟫ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero ⟨θ, hθ⟩ hΘcl hΘconv (θ + t • u) hw
    have hu_eq : (θ + t • u) - q = t • (u - p) := by
      simp only [p, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      abel
    have hw_eq : (θ + t • w) - q = t • (w - p) := by
      simp only [p, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      abel
    rw [hu_eq, hw_eq, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hvi
    exact nonpos_of_mul_nonpos_right hvi (mul_pos ht ht)

/-- One-sided directional differentiability of the Euclidean/Hilbert convex projection at any point
`θ ∈ Θ` of a closed convex set `Θ`: the right-hand directional derivative in direction `u` equals
the metric projection of `u` onto the positive tangent cone `posTangentConeAt Θ θ`. -/
theorem tendsto_convexProj_dirDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {θ : E} (hθ : θ ∈ Θ) (u : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Optimization.metricProj Θ (θ + t • u) - θ)) (𝓝[>] 0)
      (𝓝 (Optimization.metricProj (posTangentConeAt Θ θ) u)) := by
  let T : Set E := posTangentConeAt Θ θ
  have hTne : T.Nonempty := ⟨0, VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hθ⟩
  have hTcl : IsClosed T := VariationalAnalysis.isClosed_posTangentConeAt Θ θ
  have hTconv : Convex ℝ T := convex_posTangentConeAt_of_convex hΘconv hθ
  set p := Optimization.metricProj T u
  let g : ℝ → E := fun t ↦ t⁻¹ • (Optimization.metricProj Θ (θ + t • u) - θ)
  have hmemT : ∀ t : ℝ, 0 < t → g t ∈ T := fun t ht ↦ by
    have hq_mem : Optimization.metricProj Θ (θ + t • u) ∈ Θ :=
      Optimization.metricProj_mem ⟨θ, hθ⟩ hΘcl hΘconv _
    exact VariationalAnalysis.smul_mem_posTangentConeAt
      (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hΘconv hθ hq_mem)
      (inv_nonneg.mpr ht.le)
  have hpyth : ∀ t : ℝ, 0 < t → ‖g t - p‖ ^ 2 ≤ ‖u - g t‖ ^ 2 - ‖u - p‖ ^ 2 := fun t ht ↦ by
    have h := Optimization.norm_metricProj_sub_sq_add_le hTcl hTconv u (hmemT t ht)
    rw [norm_sub_rev p (g t)] at h
    linarith
  have hdist_ge : ∀ t : ℝ, 0 < t → ‖u - p‖ ≤ ‖u - g t‖ := fun t ht ↦ by
    have hsq : ‖u - p‖ ^ 2 ≤ ‖u - g t‖ ^ 2 := by
      linarith [hpyth t ht, sq_nonneg ‖g t - p‖]
    nlinarith [norm_nonneg (u - p), norm_nonneg (u - g t)]
  have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖u - g t‖) (𝓝[>] 0) (𝓝 ‖u - p‖) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp_cl : p ∈ closure {v : E | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ Θ, v = s • (y - θ)} := by
      rw [← VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hΘconv hθ]
      exact Optimization.metricProj_mem hTne hTcl hTconv u
    rcases Metric.mem_closure_iff.mp hp_cl ε hε with ⟨v, ⟨s, hs, y, hy, rfl⟩, hv⟩
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (show 0 < s + 1 by linarith))] with t ht
    have hts_le : t * s ≤ 1 := by
      have hs1 : 0 < s + 1 := by linarith
      have h1 : t * (s + 1) < (s + 1)⁻¹ * (s + 1) := mul_lt_mul_of_pos_right ht.2 hs1
      rw [inv_mul_cancel₀ hs1.ne'] at h1
      nlinarith [ht.1]
    have hvK : s • (y - θ) ∈ {w : E | θ + t • w ∈ Θ} := by
      change θ + t • (s • (y - θ)) ∈ Θ
      have hcomb : θ + t • (s • (y - θ)) = (1 - t * s) • θ + (t * s) • y := by
        rw [smul_smul, smul_sub, sub_smul, one_smul]
        abel
      rw [hcomb]
      exact hΘconv hθ hy (sub_nonneg.mpr hts_le) (mul_nonneg ht.1.le hs) (sub_add_cancel _ _)
    let K : Set E := {w : E | θ + t • w ∈ Θ}
    have hKcl : IsClosed K :=
      hΘcl.preimage (continuous_const.add (continuous_const.smul continuous_id))
    have hKconv : Convex ℝ K := convex_preimage_add_smul hΘconv θ t
    have hgt_eq : g t = Optimization.metricProj K u :=
      scaled_metricProj_eq_metricProj_preimage hΘcl hΘconv hθ ht.1 u
    have hmin_sq : ‖u - g t‖ ^ 2 ≤ ‖u - s • (y - θ)‖ ^ 2 := by
      have h := Optimization.norm_metricProj_sub_sq_add_le hKcl hKconv u hvK
      rw [← hgt_eq] at h
      linarith [sq_nonneg ‖g t - s • (y - θ)‖]
    have hmin : ‖u - g t‖ ≤ ‖u - s • (y - θ)‖ := by
      nlinarith [norm_nonneg (u - g t), norm_nonneg (u - s • (y - θ))]
    have htri : ‖u - s • (y - θ)‖ ≤ ‖u - p‖ + ‖p - s • (y - θ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u - p) (p - s • (y - θ))
    rw [dist_eq_norm] at hv
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hdist_ge t ht.1))]
    linarith
  have hdiff_sq : Tendsto (fun t : ℝ ↦ ‖u - g t‖ ^ 2 - ‖u - p‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (hnorm_tendsto.pow 2).sub_const (‖u - p‖ ^ 2)
    rwa [sub_self] at h
  have hsq_zero : Tendsto (fun t : ℝ ↦ ‖g t - p‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hdiff_sq
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hpyth t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (g t - p))

/-! ### 2. Interior tangent cones, general small-noise `L²` convergence, and risk expansion -/

/-- At any interior point `θ ∈ interior Θ`, the positive tangent cone equals the whole space. -/
theorem posTangentConeAt_eq_univ_of_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {Θ : Set E} {θ : E} (hθ : θ ∈ interior Θ) :
    posTangentConeAt Θ θ = Set.univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  have hnhds : Θ ∈ 𝓝 θ := mem_interior_iff_mem_nhds.mp hθ
  have hcont : Tendsto (fun t : ℝ ↦ θ + t • v) (𝓝[>] 0) (𝓝 θ) := by
    have h0 : Tendsto (fun t : ℝ ↦ θ + t • v) (𝓝 0) (𝓝 (θ + (0 : ℝ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (hcont.eventually hnhds) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [smul_smul, inv_mul_cancel₀ ht.ne']

/-- The statistical dimension of the full space `ℝ^d` equals `d`. -/
theorem statDim_univ (d : ℕ) :
    statDim (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = (d : ℝ) := by
  rw [statDim_def]
  simp_rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  exact integral_norm_sq_stdGaussian d

private lemma norm_metricProj_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {θ : E} (hθ : θ ∈ Θ) (σ : ℝ) (z : E) :
    ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ≤ |σ| * ‖z‖ := by
  have hlip := Optimization.lipschitzWith_one_metricProj Θ
  have h := hlip.dist_le_mul (θ + σ • z) θ
  rw [Optimization.metricProj_eq_self hθ, dist_eq_norm, dist_eq_norm,
    NNReal.coe_one, one_mul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  exact h

private lemma norm_inv_smul_metricProj_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E}
    {θ : E} (hθ : θ ∈ Θ) {σ : ℝ} (hσ : 0 < σ) (z : E) :
    ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ)‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
  have hle := norm_metricProj_sub_le hθ σ z
  rw [abs_of_pos hσ] at hle
  calc σ⁻¹ * ‖Optimization.metricProj Θ (θ + σ • z) - θ‖
      ≤ σ⁻¹ * (σ * ‖z‖) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hσ.le)
    _ = ‖z‖ := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

/-- Scaled least squares error converges in `L²(stdGaussian)` to the tangent-cone projection
`Π_{T_Θ(θ)}(Z)` as `σ → 0⁺` for any closed convex set `Θ` and `θ ∈ Θ`. -/
theorem tendsto_scaled_lse_L2 {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    Tendsto (fun σ : ℝ ↦
      ∫ z, ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
        Optimization.metricProj (posTangentConeAt Θ θ) z‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (𝓝[>] 0) (𝓝 0) := by
  let T : Set (EuclideanSpace ℝ (Fin d)) := posTangentConeAt Θ θ
  have hT0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T :=
    VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hθ
  have hprojΘ : Continuous (Optimization.metricProj Θ) :=
    Optimization.continuous_metricProj Θ
  have hprojT : Continuous (Optimization.metricProj T) :=
    Optimization.continuous_metricProj T
  have hlim : Tendsto (fun σ : ℝ ↦
      ∫ z, ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
        Optimization.metricProj T z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (𝓝[>] 0) (𝓝 (∫ _z : EuclideanSpace ℝ (Fin d), (0 : ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : EuclideanSpace ℝ (Fin d) ↦ 4 * ‖z‖ ^ 2) ?_ ?_
      ((integrable_norm_sq_stdGaussian d).const_mul 4) ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
            Optimization.metricProj T z‖ ^ 2 := by fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_inv_smul_metricProj_sub_le hθ hσ z
      have h2 : ‖Optimization.metricProj T z‖ ≤ ‖z‖ := by
        have hlip := Optimization.lipschitzWith_one_metricProj T
        have h := hlip.dist_le_mul z 0
        rw [Optimization.metricProj_eq_self hT0, dist_zero_right, dist_zero_right,
          NNReal.coe_one, one_mul] at h
        exact h
      have htri : ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
          Optimization.metricProj T z‖ ≤ 2 * ‖z‖ := by
        calc ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
              Optimization.metricProj T z‖
            ≤ ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ)‖ +
              ‖Optimization.metricProj T z‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + ‖z‖ := add_le_add h1 h2
          _ = 2 * ‖z‖ := by ring
      nlinarith [norm_nonneg (σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
        Optimization.metricProj T z)]
    · refine Eventually.of_forall fun z ↦ ?_
      have hdir := tendsto_convexProj_dirDeriv hΘcl hΘconv hθ z
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hdir).pow 2
      simpa only [zero_pow two_ne_zero] using h0
  simpa using hlim

/-- Scaled vanishing-noise risk converges to the statistical dimension of the tangent cone:
`lseRisk σ θ Θ / σ ^ 2 → statDim (posTangentConeAt Θ θ)` as `σ → 0⁺`. -/
theorem tendsto_lseRisk_div_sq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ θ Θ / σ ^ 2) (𝓝[>] 0)
      (𝓝 (statDim (posTangentConeAt Θ θ))) := by
  let T : Set (EuclideanSpace ℝ (Fin d)) := posTangentConeAt Θ θ
  have hprojΘ : Continuous (Optimization.metricProj Θ) :=
    Optimization.continuous_metricProj Θ
  have hlim : Tendsto (fun σ : ℝ ↦
      ∫ z, ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (𝓝[>] 0) (𝓝 (statDim T)) := by
    rw [statDim_def]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ?_ ?_
      (integrable_norm_sq_stdGaussian d) ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ)‖ ^ 2 := by fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_inv_smul_metricProj_sub_le hθ hσ z) 2
    · refine Eventually.of_forall fun z ↦ ?_
      exact (tendsto_convexProj_dirDeriv hΘcl hΘconv hθ z).norm.pow 2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [lseRisk_def, div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_pow, inv_pow]

/-- First-order vanishing-noise risk expansion:
`lseRisk σ θ Θ = σ ^ 2 * statDim (posTangentConeAt Θ θ) + o(σ ^ 2)` as `σ → 0⁺`. -/
theorem lseRisk_smallNoise_isLittleO {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    (fun σ : ℝ ↦ lseRisk σ θ Θ - σ ^ 2 * statDim (posTangentConeAt Θ θ))
      =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) := by
  rw [isLittleO_iff_tendsto']
  · have hsub := (tendsto_lseRisk_div_sq hΘcl hΘconv hθ).sub_const
      (statDim (posTangentConeAt Θ θ))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp [hσ2]
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ) h0
    exact absurd h0 (pow_ne_zero 2 hσ.ne')

/-- Boundary case of the vanishing-noise expansion for a compact convex set `Θ` and
`θ ∈ frontier Θ` (generalizing the source statement by dropping the unused nonempty-interior
hypothesis): both `L²` convergence of the rescaled estimator to the tangent-cone projection and
the `σ² δ(T_Θ(θ)) + o(σ²)` risk expansion hold as `σ → 0⁺`. -/
theorem smallSigmaGeneral_boundary {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ frontier Θ) :
    Tendsto (fun σ : ℝ ↦
        ∫ z, ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) -
          Optimization.metricProj (posTangentConeAt Θ θ) z‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] 0) (𝓝 0) ∧
      (fun σ : ℝ ↦ lseRisk σ θ Θ - σ ^ 2 * statDim (posTangentConeAt Θ θ))
        =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) := by
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  have hθmem : θ ∈ Θ := hΘcl.frontier_subset hθ
  exact ⟨tendsto_scaled_lse_L2 hΘcl hΘconv hθmem, lseRisk_smallNoise_isLittleO hΘcl hΘconv hθmem⟩

/-- Super-polynomial accuracy of the unconstrained risk approximation at any interior point
`θ ∈ interior Θ` of a set `Θ`: `lseRisk σ θ Θ - σ ^ 2 * d = o(σ ^ m)` as `σ → 0⁺`
for every `m : ℕ`. -/
theorem lseRisk_interior_isLittleO {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Θ) (m : ℕ) :
    (fun σ : ℝ ↦ lseRisk σ θ Θ - σ ^ 2 * (d : ℝ)) =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ m) := by
  have hθmem : θ ∈ Θ := interior_subset hθ
  rcases Metric.isOpen_iff.mp isOpen_interior θ hθ with ⟨r, hr, hball⟩
  have hballΘ : Metric.ball θ r ⊆ Θ := hball.trans interior_subset
  set M : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hprojΘ : Continuous (Optimization.metricProj Θ) :=
    Optimization.continuous_metricProj Θ
  have hbound : ∀ σ : ℝ, 0 < σ →
      |lseRisk σ θ Θ - σ ^ 2 * (d : ℝ)| ≤ (M / r ^ m) * σ ^ (m + 2) := by
    intro σ hσ
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2
    have hfle : ∀ z, f z ≤ σ ^ 2 * ‖z‖ ^ 2 := fun z ↦ by
      have h := norm_metricProj_sub_le hθmem σ z
      rw [abs_of_pos hσ] at h
      simpa [f, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    have hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hcont : Continuous f := by fun_prop
      refine Integrable.mono' ((integrable_norm_sq_stdGaussian d).const_mul (σ ^ 2))
        hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hfle z
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        σ ^ 2 * ‖z‖ ^ 2 - f z ≤ (σ ^ (m + 2) / r ^ m) * ‖z‖ ^ (m + 2) := by
      intro z
      by_cases hz : ‖z‖ < r / σ
      · have hmem : θ + σ • z ∈ Θ := by
          apply hballΘ
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hσ.le]
          exact (lt_div_iff₀' hσ).mp hz
        have hfz : f z = σ ^ 2 * ‖z‖ ^ 2 := by
          simp only [f, Optimization.metricProj_eq_self hmem, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
        rw [hfz, sub_self]
        positivity
      · push Not at hz
        have h1 : 1 ≤ (σ / r) * ‖z‖ := by
          have hmul : r ≤ σ * ‖z‖ := (div_le_iff₀' hσ).mp hz
          calc (1 : ℝ) = r / r := (div_self hr.ne').symm
            _ ≤ (σ * ‖z‖) / r := div_le_div_of_nonneg_right hmul hr.le
            _ = (σ / r) * ‖z‖ := by ring
        have hpow : 1 ≤ ((σ / r) * ‖z‖) ^ m := one_le_pow₀ h1
        have hfn : 0 ≤ f z := sq_nonneg _
        calc σ ^ 2 * ‖z‖ ^ 2 - f z
            ≤ σ ^ 2 * ‖z‖ ^ 2 := by linarith
          _ = σ ^ 2 * ‖z‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ σ ^ 2 * ‖z‖ ^ 2 * ((σ / r) * ‖z‖) ^ m :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (σ ^ (m + 2) / r ^ m) * ‖z‖ ^ (m + 2) := by
              rw [mul_pow, div_pow]; ring
    have hdiff_eq : σ ^ 2 * (d : ℝ) - lseRisk σ θ Θ =
        ∫ z, (σ ^ 2 * ‖z‖ ^ 2 - f z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      rw [integral_sub ((integrable_norm_sq_stdGaussian d).const_mul (σ ^ 2)) hf_int,
        integral_const_mul, integral_norm_sq_stdGaussian d, lseRisk_def]
    have hnonneg : 0 ≤ σ ^ 2 * (d : ℝ) - lseRisk σ θ Θ := by
      rw [hdiff_eq]
      exact integral_nonneg fun z ↦ sub_nonneg.mpr (hfle z)
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff_eq]
    calc ∫ z, (σ ^ 2 * ‖z‖ ^ 2 - f z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ z, (σ ^ (m + 2) / r ^ m) * ‖z‖ ^ (m + 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
          integral_mono (((integrable_norm_sq_stdGaussian d).const_mul (σ ^ 2)).sub hf_int)
            ((integrable_norm_pow_stdGaussian d (m + 2)).const_mul _) hpt
      _ = (σ ^ (m + 2) / r ^ m) * M := integral_const_mul _ _
      _ = (M / r ^ m) * σ ^ (m + 2) := by ring
  rw [isLittleO_iff_tendsto']
  · have hzero : Tendsto (fun σ : ℝ ↦ (M / r ^ m) * σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun σ : ℝ ↦ (M / r ^ m) * σ ^ 2) (𝓝 0) (𝓝 ((M / r ^ m) * 0 ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hσ m)]
    have hσm : 0 < σ ^ m := pow_pos hσ m
    calc |lseRisk σ θ Θ - σ ^ 2 * (d : ℝ)| / σ ^ m
        ≤ ((M / r ^ m) * σ ^ (m + 2)) / σ ^ m := div_le_div_of_nonneg_right (hbound σ hσ) hσm.le
      _ = (M / r ^ m) * σ ^ 2 := by rw [pow_add]; field_simp [hσm.ne']
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ) h0
    exact absurd h0 (pow_ne_zero m hσ.ne')

/-- Interior case of the vanishing-noise expansion for a compact convex set `Θ` and
`θ ∈ interior Θ`: the rescaled estimator converges in `L²` to `Z`, and the risk satisfies
`lseRisk σ θ Θ = σ ^ 2 * d + o(σ ^ m)` as `σ → 0⁺` for every integer `m ≥ 1`. -/
theorem smallSigmaGeneral_interior {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Θ) :
    Tendsto (fun σ : ℝ ↦
        ∫ z, ‖σ⁻¹ • (Optimization.metricProj Θ (θ + σ • z) - θ) - z‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ m : ℕ, 1 ≤ m →
        (fun σ : ℝ ↦ lseRisk σ θ Θ - σ ^ 2 * (d : ℝ)) =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ m) := by
  have hΘcl : IsClosed Θ := hΘcmp.isClosed
  refine ⟨?_, fun m _ ↦ lseRisk_interior_isLittleO hθ m⟩
  have hL2 := tendsto_scaled_lse_L2 hΘcl hΘconv (interior_subset hθ)
  rw [posTangentConeAt_eq_univ_of_mem_interior hθ] at hL2
  simpa only [Optimization.metricProj_eq_self (Set.mem_univ _)] using hL2

/-! ### 3. Statistical dimension monotonicity, no small-noise risk reversal, and interior remark -/

private lemma inner_sub_metricProj_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : E) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) (z : E) :
    ⟪z - Optimization.metricProj K z, Optimization.metricProj K z⟫ = 0 := by
  set p := Optimization.metricProj K z
  have hp : p ∈ K := Optimization.metricProj_mem ⟨0, hK0⟩ hKcl hKconv z
  have h0 : ⟪z - p, (0 : E) - p⟫ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero ⟨0, hK0⟩ hKcl hKconv z hK0
  rw [zero_sub, inner_neg_right, neg_nonpos] at h0
  have h2 : ⟪z - p, (2 : ℝ) • p - p⟫ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero ⟨0, hK0⟩ hKcl hKconv z (hKcone 2 (by norm_num) p hp)
  rw [two_smul, add_sub_cancel_right] at h2
  exact le_antisymm h2 h0

private lemma norm_sub_metricProj_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) (z : E) :
    ‖z - Optimization.metricProj C z‖ = Metric.infDist z C := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hCne).mpr fun y hy ↦ ?_
    have hpyth := Optimization.norm_metricProj_sub_sq_add_le hCcl hCconv z hy
    have hsq : ‖z - Optimization.metricProj C z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
      linarith [sq_nonneg ‖Optimization.metricProj C z - y‖]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z - Optimization.metricProj C z), norm_nonneg (z - y)]
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hCne hCcl hCconv z)

/-- Moreau Pythagorean identity for any closed convex cone `K`:
`‖metricProj K z‖ ^ 2 = ‖z‖ ^ 2 - Metric.infDist z K ^ 2`. -/
theorem norm_convexProj_sq_eq_sub_infDist_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : E) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) (z : E) :
    ‖Optimization.metricProj K z‖ ^ 2 = ‖z‖ ^ 2 - Metric.infDist z K ^ 2 := by
  set p := Optimization.metricProj K z
  have horth : ⟪z - p, p⟫ = 0 := inner_sub_metricProj_self_eq_zero hKcl hKconv hK0 hKcone z
  have hdist : ‖z - p‖ = Metric.infDist z K :=
    norm_sub_metricProj_eq_infDist ⟨0, hK0⟩ hKcl hKconv z
  have hexp : ‖z‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p⟫ + ‖p‖ ^ 2 := by
    conv_lhs => rw [show z = (z - p) + p by abel]
    exact norm_add_sq_real (z - p) p
  rw [horth, hdist] at hexp
  linarith

/-- Monotonicity of the statistical dimension with respect to inclusion of closed convex cones. -/
theorem statDim_mono_of_cone {d : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁cl : IsClosed K₁) (hK₁conv : Convex ℝ K₁) (hK₁0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₁)
    (hK₁cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K₁, t • x ∈ K₁)
    (hK₂cl : IsClosed K₂) (hK₂conv : Convex ℝ K₂) (hK₂0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₂)
    (hK₂cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K₂, t • x ∈ K₂)
    (hsub : K₁ ⊆ K₂) :
    statDim K₁ ≤ statDim K₂ := by
  have hint : ∀ {K : Set (EuclideanSpace ℝ (Fin d))},
      (0 : EuclideanSpace ℝ (Fin d)) ∈ K →
      Integrable (fun z ↦ ‖Optimization.metricProj K z‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro K hK0
    have hproj : Continuous (Optimization.metricProj K) :=
      Optimization.continuous_metricProj K
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ‖Optimization.metricProj K z‖ ^ 2 :=
      by fun_prop
    refine Integrable.mono' (integrable_norm_sq_stdGaussian d) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlip := Optimization.lipschitzWith_one_metricProj K
    have h := hlip.dist_le_mul z 0
    rw [Optimization.metricProj_eq_self hK0, dist_zero_right, dist_zero_right,
      NNReal.coe_one, one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [statDim_def, statDim_def]
  refine integral_mono (hint hK₁0) (hint hK₂0) fun z ↦ ?_
  rw [norm_convexProj_sq_eq_sub_infDist_sq hK₁cl hK₁conv hK₁0 hK₁cone z,
    norm_convexProj_sq_eq_sub_infDist_sq hK₂cl hK₂conv hK₂0 hK₂cone z]
  have hd : Metric.infDist z K₂ ≤ Metric.infDist z K₁ :=
    Metric.infDist_le_infDist_of_subset hsub ⟨0, hK₁0⟩
  have hsq : Metric.infDist z K₂ ^ 2 ≤ Metric.infDist z K₁ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hd 2
  linarith

/-- Monotonicity of the tangent-cone statistical dimension under nested convex sets. -/
theorem statDim_posTangentConeAt_mono {d : ℕ} {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hSconv : Convex ℝ Θ_S) (hLconv : Convex ℝ Θ_L) (hsub : Θ_S ⊆ Θ_L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ_S) :
    statDim (posTangentConeAt Θ_S θ) ≤ statDim (posTangentConeAt Θ_L θ) :=
  statDim_mono_of_cone
    (VariationalAnalysis.isClosed_posTangentConeAt Θ_S θ)
    (convex_posTangentConeAt_of_convex hSconv hθ)
    (VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hθ)
    (fun _ ht _ hv ↦ VariationalAnalysis.smul_mem_posTangentConeAt hv ht)
    (VariationalAnalysis.isClosed_posTangentConeAt Θ_L θ)
    (convex_posTangentConeAt_of_convex hLconv (hsub hθ))
    (VariationalAnalysis.zero_mem_posTangentConeAt_of_mem (hsub hθ))
    (fun _ ht _ hv ↦ VariationalAnalysis.smul_mem_posTangentConeAt hv ht)
    (tangentConeAt_mono hsub)

/-- No risk reversal at order `σ²` in the vanishing-noise regime: for nested compact convex sets
`Θ_S ⊆ Θ_L` and `θ ∈ Θ_S`, there exists `e = o(σ²)` as `σ → 0⁺` such that
`lseRisk σ θ Θ_S ≤ lseRisk σ θ Θ_L + e σ` for all `σ > 0`. -/
theorem no_risk_reversal_small_noise {d : ℕ} {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hScmp : IsCompact Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLcmp : IsCompact Θ_L) (hLconv : Convex ℝ Θ_L)
    (hsub : Θ_S ⊆ Θ_L) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ_S) :
    ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) ∧
      ∀ σ : ℝ, 0 < σ → lseRisk σ θ Θ_S ≤ lseRisk σ θ Θ_L + e σ := by
  set δS := statDim (posTangentConeAt Θ_S θ)
  set δL := statDim (posTangentConeAt Θ_L θ)
  have hS := lseRisk_smallNoise_isLittleO hScmp.isClosed hSconv hθ
  have hL := lseRisk_smallNoise_isLittleO hLcmp.isClosed hLconv (hsub hθ)
  have hδ : δS ≤ δL := statDim_posTangentConeAt_mono hSconv hLconv hsub hθ
  refine ⟨fun σ ↦ (lseRisk σ θ Θ_S - σ ^ 2 * δS) - (lseRisk σ θ Θ_L - σ ^ 2 * δL),
    hS.sub hL, fun σ _ ↦ ?_⟩
  nlinarith [sq_nonneg σ]

/-- The rescaled risk difference `(lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ²` converges as `σ → 0⁺`
to the nonpositive limit `δ(T_{Θ_S}(θ)) - δ(T_{Θ_L}(θ)) ≤ 0`. -/
theorem tendsto_lseRisk_sub_div_sq_nonpos {d : ℕ} {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hScl : IsClosed Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLcl : IsClosed Θ_L) (hLconv : Convex ℝ Θ_L)
    (hsub : Θ_S ⊆ Θ_L) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ_S) :
    Tendsto (fun σ : ℝ ↦ (lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ ^ 2) (𝓝[>] 0)
        (𝓝 (statDim (posTangentConeAt Θ_S θ) - statDim (posTangentConeAt Θ_L θ))) ∧
      statDim (posTangentConeAt Θ_S θ) - statDim (posTangentConeAt Θ_L θ) ≤ 0 := by
  refine ⟨?_, sub_nonpos.mpr (statDim_posTangentConeAt_mono hSconv hLconv hsub hθ)⟩
  have h := (tendsto_lseRisk_div_sq hScl hSconv hθ).sub
    (tendsto_lseRisk_div_sq hLcl hLconv (hsub hθ))
  exact h.congr fun σ ↦ (sub_div _ _ _).symm

/-- Whenever `Θ_S` has strictly smaller tangent-cone statistical dimension than `Θ_L` at `θ`, the
smaller constraint set strictly outperforms the larger one for all sufficiently small `σ > 0`. -/
theorem eventually_lseRisk_lt_of_statDim_lt {d : ℕ} {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hScl : IsClosed Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLcl : IsClosed Θ_L) (hLconv : Convex ℝ Θ_L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθS : θ ∈ Θ_S) (hθL : θ ∈ Θ_L)
    (hδ : statDim (posTangentConeAt Θ_S θ) < statDim (posTangentConeAt Θ_L θ)) :
    ∃ σ₀ > (0 : ℝ), ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, lseRisk σ θ Θ_S < lseRisk σ θ Θ_L := by
  have hlim : Tendsto (fun σ : ℝ ↦ (lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ ^ 2) (𝓝[>] 0)
      (𝓝 (statDim (posTangentConeAt Θ_S θ) - statDim (posTangentConeAt Θ_L θ))) :=
    ((tendsto_lseRisk_div_sq hScl hSconv hθS).sub
      (tendsto_lseRisk_div_sq hLcl hLconv hθL)).congr fun σ ↦ (sub_div _ _ _).symm
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, (lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ ^ 2 < 0 :=
    hlim.eventually (Iio_mem_nhds (sub_neg.mpr hδ))
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨σ₀, hσ₀, hsub_ev⟩
  refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hneg : (lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ ^ 2 < 0 := hsub_ev hσ
  have hmul : (lseRisk σ θ Θ_S - lseRisk σ θ Θ_L) / σ ^ 2 * σ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hσ.1)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hσ.1.ne')] at hmul
  linarith

/-- At any interior point `θ ∈ interior Θ` of a closed convex set `Θ`, `lseRisk σ θ Θ / σ² → d`
as `σ → 0⁺`. -/
theorem tendsto_lseRisk_div_sq_of_mem_interior {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Θ) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ θ Θ / σ ^ 2) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
  have h := tendsto_lseRisk_div_sq hΘcl hΘconv (interior_subset hθ)
  rwa [posTangentConeAt_eq_univ_of_mem_interior hθ, statDim_univ] at h

/-- For nested closed convex sets `Θ_S ⊆ Θ_L` in dimension `d ≥ 1` and an interior point
`θ ∈ interior Θ_S`, the two risks are asymptotically equivalent as `σ → 0⁺`. -/
theorem isEquivalent_lseRisk_of_mem_interior {d : ℕ} (hd : 1 ≤ d)
    {Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin d))}
    (hScl : IsClosed Θ_S) (hSconv : Convex ℝ Θ_S)
    (hLcl : IsClosed Θ_L) (hLconv : Convex ℝ Θ_L)
    (hsub : Θ_S ⊆ Θ_L) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Θ_S) :
    (fun σ : ℝ ↦ lseRisk σ θ Θ_S) ~[𝓝[>] 0] (fun σ : ℝ ↦ lseRisk σ θ Θ_L) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS := tendsto_lseRisk_div_sq_of_mem_interior hScl hSconv hθ
  have hL := tendsto_lseRisk_div_sq_of_mem_interior hLcl hLconv (interior_mono hsub hθ)
  have hratio : Tendsto (fun σ : ℝ ↦ (lseRisk σ θ Θ_S / σ ^ 2) / (lseRisk σ θ Θ_L / σ ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h := hS.div hL hdne
    rwa [div_self hdne] at h
  refine isEquivalent_of_tendsto_one (hratio.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hσ.ne') _ _

/-! ### 4. Vanishing-noise risk for the running example `Θ_S ⊆ Θ_L` -/

/-- The positive tangent cone of the segment `Θ_S = conv {v₁, v₂(c)}` at `v₁ = 0` is the ray
`{t • v₂(c) | t ≥ 0}`. -/
theorem posTangentConeAt_thetaS_v1 (c : ℝ) :
    posTangentConeAt (thetaS c) v1 =
      {z : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ z = t • v2 c} := by
  rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex
    (convex_thetaS c) (v1_mem_thetaS c)]
  have hray_eq :
      {v : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ thetaS c, v = t • (y - v1)} =
        {z : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ z = t • v2 c} := by
    ext z
    simp only [mem_ofPred_eq, v1_def, sub_zero]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      rcases (mem_thetaS_iff c y).mp hy with ⟨s, hs, rfl⟩
      exact ⟨t * s, mul_nonneg ht hs.1, by rw [smul_smul]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, v2 c, v2_mem_thetaS c, rfl⟩
  rw [hray_eq]
  have hcoord : {z : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ z = t • v2 c} =
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1 ∧ z 0 = c⁻¹ * z 1} := by
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [ht, mul_comm]
    · rintro ⟨hz1, hz0⟩
      refine ⟨z 1, hz1, ?_⟩
      ext i
      fin_cases i
      · change z 0 = (z 1 • v2 c) 0
        simp [hz0, mul_comm]
      · change z 1 = (z 1 • v2 c) 1
        simp
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ z = t • v2 c} := by
    rw [hcoord]
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} :=
      isClosed_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 0 = c⁻¹ * z 1} :=
      isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
    exact h1.inter h2
  exact hcl.closure_eq

/-- For `c > 0`, the positive tangent cone of the triangle `Θ_L = conv {v₁, v₂(c), v₃}` at
`v₁ = 0` is the planar wedge `{z | 0 ≤ z 0 ∧ c * z 0 ≤ z 1}`. -/
theorem posTangentConeAt_thetaL_v1 {c : ℝ} (hc : 0 < c) :
    posTangentConeAt (thetaL c) v1 =
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ c * z 0 ≤ z 1} := by
  rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex
    (convex_thetaL c) (v1_mem_thetaL c)]
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ c * z 0 ≤ z 1}
  have hcone_eq :
      {v : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ thetaL c, v = t • (y - v1)} = W := by
    ext z
    simp only [mem_ofPred_eq, v1_def, sub_zero, W]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      rcases (mem_thetaL_iff hc y).mp hy with ⟨hy0, _, _, hcy⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg ht hy0, by nlinarith⟩
    · rintro ⟨hz0, hcz⟩
      have hz1 : 0 ≤ z 1 := by nlinarith
      rcases eq_or_lt_of_le hz1 with hz1_eq | hz1_pos
      · have hz0_eq : z 0 = 0 := by nlinarith
        have hz_zero : z = 0 := by
          ext i
          fin_cases i
          · exact hz0_eq
          · exact hz1_eq.symm
        exact ⟨0, le_rfl, v1, v1_mem_thetaL c, by simp [hz_zero]⟩
      · refine ⟨z 1, hz1, (z 1)⁻¹ • z, ?_, ?_⟩
        · rw [mem_thetaL_iff hc]
          simp only [PiLp.smul_apply, smul_eq_mul]
          refine ⟨mul_nonneg (inv_nonneg.mpr hz1) hz0, ?_, ?_, ?_⟩
          · rw [inv_mul_cancel₀ hz1_pos.ne']; exact zero_le_one
          · rw [inv_mul_cancel₀ hz1_pos.ne']
          · rw [inv_mul_cancel₀ hz1_pos.ne']
            have h := mul_le_mul_of_nonneg_left hcz (inv_nonneg.mpr hz1)
            rw [inv_mul_cancel₀ hz1_pos.ne'] at h
            linarith
        · rw [smul_smul, mul_inv_cancel₀ hz1_pos.ne', one_smul]
  rw [hcone_eq]
  have hcl : IsClosed W := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
      isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | c * z 0 ≤ z 1} :=
      isClosed_le (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous)
        (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact h1.inter h2
  exact hcl.closure_eq

private lemma metricProj_smul_of_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : E) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) {r : ℝ} (hr : 0 ≤ r) (z : E) :
    Optimization.metricProj K (r • z) = r • Optimization.metricProj K z := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [Optimization.metricProj_eq_self hK0]
  · set p := Optimization.metricProj K z
    have hp : p ∈ K := Optimization.metricProj_mem ⟨0, hK0⟩ hKcl hKconv z
    symm
    refine (Optimization.eq_metricProj_iff ⟨0, hK0⟩ hKcl hKconv).mpr
      ⟨hKcone r hr p hp, fun y hy ↦ ?_⟩
    have hy' : r⁻¹ • y ∈ K := hKcone r⁻¹ (inv_nonneg.mpr hr) y hy
    have hvi : ⟪z - p, r⁻¹ • y - p⟫ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero ⟨0, hK0⟩ hKcl hKconv z hy'
    have heq : ⟪r • z - r • p, y - r • p⟫ = r ^ 2 * ⟪z - p, r⁻¹ • y - p⟫ := by
      have h1 : r • z - r • p = r • (z - p) := (smul_sub r z p).symm
      have h2 : y - r • p = r • (r⁻¹ • y - p) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hvi

private def unitVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

private lemma unitVec_norm_sq (φ : ℝ) : ‖unitVec φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [unitVec, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq φ

private lemma inner_unitVec (α β : ℝ) : ⟪unitVec α, unitVec β⟫ = Real.cos (α - β) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [unitVec, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
  ring

private lemma statDim_eq_div_pi_integral_unitVec {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) (a : ℝ) :
    statDim K =
      Real.pi⁻¹ * ∫ t in a..(a + 2 * Real.pi), ‖Optimization.metricProj K (unitVec t)‖ ^ 2 := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v3, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖v3‖ ^ 2 = 1 := norm_v3_sq
    nlinarith [norm_nonneg v3]⟩
  let g₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun u ↦ ‖Optimization.metricProj K (u : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  have hg₁_cont : Continuous g₁ := by
    have hproj := Optimization.continuous_metricProj K
    exact (hproj.comp continuous_subtype_val).norm.pow 2
  have hpolar : statDim K =
      2 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g₁ u
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
    rw [statDim_def]
    have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
        ‖Optimization.metricProj K z‖ ^ 2 = g₁ (TauCeti.sphereDirection e z) * ‖z‖ ^ 2 := fun z ↦ by
      have hz : z = ‖z‖ • (TauCeti.sphereDirection e z : EuclideanSpace ℝ (Fin 2)) :=
        (TauCeti.norm_smul_sphereDirection e z).symm
      conv_lhs => rw [hz]
      rw [metricProj_smul_of_cone hKcl hKconv hK0 hKcone (norm_nonneg z), norm_smul,
        Real.norm_of_nonneg (norm_nonneg z), mul_pow, mul_comm]
    simp_rw [hpt]
    let Φ : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ :=
      fun z ↦ (TauCeti.sphereDirection e z, ‖z‖)
    have hΦ : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
    have hprod_cont : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        g₁ p.1 * p.2 ^ 2 :=
      (hg₁_cont.comp continuous_fst).mul ((continuous_snd).pow 2)
    have hmap : ∫ z : EuclideanSpace ℝ (Fin 2), g₁ (TauCeti.sphereDirection e z) * ‖z‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
        ∫ p, g₁ p.1 * p.2 ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ (Fin 2))).map Φ) :=
      (integral_map hΦ.aemeasurable hprod_cont.aestronglyMeasurable).symm
    have : IsProbabilityMeasure
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    rw [hmap, TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e,
      integral_prod_mul g₁ (fun r : ℝ ↦ r ^ 2)]
    have hchi : ∫ r : ℝ, r ^ 2
        ∂(TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1) = 2 := by
      rw [← TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin 2)),
        integral_map measurable_norm.aemeasurable (continuous_pow 2).aestronglyMeasurable]
      simpa using integral_norm_sq_stdGaussian 2
    rw [hchi, mul_comm]
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcircle : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g₁ u
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      (2 * Real.pi)⁻¹ *
        ∫ t in a..(a + 2 * Real.pi), ‖Optimization.metricProj K (unitVec t)‖ ^ 2 := by
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable
        hg₁_cont.aestronglyMeasurable,
      AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) a]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g₁, TauCeti.circleSphereHomeomorph_coe, unitVec]
  rw [hpolar, hcircle, ← mul_assoc, mul_inv_rev]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma norm_metricProj_wedgeCone_seg1 {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {φ₁ φ₂ t : ℝ} (h12 : φ₁ ≤ φ₂) (hpi : φ₂ - φ₁ < Real.pi)
    (hK : K = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • unitVec φ₁ + b • unitVec φ₂})
    (ht : t ∈ Set.Icc (φ₁ - Real.pi / 2) φ₁) :
    ‖Optimization.metricProj K (unitVec t)‖ ^ 2 = Real.cos (t - φ₁) ^ 2 := by
  have hcos_nn : 0 ≤ Real.cos (t - φ₁) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
  have hsin_np : Real.sin (t - φ₁) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, Real.pi_pos])
  have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h12) hpi.le
  have hp_eq : Real.cos (t - φ₁) • unitVec φ₁ = Optimization.metricProj K (unitVec t) := by
    refine (Optimization.eq_metricProj_iff ⟨0, hK0⟩ hKcl hKconv).mpr ⟨?_, ?_⟩
    · rw [hK]; exact ⟨Real.cos (t - φ₁), 0, hcos_nn, le_rfl, by simp⟩
    · intro y hy
      rw [hK] at hy
      rcases hy with ⟨a, b, ha, hb, rfl⟩
      have hi1 : ⟪unitVec t - Real.cos (t - φ₁) • unitVec φ₁, unitVec φ₁⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, inner_unitVec, real_inner_self_eq_norm_sq,
          unitVec_norm_sq, mul_one, sub_self]
      have hi2 : ⟪unitVec t - Real.cos (t - φ₁) • unitVec φ₁, unitVec φ₂⟫ ≤ 0 := by
        rw [inner_sub_left, real_inner_smul_left, inner_unitVec, inner_unitVec,
          show t - φ₂ = (t - φ₁) - (φ₂ - φ₁) by ring, Real.cos_sub,
          show φ₁ - φ₂ = -(φ₂ - φ₁) by ring, Real.cos_neg]
        have hcancel : Real.cos (t - φ₁) * Real.cos (φ₂ - φ₁) +
            Real.sin (t - φ₁) * Real.sin (φ₂ - φ₁) -
            Real.cos (t - φ₁) * Real.cos (φ₂ - φ₁) =
            Real.sin (t - φ₁) * Real.sin (φ₂ - φ₁) := by ring
        rw [hcancel]
        exact mul_nonpos_of_nonpos_of_nonneg hsin_np hsin12
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hi1]
      nlinarith
  simp only [← hp_eq, norm_smul, Real.norm_of_nonneg hcos_nn, mul_pow, unitVec_norm_sq, mul_one]

private lemma norm_metricProj_wedgeCone_seg2 {K : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₁ φ₂ t : ℝ} (hlt : φ₁ < φ₂) (hpi : φ₂ - φ₁ < Real.pi)
    (hK : K = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • unitVec φ₁ + b • unitVec φ₂})
    (ht : t ∈ Set.Icc φ₁ φ₂) :
    ‖Optimization.metricProj K (unitVec t)‖ ^ 2 = 1 := by
  have hsin_pos : 0 < Real.sin (φ₂ - φ₁) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hpi
  have hu_mem : unitVec t ∈ K := by
    rw [hK]
    refine ⟨Real.sin (φ₂ - t) / Real.sin (φ₂ - φ₁), Real.sin (t - φ₁) / Real.sin (φ₂ - φ₁),
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
        (by linarith [ht.1, hpi])) hsin_pos.le,
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, hpi])) hsin_pos.le, ?_⟩
    ext i
    fin_cases i
    · change Real.cos t =
        Real.sin (φ₂ - t) / Real.sin (φ₂ - φ₁) * Real.cos φ₁ +
          Real.sin (t - φ₁) / Real.sin (φ₂ - φ₁) * Real.cos φ₂
      field_simp [hsin_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    · change Real.sin t =
        Real.sin (φ₂ - t) / Real.sin (φ₂ - φ₁) * Real.sin φ₁ +
          Real.sin (t - φ₁) / Real.sin (φ₂ - φ₁) * Real.sin φ₂
      field_simp [hsin_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
  rw [Optimization.metricProj_eq_self hu_mem, unitVec_norm_sq]

private lemma norm_metricProj_wedgeCone_seg3 {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {φ₁ φ₂ t : ℝ} (h12 : φ₁ ≤ φ₂) (hpi : φ₂ - φ₁ < Real.pi)
    (hK : K = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • unitVec φ₁ + b • unitVec φ₂})
    (ht : t ∈ Set.Icc φ₂ (φ₂ + Real.pi / 2)) :
    ‖Optimization.metricProj K (unitVec t)‖ ^ 2 = Real.cos (t - φ₂) ^ 2 := by
  have hcos_nn : 0 ≤ Real.cos (t - φ₂) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hsin_nn : 0 ≤ Real.sin (t - φ₂) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h12) hpi.le
  have hp_eq : Real.cos (t - φ₂) • unitVec φ₂ = Optimization.metricProj K (unitVec t) := by
    refine (Optimization.eq_metricProj_iff ⟨0, hK0⟩ hKcl hKconv).mpr ⟨?_, ?_⟩
    · rw [hK]; exact ⟨0, Real.cos (t - φ₂), le_rfl, hcos_nn, by simp⟩
    · intro y hy
      rw [hK] at hy
      rcases hy with ⟨a, b, ha, hb, rfl⟩
      have hi2 : ⟪unitVec t - Real.cos (t - φ₂) • unitVec φ₂, unitVec φ₂⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, inner_unitVec, real_inner_self_eq_norm_sq,
          unitVec_norm_sq, mul_one, sub_self]
      have hi1 : ⟪unitVec t - Real.cos (t - φ₂) • unitVec φ₂, unitVec φ₁⟫ ≤ 0 := by
        rw [inner_sub_left, real_inner_smul_left, inner_unitVec, inner_unitVec,
          show t - φ₁ = (t - φ₂) + (φ₂ - φ₁) by ring, Real.cos_add]
        have hcancel : Real.cos (t - φ₂) * Real.cos (φ₂ - φ₁) -
            Real.sin (t - φ₂) * Real.sin (φ₂ - φ₁) -
            Real.cos (t - φ₂) * Real.cos (φ₂ - φ₁) =
            -(Real.sin (t - φ₂) * Real.sin (φ₂ - φ₁)) := by ring
        rw [hcancel]
        exact neg_nonpos.mpr (mul_nonneg hsin_nn hsin12)
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hi2]
      nlinarith
  simp only [← hp_eq, norm_smul, Real.norm_of_nonneg hcos_nn, mul_pow, unitVec_norm_sq, mul_one]

private lemma norm_metricProj_wedgeCone_seg4 {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {φ₁ φ₂ t : ℝ} (h12 : φ₁ ≤ φ₂)
    (hK : K = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • unitVec φ₁ + b • unitVec φ₂})
    (ht : t ∈ Set.Icc (φ₂ + Real.pi / 2) (φ₁ + 3 * Real.pi / 2)) :
    ‖Optimization.metricProj K (unitVec t)‖ ^ 2 = 0 := by
  have hcos1 : Real.cos (t - φ₁) ≤ 0 := by
    have h := Real.cos_nonneg_of_mem_Icc (x := t - φ₁ - Real.pi)
      ⟨by linarith [ht.1, h12], by linarith [ht.2]⟩
    rw [Real.cos_sub_pi] at h
    linarith
  have hcos2 : Real.cos (t - φ₂) ≤ 0 := by
    have h := Real.cos_nonneg_of_mem_Icc (x := t - φ₂ - Real.pi)
      ⟨by linarith [ht.1], by linarith [ht.2, h12]⟩
    rw [Real.cos_sub_pi] at h
    linarith
  have hp_eq : (0 : EuclideanSpace ℝ (Fin 2)) = Optimization.metricProj K (unitVec t) := by
    refine (Optimization.eq_metricProj_iff ⟨0, hK0⟩ hKcl hKconv).mpr ⟨hK0, ?_⟩
    intro y hy
    rw [hK] at hy
    rcases hy with ⟨a, b, ha, hb, rfl⟩
    rw [sub_zero, sub_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_unitVec, inner_unitVec]
    nlinarith
  simp [← hp_eq]

private lemma statDim_eq_of_eq_wedgeCone {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKcl : IsClosed K) {φ₁ φ₂ : ℝ} (h12 : φ₁ ≤ φ₂) (hpi : φ₂ - φ₁ < Real.pi)
    (hK : K = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • unitVec φ₁ + b • unitVec φ₂}) :
    statDim K = 1 / 2 + (φ₂ - φ₁) / Real.pi := by
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    rw [hK]; exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
  have hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K := by
    intro t ht x hx
    rw [hK] at hx ⊢
    rcases hx with ⟨a, b, ha, hb, rfl⟩
    exact ⟨t * a, t * b, mul_nonneg ht ha, mul_nonneg ht hb, by
      rw [smul_add, smul_smul, smul_smul]⟩
  have hKconv : Convex ℝ K := by
    intro x hx y hy s t hs ht _
    rw [hK] at hx hy ⊢
    rcases hx with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    rcases hy with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, by positivity, by positivity, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  let F : ℝ → ℝ := fun t ↦ ‖Optimization.metricProj K (unitVec t)‖ ^ 2
  have hF_cont : Continuous F := by
    have hproj := Optimization.continuous_metricProj K
    have hu : Continuous unitVec := by
      have heq : unitVec =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun t : ℝ ↦ ![Real.cos t, Real.sin t]) := by
        ext t i; fin_cases i <;> rfl
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi_iff.mpr fun i ↦ ?_)
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    exact (hproj.comp hu).norm.pow 2
  have hseg1 : ∫ t in (φ₁ - Real.pi / 2)..φ₁, F t = Real.pi / 4 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ norm_metricProj_wedgeCone_seg1 hKcl hKconv hK0
        h12 hpi hK (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht),
      intervalIntegral.integral_comp_sub_right (fun s ↦ Real.cos s ^ 2) φ₁]
    simp only [sub_sub_cancel_left, sub_self, integral_cos_sq, Real.cos_zero, Real.sin_zero,
      Real.cos_neg, Real.cos_pi_div_two]
    ring
  have hseg2 : ∫ t in φ₁..φ₂, F t = φ₂ - φ₁ := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_congr fun t ht ↦ norm_metricProj_wedgeCone_seg2 hlt hpi
        hK (by rwa [Set.uIcc_of_le h12] at ht)]
      simp
  have hseg3 : ∫ t in φ₂..(φ₂ + Real.pi / 2), F t = Real.pi / 4 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ norm_metricProj_wedgeCone_seg3 hKcl hKconv hK0
        h12 hpi hK (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht),
      intervalIntegral.integral_comp_sub_right (fun s ↦ Real.cos s ^ 2) φ₂]
    simp only [sub_self, add_sub_cancel_left, integral_cos_sq, Real.cos_pi_div_two, Real.sin_zero]
    ring
  have hseg4 : ∫ t in (φ₂ + Real.pi / 2)..(φ₁ + 3 * Real.pi / 2), F t = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ norm_metricProj_wedgeCone_seg4 hKcl hKconv hK0
      h12 hK (by rwa [Set.uIcc_of_le (by linarith)] at ht)]
    simp
  have hsplit : ∫ t in (φ₁ - Real.pi / 2)..(φ₁ + 3 * Real.pi / 2), F t =
      (∫ t in (φ₁ - Real.pi / 2)..φ₁, F t) + (∫ t in φ₁..φ₂, F t) +
        (∫ t in φ₂..(φ₂ + Real.pi / 2), F t) +
        (∫ t in (φ₂ + Real.pi / 2)..(φ₁ + 3 * Real.pi / 2), F t) := by
    have h12' := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (φ₁ - Real.pi / 2) φ₁)
      (hF_cont.intervalIntegrable (μ := volume) φ₁ φ₂)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (φ₁ - Real.pi / 2) φ₂)
      (hF_cont.intervalIntegrable (μ := volume) φ₂ (φ₂ + Real.pi / 2))
    have h1234 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (φ₁ - Real.pi / 2) (φ₂ + Real.pi / 2))
      (hF_cont.intervalIntegrable (μ := volume) (φ₂ + Real.pi / 2) (φ₁ + 3 * Real.pi / 2))
    linarith
  rw [statDim_eq_div_pi_integral_unitVec hKcl hKconv hK0 hKcone (φ₁ - Real.pi / 2),
    show φ₁ - Real.pi / 2 + 2 * Real.pi = φ₁ + 3 * Real.pi / 2 by ring]
  change Real.pi⁻¹ * ∫ t in (φ₁ - Real.pi / 2)..(φ₁ + 3 * Real.pi / 2), F t = _
  rw [hsplit, hseg1, hseg2, hseg3, hseg4]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

private lemma v2_eq_smul_unitVec_arctan {c : ℝ} (hc : 0 < c) :
    v2 c = (Real.sqrt (1 + c ^ 2) / c) • unitVec (Real.arctan c) := by
  have hsq_pos : 0 < Real.sqrt (1 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, v2_apply_zero, PiLp.smul_apply, smul_eq_mul, unitVec,
      Matrix.cons_val_zero, Real.cos_arctan]
    field_simp [hc.ne', hsq_pos.ne']
  · simp only [Fin.mk_one, Fin.isValue, v2_apply_one, PiLp.smul_apply, smul_eq_mul, unitVec,
      Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_arctan]
    field_simp [hc.ne', hsq_pos.ne']

private lemma v3_eq_unitVec_pi_div_two : v3 = unitVec (Real.pi / 2) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, v3_apply_zero, unitVec, Matrix.cons_val_zero,
      Real.cos_pi_div_two]
  · simp only [Fin.mk_one, Fin.isValue, v3_apply_one, unitVec, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_pi_div_two]

/-- For `c > 0`, the statistical dimension of the tangent cone `T_{Θ_S}(v₁)` equals `1 / 2`. -/
theorem statDim_posTangentConeAt_thetaS {c : ℝ} (hc : 0 < c) :
    statDim (posTangentConeAt (thetaS c) v1) = 1 / 2 := by
  set α : ℝ := Real.sqrt (1 + c ^ 2) / c
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr (by positivity)) hc
  have hwedge : posTangentConeAt (thetaS c) v1 =
      {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        z = a • unitVec (Real.arctan c) + b • unitVec (Real.arctan c)} := by
    rw [posTangentConeAt_thetaS_v1 c]
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t * α, 0, mul_nonneg ht hα.le, le_rfl, ?_⟩
      rw [v2_eq_smul_unitVec_arctan hc, smul_smul, zero_smul, add_zero]
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨(a + b) / α, div_nonneg (add_nonneg ha hb) hα.le, ?_⟩
      rw [v2_eq_smul_unitVec_arctan hc, smul_smul, div_mul_cancel₀ _ hα.ne', add_smul]
  have h := statDim_eq_of_eq_wedgeCone
    (VariationalAnalysis.isClosed_posTangentConeAt (thetaS c) v1)
    (le_refl (Real.arctan c)) (by simp [Real.pi_pos]) hwedge
  simpa using h

/-- For `c > 0`, the statistical dimension of the tangent cone `T_{Θ_L}(v₁)` equals
`1 / 2 + Real.arctan c⁻¹ / Real.pi`. -/
theorem statDim_posTangentConeAt_thetaL {c : ℝ} (hc : 0 < c) :
    statDim (posTangentConeAt (thetaL c) v1) = 1 / 2 + Real.arctan c⁻¹ / Real.pi := by
  set α : ℝ := Real.sqrt (1 + c ^ 2) / c
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr (by positivity)) hc
  have hwedge : posTangentConeAt (thetaL c) v1 =
      {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        z = a • unitVec (Real.arctan c) + b • unitVec (Real.pi / 2)} := by
    rw [posTangentConeAt_thetaL_v1 hc]
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hz0, hcz⟩
      refine ⟨c * z 0 * α, z 1 - c * z 0, by positivity, sub_nonneg.mpr hcz, ?_⟩
      have hv2 : (c * z 0 * α) • unitVec (Real.arctan c) = (c * z 0) • v2 c := by
        rw [v2_eq_smul_unitVec_arctan hc, smul_smul]
      rw [hv2, ← v3_eq_unitVec_pi_div_two]
      ext i
      fin_cases i
      · change z 0 = ((c * z 0) • v2 c + (z 1 - c * z 0) • v3) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v2_apply_zero, v3_apply_zero,
          mul_zero, add_zero]
        field_simp [hc.ne']
      · change z 1 = ((c * z 0) • v2 c + (z 1 - c * z 0) • v3) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v2_apply_one, v3_apply_one,
          mul_one]
        ring
    · rintro ⟨a, b, ha, hb, rfl⟩
      have hv2 : a • unitVec (Real.arctan c) = (a / α) • v2 c := by
        rw [v2_eq_smul_unitVec_arctan hc, smul_smul, div_mul_cancel₀ _ hα.ne']
      rw [hv2, ← v3_eq_unitVec_pi_div_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v2_apply_zero, v2_apply_one,
        v3_apply_zero, v3_apply_one, mul_zero, add_zero, mul_one]
      have hmul : c * (a / α * c⁻¹) = a / α := by field_simp [hc.ne']
      exact ⟨by positivity, by linarith⟩
  have hlt : Real.arctan c < Real.pi / 2 := Real.arctan_lt_pi_div_two c
  have hpos : 0 < Real.arctan c := Real.arctan_pos.mpr hc
  have h := statDim_eq_of_eq_wedgeCone
    (VariationalAnalysis.isClosed_posTangentConeAt (thetaL c) v1)
    hlt.le (by linarith [Real.pi_pos]) hwedge
  rwa [← Real.arctan_inv_of_pos hc] at h

/-- For `c > 0`, `statDim (posTangentConeAt (thetaL c) v1)` lies strictly in `(1 / 2, 1)`. -/
theorem statDim_posTangentConeAt_thetaL_mem_Ioo {c : ℝ} (hc : 0 < c) :
    statDim (posTangentConeAt (thetaL c) v1) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rw [statDim_posTangentConeAt_thetaL hc]
  have h1 : 0 < Real.arctan c⁻¹ := Real.arctan_pos.mpr (inv_pos.mpr hc)
  have h2 : Real.arctan c⁻¹ < Real.pi / 2 := Real.arctan_lt_pi_div_two c⁻¹
  have hdiv_pos : 0 < Real.arctan c⁻¹ / Real.pi := div_pos h1 Real.pi_pos
  have hdiv_lt : Real.arctan c⁻¹ / Real.pi < 1 / 2 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For `c > 0`, the tangent cone of `Θ_S` at `v₁` has strictly smaller statistical dimension than
that of `Θ_L`. -/
theorem statDim_posTangentConeAt_thetaS_lt_thetaL {c : ℝ} (hc : 0 < c) :
    statDim (posTangentConeAt (thetaS c) v1) < statDim (posTangentConeAt (thetaL c) v1) := by
  rw [statDim_posTangentConeAt_thetaS hc]
  exact (statDim_posTangentConeAt_thetaL_mem_Ioo hc).1

/-- Vanishing-noise risk expansion for `Θ_S` at `θ⋆ = v₁`:
`lseRisk σ v1 (thetaS c) = σ ^ 2 / 2 + o(σ ^ 2)` as `σ → 0⁺`. -/
theorem vanishingNoise_thetaS_risk {c : ℝ} (hc : 0 < c) :
    (fun σ : ℝ ↦ lseRisk σ v1 (thetaS c) - σ ^ 2 / 2) =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) := by
  have h := lseRisk_smallNoise_isLittleO (isClosed_thetaS c) (convex_thetaS c) (v1_mem_thetaS c)
  rw [statDim_posTangentConeAt_thetaS hc] at h
  simpa only [div_eq_mul_inv, one_div, one_mul] using h

/-- Vanishing-noise risk expansion for `Θ_L` at `θ⋆ = v₁`:
`lseRisk σ v1 (thetaL c) = σ ^ 2 * (1 / 2 + Real.arctan c⁻¹ / Real.pi) + o(σ ^ 2)` as `σ → 0⁺`. -/
theorem vanishingNoise_thetaL_risk {c : ℝ} (hc : 0 < c) :
    (fun σ : ℝ ↦ lseRisk σ v1 (thetaL c) - σ ^ 2 * (1 / 2 + Real.arctan c⁻¹ / Real.pi))
      =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) := by
  have h := lseRisk_smallNoise_isLittleO (isClosed_thetaL c) (convex_thetaL c) (v1_mem_thetaL c)
  rwa [statDim_posTangentConeAt_thetaL hc] at h

/-- Strict small-noise risk separation for the running example: for every `c > 0`, there exists
`σ₀ > 0` such that `lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c)` for all `σ ∈ (0, σ₀)`. -/
theorem eventually_lseRisk_thetaS_lt_thetaL {c : ℝ} (hc : 0 < c) :
    ∃ σ₀ > (0 : ℝ), ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c) :=
  eventually_lseRisk_lt_of_statDim_lt (isClosed_thetaS c) (convex_thetaS c)
    (isClosed_thetaL c) (convex_thetaL c) (v1_mem_thetaS c) (v1_mem_thetaL c)
    (statDim_posTangentConeAt_thetaS_lt_thetaL hc)

end Papers.arxiv_2601_16041
