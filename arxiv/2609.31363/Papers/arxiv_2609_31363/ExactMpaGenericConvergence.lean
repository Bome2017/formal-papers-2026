module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31363.MpaBatchEvents
public import Papers.arxiv_2609_31363.MpaTermination

import PaperLib.MeasureTheory.Geometric.Kirchheim
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Generic Finiteness of Stationary Sets and Exact MPA Convergence Without Analyticity

Establishes that for any differentiable `L_z`-Lipschitz, `L_zz`-gradient-Lipschitz loss `f_loss`
and any positive-density probability distribution `P₀` with respect to an additive Haar measure
`ref`, the per-sample stationary set `stationarySet f_loss lam zhat` is finite for `P₀`-almost
every sample `zhat`, and hence exact MPA (`K = ∞`) iterates converge and satisfy the sample
domination inequality `P₀^B`-almost everywhere without requiring global real analyticity.

## Main declarations and source correspondence

- `\label{thm:mpa_global_optimality}` (`K = ∞` without `ass:analytic_loss_function`):
  `ae_finite_stationarySet`, `ascentIter_tendsto_stationarySet_of_finite`,
  `ascentLimit_mem_stationarySet_of_finite`, `ascentIter_tendsto_ascentLimit_of_finite`,
  `perSampleObj_le_ascentLimit_of_finite`, `perSampleObj_le_jointAscentLimit_of_finite`,
  `perSampleObj_le_reassignmentOp_exactMpaIter_of_finite`,
  `ae_perSampleObj_le_reassignmentOp_exactMpaIter`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal

namespace Papers.arxiv_2609_31363

/-! ### 1. Almost-Everywhere Finiteness of Stationary Sets via Kirchheim's Theorem -/

section GenericFiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under `LipschitzWith L_z f_loss`, `IsGradientLipschitz f_loss L_zz`, `Differentiable ℝ f_loss`,
`0 < lam`, and `HasPositiveDensity P₀ ref`, `stationarySet f_loss lam zhat` is finite for
`P₀`-almost every `zhat`. -/
theorem ae_finite_stationarySet [MeasurableSpace E] [BorelSpace E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam : ℝ} (hlam : 0 < lam) {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) :
    ∀ᵐ zhat ∂P₀, (stationarySet f_loss lam zhat).Finite := by
  classical
  by_cases hsub : Subsingleton E
  · exact Eventually.of_forall fun zhat ↦ Set.toFinite _
  let d : ℕ := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let h2lam_pos : 0 < 2 * lam := by positivity
  let Φ : E → E := fun z ↦ z - (2 * lam)⁻¹ • gradient f_loss z
  let Φ_F : F → F := fun w ↦ e (Φ (e.symm w))
  have hstat_iff : ∀ zhat z : E, z ∈ stationarySet f_loss lam zhat ↔ Φ z = zhat := by
    intro zhat z
    rw [mem_stationarySet_iff, gradient_perSampleObj lam zhat (hf_diff z), sub_eq_zero]
    constructor
    · intro h
      have hsm : z - zhat = (2 * lam)⁻¹ • gradient f_loss z := by
        rw [h, smul_smul, inv_mul_cancel₀ h2lam_pos.ne', one_smul]
      dsimp [Φ]
      rw [← hsm]
      abel
    · intro h
      have hsm : z - zhat = (2 * lam)⁻¹ • gradient f_loss z := by
        dsimp [Φ] at h
        rw [← h]
        abel
      rw [hsm, smul_smul, mul_inv_cancel₀ h2lam_pos.ne', one_smul]
  let K_Φ : ℝ≥0 := 1 + ⟨(L_zz : ℝ) / (2 * lam), by positivity⟩
  have hΦ_lip : LipschitzWith K_Φ Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hdiff_eq : Φ x - Φ y =
        (x - y) - (2 * lam)⁻¹ • (gradient f_loss x - gradient f_loss y) := by
      dsimp [Φ]
      rw [smul_sub]
      abel
    have hgrad_le : ‖gradient f_loss x - gradient f_loss y‖ ≤ (L_zz : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hf_smooth.dist_le_mul x y
    have hsmul_le : ‖(2 * lam)⁻¹ • (gradient f_loss x - gradient f_loss y)‖ ≤
        ((L_zz : ℝ) / (2 * lam)) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2lam_pos.le)]
      calc (2 * lam)⁻¹ * ‖gradient f_loss x - gradient f_loss y‖
          ≤ (2 * lam)⁻¹ * ((L_zz : ℝ) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hgrad_le (inv_nonneg.2 h2lam_pos.le)
        _ = ((L_zz : ℝ) / (2 * lam)) * ‖x - y‖ := by ring
    rw [dist_eq_norm, hdiff_eq, dist_eq_norm]
    calc ‖(x - y) - (2 * lam)⁻¹ • (gradient f_loss x - gradient f_loss y)‖
        ≤ ‖x - y‖ + ‖(2 * lam)⁻¹ • (gradient f_loss x - gradient f_loss y)‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + ((L_zz : ℝ) / (2 * lam)) * ‖x - y‖ := add_le_add le_rfl hsmul_le
      _ = (K_Φ : ℝ) * ‖x - y‖ := by
          have hcoe : (K_Φ : ℝ) = 1 + (L_zz : ℝ) / (2 * lam) := rfl
          rw [hcoe]
          ring
  have hΦF_lip : LipschitzWith K_Φ Φ_F := by
    simpa only [Φ_F, Function.comp_def, one_mul, mul_one] using
      e.lipschitzWith.comp (hΦ_lip.comp e.symm.lipschitzWith)
  let N_nd : Set F := { w : F | ¬ MetricDifferentiableAt Φ_F w }
  let N_sg : Set F := { w : F | MetricDifferentiableAt Φ_F w ∧ ∃ v ≠ 0, metricDeriv Φ_F w v = 0 }
  let Bad_F : Set F := Φ_F '' N_nd ∪ Φ_F '' N_sg
  have hc_ne : (2 : ℝ≥0∞) ^ d * ((volume : Measure F) (closedBall (0 : F) 1))⁻¹ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero d two_ne_zero) ?_
    exact ENNReal.inv_ne_zero.2 measure_closedBall_lt_top.ne
  have hvol_eq_zero_of_H : ∀ s : Set F, μH[(d : ℝ)] s = 0 → (volume : Measure F) s = 0 := by
    intro s hs
    have hmul := Measure.hausdorffMeasure_eq_mul_addHaar_normed (volume : Measure F) s
    rw [finrank_euclideanSpace_fin, hs] at hmul
    exact (mul_eq_zero.1 hmul.symm).resolve_left hc_ne
  have hvol_nd : (volume : Measure F) N_nd = 0 :=
    ae_iff.1 (hΦF_lip.ae_metricDifferentiableAt (volume : Measure F))
  have hH_nd : μH[(d : ℝ)] N_nd = 0 := by
    have hmul := Measure.hausdorffMeasure_eq_mul_addHaar_normed (volume : Measure F) N_nd
    rw [finrank_euclideanSpace_fin, hvol_nd, mul_zero] at hmul
    exact hmul
  have hH_img_nd : μH[(d : ℝ)] (Φ_F '' N_nd) = 0 := by
    have hle := hΦF_lip.lipschitzOnWith.hausdorffMeasure_image_le (Nat.cast_nonneg d) (s := N_nd)
    rw [hH_nd, mul_zero] at hle
    exact le_bot_iff.1 hle
  have hvol_img_nd : (volume : Measure F) (Φ_F '' N_nd) = 0 :=
    hvol_eq_zero_of_H (Φ_F '' N_nd) hH_img_nd
  have hvol_img_sg : (volume : Measure F) (Φ_F '' N_sg) = 0 :=
    hvol_eq_zero_of_H (Φ_F '' N_sg) hΦF_lip.hausdorffMeasure_image_singular_eq_zero
  have hvol_bad : (volume : Measure F) Bad_F = 0 :=
    measure_union_null hvol_img_nd hvol_img_sg
  let eA : E ≃ₜ+ F := e.toContinuousLinearEquiv.toContinuousAddEquiv
  let eM : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have href_map : (ref.map eA) Bad_F = 0 := by
    have hiff := Measure.addHaar_apply_le_addHaar_apply_iff (ref.map eA) (volume : Measure F)
      (s := Bad_F) (t := ∅)
    rw [measure_empty, hvol_bad, measure_empty, le_zero_iff, le_zero_iff] at hiff
    exact hiff.2 rfl
  have href_bad : ref (e.symm '' Bad_F) = 0 := by
    have hpre : eM ⁻¹' Bad_F = e.symm '' Bad_F := by
      ext z
      refine ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      simpa [eM] using hw
    have hmap_eq : (ref.map eM) Bad_F = 0 := href_map
    rwa [MeasurableEquiv.map_apply, hpre] at hmap_eq
  have hP0_bad : P₀ (e.symm '' Bad_F) = 0 := hP₀.absolutelyContinuous href_bad
  have hae_good : ∀ᵐ zhat ∂P₀, zhat ∉ e.symm '' Bad_F := by
    have hcompl : { zhat : E | ¬ zhat ∉ e.symm '' Bad_F } = e.symm '' Bad_F := by
      ext z; simp
    rw [ae_iff, hcompl]
    exact hP0_bad
  filter_upwards [hae_good] with zhat hzhat_good
  have hw0_not_bad : e zhat ∉ Bad_F := fun hmem ↦
    hzhat_good ⟨e zhat, hmem, e.symm_apply_apply zhat⟩
  let M : Set E := stationarySet f_loss lam zhat
  have hisol : ∀ z ∈ M, ∃ δ > (0 : ℝ), M ∩ Metric.ball z δ ⊆ {z} := by
    intro z hzM
    have hΦz : Φ z = zhat := (hstat_iff zhat z).1 hzM
    have hΦFz : Φ_F (e z) = e zhat := by
      dsimp [Φ_F]
      rw [e.symm_apply_apply, hΦz]
    have hmd : MetricDifferentiableAt Φ_F (e z) := by
      by_contra hnot
      exact hw0_not_bad (Or.inl ⟨e z, hnot, hΦFz⟩)
    have hposdef : ∀ v : F, metricDeriv Φ_F (e z) v = 0 → v = 0 := by
      intro v hv0
      by_contra hv_ne
      exact hw0_not_bad (Or.inr ⟨e z, ⟨hmd, v, hv_ne, hv0⟩, hΦFz⟩)
    obtain ⟨c, _, hc, _, hlow⟩ :=
      Seminorm.exists_pos_mul_norm_le (metricDeriv Φ_F (e z)) hposdef
    obtain ⟨δ, hδ, hmd_bound⟩ :=
      hasMetricDerivAt_iff.1 hmd.hasMetricDerivAt (c / 2) (half_pos hc)
    refine ⟨δ, hδ, fun z' ⟨hz'M, hz'_ball⟩ ↦ ?_⟩
    have hΦFz' : Φ_F (e z') = e zhat := by
      dsimp [Φ_F]
      rw [e.symm_apply_apply, (hstat_iff zhat z').1 hz'M]
    have hnorm_lt : ‖e z' - e z‖ < δ := by
      rw [← map_sub, e.norm_map]
      exact mem_ball_iff_norm.1 hz'_ball
    have hself_lt : ‖e z - e z‖ < δ := by simpa [sub_self] using hδ
    have hest := hmd_bound hnorm_lt hself_lt
    rw [hΦFz', hΦFz, dist_self, zero_sub, abs_neg, sub_self, norm_zero, add_zero,
      abs_of_nonneg (apply_nonneg _ _)] at hest
    have hcz : c * ‖e z' - e z‖ ≤ (c / 2) * ‖e z' - e z‖ :=
      (hlow (e z' - e z)).1.trans hest
    have hnorm0 : ‖e z' - e z‖ = 0 := by nlinarith [norm_nonneg (e z' - e z)]
    exact Set.mem_singleton_iff.2 (e.injective (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)))
  choose δ hδ_pos hδ_sub using hisol
  have hM_closed : IsClosed M :=
    isClosed_eq (hasLipschitzGrad_perSampleObj hf_smooth hf_diff hlam.le zhat).continuous_grad
      continuous_const
  have hM_compact : IsCompact M :=
    (isCompact_closedBall zhat ((L_z : ℝ) / (2 * lam))).of_isClosed_subset hM_closed
      (stationarySet_subset_closedBall hf_lip hf_diff hlam zhat)
  have hcover : M ⊆ ⋃ z : M, Metric.ball z.1 (δ z.1 z.2) := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos z hz)⟩
  obtain ⟨s, hs⟩ := hM_compact.elim_finite_subcover
    (fun z : M ↦ Metric.ball z.1 (δ z.1 z.2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hsub_fin : M ⊆ (s.image fun z : M ↦ z.1 : Finset E) := by
    intro y hyM
    obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.1 (hs hyM)
    have hy_eq : y = z.1 := Set.mem_singleton_iff.1 (hδ_sub z.1 z.2 ⟨hyM, hyz⟩)
    subst hy_eq
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hzs)
  exact (Finset.finite_toSet _).subset hsub_fin

end GenericFiniteness

/-! ### 2. Trapping Convergence of Ascent When the Stationary Set Is Finite -/

section FiniteStationaryConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ascentIter_mem_closedBall_generic {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) {lam η : ℝ} (hlam : 0 < lam) (zhat z₀ : E)
    (hmono : Monotone (fun t : ℕ ↦ perSampleObj f_loss lam zhat
      (ascentIter f_loss lam η zhat t z₀))) :
    ∃ R₀ : ℝ, ∀ t : ℕ, ascentIter f_loss lam η zhat t z₀ ∈ Metric.closedBall zhat R₀ := by
  let F := perSampleObj f_loss lam zhat
  let z := fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀
  refine ⟨(L_z : ℝ) / (2 * lam) +
    Real.sqrt ((max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam)) / lam), fun t ↦ ?_⟩
  have hge0 : F z₀ ≤ F (z t) := hmono (Nat.zero_le t)
  have hlip : f_loss (z t) - f_loss zhat ≤ (L_z : ℝ) * ‖z t - zhat‖ := by
    have hd := hf_lip.dist_le_mul (z t) zhat
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hsq : lam * (‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)) ^ 2 ≤
      max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam) := by
    have h1 : lam * ‖z t - zhat‖ ^ 2 - (L_z : ℝ) * ‖z t - zhat‖ ≤ f_loss zhat - F z₀ := by
      dsimp only [F] at hge0 ⊢
      rw [perSampleObj_def, perSampleObj_def] at hge0
      rw [perSampleObj_def]
      linarith
    have h2 : lam * (‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)) ^ 2 =
        lam * ‖z t - zhat‖ ^ 2 - (L_z : ℝ) * ‖z t - zhat‖ + (L_z : ℝ) ^ 2 / (4 * lam) := by
      field_simp [hlam.ne']; ring
    linarith [le_max_left (f_loss zhat - F z₀) 0]
  have habs : |‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)| ≤
      Real.sqrt ((max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam)) / lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hlam).2 hsq)
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [(abs_le.1 habs).2]

private lemma ascentIter_step_tendsto_zero {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η c_star : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat z₀ : E}
    (hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z₀))
      atTop (𝓝 c_star)) :
    Tendsto
      (fun t : ℕ ↦ dist (ascentIter f_loss lam η zhat (t + 1) z₀)
        (ascentIter f_loss lam η zhat t z₀))
      atTop (𝓝 0) := by
  let F := perSampleObj f_loss lam zhat
  let z := fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀
  have hL_pos : 0 < (L_zz : ℝ) + 2 * lam := by
    by_contra hle
    push Not at hle
    have hL0 : (L_zz : ℝ) + 2 * lam = 0 := le_antisymm hle (by positivity)
    rw [hL0, div_zero] at hη_lt
    linarith
  have hmul : η * ((L_zz : ℝ) + 2 * lam) < 2 := (lt_div_iff₀ hL_pos).1 hη_lt
  have hα_pos : 0 < 1 / η - ((L_zz : ℝ) + 2 * lam) / 2 := by
    rw [sub_pos, div_lt_div_iff₀ two_pos hη_pos]
    linarith
  have hdiff_lim : Tendsto (fun t ↦ F (z (t + 1)) - F (z t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (hF_lim.comp (tendsto_add_atTop_nat 1)).sub hF_lim
  have hstep_sq : Tendsto (fun t ↦ ‖z (t + 1) - z t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hdiff_lim.div_const (1 / η - ((L_zz : ℝ) + 2 * lam) / 2))
      (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    exact (le_div_iff₀' hα_pos).2
      (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam hη_pos zhat (z t)).1
  have hlim_z : Tendsto (fun t ↦ ‖z (t + 1) - z t‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hstep_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Function.comp_def] using h
  simpa [z, dist_eq_norm] using hlim_z

private lemma ascentIter_cluster_stationary_generic {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η c_star : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat z₀ zBar : E}
    (hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z₀))
      atTop (𝓝 c_star))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun n : ℕ ↦ ascentIter f_loss lam η zhat (φ n) z₀) atTop (𝓝 zBar)) :
    zBar ∈ stationarySet f_loss lam zhat := by
  let F := perSampleObj f_loss lam zhat
  let z := fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀
  have hlim_z := ascentIter_step_tendsto_zero hf_smooth hf_diff hlam hη_pos hη_lt hF_lim
  have hgrad_norm : Tendsto (fun t ↦ ‖gradient F (z t)‖) atTop (𝓝 0) := by
    have heq : (fun t ↦ ‖gradient F (z t)‖) = fun t ↦ η⁻¹ * ‖z (t + 1) - z t‖ := by
      ext t
      have hstep : z (t + 1) - z t = η • gradient F (z t) := by
        dsimp only [z, F]
        rw [ascentIter_succ, ascentStep_def, add_sub_cancel_left]
      rw [hstep, norm_smul, Real.norm_of_nonneg hη_pos.le, inv_mul_cancel_left₀ hη_pos.ne']
    rw [heq]
    have hlim_norm : Tendsto (fun t ↦ ‖z (t + 1) - z t‖) atTop (𝓝 0) := by
      simpa [z, dist_eq_norm] using hlim_z
    simpa [mul_zero] using hlim_norm.const_mul η⁻¹
  have hgrad_cont : Continuous (gradient F) :=
    (hasLipschitzGrad_perSampleObj hf_smooth hf_diff hlam zhat).continuous_grad
  have hnorm_lim : Tendsto (fun n ↦ ‖gradient F (z (φ n))‖) atTop (𝓝 ‖gradient F zBar‖) :=
    (continuous_norm.tendsto _).comp (hgrad_cont.continuousAt.tendsto.comp hφ_lim)
  exact mem_stationarySet_iff.2 (norm_eq_zero.1
    (tendsto_nhds_unique hnorm_lim (hgrad_norm.comp hφ_mono.tendsto_atTop)))

/-- When `stationarySet f_loss lam zhat` is finite, gradient ascent iterates
`ascentIter f_loss lam η zhat t z₀` converge to a stationary point in `stationarySet` without
requiring real analyticity of `f_loss`. -/
theorem ascentIter_tendsto_stationarySet_of_finite {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : E}
    (hM_fin : (stationarySet f_loss lam zhat).Finite) (z₀ : E) :
    ∃ z_star ∈ stationarySet f_loss lam zhat,
      Tendsto (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀) atTop (𝓝 z_star) := by
  classical
  let F : E → ℝ := perSampleObj f_loss lam zhat
  let z : ℕ → E := fun t ↦ ascentIter f_loss lam η zhat t z₀
  have hmono : Monotone (F ∘ z) :=
    perSampleObj_ascentIter_monotone hf_smooth hf_diff hlam.le hη_pos hη_lt.le zhat z₀
  have hbdd_top : BddAbove (Set.range (F ∘ z)) :=
    ⟨f_loss zhat + (L_z : ℝ) ^ 2 / (4 * lam), by
      rintro _ ⟨t, rfl⟩
      exact droDualObjective_le_quadratic_bound hf_lip hlam zhat (z t)⟩
  let c_star : ℝ := ⨆ t : ℕ, F (z t)
  have hF_lim : Tendsto (F ∘ z) atTop (𝓝 c_star) := tendsto_atTop_ciSup hmono hbdd_top
  obtain ⟨R₀, hz_ball⟩ := ascentIter_mem_closedBall_generic hf_lip hlam zhat z₀ hmono
  have hstep_zero := ascentIter_step_tendsto_zero hf_smooth hf_diff hlam.le hη_pos hη_lt hF_lim
  let S : Finset E := hM_fin.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := nonempty_stationarySet hf_lip hlam zhat
    exact ⟨s₀, hM_fin.mem_toFinset.2 hs₀⟩
  have hev_near : ∀ r > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∃ s ∈ S, dist (z t) s < r := by
    intro r hr
    by_contra hnot
    rw [not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_out⟩ := extraction_of_frequently_atTop hnot
    obtain ⟨zBar, _, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_closedBall zhat R₀).tendsto_subseq (fun n ↦ hz_ball (φ n))
    have hzBar_stat : zBar ∈ stationarySet f_loss lam zhat :=
      ascentIter_cluster_stationary_generic hf_smooth hf_diff hlam.le hη_pos hη_lt hF_lim
        (hφ_mono.comp hψ_mono) hψ_lim
    have hzBar_S : zBar ∈ S := hM_fin.mem_toFinset.2 hzBar_stat
    have hge_r : ∀ n : ℕ, r ≤ dist (z (φ (ψ n))) zBar := fun n ↦ by
      by_contra hlt
      exact hφ_out (ψ n) ⟨zBar, hzBar_S, not_le.1 hlt⟩
    have hlim0 : Tendsto (fun n : ℕ ↦ dist (z (φ (ψ n))) zBar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hψ_lim
    have hr0 : r ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall hge_r)
    linarith
  let P : Finset (E × E) := (S ×ˢ S).filter (fun p : E × E ↦ p.1 ≠ p.2)
  by_cases hP : P.Nonempty
  · let d_min : ℝ := P.inf' hP (fun p : E × E ↦ dist p.1 p.2)
    have hd_pos : 0 < d_min :=
      (Finset.lt_inf'_iff hP).2 fun p hp ↦ dist_pos.2 (Finset.mem_filter.1 hp).2
    let r : ℝ := d_min / 3
    have hr : 0 < r := by positivity
    have hd_sep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 3 * r ≤ dist s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂ hne
      have hmem : (s₁, s₂) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs₁, hs₂⟩, hne⟩
      have hle : d_min ≤ dist s₁ s₂ := Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmem
      dsimp [r] at hle ⊢
      linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hev_near r hr)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.1
      (hstep_zero.eventually (Iio_mem_nhds hr))
    let T : ℕ := max T₁ T₂
    obtain ⟨s₀, hs₀, hTs₀⟩ := hT₁ T (le_max_left _ _)
    have htrap : ∀ k : ℕ, dist (z (T + k)) s₀ < r := fun k ↦ by
      induction k with
      | zero => simpa using hTs₀
      | succ k ih =>
        obtain ⟨s', hs', hs'_dist⟩ := hT₁ (T + k + 1) (by omega)
        have hstep_k : dist (z (T + k + 1)) (z (T + k)) < r :=
          hT₂ (T + k) (by omega)
        have hs'_eq : s' = s₀ := by
          by_contra hne
          have hsep := hd_sep s₀ hs₀ s' hs' (Ne.symm hne)
          have htri : dist s₀ s' ≤ dist s₀ (z (T + k)) + dist (z (T + k)) (z (T + k + 1)) +
              dist (z (T + k + 1)) s' :=
            (dist_triangle _ _ _).trans
              (add_le_add_left (dist_triangle _ _ _) _)
          rw [dist_comm s₀ (z (T + k)), dist_comm (z (T + k)) (z (T + k + 1))] at htri
          linarith
        simpa [Nat.add_assoc, hs'_eq] using hs'_dist
    refine ⟨s₀, hM_fin.mem_toFinset.1 hs₀, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let r' : ℝ := min ε r
    have hr' : 0 < r' := lt_min hε hr
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (hev_near r' hr')
    refine ⟨max T T', fun t ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((le_max_left T T').trans ht)
    have hdist_r : dist (z t) s₀ < r := by rw [hk]; exact htrap k
    obtain ⟨s', hs', hs'_dist⟩ := hT' t ((le_max_right T T').trans ht)
    have hs'_eq : s' = s₀ := by
      by_contra hne
      have hsep := hd_sep s₀ hs₀ s' hs' (Ne.symm hne)
      have htri : dist s₀ s' ≤ dist s₀ (z t) + dist (z t) s' := dist_triangle _ _ _
      rw [dist_comm s₀ (z t)] at htri
      have hr'_le : r' ≤ r := min_le_right _ _
      linarith
    rw [hs'_eq] at hs'_dist
    exact hs'_dist.trans_le (min_le_left _ _)
  · obtain ⟨s₀, hs₀⟩ := hS_ne
    have huniq : ∀ s ∈ S, s = s₀ := fun s hs ↦ by
      by_contra hne
      exact hP ⟨(s, s₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hs₀⟩, hne⟩⟩
    refine ⟨s₀, hM_fin.mem_toFinset.1 hs₀, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (hev_near ε hε)
    refine ⟨T', fun t ht ↦ ?_⟩
    obtain ⟨s, hs, hdist⟩ := hT' t ht
    rwa [huniq s hs] at hdist

/-- `ascentLimit` lands in `stationarySet` whenever `stationarySet f_loss lam zhat` is finite. -/
theorem ascentLimit_mem_stationarySet_of_finite {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : E}
    (hM_fin : (stationarySet f_loss lam zhat).Finite) (z₀ : E) :
    ascentLimit f_loss lam η zhat z₀ ∈ stationarySet f_loss lam zhat := by
  obtain ⟨z_star, hz_stat, hlim⟩ :=
    ascentIter_tendsto_stationarySet_of_finite hf_lip hf_smooth hf_diff hlam hη_pos hη_lt hM_fin z₀
  rw [ascentLimit_def, hlim.limUnder_eq]
  exact hz_stat

/-- Convergence of `ascentIter` to `ascentLimit` whenever `stationarySet f_loss lam zhat` is
finite. -/
theorem ascentIter_tendsto_ascentLimit_of_finite {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : E}
    (hM_fin : (stationarySet f_loss lam zhat).Finite) (z₀ : E) :
    Tendsto (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀) atTop
      (𝓝 (ascentLimit f_loss lam η zhat z₀)) := by
  obtain ⟨z_star, _, hlim⟩ :=
    ascentIter_tendsto_stationarySet_of_finite hf_lip hf_smooth hf_diff hlam hη_pos hη_lt hM_fin z₀
  rwa [ascentLimit_def, hlim.limUnder_eq]

/-- Monotonicity of `ascentLimit` along `perSampleObj` whenever `stationarySet f_loss lam zhat`
is finite. -/
theorem perSampleObj_le_ascentLimit_of_finite {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : E}
    (hM_fin : (stationarySet f_loss lam zhat).Finite) (z : E) :
    perSampleObj f_loss lam zhat z ≤
      perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z) := by
  have hF_cont : Continuous (perSampleObj f_loss lam zhat) :=
    hf_diff.continuous.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hlim := ascentIter_tendsto_ascentLimit_of_finite hf_lip hf_smooth hf_diff hlam hη_pos
    hη_lt hM_fin z
  have hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z))
      atTop (𝓝 (perSampleObj f_loss lam zhat (ascentLimit f_loss lam η zhat z))) :=
    hF_cont.continuousAt.tendsto.comp hlim
  exact ge_of_tendsto hF_lim (Eventually.of_forall fun t ↦
    perSampleObj_le_ascentIter hf_smooth hf_diff hlam.le hη_pos hη_lt.le t zhat z)

/-- Coordinatewise monotonicity of `jointAscentLimit` when each coordinate stationary set is
finite. -/
theorem perSampleObj_le_jointAscentLimit_of_finite {B : ℕ} {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : Fin B → E}
    (hfin : ∀ i : Fin B, (stationarySet f_loss lam (zhat i)).Finite) (z : Fin B → E) (i : Fin B) :
    perSampleObj f_loss lam (zhat i) (z i) ≤
      perSampleObj f_loss lam (zhat i) (jointAscentLimit f_loss lam η zhat z i) :=
  perSampleObj_le_ascentLimit_of_finite hf_lip hf_smooth hf_diff hlam hη_pos hη_lt (hfin i) (z i)

/-- Every coordinate of `reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat R)`
dominates `perSampleObj f_loss lam (zhat i) (zhat j)` whenever each coordinate stationary set is
finite. -/
theorem perSampleObj_le_reassignmentOp_exactMpaIter_of_finite {B : ℕ} {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat : Fin B → E}
    (hfin : ∀ i : Fin B, (stationarySet f_loss lam (zhat i)).Finite) (R : ℕ) (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (zhat j) ≤
      perSampleObj f_loss lam (zhat i)
        (reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat R) i) := by
  have hiter : ∀ r : ℕ, 1 ≤ r →
      perSampleObj f_loss lam (zhat i) (zhat j) ≤
        perSampleObj f_loss lam (zhat i) (exactMpaIter f_loss lam η zhat r i) := fun r hr ↦ by
    induction r, hr using Nat.le_induction with
    | base =>
      exact (perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat i j).trans
        (perSampleObj_le_jointAscentLimit_of_finite hf_lip hf_smooth hf_diff hlam hη_pos hη_lt
          hfin _ i)
    | succ r _ ih =>
      have h1 := perSampleObj_le_reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r) i
      have h2 := perSampleObj_le_jointAscentLimit_of_finite hf_lip hf_smooth hf_diff hlam hη_pos
        hη_lt hfin (reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat r)) i
      exact ih.trans (h1.trans h2)
  cases R with
  | zero =>
    rw [exactMpaIter_zero]
    exact perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat i j
  | succ r =>
    exact (hiter (r + 1) (Nat.le_add_left 1 r)).trans
      (perSampleObj_le_reassignmentOp f_loss lam zhat _ i)

/-- Under Assumptions 1 and 3 (`IsGradientLipschitz` and `HasPositiveDensity`) plus
differentiability and `LipschitzWith`, `reassignmentOp f_loss lam Z (exactMpaIter f_loss lam η Z R)`
dominates every empirical sample `Z j` for `P₀^B`-almost every batch `Z`. -/
theorem ae_perSampleObj_le_reassignmentOp_exactMpaIter [MeasurableSpace E] [BorelSpace E] {B : ℕ}
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin B ↦ P₀), ∀ i j : Fin B,
      perSampleObj f_loss lam (Z i) (Z j) ≤
        perSampleObj f_loss lam (Z i)
          (reassignmentOp f_loss lam Z (exactMpaIter f_loss lam η Z R) i) := by
  let _ : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
  have hnull_sing : P₀ { zhat : E | ¬ (stationarySet f_loss lam zhat).Finite } = 0 :=
    ae_iff.1 (ae_finite_stationarySet hf_lip hf_smooth hf_diff hlam hP₀)
  obtain ⟨M, hsub, hM_meas, hM0⟩ := exists_measurable_superset_of_null hnull_sing
  have hnull_pi : P₀B (⋃ i : Fin B, (Function.eval i) ⁻¹' M) = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ P₀) i
    rw [hmp.measure_preimage hM_meas.nullMeasurableSet, hM0]
  have hae_fin : ∀ᵐ Z ∂P₀B, ∀ i : Fin B, (stationarySet f_loss lam (Z i)).Finite := by
    rw [ae_iff]
    refine measure_mono_null (fun Z hZ ↦ ?_) hnull_pi
    simp only [Set.mem_ofPred_eq, not_forall] at hZ
    obtain ⟨i, hi⟩ := hZ
    exact Set.mem_iUnion.2 ⟨i, hsub hi⟩
  filter_upwards [hae_fin] with Z hfin i j
  exact perSampleObj_le_reassignmentOp_exactMpaIter_of_finite hf_lip hf_smooth hf_diff hlam
    hη_pos hη_lt hfin R i j

end FiniteStationaryConvergence

end Papers.arxiv_2609_31363

end
