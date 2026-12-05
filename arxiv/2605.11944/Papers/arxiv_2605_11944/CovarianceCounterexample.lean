module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.DiscreteScheme

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to the Unnormalized Discrete Covariance Update

This module formalizes in Lean with standard Lean axioms a genuine intended-domain counterexample
on `closedUnitBall d` (`0 < d`) showing that the unnormalized discrete covariance update formula in
Equation `\eqref{eq:cov_update_app}` of `arXiv:2605.11944` (Appendix Q.2) fails whenever the
conditional weight expectation `𝔼[w | I_s = z]` is not equal to `1` and `Cov[w, İ_s | I_s = z] ≠ 0`,
whereas the normalized update `(condExpBridge π p_s w z)⁻¹ • condCovBridge π p_s w (v_s z) z` holds.

## Main declarations

- `Papers.«arxiv-2605.11944».covCounterexampleMarginal`,
  `Papers.«arxiv-2605.11944».covCounterexampleMeasure`,
  `Papers.«arxiv-2605.11944».covCounterexampleWeight`.
- `Papers.«arxiv-2605.11944».unnormalized_cov_update_counterexample`.

## Source correspondence

- `appendix.tex`: Appendix Q.2 (`\eqref{eq:cov_update_app}`).

## Formalization notes

- `appendix.tex`, Appendix Q.2, equation `\eqref{eq:cov_update_app}`:
  the population-level first-order optimality condition for weighted CFM requires dividing the
  conditional covariance term by `𝔼[w_k | I_s = z]` (`weightedBridgeField_eq_add_inv_smul_condCov`);
  omitting this normalization factor yields a strictly different vector field unless
  `Cov[w_k, İ_s | I_s = z] = 0` or `𝔼[w_k | I_s = z] = 1` (see `Papers/arxiv-2605.11944/README.md`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private abbrev covAxisVec {d : ℕ} (hd : 0 < d) : Euclid d :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_covAxisVec {d : ℕ} (hd : 0 < d) : ‖covAxisVec hd‖ = 1 := by
  simp [covAxisVec, EuclideanSpace.single, PiLp.norm_single]

private lemma half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Uniform probability measure on `closedUnitBall d`. -/
def covCounterexampleMarginal (d : ℕ) : Measure (Euclid d) :=
  (ENNReal.ofReal ((closedUnitBall d).vol.real Set.univ))⁻¹ • (closedUnitBall d).vol

/-- Unfolding identity for `covCounterexampleMarginal`. -/
theorem covCounterexampleMarginal_def (d : ℕ) :
    covCounterexampleMarginal d =
      (ENNReal.ofReal ((closedUnitBall d).vol.real Set.univ))⁻¹ • (closedUnitBall d).vol := by
  rfl

/-- Uniform product probability measure on
`(closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier`. -/
def covCounterexampleMeasure (d : ℕ) : Measure (Euclid d × Euclid d) :=
  (covCounterexampleMarginal d).prod (covCounterexampleMarginal d)

/-- Unfolding identity for `covCounterexampleMeasure`. -/
theorem covCounterexampleMeasure_def (d : ℕ) :
    covCounterexampleMeasure d =
      (covCounterexampleMarginal d).prod (covCounterexampleMarginal d) := by rfl

/-- `covCounterexampleMarginal d` is a probability measure for every dimension `d`. -/
instance instIsProbabilityMeasureCovMarginal (d : ℕ) :
    IsProbabilityMeasure (covCounterexampleMarginal d) := by
  refine ⟨?_⟩
  have hpos : 0 < (closedUnitBall d).vol.real Set.univ := (closedUnitBall d).vol_univ_pos
  have hlt : (closedUnitBall d).vol Set.univ < ⊤ := measure_lt_top (closedUnitBall d).vol Set.univ
  have hne0 : (closedUnitBall d).vol Set.univ ≠ 0 :=
    fun h0 ↦ by simp [Measure.real, h0] at hpos
  rw [covCounterexampleMarginal_def, smul_apply, smul_eq_mul]
  change (ENNReal.ofReal ((closedUnitBall d).vol Set.univ).toReal)⁻¹ *
      (closedUnitBall d).vol Set.univ = 1
  rw [ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.inv_mul_cancel hne0 hlt.ne

/-- `covCounterexampleMeasure d` is a probability measure for every dimension `d`. -/
instance instIsProbabilityMeasureCovMeasure (d : ℕ) :
    IsProbabilityMeasure (covCounterexampleMeasure d) := by
  rw [covCounterexampleMeasure_def]
  infer_instance

/-- Gibbs tilting weight `w(x, y) = exp(2 + ⟪y - x, e₀⟫)` for the discrete covariance-update
counterexample, realized with `δ = 1`, `a(x) = 1 - ⟪x, e₀⟫`, and `b(y) = 1 + ⟪y, e₀⟫`. -/
def covCounterexampleWeight {d : ℕ} (hd : 0 < d) (xy : Euclid d × Euclid d) : ℝ :=
  Real.exp (2 + ⟪xy.2 - xy.1, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫_ℝ)

/-- Unfolding identity for `covCounterexampleWeight`. -/
theorem covCounterexampleWeight_def {d : ℕ} (hd : 0 < d) (xy : Euclid d × Euclid d) :
    covCounterexampleWeight hd xy =
      Real.exp (2 + ⟪xy.2 - xy.1, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫_ℝ) := by rfl

private lemma covCounterexampleMarginal_compl_eq_zero (d : ℕ) :
    covCounterexampleMarginal d (closedUnitBall d).carrierᶜ = 0 := by
  rw [covCounterexampleMarginal_def, smul_apply, smul_eq_mul,
    CompactStateSpace.vol_def, Measure.restrict_apply (closedUnitBall d).measurableSet.compl,
    compl_inter_self, measure_empty, mul_zero]

private lemma covCounterexampleMeasure_compl_eq_zero (d : ℕ) :
    covCounterexampleMeasure d ((closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier)ᶜ = 0 := by
  have hsub : ((closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier)ᶜ =
      ((closedUnitBall d).carrierᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ (closedUnitBall d).carrierᶜ) := by
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and]
    tauto
  rw [covCounterexampleMeasure_def, hsub]
  refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
  rw [Measure.prod_prod, Measure.prod_prod, covCounterexampleMarginal_compl_eq_zero d,
    zero_mul, mul_zero, add_zero]

private lemma gaussianBridgeDensity_half_zero_swap (d : ℕ) (xy : Euclid d × Euclid d) :
    gaussianBridgeDensity d 1 (1 / 2) 0 xy.swap = gaussianBridgeDensity d 1 (1 / 2) 0 xy := by
  simp only [gaussianBridgeDensity_apply, Prod.fst_swap, Prod.snd_swap, zero_sub, norm_neg]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have heq : (1 / 2 : ℝ) • xy.2 + (1 / 2 : ℝ) • xy.1 = (1 / 2 : ℝ) • xy.1 + (1 / 2 : ℝ) • xy.2 :=
    add_comm _ _
  rw [h1, heq]

private lemma bridgeCondVel_half_zero (d : ℕ) (xy : Euclid d × Euclid d) :
    bridgeCondVel (1 / 2) (0 : Euclid d) xy = xy.2 - xy.1 := by
  rw [bridgeCondVel_apply]
  have h0 : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num
  rw [h0, zero_div, zero_smul, add_zero]

private lemma integrable_covWeight {d : ℕ} (f : Euclid d × Euclid d → ℝ)
    (hf_cont : Continuous f) :
    Integrable f (covCounterexampleMeasure d) := by
  obtain ⟨M, hM⟩ := ((closedUnitBall d).isCompact.prod
    (closedUnitBall d).isCompact).exists_bound_of_continuousOn hf_cont.continuousOn
  refine Integrable.of_bound hf_cont.aestronglyMeasurable M ?_
  filter_upwards [ae_iff.mpr (covCounterexampleMeasure_compl_eq_zero d)] with xy hxy
  exact hM xy hxy

private lemma covCounterexampleMeasure_open_ball_pos (d : ℕ) {z₀ : Euclid d × Euclid d}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.ball z₀ r ⊆
      (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier) :
    0 < covCounterexampleMeasure d (Metric.ball z₀ r) := by
  set V := (closedUnitBall d).vol.real Set.univ
  have hV_pos : 0 < V := (closedUnitBall d).vol_univ_pos
  have hV_lt : (closedUnitBall d).vol Set.univ < ⊤ :=
    measure_lt_top (closedUnitBall d).vol Set.univ
  have hvol_eq : (covCounterexampleMarginal d).prod (covCounterexampleMarginal d) =
      ((ENNReal.ofReal V)⁻¹ * (ENNReal.ofReal V)⁻¹) •
        (volume.restrict (closedUnitBall d).carrier).prod
          (volume.restrict (closedUnitBall d).carrier) := by
    rw [covCounterexampleMarginal_def, CompactStateSpace.vol_def,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl
  rw [covCounterexampleMeasure_def, hvol_eq, smul_apply, smul_eq_mul,
    Measure.prod_restrict, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hsub, ← Measure.volume_eq_prod]
  have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball z₀ r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
  exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ne' hvol_pos.ne'

private lemma integral_covMeasure_strict_pos_of_nonneg (d : ℕ) {f : Euclid d × Euclid d → ℝ}
    (hf_cont : Continuous f)
    (hf_nn : ∀ xy ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier, 0 ≤ f xy)
    {z₀ : Euclid d × Euclid d} (hz₀ : z₀ ∈ interior ((closedUnitBall d).carrier ×ˢ
      (closedUnitBall d).carrier)) (hf_pos : 0 < f z₀) :
    0 < ∫ xy, f xy ∂covCounterexampleMeasure d := by
  have hint := integrable_covWeight f hf_cont
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := z₀))
    (f z₀ / 2) (half_pos hf_pos)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub : Metric.ball z₀ δ ⊆ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hball₁.trans interior_subset)
  have hm_pos : 0 < (covCounterexampleMeasure d).real (Metric.ball z₀ δ) := by
    refine ENNReal.toReal_pos (covCounterexampleMeasure_open_ball_pos d hδ hsub).ne' ?_
    exact measure_ne_top (covCounterexampleMeasure d) _
  have hmono : ∫ xy in Metric.ball z₀ δ, f xy ∂covCounterexampleMeasure d ≤
      ∫ xy, f xy ∂covCounterexampleMeasure d := by
    refine setIntegral_le_integral hint ?_
    filter_upwards [ae_iff.mpr (covCounterexampleMeasure_compl_eq_zero d)] with xy hxy
    exact hf_nn xy hxy
  have hlow : (f z₀ / 2) * (covCounterexampleMeasure d).real (Metric.ball z₀ δ) ≤
      ∫ xy in Metric.ball z₀ δ, f xy ∂covCounterexampleMeasure d := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
      Metric.isOpen_ball.measurableSet fun xy hxy ↦ ?_
    have hd := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hxy)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  exact lt_of_lt_of_le (mul_pos (half_pos hf_pos) hm_pos) (hlow.trans hmono)

/-- **Counterexample to the unnormalized discrete covariance update** (`appendix.tex`, Appendix Q.2,
`\eqref{eq:cov_update_app}`): on `closedUnitBall d` (`0 < d`) with uniform product coupling
`covCounterexampleMeasure d`, Gibbs weight `w(x, y) = exp(2 + ⟪y - x, e₀⟫)` (`δ = 1`), `σ = 1`,
`s = 1 / 2`, and `z = 0`:
- `unweightedBridgeField π v p 0 = 0`,
- `1 < condExpBridge π p w 0`,
- `0 < ⟪condCovBridge π p w (v 0) 0, e₀⟫_ℝ` (so `condCovBridge π p w (v 0) 0 ≠ 0`),
- the normalized update holds, whereas the unnormalized update fails strictly. -/
theorem unnormalized_cov_update_counterexample {d : ℕ} (hd : 0 < d) :
    let π := covCounterexampleMeasure d
    let w := covCounterexampleWeight hd
    let p := gaussianBridgeDensity d 1 (1 / 2)
    let v := bridgeCondVel (1 / 2)
    unweightedBridgeField π v p 0 = 0 ∧
      bridgeDen π (fun _ ↦ 1) p 0 ≠ 0 ∧ bridgeDen π w p 0 ≠ 0 ∧
      1 < condExpBridge π p w 0 ∧
      0 < ⟪condCovBridge π p w (v 0) 0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫_ℝ ∧
      weightedBridgeField π w v p 0 =
        unweightedBridgeField π v p 0 +
          (condExpBridge π p w 0)⁻¹ • condCovBridge π p w (v 0) 0 ∧
      weightedBridgeField π w v p 0 ≠
        unweightedBridgeField π v p 0 + condCovBridge π p w (v 0) 0 := by
  intro mu_prod w p v
  set π := mu_prod
  set e₀ : Euclid d := covAxisVec hd
  have he₀ : ‖e₀‖ = 1 := norm_covAxisVec hd
  have hcomp := covCounterexampleMeasure_compl_eq_zero d
  have hden_pos : 0 < bridgeDen π (fun _ ↦ 1) p 0 := by
    have hp_cont : Continuous fun xy : Euclid d × Euclid d ↦ (1 : ℝ) * p 0 xy :=
      continuous_const.mul ((continuous_gaussianBridgeDensity_spatial d 1 (1 / 2)).comp
        (continuous_const.prodMk continuous_id))
    refine integral_covMeasure_strict_pos_of_nonneg d hp_cont (fun xy _ ↦ ?_) (z₀ := (0, 0)) ?_ ?_
    · rw [one_mul]; exact (gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 xy).le
    · have h0 : (0 : Euclid d) ∈ interior (closedUnitBall d).carrier :=
        interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self zero_lt_one)
      rw [interior_prod_eq]; exact ⟨h0, h0⟩
    · rw [one_mul]; exact gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 (0, 0)
  have hden_ne : bridgeDen π (fun _ ↦ 1) p 0 ≠ 0 := hden_pos.ne'
  have hw_nn : ∀ xy ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier, 1 ≤ w xy := by
    intro xy hxy
    dsimp only [w, covCounterexampleWeight]
    refine Real.one_le_exp ?_
    have hnorm : ‖xy.2 - xy.1‖ ≤ 2 := by
      have h1 : ‖xy.1‖ ≤ 1 := by
        simpa only [dist_zero_right] using Metric.mem_closedBall.mp hxy.1
      have h2 : ‖xy.2‖ ≤ 1 := by
        simpa only [dist_zero_right] using Metric.mem_closedBall.mp hxy.2
      exact (norm_sub_le _ _).trans (by linarith)
    have habs : |⟪xy.2 - xy.1, e₀⟫_ℝ| ≤ 2 :=
      (abs_real_inner_le_norm _ _).trans (by rw [he₀, mul_one]; exact hnorm)
    linarith [(abs_le.mp habs).1]
  have hw_cont : Continuous w := by
    rw [show w = fun xy ↦ Real.exp (2 + ⟪xy.2 - xy.1, e₀⟫_ℝ) from
      funext fun xy ↦ covCounterexampleWeight_def hd xy]
    fun_prop
  have hp0_cont : Continuous fun xy : Euclid d × Euclid d ↦ p 0 xy :=
    (continuous_gaussianBridgeDensity_spatial d 1 (1 / 2)).comp
      (continuous_const.prodMk continuous_id)
  have hden_w_gt : bridgeDen π (fun _ ↦ 1) p 0 < bridgeDen π w p 0 := by
    have hp_int := integrable_covWeight (fun xy ↦ (1 : ℝ) * p 0 xy) (continuous_const.mul hp0_cont)
    have hwp_int := integrable_covWeight (fun xy ↦ w xy * p 0 xy) (hw_cont.mul hp0_cont)
    have hdiff_pos : 0 < ∫ xy, (w xy - 1) * p 0 xy ∂π := by
      refine integral_covMeasure_strict_pos_of_nonneg d
        ((hw_cont.sub continuous_const).mul hp0_cont)
        (fun xy hxy ↦ mul_nonneg (sub_nonneg.mpr (hw_nn xy hxy))
          (gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 xy).le) (z₀ := (0, 0)) ?_ ?_
      · have h0 : (0 : Euclid d) ∈ interior (closedUnitBall d).carrier :=
          interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
            (Metric.mem_ball_self zero_lt_one)
        rw [interior_prod_eq]; exact ⟨h0, h0⟩
      · have hw0 : w (0, 0) = Real.exp 2 := by simp [w, covCounterexampleWeight]
        have h1e2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
        exact mul_pos (by linarith) (gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 (0, 0))
    have hsub_eq : ∫ xy, (w xy - 1) * p 0 xy ∂π =
        bridgeDen π w p 0 - bridgeDen π (fun _ ↦ 1) p 0 := by
      have heq : (fun xy ↦ (w xy - 1) * p 0 xy) = fun xy ↦ w xy * p 0 xy - (1 : ℝ) * p 0 xy := by
        ext xy; ring
      rw [heq, integral_sub hwp_int hp_int]; rfl
    linarith
  have hden_w_pos : 0 < bridgeDen π w p 0 := hden_pos.trans hden_w_gt
  have hden_w_ne : bridgeDen π w p 0 ≠ 0 := hden_w_pos.ne'
  have hEw_gt : 1 < condExpBridge π p w 0 := by
    rw [condExpBridge_real_eq_div, one_lt_div hden_pos]; exact hden_w_gt
  have hunw_num : ∫ xy, p 0 xy • v 0 xy ∂π = 0 := by
    have hswap : ∫ xy, p 0 xy.swap • v 0 xy.swap ∂π = ∫ xy, p 0 xy • v 0 xy ∂π :=
      MeasureTheory.integral_prod_swap (fun xy ↦ p 0 xy • v 0 xy)
    have hanti : ∀ xy : Euclid d × Euclid d, p 0 xy.swap • v 0 xy.swap = -(p 0 xy • v 0 xy) :=
      fun xy ↦ by
        dsimp only [p, v]
        rw [gaussianBridgeDensity_half_zero_swap, bridgeCondVel_half_zero,
          bridgeCondVel_half_zero, Prod.fst_swap, Prod.snd_swap, ← neg_sub xy.2 xy.1, smul_neg]
    have heq_neg : ∫ xy, p 0 xy.swap • v 0 xy.swap ∂π = -(∫ xy, p 0 xy • v 0 xy ∂π) := by
      simp_rw [hanti]; exact integral_neg _
    have hself : ∫ xy, p 0 xy • v 0 xy ∂π = -(∫ xy, p 0 xy • v 0 xy ∂π) := hswap.symm.trans heq_neg
    have h2 : (2 : ℝ) • ∫ xy, p 0 xy • v 0 xy ∂π = 0 := by
      calc (2 : ℝ) • ∫ xy, p 0 xy • v 0 xy ∂π
          = (∫ xy, p 0 xy • v 0 xy ∂π) + ∫ xy, p 0 xy • v 0 xy ∂π := two_smul ℝ _
        _ = (∫ xy, p 0 xy • v 0 xy ∂π) + (-(∫ xy, p 0 xy • v 0 xy ∂π)) := by nth_rw 2 [hself]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hunw_zero : unweightedBridgeField π v p 0 = 0 := by
    rw [unweightedBridgeField_def, weightedBridgeField_def, bridgeNum_def]
    simp only [one_mul, hunw_num, smul_zero]
  have hcond_v_zero : condExpBridge π p (v 0) 0 = 0 := by
    rw [condExpBridge_eq_unweightedBridgeField, hunw_zero]
  have hcov_pos : 0 < ⟪condCovBridge π p w (v 0) 0, e₀⟫_ℝ := by
    rw [condCovBridge_def, hcond_v_zero, smul_zero, sub_zero, condExpBridge_def]
    have hv0_cont : Continuous fun xy : Euclid d × Euclid d ↦ v 0 xy :=
      (continuous_bridgeCondVel_spatial (1 / 2)).comp (continuous_const.prodMk continuous_id)
    have hnum_cont : Continuous fun xy : Euclid d × Euclid d ↦ p 0 xy • (w xy • v 0 xy) :=
      hp0_cont.smul (hw_cont.smul hv0_cont)
    have hnum_int : Integrable (fun xy : Euclid d × Euclid d ↦ p 0 xy • (w xy • v 0 xy)) π := by
      obtain ⟨M, hM⟩ := ((closedUnitBall d).isCompact.prod
        (closedUnitBall d).isCompact).exists_bound_of_continuousOn hnum_cont.continuousOn
      refine Integrable.of_bound hnum_cont.aestronglyMeasurable M ?_
      filter_upwards [ae_iff.mpr hcomp] with xy hxy
      exact hM xy hxy
    have hcomm := (innerSL ℝ e₀).integral_comp_comm hnum_int
    simp_rw [innerSL_apply_apply] at hcomm
    have hcomm_inner : ⟪∫ xy, p 0 xy • (w xy • v 0 xy) ∂π, e₀⟫_ℝ =
        ⟪e₀, ∫ xy, p 0 xy • (w xy • v 0 xy) ∂π⟫_ℝ := real_inner_comm _ _
    rw [real_inner_smul_left, hcomm_inner, ← hcomm]
    refine mul_pos (inv_pos.mpr hden_pos) ?_
    let f : Euclid d × Euclid d → ℝ := fun xy ↦ p 0 xy * w xy * ⟪xy.2 - xy.1, e₀⟫_ℝ
    have hf_eq : (fun xy : Euclid d × Euclid d ↦ ⟪e₀, p 0 xy • (w xy • v 0 xy)⟫_ℝ) = f := by
      ext xy; dsimp only [f, v]
      rw [bridgeCondVel_half_zero, inner_smul_right, inner_smul_right, real_inner_comm e₀]
      ring
    have hf_cont : Continuous f :=
      (hp0_cont.mul hw_cont).mul ((continuous_snd.sub continuous_fst).inner continuous_const)
    have hf_int := integrable_covWeight f hf_cont
    have hf_swap_int := integrable_covWeight (fun xy ↦ f xy.swap) (hf_cont.comp continuous_swap)
    have h2 : 2 * ∫ xy, f xy ∂π = ∫ xy, (f xy + f xy.swap) ∂π := by
      have hswap_eq : ∫ xy, f xy.swap ∂π = ∫ xy, f xy ∂π := MeasureTheory.integral_prod_swap f
      rw [integral_add hf_int hf_swap_int, hswap_eq, two_mul]
    have hsym_eq : ∀ xy : Euclid d × Euclid d, f xy + f xy.swap =
        p 0 xy * Real.exp 2 * (⟪xy.2 - xy.1, e₀⟫_ℝ *
          (Real.exp ⟪xy.2 - xy.1, e₀⟫_ℝ - Real.exp (-⟪xy.2 - xy.1, e₀⟫_ℝ))) := fun xy ↦ by
      set t := ⟪xy.2 - xy.1, e₀⟫_ℝ
      have hts : ⟪xy.swap.2 - xy.swap.1, e₀⟫_ℝ = -t := by
        dsimp only [t, Prod.fst_swap, Prod.snd_swap]; rw [← neg_sub xy.2 xy.1, inner_neg_left]
      dsimp only [f, p, w, covCounterexampleWeight]
      rw [gaussianBridgeDensity_half_zero_swap, hts, Real.exp_add 2 t, Real.exp_add 2 (-t)]
      ring
    have hsym_nn : ∀ xy : Euclid d × Euclid d, 0 ≤ f xy + f xy.swap := fun xy ↦ by
      rw [hsym_eq xy]
      set t := ⟪xy.2 - xy.1, e₀⟫_ℝ
      have hprod_nn : 0 ≤ t * (Real.exp t - Real.exp (-t)) := by
        rcases le_total 0 t with ht | ht
        · exact mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos ht
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
      exact mul_nonneg (mul_nonneg (gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 xy).le
        (Real.exp_pos 2).le) hprod_nn
    set z₀ : Euclid d × Euclid d := ((-(1 / 2 : ℝ)) • e₀, (1 / 2 : ℝ) • e₀)
    have hz₀_int : z₀ ∈ interior ((closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier) := by
      rw [interior_prod_eq]
      have hn (c : ℝ) (hc : |c| < 1) : c • e₀ ∈ interior (closedUnitBall d).carrier :=
        interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀, mul_one]
          exact hc)
      exact ⟨hn (-(1 / 2)) (by norm_num), hn (1 / 2) (by norm_num)⟩
    have hz₀_pos : 0 < f z₀ + f z₀.swap := by
      rw [hsym_eq z₀]
      have ht : ⟪z₀.2 - z₀.1, e₀⟫_ℝ = 1 := by
        dsimp only [z₀]; rw [← sub_smul, show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num,
          one_smul, real_inner_self_eq_norm_sq, he₀, one_pow]
      rw [ht, one_mul]
      have hexp : 0 < Real.exp 1 - Real.exp (-1) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
      exact mul_pos (mul_pos (gaussianBridgeDensity_pos one_pos half_mem_Ioo 0 z₀)
        (Real.exp_pos 2)) hexp
    have hsum_pos : 0 < ∫ xy, (f xy + f xy.swap) ∂π :=
      integral_covMeasure_strict_pos_of_nonneg d (hf_cont.add (hf_cont.comp continuous_swap))
        (fun xy _ ↦ hsym_nn xy) hz₀_int hz₀_pos
    rw [hf_eq]; linarith
  have hcov_ne : condCovBridge π p w (v 0) 0 ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hcov_pos; exact lt_irrefl 0 hcov_pos
  have hnorm := weightedBridgeField_eq_add_inv_smul_condCov π w v p 0 hden_w_ne hden_ne
  have hunnorm : weightedBridgeField π w v p 0 ≠
      unweightedBridgeField π v p 0 + condCovBridge π p w (v 0) 0 := by
    intro heq
    rw [weightedBridgeField_eq_add_condCov_iff π w v p 0 hden_w_ne hden_ne] at heq
    rcases heq with h0 | h1
    · exact hcov_ne h0
    · linarith
  exact ⟨hunw_zero, hden_ne, hden_w_ne, hEw_gt, hcov_pos, hnorm, hunnorm⟩

end Papers.arxiv_2605_11944
