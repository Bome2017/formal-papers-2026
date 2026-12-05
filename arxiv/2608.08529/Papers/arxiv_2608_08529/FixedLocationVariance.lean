module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.FixedLocationConcentration

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fixed-Location Variance Bound for Maximum Spanning Trees of BRGGs

This module formalizes the remark following **Theorem 2** (`max_wt_mst15.tex:661`) of Ghurumuruhan
Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`): when the vertex locations `X : Fin n → Point2` are deterministic and
satisfy the grid cell regularity condition (`IsRegularVertexConfig`), the variance of the maximum
spanning tree weight `τ_n` under independent Bernoulli edge states and edge weights satisfies
`Var[τ_n] ≤ γ * n * σ²_wt = γ * n * H(n r_n^2 p_n)^2`, eliminating the `n * σ²_loc` vertex-location
contribution from Theorem 2.

## Main declarations

* `Papers.arxiv_2608_08529.integral_tree_sq_sum_fixed_le`: fixed-location squared-weight
  tree majorant expectation bound valid for `2 < s`.
* `Papers.arxiv_2608_08529.sum_integral_sub_tauFixedRemEdge_sq_le`: fixed-location Step 2
  edge-deletion Efron–Stein contribution bound.
* `Papers.arxiv_2608_08529.thm_var_est_fixed_locations_of_two_lt`,
  `Papers.arxiv_2608_08529.thm_var_est_fixed_locations`: fixed-location variance bound
  `Var[τ_n] ≤ γ * n * weightQuantile μW (n r^2 p)^2` for `2 < s` and `3 < s`.

## Source correspondence

* Section 2 remark following Theorem 2 (`max_wt_mst15.tex:661`) and Step 2 edge-deletion variance
  analysis (`max_wt_mst15.tex:829-903`): `integral_tree_sq_sum_fixed_le`,
  `sum_integral_sub_tauFixedRemEdge_sq_le`, `thm_var_est_fixed_locations_of_two_lt`,
  `thm_var_est_fixed_locations`.

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Fixed-Location Squared-Weight Tree Majorant Bound -/

section FixedTreeMajorant

private lemma measurableSet_mem_brggGraph_edgeSet_fixed {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (e : EdgeIdx n) :
    MeasurableSet {Z : EdgeIdx n → Bool | e.1 ∈ (brggGraph r X Z).edgeSet} :=
  ((measurable_brggGraph n r).comp (measurable_const.prodMk measurable_id))
    (t := {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet}) trivial

private lemma integrable_sum_heavy_fixed {n : ℕ} {r p y : ℝ} {X : Fin n → Point2}
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) :
    Integrable (fun zw : BRGGFixedSample n ↦
      let _ := Classical.decRel (brggGraph r X zw.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e
        then (zw.2 e) ^ 2 else 0) (brggFixedMeasure n p μW) := by
  classical
  refine MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ ?_
  have hw : Measurable fun zw : BRGGFixedSample n ↦ zw.2 e :=
    (measurable_pi_apply e).comp measurable_snd
  have hset : MeasurableSet
      {zw : BRGGFixedSample n | e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e} :=
    (measurable_fst (measurableSet_mem_brggGraph_edgeSet_fixed r X e)).inter
      (measurableSet_le measurable_const hw)
  have heq : (fun zw : BRGGFixedSample n ↦ let _ := Classical.decRel (brggGraph r X zw.1).Adj
      if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then (zw.2 e) ^ 2 else 0) =
      fun zw ↦ if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e
        then (zw.2 e) ^ 2 else 0 :=
    funext fun zw ↦ by
      by_cases h1 : e.1 ∈ (brggGraph r X zw.1).edgeSet <;>
        by_cases h2 : 2 * y ≤ zw.2 e <;> simp [h1, h2]
  refine (integrable_coord_sq_fixed n p μW hsq e).mono ?_ ?_
  · rw [heq]; exact (Measurable.ite hset (hw.pow_const 2) measurable_const).aestronglyMeasurable
  · filter_upwards [ae_forall_pos_edgeWeight_fixed n p μW hpos] with zw _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs <;> simp [sq_nonneg]

/-- Fixed-location squared-weight majorant expectation bound
(`𝔼[∑_{e ∈ T} W(e)²] ≤ D * n * H(n r² p)²`) valid for all `s > 2` and any regular vertex
configuration `X : Fin n → Point2`. -/
theorem integral_tree_sq_sum_fixed_le {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hreg : IsTailRegular μW C x₀ s) :
    ∃ D > 0, ∃ M₀ ≥ (1 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {X : Fin n → Point2}, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X →
      ∫ zw, (4 * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 +
        let _ := Classical.decRel (brggGraph r X zw.1).Adj
        ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧
            2 * weightQuantile μW ((n : ℝ) * r ^ 2 * p) ≤ zw.2 e
          then (zw.2 e) ^ 2 else 0) ∂(brggFixedMeasure n p μW) ≤
        D * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
  classical
  have hC := hreg.C_pos
  have hx₀ := hreg.x₀_pos
  have hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW := hreg.integrable_sq hpos hs
  obtain ⟨Z₀, hZ₀, hthresh⟩ := exists_quantile_threshold hC hx₀ (by linarith) hpos hreg
  obtain ⟨C₁, hC₁, M₁, hM₁, N₁, hnei⟩ := exists_const_measureReal_compl_eventNeiFixed_le hε₁ hε₂
  let K₂ : ℝ := 16 * C / (1 - 4 / (2 : ℝ) ^ s)
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ s := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
  have h1r_pos : 0 < 1 - 4 / (2 : ℝ) ^ s := sub_pos.mpr ((div_lt_one (by positivity)).mpr h4_lt)
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  let D : ℝ := 4 + (182 * ε₂ * K₂ + (4 + K₂ / 2))
  let M₀ : ℝ := max M₁ (max (2 / C₁) (max ((N₁ : ℝ) / Real.log 2) (Z₀ / Real.log 2)))
  have hM₀_ge1 : 1 ≤ M₀ := hM₁.trans (le_max_left _ _)
  refine ⟨D, by dsimp [D]; positivity, M₀, hM₀_ge1, ?_⟩
  intro n hn r p hr0 hr1 hp0 hp1 M hM hnrp X hregX
  have hM_nn : 0 ≤ M := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_cast]
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hr2p_lt1 : r ^ 2 * p < 1 := by nlinarith [mul_le_of_le_one_right hr0.le hr1.le]
  have hnrp_lt_n : (n : ℝ) * r ^ 2 * p < (n : ℝ) := by nlinarith
  have hM_N1 : (N₁ : ℝ) / Real.log 2 ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hnN1 : N₁ ≤ n := by
    have h1 : (N₁ : ℝ) = ((N₁ : ℝ) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    have h2 : ((N₁ : ℝ) / Real.log 2) * Real.log 2 ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hM_N1 hlog_ge hlog2_pos.le hM_nn
    exact_mod_cast (h1.trans_lt ((h2.trans hnrp).trans_lt hnrp_lt_n)).le
  have hM_Z0 : Z₀ / Real.log 2 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hz_ge_Z0 : Z₀ ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : Z₀ = (Z₀ / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    exact h1.trans_le ((mul_le_mul hM_Z0 hlog_ge hlog2_pos.le hM_nn).trans hnrp)
  have hM_M1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM_C1 : 2 / C₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  let P := brggFixedMeasure n p μW
  let μZ := brggZMeasure n p
  let z : ℝ := (n : ℝ) * r ^ 2 * p
  let y : ℝ := weightQuantile μW z
  have hz2 : 2 ≤ z := hZ₀.trans hz_ge_Z0
  have hz_pos : 0 < z := by linarith
  have hy_pos : 0 < y := weightQuantile_pos_of_one_lt μW hpos (by linarith)
  have hnei_est := hnei hnN1 hr0 hr1 hp0 hp1 hM_M1 hnrp hregX (μW := μW)
  have hnei_bound : (n : ℝ) ^ 2 * P.real (eventNeiFixed r p ε₁ ε₂ X)ᶜ ≤ (n : ℝ) := by
    have hlog2 : 2 * Real.log (n : ℝ) ≤ C₁ * z := by
      have h1 : 2 ≤ C₁ * M := (div_le_iff₀ hC₁).mp hM_C1 |>.trans_eq (mul_comm M C₁)
      have h2 := mul_le_mul_of_nonneg_left hnrp hC₁.le
      nlinarith [hlog2_pos.trans_le hlog_ge]
    have hexp_le : Real.exp (-C₁ * z) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc
        Real.exp (-C₁ * z) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    calc
      (n : ℝ) ^ 2 * P.real (eventNeiFixed r p ε₁ ε₂ X)ᶜ
        ≤ (n : ℝ) ^ 2 * Real.exp (-C₁ * (n : ℝ) * r ^ 2 * p) :=
            mul_le_mul_of_nonneg_left hnei_est (by positivity)
      _ = (n : ℝ) ^ 2 * Real.exp (-C₁ * z) := by
            congr 2; dsimp [z]; ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
      _ ≤ (n : ℝ) := by linarith
  let S₂ : BRGGFixedSample n → ℝ := fun zw ↦
    let _ := Classical.decRel (brggGraph r X zw.1).Adj
    ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e
      then (zw.2 e) ^ 2 else 0
  have hint_S : Integrable S₂ P := integrable_sum_heavy_fixed hpos hsq
  let E_nei := eventNeiFixed r p ε₁ ε₂ X
  let E_nei_Z := eventNeiFixedZ r p ε₁ ε₂ X
  have hE_nei_m : MeasurableSet E_nei := measurableSet_eventNeiFixed n r p ε₁ ε₂ X
  have hE_nei_Z_m : MeasurableSet E_nei_Z := measurableSet_eventNeiFixedZ n r p ε₁ ε₂ X
  have hE_nei_pre : E_nei = {zw : BRGGFixedSample n | zw.1 ∈ E_nei_Z} := by
    ext zw
    simp [E_nei, E_nei_Z, mem_eventNeiFixed, mem_eventNeiFixedZ]
  have h_on_nei : ∫ zw in E_nei, S₂ zw ∂P ≤ 182 * ε₂ * K₂ * (n : ℝ) * y ^ 2 := by
    have h_pt (e : EdgeIdx n) (zw : BRGGFixedSample n) :
        Set.indicator {zw : BRGGFixedSample n |
            zw.1 ∈ E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}}
          (fun zw ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) (zw.2 e)) zw =
        if zw ∈ E_nei ∧ e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then
          (zw.2 e) ^ 2
        else 0 := by
      rw [Set.indicator_apply, Set.indicator_apply]
      have hiff : zw.1 ∈ E_nei_Z ↔ zw ∈ E_nei := by rw [hE_nei_pre]; rfl
      by_cases h1 : zw ∈ E_nei <;> by_cases h2 : e.1 ∈ (brggGraph r X zw.1).edgeSet <;>
        by_cases h3 : 2 * y ≤ zw.2 e <;> simp [hiff, h1, h2, h3]
    have hS_ind : ∫ zw in E_nei, S₂ zw ∂P =
        ∑ e : EdgeIdx n, ∫ zw, Set.indicator {zw : BRGGFixedSample n |
            zw.1 ∈ E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}}
          (fun zw ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) (zw.2 e)) zw ∂P := by
      rw [← integral_indicator hE_nei_m]
      have hrew : E_nei.indicator S₂ = fun zw ↦ ∑ e : EdgeIdx n,
          Set.indicator {zw : BRGGFixedSample n |
            zw.1 ∈ E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}}
          (fun zw ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) (zw.2 e)) zw := by
        ext zw
        simp_rw [h_pt]
        by_cases hzw : zw ∈ E_nei
        · rw [Set.indicator_of_mem hzw]
          exact Finset.sum_congr rfl fun e _ ↦ by simp [hzw]
        · rw [Set.indicator_of_notMem hzw]
          exact (Finset.sum_eq_zero fun e _ ↦ by simp [hzw]).symm
      rw [hrew, MeasureTheory.integral_finsetSum]
      intro e _
      have hw : Measurable fun zw : BRGGFixedSample n ↦ zw.2 e :=
        (measurable_pi_apply e).comp measurable_snd
      have hset : MeasurableSet
          {zw : BRGGFixedSample n | e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e} :=
        (measurable_fst (measurableSet_mem_brggGraph_edgeSet_fixed r X e)).inter
          (measurableSet_le measurable_const hw)
      have heq' : (fun zw : BRGGFixedSample n ↦ let _ := Classical.decRel (brggGraph r X zw.1).Adj
          if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then (zw.2 e) ^ 2 else 0) =
          fun zw ↦ if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e
            then (zw.2 e) ^ 2 else 0 :=
        funext fun zw ↦ by
          by_cases h1 : e.1 ∈ (brggGraph r X zw.1).edgeSet <;>
            by_cases h2 : 2 * y ≤ zw.2 e <;> simp [h1, h2]
      have hint_e_ind : Integrable (E_nei.indicator fun zw : BRGGFixedSample n ↦
          let _ := Classical.decRel (brggGraph r X zw.1).Adj
          if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then (zw.2 e) ^ 2 else 0) P := by
        refine ((integrable_coord_sq_fixed n p μW hsq e).mono ?_ ?_).indicator hE_nei_m
        · rw [heq']
          exact (Measurable.ite hset (hw.pow_const 2) measurable_const).aestronglyMeasurable
        · filter_upwards [ae_forall_pos_edgeWeight_fixed n p μW hpos] with zw _
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          split_ifs <;> simp [sq_nonneg]
      refine hint_e_ind.congr (ae_of_all _ fun zw ↦ ?_)
      rw [h_pt]
      by_cases hzw : zw ∈ E_nei <;> simp [hzw]
    have hfactor : ∀ e : EdgeIdx n,
        ∫ zw, Set.indicator {zw : BRGGFixedSample n |
            zw.1 ∈ E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}}
          (fun zw ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) (zw.2 e)) zw ∂P =
          μZ.real (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}) *
            ∫ w in Set.Ici (2 * y), w ^ 2 ∂μW := fun e ↦ by
      have he_m : MeasurableSet (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}) :=
        hE_nei_Z_m.inter (measurableSet_mem_brggGraph_edgeSet_fixed r X e)
      rw [integral_indicator_z_mul_weight_fixed n p μW he_m
        (g := fun W : EdgeIdx n → ℝ ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) (W e))]
      congr 1
      have mp_e := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
      have hg_m : Measurable fun w : ℝ ↦ (Set.Ici (2 * y)).indicator (fun w ↦ w ^ 2) w :=
        (measurable_id.pow_const 2).indicator measurableSet_Ici
      rw [brggWMeasure_def, ← integral_map (measurable_pi_apply e).aemeasurable
        hg_m.aestronglyMeasurable, mp_e.map_eq, integral_indicator measurableSet_Ici]
    have htail_bound := setIntegral_Ici_sq_le_of_tail_bound hC hs hy_pos hz_pos
      (hthresh hz_ge_Z0).1 hsq hpos
    have htail_nn : 0 ≤ ∫ w in Set.Ici (2 * y), w ^ 2 ∂μW :=
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
    have hsum_edges :
        ∑ e : EdgeIdx n, μZ.real (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}) ≤
          182 * ε₂ * (n : ℝ) * z := by
      have hterm_int : ∀ e : EdgeIdx n,
          μZ.real (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}) =
            ∫ Z, E_nei_Z.indicator
              (fun Z ↦ if e.1 ∈ (brggGraph r X Z).edgeSet then (1 : ℝ) else 0) Z ∂μZ := by
        intro e
        have he_m : MeasurableSet (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet}) :=
          hE_nei_Z_m.inter (measurableSet_mem_brggGraph_edgeSet_fixed r X e)
        rw [← mul_one (μZ.real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) he_m]
        congr 1; ext Z
        by_cases h1 : Z ∈ E_nei_Z <;>
          by_cases h2 : e.1 ∈ (brggGraph r X Z).edgeSet <;> simp [h1, h2]
      have hint_e : ∀ e : EdgeIdx n, Integrable (fun Z : EdgeIdx n → Bool ↦
          E_nei_Z.indicator
            (fun Z ↦ if e.1 ∈ (brggGraph r X Z).edgeSet then (1 : ℝ) else 0) Z) μZ :=
        fun e ↦ Integrable.of_bound
          ((Measurable.ite (measurableSet_mem_brggGraph_edgeSet_fixed r X e)
            measurable_const measurable_const).indicator hE_nei_Z_m).aestronglyMeasurable
          1 (ae_of_all _ fun Z ↦ by
            by_cases h1 : Z ∈ E_nei_Z <;>
              by_cases h2 : e.1 ∈ (brggGraph r X Z).edgeSet <;> simp [h1, h2])
      simp_rw [hterm_int]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
      have hsum_z : (fun Z : EdgeIdx n → Bool ↦ ∑ e : EdgeIdx n, E_nei_Z.indicator
            (fun Z ↦ if e.1 ∈ (brggGraph r X Z).edgeSet then (1 : ℝ) else 0) Z) =
          E_nei_Z.indicator (fun Z ↦ (edgeCount r X Z : ℝ)) := by
        ext Z
        by_cases hZ : Z ∈ E_nei_Z
        · simp only [Set.indicator_of_mem hZ]
          rw [← card_filter_edgeSet_eq_edgeCount, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> norm_num
        · simp [hZ]
      rw [hsum_z, integral_indicator hE_nei_Z_m]
      have hm_ec : Measurable fun Z : EdgeIdx n → Bool ↦ (edgeCount r X Z : ℝ) := by
        have heq_ec : (fun Z : EdgeIdx n → Bool ↦ (edgeCount r X Z : ℝ)) = fun Z ↦ ∑ e : EdgeIdx n,
            if e.1 ∈ (brggGraph r X Z).edgeSet then (1 : ℝ) else 0 := by
          ext Z
          rw [← card_filter_edgeSet_eq_edgeCount, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> norm_num
        rw [heq_ec]
        exact Finset.measurable_sum Finset.univ fun e _ ↦
          Measurable.ite (measurableSet_mem_brggGraph_edgeSet_fixed r X e)
            measurable_const measurable_const
      have hmono_int : Integrable (fun Z : EdgeIdx n → Bool ↦ (edgeCount r X Z : ℝ)) μZ :=
        Integrable.of_bound hm_ec.aestronglyMeasurable ((n : ℝ) ^ 2) (ae_of_all _ fun Z ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast edgeCount_le_sq r X Z)
      have hmono : ∫ Z in E_nei_Z, (edgeCount r X Z : ℝ) ∂μZ ≤
          ∫ _Z in E_nei_Z, 182 * ε₂ * (n : ℝ) * z ∂μZ := by
        refine setIntegral_mono_on hmono_int.integrableOn (integrable_const _).integrableOn
          hE_nei_Z_m fun Z hZ ↦ ?_
        exact (edgeCount_le_of_mem_eventNeiFixedZ hε₂_pos.le hZ (by positivity)).trans_eq
          (by dsimp [z]; ring)
      calc
        ∫ Z in E_nei_Z, (edgeCount r X Z : ℝ) ∂μZ
          ≤ μZ.real E_nei_Z * (182 * ε₂ * (n : ℝ) * z) :=
              hmono.trans_eq (by simp [Measure.real, smul_eq_mul])
        _ ≤ 1 * (182 * ε₂ * (n : ℝ) * z) :=
              mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ = 182 * ε₂ * (n : ℝ) * z := one_mul _
    calc
      ∫ zw in E_nei, S₂ zw ∂P
        = (∑ e : EdgeIdx n, μZ.real (E_nei_Z ∩ {Z | e.1 ∈ (brggGraph r X Z).edgeSet})) *
            ∫ w in Set.Ici (2 * y), w ^ 2 ∂μW := by
          rw [hS_ind]; simp_rw [hfactor]; rw [Finset.sum_mul]
      _ ≤ (182 * ε₂ * (n : ℝ) * z) * (K₂ * y ^ 2 / z) :=
          mul_le_mul hsum_edges htail_bound htail_nn (by positivity)
      _ = 182 * ε₂ * K₂ * (n : ℝ) * y ^ 2 := by
          dsimp [K₂]; field_simp [hz_pos.ne']
  have h_on_compl : ∫ zw in E_neiᶜ, S₂ zw ∂P ≤ (4 + K₂ / 2) * (n : ℝ) * y ^ 2 := by
    have hpow_int := integral_pow_le_of_tail_bound hC hy_pos hz2 (hthresh hz_ge_Z0).1 2
      (by norm_num; exact hs) hsq hpos
    norm_num only at hpow_int
    have hhint_sum : Integrable (fun zw : BRGGFixedSample n ↦ ∑ e : EdgeIdx n, (zw.2 e) ^ 2) P :=
      MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
        integrable_coord_sq_fixed n p μW hsq e
    have h_ae_le : ∀ᵐ zw ∂P.restrict E_neiᶜ, S₂ zw ≤ ∑ e : EdgeIdx n, (zw.2 e) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_forall_pos_edgeWeight_fixed n p μW hpos)] with zw _
      dsimp only [S₂]
      exact Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hmono := setIntegral_mono_ae_restrict hint_S.integrableOn hhint_sum.integrableOn h_ae_le
    have hint_c : ∀ e : EdgeIdx n, Integrable (E_neiᶜ.indicator fun zw ↦ (zw.2 e) ^ 2) P :=
      fun e ↦ (integrable_coord_sq_fixed n p μW hsq e).indicator hE_nei_m.compl
    have hsum_compl : ∫ zw in E_neiᶜ, (∑ e : EdgeIdx n, (zw.2 e) ^ 2) ∂P =
        ((Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ) * ∫ w, w ^ 2 ∂μW := by
      rw [← integral_indicator hE_nei_m.compl]
      have hrew : E_neiᶜ.indicator (fun zw : BRGGFixedSample n ↦ ∑ e : EdgeIdx n, (zw.2 e) ^ 2) =
          fun zw ↦ ∑ e : EdgeIdx n, E_neiᶜ.indicator (fun zw ↦ (zw.2 e) ^ 2) zw := by
        ext zw; by_cases hzw : zw ∈ E_neiᶜ <;> simp [hzw]
      rw [hrew, MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_c e]
      have hpre_c_eq : E_neiᶜ = {zw : BRGGFixedSample n | zw.1 ∈ E_nei_Zᶜ} := by
        ext zw; simp [hE_nei_pre]
      have hfac : ∀ e : EdgeIdx n, ∫ zw, E_neiᶜ.indicator (fun zw ↦ (zw.2 e) ^ 2) zw ∂P =
          μZ.real E_nei_Zᶜ * ∫ w, w ^ 2 ∂μW := fun e ↦ by
        rw [hpre_c_eq, integral_indicator_z_mul_weight_fixed n p μW hE_nei_Z_m.compl
          (g := fun W : EdgeIdx n → ℝ ↦ (W e) ^ 2), integral_brggW_eval_sq n μW e]
      have hpre_c : P.real E_neiᶜ = μZ.real E_nei_Zᶜ := by
        rw [hpre_c_eq]
        exact brggFixedMeasure_real_preimage_z n p μW (E_z := E_nei_Zᶜ)
      simp_rw [hfac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hpre_c]; ring
    have hcard_le : (Fintype.card (EdgeIdx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [card_edgeIdx, Nat.choose_two_right]
      exact_mod_cast
        (Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1]) : n * (n - 1) / 2 ≤ n ^ 2)
    have hpref_le : (Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg).trans hnei_bound
    have hW2_nn : 0 ≤ ∫ w, w ^ 2 ∂μW := integral_nonneg fun _ ↦ sq_nonneg _
    calc
      ∫ zw in E_neiᶜ, S₂ zw ∂P
        ≤ ((Fintype.card (EdgeIdx n) : ℝ) * P.real E_neiᶜ) * ∫ w, w ^ 2 ∂μW :=
            hmono.trans_eq hsum_compl
      _ ≤ (n : ℝ) * ((4 + K₂ / 2) * y ^ 2) :=
            mul_le_mul hpref_le hpow_int hW2_nn (Nat.cast_nonneg n)
      _ = (4 + K₂ / 2) * (n : ℝ) * y ^ 2 := by ring
  have hS_split : ∫ zw, S₂ zw ∂P ≤ (182 * ε₂ * K₂ + (4 + K₂ / 2)) * (n : ℝ) * y ^ 2 := by
    rw [← integral_add_compl hE_nei_m hint_S]
    linarith [h_on_nei, h_on_compl]
  rw [integral_add (integrable_const _) hint_S, integral_const, smul_eq_mul, probReal_univ, one_mul]
  change 4 * (n : ℝ) * y ^ 2 + ∫ zw, S₂ zw ∂P ≤ D * (n : ℝ) * y ^ 2
  dsimp [D]
  linarith [hS_split]

end FixedTreeMajorant

/-! ### 2. Fixed-Location Edge-Deletion Bound and Main Theorem -/

section FixedEdgeDeletionStep

private def edgeEndSet {n : ℕ} (e₀ : EdgeIdx n) : Set (Fin n) := {v | v ∈ e₀.1}

private lemma mem_edgeEndSet {n : ℕ} {e₀ : EdgeIdx n} {v : Fin n} :
    v ∈ edgeEndSet e₀ ↔ v ∈ e₀.1 := Iff.rfl

private lemma ncard_edgeEndSet_le {n : ℕ} (e₀ : EdgeIdx n) : (edgeEndSet e₀).ncard ≤ 2 := by
  change ({v : Fin n | v ∈ e₀.1} : Set (Fin n)).ncard ≤ 2
  refine Sym2.ind (fun a b ↦ ?_) e₀.1
  have heq : {v : Fin n | v ∈ s(a, b)} = {a, b} := by ext v; simp [Sym2.mem_iff]
  rw [heq]
  exact (Set.ncard_insert_le a {b}).trans (by simp)

private lemma card_filter_mem_sym2_ne_le_one {n : ℕ} (e : Sym2 (Fin n)) {u : Fin n}
    (hu : u ∈ e) :
    (Finset.univ.filter fun v : Fin n ↦ v ∈ e ∧ v ≠ u).card ≤ 1 := by
  revert hu
  refine Sym2.ind (fun a b hu ↦ ?_) e
  simp only [Sym2.mem_iff] at hu
  have hsub : (Finset.univ.filter fun v : Fin n ↦ v ∈ s(a, b) ∧ v ≠ u) ⊆
      {if u = a then b else a} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
      Finset.mem_singleton] at hv ⊢
    rcases hv with ⟨rfl | rfl, hvu⟩ <;> rcases hu with rfl | rfl
    · exact False.elim (hvu rfl)
    · simp [hvu.symm]
    · simp
    · exact False.elim (hvu rfl)
  exact (Finset.card_le_card hsub).trans (by simp)

private noncomputable def eventNiceFixed {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n) : Set (BRGGFixedSample n) :=
  eventTotFixed r hr0 hr1 ∅ X ∩ eventTotFixed r hr0 hr1 (edgeEndSet e₀) X ∩
    eventNeiFixed r p ε₁ ε₂ X

private noncomputable def eventNiceFixedZ {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n) : Set (EdgeIdx n → Bool) :=
  eventTotFixedZ r hr0 hr1 ∅ X ∩ eventTotFixedZ r hr0 hr1 (edgeEndSet e₀) X ∩
    eventNeiFixedZ r p ε₁ ε₂ X

private lemma measurableSet_eventNiceFixedZ {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n) :
    MeasurableSet (eventNiceFixedZ r p hr0 hr1 ε₁ ε₂ X e₀) :=
  ((measurableSet_eventTotFixedZ r hr0 hr1 ∅ X).inter
    (measurableSet_eventTotFixedZ r hr0 hr1 (edgeEndSet e₀) X)).inter
    (measurableSet_eventNeiFixedZ n r p ε₁ ε₂ X)

private lemma measurableSet_eventNiceFixed {n : ℕ} (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n) :
    MeasurableSet (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀) :=
  ((measurableSet_eventTotFixed r hr0 hr1 ∅ X).inter
    (measurableSet_eventTotFixed r hr0 hr1 (edgeEndSet e₀) X)).inter
    (measurableSet_eventNeiFixed n r p ε₁ ε₂ X)

private lemma connected_deleteEdge_of_mem_eventNiceFixed {n : ℕ} {r p : ℝ}
    {hr0 : 0 < r} {hr1 : r < 1} {ε₁ ε₂ : ℝ} {X : Fin n → Point2}
    (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 400)
    {e₀ : EdgeIdx n} {zw : BRGGFixedSample n}
    (hzw : zw ∈ eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀) :
    (deleteEdge (brggGraph r X zw.1) e₀.1).Connected := by
  classical
  let G := brggGraph r X zw.1
  let H := deleteEdge G e₀.1
  let Vdel := edgeEndSet e₀
  have hGdel : (vertexDeletedGraph r X zw.1 Vdel).Connected :=
    connected_of_mem_eventTotFixed hreg (ncard_edgeEndSet_le e₀) hcard4 hzw.1.2
  have : Nonempty {v : Fin n // v ∉ Vdel} := hGdel.nonempty
  let w₀ : {v : Fin n // v ∉ Vdel} := Classical.arbitrary _
  have : Nonempty (Fin n) := ⟨w₀.1⟩
  let φ : vertexDeletedGraph r X zw.1 Vdel →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ by
        rw [vertexDeletedGraph_def, SimpleGraph.comap_adj] at hab
        exact (deleteEdge_adj G e₀.1 a.1 b.1).mpr
          ⟨hab, fun heq ↦ a.2 (mem_edgeEndSet.mpr (heq ▸ Sym2.mem_mk_left a.1 b.1))⟩ }
  have hreach : ∀ u : Fin n, H.Reachable w₀.1 u := by
    intro u
    by_cases hu : u ∈ Vdel
    · have hdeg_u : 2 ≤ (G.neighborFinset u).card := by
        have h1 : ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X zw.1 u : ℝ) :=
          ((mem_eventNeiFixed.mp hzw.2) u).1
        have h2 : 2 ≤ vertexDegree r X zw.1 u := by exact_mod_cast hdeg2.trans h1
        rw [vertexDegree_def] at h2; dsimp only at h2
        exact h2.trans_eq (congr_arg Finset.card (Finset.ext fun _ ↦ by simp [G]))
      have hbad_le := card_filter_mem_sym2_ne_le_one e₀.1 hu
      have hne_sub :
          ¬ (G.neighborFinset u ⊆ Finset.univ.filter fun v : Fin n ↦ v ∈ e₀.1 ∧ v ≠ u) :=
        fun hsub ↦ by have := (Finset.card_le_card hsub).trans hbad_le; omega
      obtain ⟨v, hvN, hv_bad⟩ := Finset.not_subset.mp hne_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv_bad
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      have hv_ne : v ∉ Vdel := fun hv_in ↦ huv.ne' (hv_bad hv_in)
      have hH_adj : H.Adj u v := (deleteEdge_adj G e₀.1 u v).mpr
        ⟨huv, fun heq ↦ hv_ne (mem_edgeEndSet.mpr (heq ▸ Sym2.mem_mk_right u v))⟩
      exact ((hGdel.preconnected w₀ ⟨v, hv_ne⟩).map φ).trans hH_adj.symm.reachable
    · exact (hGdel.preconnected w₀ ⟨u, hu⟩).map φ
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma sum_eventNiceFixed_sq_sub_tauFixedRemEdge_le {n : ℕ} {r p : ℝ}
    {hr0 : 0 < r} {hr1 : r < 1} {ε₁ ε₂ y : ℝ} {X : Fin n → Point2}
    (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 400)
    {zw : BRGGFixedSample n} (hW : ∀ e, 0 ≤ zw.2 e) (hy : 0 ≤ y) :
    ∑ e₀ : EdgeIdx n,
        (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
          (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw ≤
      4 * (n : ℝ) * y ^ 2 +
        (let _ := Classical.decRel (brggGraph r X zw.1).Adj
         ∑ e : EdgeIdx n,
           if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then
             (zw.2 e) ^ 2 else 0) := by
  classical
  by_cases hG : (brggGraph r X zw.1).Connected
  · obtain ⟨T, hT, hTG, hTwt⟩ :=
      exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected hG (edgeWeight zw.2)
    have hw0 : ∀ e ∈ (brggGraph r X zw.1).edgeSet, 0 ≤ edgeWeight zw.2 e :=
      fun e _ ↦ edgeWeight_nonneg hW e
    have hterm : ∀ e₀ : EdgeIdx n,
        (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
          (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw ≤
          if e₀.1 ∈ T.edgeSet then (zw.2 e₀) ^ 2 else 0 := by
      intro e₀
      by_cases hzw : zw ∈ eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀
      · rw [Set.indicator_of_mem hzw]
        have hdel := connected_deleteEdge_of_mem_eventNiceFixed hreg hcard4 hdeg2 hzw
        have habs := abs_sub_maxSpanningTreeWeight_deleteEdge_le e₀.1 hdel hw0 hT hTG hTwt
        rw [← maxTreeWeight_def (ω := (X, zw.1, zw.2)),
          ← tauRemEdge_def (ω := (X, zw.1, zw.2)), edgeWeight_coe] at habs
        rw [tauFixed_def, tauFixedRemEdge_def]
        have habs' : |maxTreeWeight r (X, zw.1, zw.2) - tauRemEdge r e₀ (X, zw.1, zw.2)| ≤
            if e₀.1 ∈ T.edgeSet then zw.2 e₀ else 0 := by convert habs
        have hsq : (maxTreeWeight r (X, zw.1, zw.2) - tauRemEdge r e₀ (X, zw.1, zw.2)) ^ 2 ≤
            (if e₀.1 ∈ T.edgeSet then zw.2 e₀ else 0) ^ 2 := by
          nlinarith [abs_nonneg (maxTreeWeight r (X, zw.1, zw.2) -
              tauRemEdge r e₀ (X, zw.1, zw.2)),
            sq_abs (maxTreeWeight r (X, zw.1, zw.2) - tauRemEdge r e₀ (X, zw.1, zw.2)), habs']
        refine hsq.trans_eq ?_
        by_cases he : e₀.1 ∈ T.edgeSet <;> simp [he]
      · rw [Set.indicator_of_notMem hzw]
        split_ifs <;> positivity
    have hsum1 := Finset.sum_le_sum fun e₀ (_ : e₀ ∈ Finset.univ) ↦ hterm e₀
    have hsum2 := @sum_tree_sq_le_four_mul_add_sum_heavy n r y (X, zw.1, zw.2) T hT hTG hW hy
    refine hsum1.trans ?_
    convert hsum2 using 2
  · have h0 : ∀ e₀ : EdgeIdx n, zw ∉ eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀ := fun e₀ hzw ↦
      hG (brggGraph_connected_of_mem_eventTotFixed_empty hreg hzw.1.1)
    have hlhs : ∑ e₀ : EdgeIdx n, (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
        (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw = 0 :=
      Finset.sum_eq_zero fun e₀ _ ↦ Set.indicator_of_notMem (h0 e₀) _
    rw [hlhs]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity)

private lemma measureReal_compl_inter_three_le {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (A B C : Set α) :
    μ.real (A ∩ B ∩ C)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ := by
  have hsub : (A ∩ B ∩ C)ᶜ ⊆ Aᶜ ∪ Bᶜ ∪ Cᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · by_cases hb : x ∈ B
      · by_cases hc : x ∈ C
        · exact False.elim (hx ⟨⟨ha, hb⟩, hc⟩)
        · exact Or.inr hc
      · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl ha)
  have h0 := measureReal_mono hsub (measure_ne_top μ _)
  have h1 := measureReal_union_le (Aᶜ ∪ Bᶜ) Cᶜ (μ := μ)
  have h2 := measureReal_union_le Aᶜ Bᶜ (μ := μ)
  linarith

/-- Total fixed-location edge-deletion Efron–Stein variance contribution bound. -/
theorem sum_integral_sub_tauFixedRemEdge_sq_le {n : ℕ} {r p ε₁ ε₂ C_min : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {X : Fin n → Point2}
    (hregX : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    (hmem_wt : MemLp (tauFixed (n := n) r X) 2 (brggFixedMeasure n p μW))
    (hmem_rem : ∀ e₀ : EdgeIdx n,
      MemLp (tauFixedRemEdge (n := n) r X e₀) 2 (brggFixedMeasure n p μW))
    {D_wt K_W2 : ℝ} (hK_W2_nn : 0 ≤ K_W2)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100)
    (hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 400)
    (hCmin_tot : ∀ Vdel : Set (Fin n), Vdel.ncard ≤ 2 →
      (brggFixedMeasure n p μW).real (eventTotFixed r hr0 hr1 Vdel X)ᶜ ≤
        Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))
    (hCmin_nei : (brggFixedMeasure n p μW).real (eventNeiFixed r p ε₁ ε₂ X)ᶜ ≤
      Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))
    (hW2_le : ∫ w, w ^ 2 ∂μW ≤ K_W2 * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2)
    (h_n5_exp : (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) ≤ 1)
    (h_tree_int : ∫ zw, (4 * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 +
      let _ := Classical.decRel (brggGraph r X zw.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧
          2 * weightQuantile μW ((n : ℝ) * r ^ 2 * p) ≤ zw.2 e
        then (zw.2 e) ^ 2 else 0) ∂(brggFixedMeasure n p μW) ≤
      D_wt * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2) :
    ∑ e₀ : EdgeIdx n, ∫ zw, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2
      ∂(brggFixedMeasure n p μW) ≤
      (D_wt + 3 * K_W2) * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
  classical
  let P := brggFixedMeasure n p μW
  let μZ := brggZMeasure n p
  let y := weightQuantile μW ((n : ℝ) * r ^ 2 * p)
  have hint_diff : ∀ e₀ : EdgeIdx n,
      Integrable (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) P := fun e₀ ↦
    (memLp_two_iff_integrable_sq (hmem_wt.sub (hmem_rem e₀)).aestronglyMeasurable).1
      (hmem_wt.sub (hmem_rem e₀))
  have hsum_ind : (∑ e₀ : EdgeIdx n, ∫ zw, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P) =
      (∫ zw, (∑ e₀ : EdgeIdx n, (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
          (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw) ∂P) +
        ∑ e₀ : EdgeIdx n, ∫ zw in (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)ᶜ,
          (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P := by
    have hsplit : ∀ e₀ : EdgeIdx n,
        ∫ zw, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P =
          (∫ zw, (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
            (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw ∂P) +
          ∫ zw in (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)ᶜ,
            (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P := fun e₀ ↦ by
      rw [← integral_add_compl (measurableSet_eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀) (hint_diff e₀),
        integral_indicator (measurableSet_eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun e₀ _ ↦
      (hint_diff e₀).indicator (measurableSet_eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)]
  have h_rhs_int : Integrable (fun zw : BRGGFixedSample n ↦ 4 * (n : ℝ) * y ^ 2 +
      let _ := Classical.decRel (brggGraph r X zw.1).Adj
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X zw.1).edgeSet ∧ 2 * y ≤ zw.2 e then
        (zw.2 e) ^ 2 else 0) P :=
    (integrable_const _).add (integrable_sum_heavy_fixed hpos hsq)
  have hgood_int : Integrable (fun zw : BRGGFixedSample n ↦ ∑ e₀ : EdgeIdx n,
      (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
        (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun e₀ _ ↦
      (hint_diff e₀).indicator (measurableSet_eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)
  have hgood_le : ∫ zw, (∑ e₀ : EdgeIdx n, (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀).indicator
      (fun zw ↦ (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2) zw) ∂P ≤
      D_wt * (n : ℝ) * y ^ 2 := by
    refine (integral_mono_ae hgood_int h_rhs_int ?_).trans h_tree_int
    filter_upwards [ae_forall_pos_edgeWeight_fixed n p μW hpos] with zw hW
    exact sum_eventNiceFixed_sq_sub_tauFixedRemEdge_le hregX hcard4 hdeg2
      (fun e ↦ (hW e).le) (weightQuantile_nonneg _ _)
  have hcard_le : (Fintype.card (EdgeIdx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edgeIdx, Nat.choose_two_right]
    exact_mod_cast (Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1]) :
      n * (n - 1) / 2 ≤ n ^ 2)
  have hbad_e : ∀ e₀ : EdgeIdx n,
      ∫ zw in (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)ᶜ,
        (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P ≤
        (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) := by
    intro e₀
    let E := eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀
    let E_Z := eventNiceFixedZ r p hr0 hr1 ε₁ ε₂ X e₀
    have hEm : MeasurableSet E := measurableSet_eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀
    have hEZm : MeasurableSet E_Z := measurableSet_eventNiceFixedZ r p hr0 hr1 ε₁ ε₂ X e₀
    have hmaj_int : Integrable (fun zw : BRGGFixedSample n ↦
        (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, (zw.2 e) ^ 2) P :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
        integrable_coord_sq_fixed n p μW hsq e).const_mul _
    have h_le_maj : ∫ zw in Eᶜ, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P ≤
        ∫ zw in Eᶜ, (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, (zw.2 e) ^ 2 ∂P := by
      refine setIntegral_mono_ae_restrict (hint_diff e₀).integrableOn hmaj_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (ae_forall_pos_edgeWeight_fixed n p μW hpos)] with zw hW
      have hW0 : ∀ e, 0 ≤ zw.2 e := fun e ↦ (hW e).le
      have h0 := maxTreeWeight_nonneg (r := r) (ω := (X, zw.1, zw.2)) hW0
      have h1 := maxTreeWeight_le_sum_edgeWeight (r := r) (ω := (X, zw.1, zw.2)) hW0
      have h2 := tauRemEdge_nonneg (r := r) (e₀ := e₀) (ω := (X, zw.1, zw.2)) hW0
      have h3 := (tauRemEdge_le_graphWeight (r := r) (e₀ := e₀) (ω := (X, zw.1, zw.2)) hW0).trans
        (graphWeight_le_sum_edgeWeight (W := zw.2) hW0)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (EdgeIdx n)))
        (f := fun e ↦ zw.2 e)
      rw [Finset.card_univ] at hcs
      have hdiff_sq : (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ≤
          (∑ e : EdgeIdx n, zw.2 e) ^ 2 := by
        rw [tauFixed_def, tauFixedRemEdge_def]
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (Finset.sum_nonneg fun e _ ↦ hW0 e), abs_le]
        exact ⟨by linarith, by linarith⟩
      have hmul_le : (Fintype.card (EdgeIdx n) : ℝ) * ∑ e : EdgeIdx n, (zw.2 e) ^ 2 ≤
          (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, (zw.2 e) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact hdiff_sq.trans (hcs.trans hmul_le)
    have hE_pre : E = {zw : BRGGFixedSample n | zw.1 ∈ E_Z} := by
      ext zw
      simp [E, E_Z, eventNiceFixed, eventNiceFixedZ, mem_eventTotFixed, mem_eventTotFixedZ,
        mem_eventNeiFixed, mem_eventNeiFixedZ]
    have hEc_pre : Eᶜ = {zw : BRGGFixedSample n | zw.1 ∈ E_Zᶜ} := by
      ext zw; simp [hE_pre]
    have h_exact : ∫ zw in Eᶜ, (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, (zw.2 e) ^ 2 ∂P =
        (n : ℝ) ^ 2 * ((Fintype.card (EdgeIdx n) : ℝ) * P.real Eᶜ * ∫ w, w ^ 2 ∂μW) := by
      have hint_c : ∀ e : EdgeIdx n, Integrable (Eᶜ.indicator fun zw ↦ (zw.2 e) ^ 2) P :=
        fun e ↦ (integrable_coord_sq_fixed n p μW hsq e).indicator hEm.compl
      rw [integral_const_mul, ← integral_indicator hEm.compl]
      have hrew : Eᶜ.indicator (fun zw : BRGGFixedSample n ↦ ∑ e : EdgeIdx n, (zw.2 e) ^ 2) =
          fun zw ↦ ∑ e : EdgeIdx n, Eᶜ.indicator (fun zw ↦ (zw.2 e) ^ 2) zw := by
        ext zw; by_cases hzw : zw ∈ Eᶜ <;> simp [hzw]
      rw [hrew, MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_c e]
      have hfac : ∀ e : EdgeIdx n, ∫ zw, Eᶜ.indicator (fun zw ↦ (zw.2 e) ^ 2) zw ∂P =
          μZ.real E_Zᶜ * ∫ w, w ^ 2 ∂μW := fun e ↦ by
        rw [hEc_pre, integral_indicator_z_mul_weight_fixed n p μW hEZm.compl
          (g := fun W : EdgeIdx n → ℝ ↦ (W e) ^ 2), integral_brggW_eval_sq n μW e]
      have hpre_c : P.real Eᶜ = μZ.real E_Zᶜ := by
        rw [hEc_pre]
        exact brggFixedMeasure_real_preimage_z n p μW (E_z := E_Zᶜ)
      simp_rw [hfac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hpre_c]; ring
    have hunion := measureReal_compl_inter_three_le P
      (eventTotFixed r hr0 hr1 ∅ X) (eventTotFixed r hr0 hr1 (edgeEndSet e₀) X)
      (eventNeiFixed r p ε₁ ε₂ X)
    have hP_le : P.real Eᶜ ≤ 3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) := by
      have h0 := hCmin_tot ∅ (by simp)
      have h1 := hCmin_tot (edgeEndSet e₀) (ncard_edgeEndSet_le e₀)
      change P.real (eventTotFixed r hr0 hr1 ∅ X ∩ eventTotFixed r hr0 hr1 (edgeEndSet e₀) X ∩
        eventNeiFixed r p ε₁ ε₂ X)ᶜ ≤ _
      linarith
    have hW2_nn : 0 ≤ ∫ w, w ^ 2 ∂μW := integral_nonneg fun _ ↦ sq_nonneg _
    calc
      ∫ zw in Eᶜ, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P
        ≤ (n : ℝ) ^ 2 * ((Fintype.card (EdgeIdx n) : ℝ) * P.real Eᶜ * ∫ w, w ^ 2 ∂μW) :=
            h_le_maj.trans_eq h_exact
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) *
            ∫ w, w ^ 2 ∂μW) := by gcongr
      _ = (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) := by
            ring
  have hbad_sum : ∑ e₀ : EdgeIdx n, ∫ zw in (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)ᶜ,
      (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P ≤ 3 * K_W2 * (n : ℝ) * y ^ 2 := by
    calc
      ∑ e₀ : EdgeIdx n, ∫ zw in (eventNiceFixed r p hr0 hr1 ε₁ ε₂ X e₀)ᶜ,
          (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P
        ≤ ∑ _e₀ : EdgeIdx n, (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) *
            (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) :=
            Finset.sum_le_sum fun e₀ _ ↦ hbad_e e₀
      _ = (Fintype.card (EdgeIdx n) : ℝ) *
            ((n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))) := by
            simp
      _ ≤ (n : ℝ) ^ 2 *
            ((n : ℝ) ^ 4 * (K_W2 * y ^ 2) * (3 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p))) := by
            refine mul_le_mul hcard_le ?_ (by positivity) (sq_nonneg _)
            gcongr
      _ = 3 * K_W2 * ((n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)) * (n : ℝ) * y ^ 2 := by
            ring
      _ ≤ 3 * K_W2 * 1 * (n : ℝ) * y ^ 2 := by gcongr
      _ = 3 * K_W2 * (n : ℝ) * y ^ 2 := by ring
  change ∑ e₀ : EdgeIdx n, ∫ zw, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂P ≤
    (D_wt + 3 * K_W2) * (n : ℝ) * y ^ 2
  exact (hsum_ind ▸ add_le_add hgood_le hbad_sum).trans_eq (by ring)

end FixedEdgeDeletionStep

section FixedMainTheorem

/-- Generalization of the fixed-location variance bound (`max_wt_mst15.tex:661`) valid for all
tail exponents `2 < s`: when deterministic vertex locations `X : Fin n → Point2` satisfy
`IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X`, `Var[tauFixed r X] ≤ γ * n * H(n r² p)²`. -/
theorem thm_var_est_fixed_locations_of_two_lt {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {X : Fin n → Point2}, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X →
      Var[tauFixed r X; brggFixedMeasure n p μW] ≤
        γ * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 := by
  have hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW := hreg.integrable_sq hpos hs
  obtain ⟨C_tot, hC_tot, M_tot, _, N_tot, htot⟩ :=
    exists_const_measureReal_compl_eventTotFixed_le hε₁ hε₂
  obtain ⟨C_nei, hC_nei, M_nei, _, N_nei, hnei⟩ :=
    exists_const_measureReal_compl_eventNeiFixed_le hε₁ hε₂
  obtain ⟨K_W2, hK_W2, Z₀, _, hW2_q⟩ :=
    integral_edge_sq_le_const_mul_weightQuantile_sq hs hpos hreg
  obtain ⟨D_wt, hD_wt, M_wt, _, htree⟩ := integral_tree_sq_sum_fixed_le hε₁ hε₂ hs hpos hreg
  obtain ⟨C_min, hC_min_eq⟩ : ∃ C_min : ℝ, C_min = min C_tot C_nei := ⟨_, rfl⟩
  have hC_min : 0 < C_min := by rw [hC_min_eq]; exact lt_min hC_tot hC_nei
  have hC_min_le : C_min ≤ C_tot ∧ C_min ≤ C_nei := by
    rw [hC_min_eq]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  let N_all : ℕ := max N_tot N_nei
  let M_req : ℝ := max (max M_tot M_nei) (max M_wt (5 / C_min))
  let Z_req : ℝ := max (max (N_all : ℝ) Z₀) (800 / ε₁)
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : ℝ, γ = max (D_wt + 3 * K_W2) (max M_req (Z_req / Real.log 2)) :=
    ⟨_, rfl⟩
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]
    exact (by positivity : 0 < D_wt + 3 * K_W2).trans_le (le_max_left _ _)
  have hDwt_c : D_wt + 3 * K_W2 ≤ γ := by rw [hγ_eq]; exact le_max_left _ _
  refine ⟨γ, hγ_pos, ?_⟩
  intro n hn r p hr0 hr1 hp0 hp1 M hM hnrp X hregX
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_cast]
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
  have hM_nn : 0 ≤ M := (hγ_pos.trans hM).le
  have hnrp_lt_n : (n : ℝ) * r ^ 2 * p < (n : ℝ) := by
    have hr2 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
    have hr2p : r ^ 2 * p < 1 := by nlinarith only [hr2, hp0, hp1]
    nlinarith only [hr2p, hn_pos]
  have hZ_le_nrp : Z_req ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : Z_req / Real.log 2 ≤ M := by
      have hle : Z_req / Real.log 2 ≤ γ := by
        rw [hγ_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact hle.trans hM.le
    have h2 : Z_req = (Z_req / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
    exact h2.symm ▸ (mul_le_mul h1 hlog_ge hlog2_pos.le hM_nn).trans hnrp
  have hN_le : N_all ≤ n := by
    have h1 : (N_all : ℝ) ≤ (n : ℝ) * r ^ 2 * p :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hZ_le_nrp
    exact_mod_cast (h1.trans_lt hnrp_lt_n).le
  have hZ0_le : Z₀ ≤ (n : ℝ) * r ^ 2 * p :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hZ_le_nrp
  have h800_le : 800 / ε₁ ≤ (n : ℝ) * r ^ 2 * p := (le_max_right _ _).trans hZ_le_nrp
  have hdeg2 : 2 ≤ ε₁ * (n : ℝ) * r ^ 2 * p / 400 := by
    have h1 : 800 ≤ ε₁ * ((n : ℝ) * r ^ 2 * p) :=
      (div_le_iff₀ hε₁).mp h800_le |>.trans_eq (mul_comm _ _)
    linarith only [h1]
  have hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100 := by
    have h1 : 800 ≤ ε₁ * ((n : ℝ) * r ^ 2 * p) :=
      (div_le_iff₀ hε₁).mp h800_le |>.trans_eq (mul_comm _ _)
    have h2 : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) * r ^ 2 :=
      mul_le_of_le_one_right (by positivity) hp1
    have h3 : 800 ≤ ε₁ * ((n : ℝ) * r ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 hε₁.le)
    linarith only [h3]
  have hM_req : M_req ≤ M := by
    have hle : M_req ≤ γ := by rw [hγ_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    exact hle.trans hM.le
  have hM_tot_le : M_tot ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM_req)
  have hM_nei_le : M_nei ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM_req)
  have hM_wt_le : M_wt ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM_req)
  have hM_5_le : 5 / C_min ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM_req)
  have h_n5_exp : (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) ≤ 1 := by
    have h5log : 5 * Real.log (n : ℝ) ≤ C_min * (n : ℝ) * r ^ 2 * p := by
      have h1 : 5 ≤ C_min * M := (div_le_iff₀ hC_min).mp hM_5_le |>.trans_eq (mul_comm _ _)
      have h2 := mul_le_mul_of_nonneg_left hnrp hC_min.le
      nlinarith only [h1, h2, hlog2_pos, hlog_ge]
    have hpow : (n : ℝ) ^ 5 ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) := by
      calc
        (n : ℝ) ^ 5 = Real.exp (5 * Real.log (n : ℝ)) := by
            rw [show (5 : ℝ) * Real.log (n : ℝ) = ((5 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
        _ ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) := Real.exp_le_exp.mpr h5log
    calc
      (n : ℝ) ^ 5 * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p)
        ≤ Real.exp (C_min * (n : ℝ) * r ^ 2 * p) * Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hnrp_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
  have htot_min : ∀ Vdel : Set (Fin n), Vdel.ncard ≤ 2 →
      (brggFixedMeasure n p μW).real (eventTotFixed r hr0 hr1 Vdel X)ᶜ ≤
        Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) := fun Vdel hV ↦
    (htot (le_trans (le_max_left _ _) hN_le) hr0 hr1 hp0 hp1 hM_tot_le hnrp hregX hV
      (μW := μW)).trans
      (Real.exp_le_exp.mpr (by nlinarith only [hC_min_le.1, hnrp_nn]))
  have hnei_min : (brggFixedMeasure n p μW).real (eventNeiFixed r p ε₁ ε₂ X)ᶜ ≤
      Real.exp (-C_min * (n : ℝ) * r ^ 2 * p) :=
    (hnei (le_trans (le_max_right _ _) hN_le) hr0 hr1 hp0 hp1 hM_nei_le hnrp hregX (μW := μW)).trans
      (Real.exp_le_exp.mpr (by nlinarith only [hC_min_le.2, hnrp_nn]))
  have hmem_wt : MemLp (tauFixed (n := n) r X) 2 (brggFixedMeasure n p μW) :=
    memLp_two_of_le_sum_edgeWeight_fixed hpos hsq (measurable_tauFixed n r X) fun zw hW ↦ by
      rw [tauFixed_def]
      exact ⟨maxTreeWeight_nonneg (ω := (X, zw.1, zw.2)) hW,
        maxTreeWeight_le_sum_edgeWeight (ω := (X, zw.1, zw.2)) hW⟩
  have hmem_e : ∀ e₀ : EdgeIdx n,
      MemLp (tauFixedRemEdge (n := n) r X e₀) 2 (brggFixedMeasure n p μW) := fun e₀ ↦
    memLp_two_of_le_sum_edgeWeight_fixed hpos hsq (measurable_tauFixedRemEdge n r X e₀)
      fun zw hW ↦ by
        rw [tauFixedRemEdge_def]
        exact ⟨tauRemEdge_nonneg (ω := (X, zw.1, zw.2)) hW,
          (tauRemEdge_le_graphWeight (ω := (X, zw.1, zw.2)) hW).trans
            (graphWeight_le_sum_edgeWeight hW)⟩
  have hes := variance_tauFixed_le_efronStein (n := n) (r := r) (p := p) hs hpos hreg X
  have hstep2 := sum_integral_sub_tauFixedRemEdge_sq_le hr0 hr1 hregX hpos hsq hmem_wt hmem_e
    hK_W2.le hcard4 hdeg2 htot_min hnei_min (hW2_q hZ0_le) h_n5_exp
    (htree hn hr0 hr1 hp0 hp1 hM_wt_le hnrp hregX)
  exact hes.trans (hstep2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDwt_c hn_pos.le) (sq_nonneg _)))

/-- Fixed-location variance bound (**Theorem 2 remark**, `max_wt_mst15.tex:661`) for all tail
exponents `s > 3`: `Var[tauFixed r X] ≤ γ * n * H(n r² p)²`. -/
theorem thm_var_est_fixed_locations {ε₁ ε₂ C x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 3 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    ∃ γ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {X : Fin n → Point2}, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X →
      Var[tauFixed r X; brggFixedMeasure n p μW] ≤
        γ * (n : ℝ) * (weightQuantile μW ((n : ℝ) * r ^ 2 * p)) ^ 2 :=
  thm_var_est_fixed_locations_of_two_lt hε₁ hε₂ (by linarith) hpos hreg

end FixedMainTheorem

end Papers.arxiv_2608_08529

end
