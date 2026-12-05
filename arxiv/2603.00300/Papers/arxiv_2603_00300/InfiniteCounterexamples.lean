module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.Counterexamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Vehicle Chain Impossibility and Remark 3.8 Counterexample

This module complements `WellPosedness.lean`, `MultiVehicleConvergence.lean`, and
`Counterexamples.lean` for the $N \to \infty$ extension in Remark 3.8
(`rem_well_posed_inifitely_cars`, `ex_article.tex:591-602`) and Remark 4.10
(`rem:generalization`, `ex_article.tex:1833-1836`).

## Main declarations

* `infiniteVehicles_hBar_chain_contradiction`: proves that over $k \in \mathbb{N}$, the uniform
  initial headway lower bound $h_{k,0} \ge \underline{h}_0 > 0$ of Remark 3.8 and the inductive
  chain condition $h_{k+1,0} \le h_{k+1,\min}$ of Corollary 3.7 are mutually contradictory
  (`False`).
* `infiniteVehicles_hMin_counterexample`: extends `bandoFtL_hMin_counterexample` to an infinite
  follower sequence $k \in \mathbb{N}$ with $h_{k,0} = 9/2 = \underline{h}_0 > 0$, showing that
  the dynamical lower bound in Eq. (3.16) of Remark 3.8 fails at $k = 0$ even when every
  finite prefix solves `IsBandoFtLSol`.

## Source correspondence

* `ex_article.tex`, `cor_well_posed_N_cars`, `rem_well_posed_inifitely_cars`, `rem:generalization`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

private lemma quadMinHeadway_step_gap {α β vMax hBar₀ hTop x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hvMax : 0 < vMax) (hhBar₀ : 0 < hBar₀)
    (hx_lo : hBar₀ ≤ x) (hx_hi : x ≤ hTop) :
    quadMinHeadway α β vMax x ≤ x - vMax * hBar₀ / (vMax + α * hTop + β / hBar₀) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hhBar₀ hx_lo
  set A₀ := headwayQuadCoeffMin α β vMax x
  set D := Real.sqrt (A₀ ^ 2 + 4 * α * β)
  set U := vMax + α * x + β / x
  have hU_pos : 0 < U := by positivity
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg A₀])
  have hU_sq_sub : U ^ 2 - D ^ 2 = 4 * α * vMax * x := by
    have hD_sq : D ^ 2 = A₀ ^ 2 + 4 * α * β := Real.sq_sqrt (by nlinarith [sq_nonneg A₀])
    rw [hD_sq]
    dsimp [U, A₀]
    rw [headwayQuadCoeffMin_def]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring
  have hD_lt_U : D < U := by
    have h1 : D ^ 2 < U ^ 2 := by linarith [show 0 < 4 * α * vMax * x by positivity]
    nlinarith
  have h_gap_eq : (x - quadMinHeadway α β vMax x) * (U + D) = 2 * vMax * x := by
    have h_id : 2 * α * x - A₀ = U := by
      dsimp [U, A₀]
      rw [headwayQuadCoeffMin_def]
      ring
    have h2α_ne : (2 * α : ℝ) ≠ 0 := by positivity
    have hnum : (2 * α) * ((x - quadMinHeadway α β vMax x) * (U + D)) = (U - D) * (U + D) := by
      rw [quadMinHeadway_def]
      change (2 * α) * ((x - (A₀ + D) / (2 * α)) * (U + D)) = (U - D) * (U + D)
      field_simp
      rw [← h_id]
      ring
    have h_ud : (U - D) * (U + D) = (2 * α) * (2 * vMax * x) := by
      calc (U - D) * (U + D) = U ^ 2 - D ^ 2 := by ring
        _ = 4 * α * vMax * x := hU_sq_sub
        _ = (2 * α) * (2 * vMax * x) := by ring
    exact mul_left_cancel₀ h2α_ne (hnum.trans h_ud)
  have hU_le_top : U ≤ vMax + α * hTop + β / hBar₀ := by
    dsimp [U]
    have hdiv : β / x ≤ β / hBar₀ := div_le_div_of_nonneg_left hβ.le hhBar₀ hx_lo
    nlinarith
  have hUD_le : U + D ≤ 2 * (vMax + α * hTop + β / hBar₀) := by linarith
  have hden_top_pos : 0 < vMax + α * hTop + β / hBar₀ := by
    have : 0 ≤ α * hTop := mul_nonneg hα.le (le_trans hhBar₀.le (le_trans hx_lo hx_hi))
    positivity
  have h_gap_lb : vMax * hBar₀ / (vMax + α * hTop + β / hBar₀) ≤ x - quadMinHeadway α β vMax x := by
    have hnum_le : 2 * vMax * hBar₀ ≤ 2 * vMax * x := by nlinarith
    have hprod_le : (vMax * hBar₀) * (U + D) ≤ (2 * vMax * x) * (vMax + α * hTop + β / hBar₀) := by
      calc (vMax * hBar₀) * (U + D)
          ≤ (vMax * hBar₀) * (2 * (vMax + α * hTop + β / hBar₀)) :=
            mul_le_mul_of_nonneg_left hUD_le (by positivity)
        _ = (2 * vMax * hBar₀) * (vMax + α * hTop + β / hBar₀) := by ring
        _ ≤ (2 * vMax * x) * (vMax + α * hTop + β / hBar₀) :=
            mul_le_mul_of_nonneg_right hnum_le hden_top_pos.le
    rw [← h_gap_eq] at hprod_le
    rw [div_le_iff₀ hden_top_pos]
    have hUD_pos : 0 < U + D := by linarith
    have hmul : (vMax * hBar₀) * (U + D) ≤
        ((x - quadMinHeadway α β vMax x) * (vMax + α * hTop + β / hBar₀)) * (U + D) := by
      linarith
    exact le_of_mul_le_mul_right hmul hUD_pos
  linarith

/-- Over infinitely many vehicles ($k \in \mathbb{N}$), the uniform positive initial headway lower
bound $h_{k,0} \ge \underline{h}_0 > 0$ of Remark 3.8 (`rem_well_posed_inifitely_cars`) and the
inductive chain condition $h_{k+1,0} \le h_{k+1,\min}$ of Corollary 3.7 (`cor_well_posed_N_cars`)
are mutually contradictory: since $\underline{h}(x) < x$ uniformly on $[\underline{h}_0,
h_{2,\min}]$, the chain condition forces `inductiveMinHeadway` below $\underline{h}_0$ in
finitely many steps. -/
theorem infiniteVehicles_hBar_chain_contradiction
    {α β vMax hStarMin hBar₀ : ℝ} {h₀ : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hvMax : 0 < vMax) (hhBar₀ : 0 < hBar₀)
    (hh₀_ge : ∀ k : ℕ, hBar₀ ≤ h₀ k)
    (hChain : ∀ k : ℕ,
      h₀ k ≤ Nat.rec hStarMin (fun j _ ↦ inductiveMinHeadway α β vMax hStarMin h₀ j) k) :
    False := by
  let M : ℕ → ℝ := inductiveMinHeadway α β vMax hStarMin h₀
  have hM_ge : ∀ k : ℕ, hBar₀ ≤ M k := fun k ↦ le_trans (hh₀_ge (k + 1)) (hChain (k + 1))
  have hM_le0 : ∀ k : ℕ, M k ≤ M 0 := fun k ↦ inductiveMinHeadway_antitone (Nat.zero_le k)
  let δ : ℝ := vMax * hBar₀ / (vMax + α * M 0 + β / hBar₀)
  have hden_pos : 0 < vMax + α * M 0 + β / hBar₀ := by
    have : 0 < M 0 := lt_of_lt_of_le hhBar₀ (hM_ge 0)
    positivity
  have hδ_pos : 0 < δ := div_pos (mul_pos hvMax hhBar₀) hden_pos
  have hM_step : ∀ k : ℕ, M (k + 1) ≤ M k - δ := by
    intro k
    have hk_pos : 0 < h₀ (k + 1) := lt_of_lt_of_le hhBar₀ (hh₀_ge (k + 1))
    have hMk_pos : 0 < M k := lt_of_lt_of_le hhBar₀ (hM_ge k)
    have h_quad_mono : M (k + 1) ≤ quadMinHeadway α β vMax (M k) := by
      have h1 : M (k + 1) ≤ quadMinHeadway α β vMax (h₀ (k + 1)) := by
        dsimp [M]
        rw [inductiveMinHeadway_succ]
        exact min_le_left _ _
      exact le_trans h1
        (quadMinHeadway_monotoneOn hα hβ hk_pos hMk_pos (hChain (k + 1)))
    have h_gap := quadMinHeadway_step_gap hα hβ hvMax hhBar₀ (hM_ge k) (hM_le0 k)
    exact le_trans h_quad_mono h_gap
  have hM_linear : ∀ k : ℕ, M k ≤ M 0 - (k : ℝ) * δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hM_step k
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (M 0 / δ)
  have hK_mul : M 0 < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
  have hMK := hM_linear K
  linarith [hM_ge K]

/-- Infinite-vehicle dynamical counterexample refuting Remark 3.8 (`rem_well_posed_inifitely_cars`,
Eq. 3.16): extending `bandoFtL_hMin_counterexample` to $k \in \mathbb{N}$ with uniform initial
headways $h_{k,0} = 9/2 = \underline{h}_0 > 0$, every finite prefix $(0, \dots, N)$ solves
`IsBandoFtLSol` on every $[0, T]$ with $v_{k+1,0} \in [V(h_{k+2,\min}), v_{\max}]$, yet
$h_0(t_0) < 1 = \min\{\underline{h}(\underline{h}_0), V^{-1}(v_{\min})\}$. -/
theorem infiniteVehicles_hMin_counterexample :
    ∃ (V : OptimalVelocityFn) (α β l vMin hBar₀ : ℝ) (vLead : ℝ → ℝ)
      (x₀ v₀ : ℕ → ℝ) (x v : ℕ → ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < l ∧ V 0 < vMin ∧ vMin < V.vMax ∧ 0 < hBar₀ ∧
      ContinuousOn vLead (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax) ∧
      (∀ k : ℕ, hBar₀ ≤ x₀ k - x₀ (k + 1) - l) ∧
      (∀ k : ℕ,
        let hSeq : ℕ → ℝ := fun j ↦ x₀ j - x₀ (j + 1) - l
        v₀ (k + 1) ∈ Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)) V.vMax) ∧
      (∀ (N : ℕ) (T : ℝ), 0 < T →
        IsBandoFtLSol α β l V T vLead
          (fun i : Fin (N + 1) ↦ x₀ i.1) (fun i : Fin (N + 1) ↦ v₀ i.1)
          (fun i : Fin (N + 1) ↦ x i.1) (fun i : Fin (N + 1) ↦ v i.1)) ∧
      (∃ t : ℝ, 0 ≤ t ∧
        x 0 t - x 1 t - l < min (quadMinHeadway α β V.vMax hBar₀) (V.invVel vMin)) := by
  obtain ⟨V, α, β, l, vMin, vLead, xLead₀, x₀2, v₀2, xLead, x2, v2,
    _, _, _, _, hα, hβ, hl, hvMin_gt, hvMin_lt, hvLead_cont, hvLead_icc,
    hv₀2_mem, hh₀2_pos, _, hsol2, _, ⟨t₀, ht₀_nn, ht₀_lt⟩, _, _, _, _⟩ :=
    bandoFtL_hMin_counterexample
  let hBar₀ : ℝ := xLead₀ - x₀2 - l
  have hhBar₀ : 0 < hBar₀ := hh₀2_pos
  let x₀Inf : ℕ → ℝ := fun k ↦ x₀2 - ((k : ℕ) : ℝ) * (hBar₀ + l) + (hBar₀ + l)
  let v₀Inf : ℕ → ℝ := fun k ↦ if k = 0 then vLead 0 else if k = 1 then v₀2 else vMin
  have hx₀_0 : x₀Inf 0 = xLead₀ := by
    dsimp [x₀Inf, hBar₀]
    ring
  have hx₀_1 : x₀Inf 1 = x₀2 := by
    dsimp [x₀Inf, hBar₀]
    norm_num
  have hx₀_diff : ∀ k : ℕ, x₀Inf k - x₀Inf (k + 1) - l = hBar₀ := by
    intro k
    dsimp [x₀Inf]
    push_cast
    ring
  have hv₀_0 : v₀Inf 0 = vLead 0 := rfl
  have hv₀_1 : v₀Inf 1 = v₀2 := by simp [v₀Inf]
  have hvLead_0_vMax : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc 0 V.vMax := fun t ht ↦
    ⟨le_trans (V.nonneg le_rfl) (le_trans hvMin_gt.le (hvLead_icc t ht).1),
      (hvLead_icc t ht).2⟩
  have hv₀2_0_vMax : v₀2 ∈ Icc 0 V.vMax := by
    have hhMin_pos : 0 < hMin α β V.vMax hBar₀ (V.invVel vMin) :=
      hMin_pos hα hβ hhBar₀ (V.invVel_pos ⟨hvMin_gt, hvMin_lt⟩)
    exact ⟨le_trans (V.nonneg hhMin_pos.le) hv₀2_mem.1, hv₀2_mem.2⟩
  let StepState : (k : ℕ) → Type := fun k ↦
    { p : (ℝ → ℝ) × (ℝ → ℝ) //
      p.1 0 = x₀Inf k ∧
      p.2 0 = v₀Inf k ∧
      ContinuousOn p.2 (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → p.2 t ∈ Icc 0 V.vMax) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt p.1 (p.2 t) t) ∧
      (k = 0 → ∀ t : ℝ, 0 ≤ t → p.1 t = xLead t ∧ p.2 t = vLead t) }
  have hStep0 : StepState 0 :=
    ⟨(xLead, vLead), hx₀_0 ▸ hsol2.xLead_zero, hv₀_0, hvLead_cont, hvLead_0_vMax,
      fun t ht ↦ hsol2.hasDerivAt_xLead ht, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  let StepOut (k : ℕ) (s : StepState k) : Type :=
    { q : StepState (k + 1) //
      (∀ t : ℝ, 0 ≤ t → 0 < s.1.1 t - q.1.1 t - l) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt q.1.2
        (bandoAcc α β V (s.1.1 t - q.1.1 t - l) (q.1.2 t) (s.1.2 t)) t) ∧
      (k = 0 → ∀ t : ℝ, 0 ≤ t → q.1.1 t = x2 t ∧ q.1.2 t = v2 t) }
  have h_chain_step : ∀ (k : ℕ) (s : StepState k), Nonempty (StepOut k s) := by
    intro k s
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have hz := s.2.2.2.2.2.2 rfl
      have hx2_v : ∀ t : ℝ, 0 ≤ t → v2 t ∈ Icc 0 V.vMax := fun t ht ↦ by
        have hv_b := (twoVehicle_apriori_bounds_on_Icc (T := t + 1) hα hβ le_rfl
          (fun w hw ↦ hvLead_0_vMax w hw.1) hv₀2_0_vMax.1 hh₀2_pos hsol2 t
          ⟨ht, by linarith⟩).1
        rw [max_eq_left hv₀2_0_vMax.2] at hv_b
        exact hv_b
      refine ⟨⟨⟨(x2, v2), hx₀_1 ▸ hsol2.x_zero, hv₀_1 ▸ hsol2.v_zero,
        fun t ht ↦ (hsol2.hasDerivAt_v ht).continuousAt.continuousWithinAt,
        hx2_v, fun t ht ↦ hsol2.hasDerivAt_x ht, fun hk0 ↦ absurd hk0 one_ne_zero⟩,
        fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩
      · rw [(hz t ht).1]; exact hsol2.headway_pos ht
      · rw [(hz t ht).1, (hz t ht).2]; exact hsol2.hasDerivAt_v ht
    · have hv_next_nn : 0 ≤ v₀Inf (k + 1) := by
        simp only [v₀Inf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs
        · exact hv₀2_0_vMax.1
        · exact le_trans (V.nonneg le_rfl) hvMin_gt.le
      have hv_next_le : v₀Inf (k + 1) ≤ V.vMax := by
        simp only [v₀Inf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs
        · exact hv₀2_0_vMax.2
        · exact hvMin_lt.le
      have hh_diff_pos : 0 < x₀Inf k - x₀Inf (k + 1) - l := by
        rw [hx₀_diff]; exact hhBar₀
      obtain ⟨xL', x', v', hsol'⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := l)
        (V := V) (vLead := s.1.2) (xLead₀ := x₀Inf k) (x₀ := x₀Inf (k + 1))
        (v₀ := v₀Inf (k + 1)) hα hβ s.2.2.2.1 s.2.2.2.2.1 hv_next_nn hh_diff_pos
      have hxL'_eq : ∀ t : ℝ, 0 ≤ t → xL' t = s.1.1 t := by
        intro t ht
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun w hw ↦ hsol'.hasDerivAt_xLead (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hw).1)
          ((s.2.2.2.1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun w hw ↦ s.2.2.2.2.2.1 w (uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hw).1)
          ((s.2.2.2.1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
        rw [hsol'.xLead_zero] at h1
        rw [s.2.1] at h2
        linarith
      have hv'_b : ∀ t : ℝ, 0 ≤ t → v' t ∈ Icc 0 V.vMax := fun t ht ↦ by
        have hv_b := (twoVehicle_apriori_bounds_on_Icc (T := t + 1) hα hβ le_rfl
          (fun w hw ↦ s.2.2.2.2.1 w hw.1) hv_next_nn hh_diff_pos hsol' t
          ⟨ht, by linarith⟩).1
        rw [max_eq_left hv_next_le] at hv_b
        exact hv_b
      refine ⟨⟨⟨(x', v'), hsol'.x_zero, hsol'.v_zero,
        fun t ht ↦ (hsol'.hasDerivAt_v ht).continuousAt.continuousWithinAt,
        hv'_b, fun t ht ↦ hsol'.hasDerivAt_x ht, fun hk0 ↦ absurd hk0 (Nat.succ_ne_zero k)⟩,
        fun t ht ↦ ?_, fun t ht ↦ ?_, fun hk0 ↦ absurd hk0 hk_ne⟩⟩
      · rw [← hxL'_eq t ht]; exact hsol'.headway_pos ht
      · rw [← hxL'_eq t ht]; exact hsol'.hasDerivAt_v ht
  let nextStep (k : ℕ) (s : StepState k) : StepOut k s := Classical.choice (h_chain_step k s)
  let seq : ∀ k : ℕ, StepState k := fun k ↦ Nat.rec hStep0 (fun j s ↦ (nextStep j s).1) k
  let xInf : ℕ → ℝ → ℝ := fun k ↦ (seq k).1.1
  let vInf : ℕ → ℝ → ℝ := fun k ↦ (seq k).1.2
  have hx1_eq : ∀ t : ℝ, 0 ≤ t → xInf 1 t = x2 t := fun t ht ↦
    ((nextStep 0 hStep0).2.2.2 rfl t ht).1
  have hInitInf : ∀ k : ℕ,
      let hSeq : ℕ → ℝ := fun j ↦ x₀Inf j - x₀Inf (j + 1) - l
      v₀Inf (k + 1) ∈ Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)) V.vMax := by
    intro k hSeq
    have hSeq_pos : ∀ j : ℕ, 0 < hSeq j := fun j ↦ by
      dsimp [hSeq]
      rw [hx₀_diff]
      exact hhBar₀
    have hk_pos : 0 < inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k :=
      inductiveMinHeadway_pos hα hβ (V.invVel_pos ⟨hvMin_gt, hvMin_lt⟩) hSeq_pos k
    have hk_le : inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k ≤ V.invVel vMin :=
      inductiveMinHeadway_le_hStarMin k
    have hV_le : V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k) ≤ vMin := by
      calc V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)
          ≤ V (V.invVel vMin) := V.monotoneOn hk_pos.le (V.invVel_nonneg vMin) hk_le
        _ = vMin := V.apply_invVel ⟨hvMin_gt.le, hvMin_lt⟩
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have h0_eq : hSeq 0 = xLead₀ - x₀2 - l := by dsimp [hSeq]; exact hx₀_diff 0
      change v₀Inf 1 ∈ Icc (V (hMin α β V.vMax (hSeq 0) (V.invVel vMin))) V.vMax
      rw [h0_eq, hv₀_1]
      exact hv₀2_mem
    · have hv_eq : v₀Inf (k + 1) = vMin := by simp [v₀Inf, hk_ne]
      rw [hv_eq]
      exact ⟨hV_le, hvMin_lt.le⟩
  have hsolInf : ∀ (N : ℕ) (T : ℝ), 0 < T →
      IsBandoFtLSol α β l V T vLead
        (fun i : Fin (N + 1) ↦ x₀Inf i.1) (fun i : Fin (N + 1) ↦ v₀Inf i.1)
        (fun i : Fin (N + 1) ↦ xInf i.1) (fun i : Fin (N + 1) ↦ vInf i.1) := by
    intro N T hT
    refine
      { leader_vel := fun t ht ↦ ((seq 0).2.2.2.2.2.2 rfl t ht.1).2
        vel_nonneg := fun i t ht ↦ ((seq i.1).2.2.2.2.1 t ht.1).1
        headway_pos := fun k hk t ht ↦ (nextStep k (seq k)).2.1 t ht.1
        vel_integrable := fun i ↦
          ((seq i.1).2.2.2.1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
        pos_eq := fun i t ht ↦ by
          dsimp [xInf, vInf]
          have hc : ContinuousOn (seq i.1).1.2 (Icc 0 t) :=
            (seq i.1).2.2.2.1.mono (fun _ hs ↦ hs.1)
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ (seq i.1).2.2.2.2.2.1 s
              (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hs).1)
            (hc.intervalIntegrable_of_Icc ht.1)
          rw [(seq i.1).2.1] at hsub
          linarith
        acc_integrable := fun k hk ↦ by
          refine ContinuousOn.intervalIntegrable_of_Icc hT.le ?_
          have hx0_c : ContinuousOn (xInf k) (Icc 0 T) := fun t ht ↦
            ((seq k).2.2.2.2.2.1 t ht.1).continuousAt.continuousWithinAt
          have hx1_c : ContinuousOn (xInf (k + 1)) (Icc 0 T) := fun t ht ↦
            ((seq (k + 1)).2.2.2.2.2.1 t ht.1).continuousAt.continuousWithinAt
          have hv0_c : ContinuousOn (vInf k) (Icc 0 T) :=
            (seq k).2.2.2.1.mono Icc_subset_Ici_self
          have hv1_c : ContinuousOn (vInf (k + 1)) (Icc 0 T) :=
            (seq (k + 1)).2.2.2.1.mono Icc_subset_Ici_self
          have hh_c : ContinuousOn (fun t ↦ xInf k t - xInf (k + 1) t - l) (Icc 0 T) :=
            (hx0_c.sub hx1_c).sub continuousOn_const
          have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < xInf k t - xInf (k + 1) t - l := fun t ht ↦
            (nextStep k (seq k)).2.1 t ht.1
          have hV_c : ContinuousOn (fun t ↦ V (xInf k t - xInf (k + 1) t - l)) (Icc 0 T) :=
            V.continuousOn.comp hh_c fun t ht ↦ (hpos t ht).le
          have hden : ∀ t ∈ Icc (0 : ℝ) T, (xInf k t - xInf (k + 1) t - l) ^ 2 ≠ 0 :=
            fun t ht ↦ pow_ne_zero 2 (hpos t ht).ne'
          change ContinuousOn (fun t ↦ bandoAcc α β V (xInf k t - xInf (k + 1) t - l)
            (vInf (k + 1) t) (vInf k t)) (Icc 0 T)
          simp only [bandoAcc_apply]
          exact (continuousOn_const.mul (hV_c.sub hv1_c)).add
            (continuousOn_const.mul ((hv0_c.sub hv1_c).div (hh_c.pow 2) hden))
        vel_eq := fun k hk t ht ↦ by
          dsimp [xInf, vInf]
          change (nextStep k (seq k)).1.1.2 t = v₀Inf (k + 1) +
            ∫ s in (0 : ℝ)..t, bandoAcc α β V
              ((seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l)
              ((nextStep k (seq k)).1.1.2 s) ((seq k).1.2 s)
          have hx0_c : ContinuousOn (seq k).1.1 (Icc 0 t) := fun s hs ↦
            ((seq k).2.2.2.2.2.1 s hs.1).continuousAt.continuousWithinAt
          have hx1_c : ContinuousOn (nextStep k (seq k)).1.1.1 (Icc 0 t) := fun s hs ↦
            ((nextStep k (seq k)).1.2.2.2.2.2.1 s hs.1).continuousAt.continuousWithinAt
          have hv0_c : ContinuousOn (seq k).1.2 (Icc 0 t) :=
            (seq k).2.2.2.1.mono (fun _ hs ↦ hs.1)
          have hv1_c : ContinuousOn (nextStep k (seq k)).1.1.2 (Icc 0 t) :=
            (nextStep k (seq k)).1.2.2.2.1.mono (fun _ hs ↦ hs.1)
          have hh_c : ContinuousOn (fun s ↦
              (seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l) (Icc 0 t) :=
            (hx0_c.sub hx1_c).sub continuousOn_const
          have hpos : ∀ s ∈ Icc (0 : ℝ) t,
              0 < (seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l := fun s hs ↦
            (nextStep k (seq k)).2.1 s hs.1
          have hV_c : ContinuousOn (fun s ↦
              V ((seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l)) (Icc 0 t) :=
            V.continuousOn.comp hh_c fun s hs ↦ (hpos s hs).le
          have hden : ∀ s ∈ Icc (0 : ℝ) t,
              ((seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l) ^ 2 ≠ 0 := fun s hs ↦
            pow_ne_zero 2 (hpos s hs).ne'
          have hacc_c : ContinuousOn
              (fun s ↦ bandoAcc α β V ((seq k).1.1 s - (nextStep k (seq k)).1.1.1 s - l)
                ((nextStep k (seq k)).1.1.2 s) ((seq k).1.2 s)) (Icc 0 t) := by
            simp only [bandoAcc_apply]
            exact (continuousOn_const.mul (hV_c.sub hv1_c)).add
              (continuousOn_const.mul ((hv0_c.sub hv1_c).div (hh_c.pow 2) hden))
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ (nextStep k (seq k)).2.2.1 s
              (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hs).1)
            (hacc_c.intervalIntegrable_of_Icc ht.1)
          rw [(nextStep k (seq k)).1.2.2.1] at hsub
          linarith }
  have h_drop_inf : xInf 0 t₀ - xInf 1 t₀ - l <
      min (quadMinHeadway α β V.vMax hBar₀) (V.invVel vMin) := by
    have hx0_eq : xInf 0 t₀ = xLead t₀ := ((seq 0).2.2.2.2.2.2 rfl t₀ ht₀_nn).1
    have hx1_eq' : xInf 1 t₀ = x2 t₀ := hx1_eq t₀ ht₀_nn
    rw [hx0_eq, hx1_eq']
    have h_le : hMin α β V.vMax (xLead₀ - x₀2 - l) (V.invVel vMin) ≤
        min (quadMinHeadway α β V.vMax hBar₀) (V.invVel vMin) := by
      rw [hMin_def]
      exact min_le_min (le_of_eq (by dsimp [hBar₀])) (min_le_right _ _)
    exact lt_of_lt_of_le ht₀_lt h_le
  exact ⟨V, α, β, l, vMin, hBar₀, vLead, x₀Inf, v₀Inf, xInf, vInf,
    hα, hβ, hl, hvMin_gt, hvMin_lt, hhBar₀, hvLead_cont, hvLead_icc,
    fun k ↦ (hx₀_diff k).ge, hInitInf, hsolInf, ⟨t₀, ht₀_nn, h_drop_inf⟩⟩

end Papers.arxiv_2603_00300
