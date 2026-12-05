module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Papers.arxiv_2607_07152.IntersectionSpillback
public import Papers.arxiv_2607_07152.IntersectionTramLP
public import Papers.arxiv_2607_07152.TableOneStopBenchmark
public import Papers.arxiv_2607_07152.ValidationMetrics

/-!
# One-Node Signalized Intersection Case Studies and Metric Acceptance Witness

This module formalizes the one-node 4-way signalized intersection road water-filling, spillback,
and tramway LP scenarios from Section 4.1.2, together with a piecewise-continuous GEH and
normalized $L^2$ deviation acceptance benchmark, for `arXiv:2607.07152v1` under standard Lean
axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `fourWayRoadTurnRatio`, `sec412BottleneckLP`, `sec412BottleneckLP_conservation`,
  `sec412BottleneckLP_unsaturated_feasible`, `sec412BottleneckLP_peak_infeasible`.
* `sec412RoadIntersection`, `sec412RoadIntersection_linkDemandCap`,
  `sec412RoadIntersection_waterFill_analysis`,
  `sec412RoadIntersection_tramPriority_dissipation`.
* `sec412TramTurnIndicator`, `sec412TramwayLP`, `sec412TramwayLP_turnRatio_eq`,
  `sec412TramwayLP_conservation`, `sec412TramwayLP_merging_east`.
* `shiftedPiecewiseInflow`, `shiftedPiecewise_benchmark_acceptance`.

## Source correspondence

* Section 4.1:
  - One-node 4-way signalized intersection scenario: `fourWayRoadTurnRatio`, `sec412BottleneckLP`,
    `sec412RoadIntersection`, `sec412RoadIntersection_waterFill_analysis`,
    `sec412RoadIntersection_tramPriority_dissipation`, `sec412TramwayLP`,
    `sec412TramwayLP_merging_east`.
  - Benchmark acceptance witness (`GEH < 4` and `D < 1%`):
    `shiftedPiecewise_benchmark_acceptance`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_07152

/-! ### Section 4.1.2: One-node 4-way signalized intersection -/

/-- Four-way signalized intersection road turning matrix on `Fin 4` (`0 = N, 1 = S, 2 = W, 3 = E`),
splitting each incoming approach into `0.7` through flow and `0.3` right-turn flow. -/
noncomputable def fourWayRoadTurnRatio (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 7 / 10
  else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 3 / 10
  else 0

/-- Unfolding equation for `fourWayRoadTurnRatio`. -/
theorem fourWayRoadTurnRatio_def (i j : Fin 4) :
    fourWayRoadTurnRatio i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 7 / 10
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 3 / 10
      else 0 := rfl

/-- Nonnegativity of `fourWayRoadTurnRatio`. -/
theorem fourWayRoadTurnRatio_nonneg (i j : Fin 4) : 0 ≤ fourWayRoadTurnRatio i j := by
  rw [fourWayRoadTurnRatio_def]; split_ifs <;> norm_num

/-- Row-sum conservation of `fourWayRoadTurnRatio` (`0.7 + 0.3 = 1`). -/
theorem sum_fourWayRoadTurnRatio_eq_one (i : Fin 4) : ∑ j, fourWayRoadTurnRatio i j = 1 := by
  fin_cases i <;> rw [Fin.sum_univ_four] <;> norm_num [fourWayRoadTurnRatio_def]

/-- Column-sum balance of `fourWayRoadTurnRatio` (`0.7 + 0.3 = 1` on every outgoing link). -/
theorem sum_fourWayRoadTurnRatio_col_eq_one (j : Fin 4) : ∑ i, fourWayRoadTurnRatio i j = 1 := by
  fin_cases j <;> rw [Fin.sum_univ_four] <;> norm_num [fourWayRoadTurnRatio_def]

/-- Four-way intersection flow-allocation linear program (`TramwayLP (Fin 4) (Fin 4)`). -/
noncomputable def sec412BottleneckLP (sendRate eastSupply : ℝ) (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) : TramwayLP (Fin 4) (Fin 4) where
  sendBound := fun _ ↦ sendRate
  recvBound := fun j ↦ if j = 1 then 3 / 10 else if j = 3 then eastSupply else 1
  turnRatio := fourWayRoadTurnRatio
  sendBound_nonneg _ := hsend
  recvBound_nonneg j := by fin_cases j <;> [norm_num; norm_num; norm_num; simpa using heast]
  turnRatio_nonneg := fourWayRoadTurnRatio_nonneg
  sum_turnRatio_le_one i := (sum_fourWayRoadTurnRatio_eq_one i).le

/-- Unfolding projections for `sec412BottleneckLP`. -/
theorem sec412BottleneckLP_def (sendRate eastSupply : ℝ) (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) :
    (sec412BottleneckLP sendRate eastSupply hsend heast).sendBound = (fun _ ↦ sendRate) ∧
      (sec412BottleneckLP sendRate eastSupply hsend heast).recvBound =
        (fun j ↦ if j = 1 then 3 / 10 else if j = 3 then eastSupply else 1) ∧
      (sec412BottleneckLP sendRate eastSupply hsend heast).turnRatio = fourWayRoadTurnRatio :=
  ⟨rfl, rfl, rfl⟩

/-- Exact flow conservation on `sec412BottleneckLP` via `tramwayLP_conservation`. -/
theorem sec412BottleneckLP_conservation (sendRate eastSupply : ℝ) (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) (x : Fin 4 → ℝ) :
    ∑ j, tramwayInflow (sec412BottleneckLP sendRate eastSupply hsend heast) x j = ∑ i, x i :=
  tramwayLP_conservation _ (fun i ↦ by
    rw [(sec412BottleneckLP_def sendRate eastSupply hsend heast).2.2]
    exact sum_fourWayRoadTurnRatio_eq_one i) x

/-- Unsaturated (`1 / 5` veh/s) and post-`2400` s recovery (`3 / 10` veh/s) uniform feasibility. -/
theorem sec412BottleneckLP_unsaturated_feasible :
    Function.const (Fin 4) (720 / 3600 : ℝ) ∈
        tramwayLPFeasible (sec412BottleneckLP (720 / 3600) (3 / 10) (by norm_num) (by norm_num)) ∧
      Function.const (Fin 4) (1080 / 3600 : ℝ) ∈
        tramwayLPFeasible (sec412BottleneckLP (1080 / 3600) 1 (by norm_num) (by norm_num)) := by
  have hin : ∀ (P : TramwayLP (Fin 4) (Fin 4)) (q : ℝ),
      P.turnRatio = fourWayRoadTurnRatio →
      ∀ j, tramwayInflow P (Function.const (Fin 4) q) j = q := fun P q hturn j ↦ by
    rw [tramwayInflow_def, hturn,
      show ∑ i, fourWayRoadTurnRatio i j * Function.const (Fin 4) q i =
          (∑ i, fourWayRoadTurnRatio i j) * q by simp [Function.const_apply, Finset.sum_mul],
      sum_fourWayRoadTurnRatio_col_eq_one j, one_mul]
  constructor
  · rw [mem_tramwayLPFeasible_iff]
    refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [(sec412BottleneckLP_def _ _ _ _).1]; norm_num
    · rw [hin _ _ (sec412BottleneckLP_def _ _ _ _).2.2 j, (sec412BottleneckLP_def _ _ _ _).2.1]
      fin_cases j <;> norm_num
  · rw [mem_tramwayLPFeasible_iff]
    refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [(sec412BottleneckLP_def _ _ _ _).1]; norm_num
    · rw [hin _ _ (sec412BottleneckLP_def _ _ _ _).2.2 j, (sec412BottleneckLP_def _ _ _ _).2.1]
      fin_cases j <;> norm_num

/-- Peak-demand bottleneck (`[1200, 2400)` s, `2 / 5` veh/s): infeasible under `3 / 10` supply. -/
theorem sec412BottleneckLP_peak_infeasible :
    let P := sec412BottleneckLP (1440 / 3600) (3 / 10) (by norm_num) (by norm_num)
    let qPeak := (1440 / 3600 : ℝ)
    (3 / 10 : ℝ) < qPeak ∧
      tramwayInflow P (Function.const (Fin 4) qPeak) 1 = 2 / 5 ∧
      tramwayInflow P (Function.const (Fin 4) qPeak) 3 = 2 / 5 ∧
      Function.const (Fin 4) qPeak ∉ tramwayLPFeasible P ∧
      Function.const (Fin 4) (3 / 10 : ℝ) ∈ tramwayLPFeasible P := by
  intro P qPeak
  have hPdef := sec412BottleneckLP_def (1440 / 3600) (3 / 10) (by norm_num) (by norm_num)
  have hin : ∀ (q : ℝ) (j : Fin 4), tramwayInflow P (Function.const (Fin 4) q) j = q := fun q j ↦ by
    rw [tramwayInflow_def, hPdef.2.2,
      show ∑ i, fourWayRoadTurnRatio i j * Function.const (Fin 4) q i =
          (∑ i, fourWayRoadTurnRatio i j) * q by simp [Function.const_apply, Finset.sum_mul],
      sum_fourWayRoadTurnRatio_col_eq_one j, one_mul]
  have hq : qPeak = 2 / 5 := by norm_num [qPeak]
  have h1 : tramwayInflow P (Function.const (Fin 4) qPeak) 1 = 2 / 5 := by rw [hin, hq]
  have h3 : tramwayInflow P (Function.const (Fin 4) qPeak) 3 = 2 / 5 := by rw [hin, hq]
  have hnot : Function.const (Fin 4) qPeak ∉ tramwayLPFeasible P := by
    intro hmem; rw [mem_tramwayLPFeasible_iff] at hmem
    have hrecv := hmem.2.2 1; rw [h1, hPdef.2.1] at hrecv; norm_num at hrecv
  have hfeas : Function.const (Fin 4) (3 / 10 : ℝ) ∈ tramwayLPFeasible P := by
    rw [mem_tramwayLPFeasible_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_, fun j ↦ ?_⟩
    · rw [hPdef.1]; norm_num
    · rw [hin, hPdef.2.1]; fin_cases j <;> norm_num
  exact ⟨by norm_num [qPeak], h1, h3, hnot, hfeas⟩

/-- Four-way signalized road intersection (`0 = N, 1 = S, 2 = W, 3 = E`) with through/right turn
splits `0.7` / `0.3`, uniform approach demand `sendRate`, South supply `3 / 10`, and East supply
`eastSupply`. -/
noncomputable def sec412RoadIntersection (sendRate eastSupply : ℝ) (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) : RoadIntersection (Fin 4) (Fin 4) where
  turn := fourWayRoadTurnRatio
  sat := fourWayRoadTurnRatio
  qSend _ := sendRate
  qRecv j := if j = 1 then 3 / 10 else if j = 3 then eastSupply else 1
  turn_nonneg := fourWayRoadTurnRatio_nonneg
  sat_nonneg := fourWayRoadTurnRatio_nonneg
  qSend_nonneg _ := hsend
  qRecv_nonneg j := by fin_cases j <;> [norm_num; norm_num; norm_num; simpa using heast]
  sum_turn_le_one i := (sum_fourWayRoadTurnRatio_eq_one i).le

/-- Unfolding projections for `sec412RoadIntersection`. -/
theorem sec412RoadIntersection_def (sendRate eastSupply : ℝ) (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) :
    (sec412RoadIntersection sendRate eastSupply hsend heast).turn = fourWayRoadTurnRatio ∧
      (sec412RoadIntersection sendRate eastSupply hsend heast).sat = fourWayRoadTurnRatio ∧
      (sec412RoadIntersection sendRate eastSupply hsend heast).qSend = (fun _ ↦ sendRate) ∧
      (sec412RoadIntersection sendRate eastSupply hsend heast).qRecv =
        (fun j ↦ if j = 1 then 3 / 10 else if j = 3 then eastSupply else 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact demand cap on `sec412RoadIntersection` is `min sendRate 1`. -/
theorem sec412RoadIntersection_linkDemandCap {sendRate eastSupply : ℝ} (hsend : 0 ≤ sendRate)
    (heast : 0 ≤ eastSupply) (i : Fin 4) :
    linkDemandCap (sec412RoadIntersection sendRate eastSupply hsend heast) i = min sendRate 1 := by
  let N := sec412RoadIntersection sendRate eastSupply hsend heast
  refine le_antisymm ?_ ((le_linkDemandCap_iff N i (min sendRate 1)).mpr ⟨min_le_left _ _, ?_⟩)
  · refine csInf_le ⟨0, ?_⟩ ?_
    · rintro x (rfl | ⟨j, _, rfl⟩)
      · exact hsend
      · exact div_nonneg (fourWayRoadTurnRatio_nonneg i j) (fourWayRoadTurnRatio_nonneg i j)
    · rcases le_total sendRate 1 with hle | hge
      · rw [min_eq_left hle]; exact Set.mem_insert _ _
      · rw [min_eq_right hge]
        obtain ⟨j, hjpos⟩ : ∃ j : Fin 4, 0 < fourWayRoadTurnRatio i j := by
          fin_cases i <;> [exact ⟨1, by norm_num [fourWayRoadTurnRatio_def]⟩;
            exact ⟨0, by norm_num [fourWayRoadTurnRatio_def]⟩;
            exact ⟨3, by norm_num [fourWayRoadTurnRatio_def]⟩;
            exact ⟨2, by norm_num [fourWayRoadTurnRatio_def]⟩]
        refine Set.mem_insert_of_mem _ ⟨j, hjpos, ?_⟩
        simp [sec412RoadIntersection, div_self hjpos.ne']
  · intro j
    calc N.turn i j * min sendRate 1 ≤ N.turn i j * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (N.turn_nonneg i j)
      _ = N.sat i j := by simp [N, sec412RoadIntersection]

private lemma fin4_eq (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

private lemma stepLinkCap_eq_zero_of_eq_zero {N : RoadIntersection (Fin 4) (Fin 4)} {i : Fin 4}
    (h0 : linkDemandCap N i = 0) :
    stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i = 0 := by
  have hnn : ∀ x ∈ insert (0 : ℝ)
      ((fun j ↦ N.qRecv j / activeTurnSum N Finset.univ j) '' {j | 0 < N.turn i j}), 0 ≤ x := by
    rintro x (rfl | ⟨j, _, rfl⟩)
    · exact le_rfl
    · dsimp only; rw [activeTurnSum_def]
      exact div_nonneg (N.qRecv_nonneg j) (Finset.sum_nonneg fun i' _ ↦ N.turn_nonneg i' j)
  rw [stepLinkCap_def, h0]
  exact le_antisymm (csInf_le ⟨0, hnn⟩ (Set.mem_insert _ _))
    (le_csInf (Set.insert_nonempty _ _) hnn)

private lemma sInf_insert_pair_eq_min (s a b : ℝ) :
    sInf ({s, a, b} : Set ℝ) = min s (min a b) := by
  refine le_antisymm (le_min (csInf_le (Set.Finite.bddBelow (by simp)) (by simp))
    (le_min (csInf_le (Set.Finite.bddBelow (by simp)) (by simp))
      (csInf_le (Set.Finite.bddBelow (by simp)) (by simp))))
    (le_csInf (Set.insert_nonempty _ _) ?_)
  rintro x (rfl | rfl | rfl)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma sec412RoadIntersection_turnPos_sets {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) :
    let N := sec412RoadIntersection s e hs he
    {j : Fin 4 | 0 < N.turn 0 j} = {1, 2} ∧
      {j : Fin 4 | 0 < N.turn 1 j} = {0, 3} ∧
      {j : Fin 4 | 0 < N.turn 2 j} = {1, 3} ∧
      {j : Fin 4 | 0 < N.turn 3 j} = {0, 2} := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext j; fin_cases j <;> norm_num [N, sec412RoadIntersection, fourWayRoadTurnRatio_def])

private lemma sec412RoadIntersection_step4_eval (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsge : (3 / 10 : ℝ) ≤ s) :
    let Ns := sec412RoadIntersection s (3 / 10) hs0 (by norm_num)
    waterFill Ns 0 = 3 / 10 ∧ waterFill Ns 1 = 3 / 10 ∧
      waterFill Ns 2 = 3 / 10 ∧ waterFill Ns 3 = s := by
  intro Ns
  have hd : ∀ i, linkDemandCap Ns i = s := fun i ↦ by
    rw [sec412RoadIntersection_linkDemandCap, min_eq_left hs1]
  rcases eq_or_lt_of_le hsge with rfl | hlt
  · have hall : ∀ i, waterFill Ns i = 3 / 10 := fun i ↦ by
      refine (waterFill_eq_linkDemandCap_of_sum_le Ns (fun j ↦ ?_) i).trans (hd i)
      simp_rw [hd, ← Finset.sum_mul]
      change (∑ i, fourWayRoadTurnRatio i j) * (3 / 10) ≤ Ns.qRecv j
      rw [sum_fourWayRoadTurnRatio_col_eq_one j, one_mul]
      fin_cases j <;> simp [Ns, sec412RoadIntersection] <;> norm_num
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  · have hact_univ : ∀ j, activeTurnSum Ns Finset.univ j = 1 := fun j ↦ by
      rw [activeTurnSum_def]; exact sum_fourWayRoadTurnRatio_col_eq_one j
    obtain ⟨hJ0, hJ1, hJ2, hJ3⟩ :=
      sec412RoadIntersection_turnPos_sets hs0 (by norm_num : (0 : ℝ) ≤ 3 / 10)
    change {j | 0 < Ns.turn 0 j} = {1, 2} at hJ0
    change {j | 0 < Ns.turn 1 j} = {0, 3} at hJ1
    change {j | 0 < Ns.turn 2 j} = {1, 3} at hJ2
    change {j | 0 < Ns.turn 3 j} = {0, 2} at hJ3
    have hcap1 : ∀ i, stepLinkCap Ns (linkDemandCap Ns) Finset.univ Ns.qRecv i =
        if i = 3 then s else 3 / 10 := fun i ↦ by
      rw [stepLinkCap_def]; simp_rw [hd, hact_univ, div_one]
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · rw [hJ0, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ns, sec412RoadIntersection, hsge]; norm_num
      · rw [hJ1, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ns, sec412RoadIntersection, hsge]; norm_num
      · rw [hJ2, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ns, sec412RoadIntersection, hsge]
      · rw [hJ3, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ns, sec412RoadIntersection, hs1]
    have htwo := waterFill_eq_of_two_rounds Ns {0, 1, 2} {3} (by simp) (by simp)
      (fun i ↦ by fin_cases i <;> decide)
      (c₁ := 3 / 10) (c₂ := s)
      (fun i hi ↦ by rw [hcap1 i, ite_eq_right (by fin_cases i <;> simp_all)])
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hcap1 3, ite_eq_left rfl]; exact hlt)
      (fun i hi ↦ ?_)
    · exact ⟨htwo.1 0 (by simp), htwo.1 1 (by simp), htwo.1 2 (by simp), htwo.2 3 (by simp)⟩
    · rw [Finset.mem_singleton.mp hi, stepLinkCap_def, hd 3, hJ3, Set.image_pair,
        sInf_insert_pair_eq_min]
      have ha0 : activeTurnSum Ns {3} 0 = 3 / 10 := by
        simp [activeTurnSum_def, Ns, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have ha2 : activeTurnSum Ns {3} 2 = 7 / 10 := by
        simp [activeTurnSum_def, Ns, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have hr0 : (Ns.qRecv 0 - ∑ i' ∈ ({0, 1, 2} : Finset (Fin 4)), Ns.turn i' 0 * (3 / 10)) /
          activeTurnSum Ns {3} 0 = 79 / 30 := by
        rw [ha0]; norm_num [Ns, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have hr2 : (Ns.qRecv 2 - ∑ i' ∈ ({0, 1, 2} : Finset (Fin 4)), Ns.turn i' 2 * (3 / 10)) /
          activeTurnSum Ns {3} 2 = 91 / 70 := by
        rw [ha2]; norm_num [Ns, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      rw [hr0, hr2]
      exact min_eq_left (le_min (hs1.trans (by norm_num)) (hs1.trans (by norm_num)))

/-- Exact `waterFill` analysis on `sec412RoadIntersection` (`0 = N, 1 = S, 2 = W, 3 = E`,
`0.7` through + `0.3` right turn, `0.3` bottleneck supply on South `j = 1` and East `j = 3`) across
unsaturated (`1 / 5` veh/s), peak (`2 / 5` veh/s), demand-invariant, high-demand, `3 / 10` veh/s
recovery, South outgoing (`j = 1`) spillback blocking (blocking downstream approaches North `0` and
West `2`, plus conflicting East `3`), and East outgoing (`j = 3`) spillback (`cBuf = 3 / 100`,
preserving full row sums on `{0, 3}` while North `0` saturates South's `33 / 100` buffered supply
at `33 / 70 < 1`). -/
theorem sec412RoadIntersection_waterFill_analysis :
    let NUnsat := sec412RoadIntersection (1 / 5) (3 / 10) (by norm_num) (by norm_num)
    let NPeak := sec412RoadIntersection (2 / 5) (3 / 10) (by norm_num) (by norm_num)
    let NPeakDemandInv : RoadIntersection (Fin 4) (Fin 4) :=
      { turn := fourWayRoadTurnRatio, sat := fourWayRoadTurnRatio
        qSend := fun i ↦ if i = 3 then 2 / 5 else 1, qRecv := NPeak.qRecv
        turn_nonneg := fourWayRoadTurnRatio_nonneg, sat_nonneg := fourWayRoadTurnRatio_nonneg
        qSend_nonneg := fun i ↦ by fin_cases i <;> norm_num
        qRecv_nonneg := NPeak.qRecv_nonneg
        sum_turn_le_one := fun i ↦ (sum_fourWayRoadTurnRatio_eq_one i).le }
    let NPeakHighDemand := sec412RoadIntersection 1 (3 / 10) (by norm_num) (by norm_num)
    let NPost := sec412RoadIntersection (3 / 10) 1 (by norm_num) (by norm_num)
    let εSouth : Fin 4 → ℝ := fun j ↦ if j = 1 then 1 else 0
    let conflictsSouth : Fin 4 → Fin 4 → Prop := fun i j ↦ i = 3 ∧ j = 1
    let NSpillSouth := spillbackActiveIntersection NPeak (fun _ _ ↦ False) εSouth
      (by norm_num : (0 : ℝ) ≤ 3 / 100)
    let NSpillSouthGrid := spillbackActiveIntersection NPeak conflictsSouth εSouth
      (by norm_num : (0 : ℝ) ≤ 3 / 100)
    let εEast : Fin 4 → ℝ := fun j ↦ if j = 3 then 1 else 0
    let NSpillEast := spillbackActiveIntersection NPeakHighDemand (fun _ _ ↦ False) εEast
      (by norm_num : (0 : ℝ) ≤ 3 / 100)
    (∀ i, waterFill NUnsat i = 1 / 5) ∧
      (waterFill NPeak 0 = 3 / 10 ∧ waterFill NPeak 1 = 3 / 10 ∧
        waterFill NPeak 2 = 3 / 10 ∧ waterFill NPeak 3 = 2 / 5) ∧
      (∑ i, waterFillFlow NPeak i 1 = 3 / 10 ∧ ∑ i, waterFillFlow NPeak i 3 = 3 / 10) ∧
      (∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
        waterFill NPeak i < linkDemandCap NPeak i ∧
          ∃ j, 0 < NPeak.turn i j ∧ ∑ i', waterFillFlow NPeak i' j = NPeak.qRecv j) ∧
      waterFill NPeakDemandInv = waterFill NPeak ∧
      (waterFill NPeakHighDemand 0 = 3 / 10 ∧ waterFill NPeakHighDemand 1 = 3 / 10 ∧
        waterFill NPeakHighDemand 2 = 3 / 10 ∧ waterFill NPeakHighDemand 3 = 1) ∧
      waterFill NPost = (fun _ ↦ 3 / 10) ∧
      waterFill (sec412RoadIntersection (3 / 10) 2 (by norm_num) (by norm_num)) =
        waterFill NPost ∧
      (waterFill NSpillSouth 0 = 0 ∧ waterFill NSpillSouth 2 = 0 ∧
        ∀ j ∈ spillbackActiveOutgoing εSouth,
          ∑ i, waterFillFlow NSpillSouth i j ≤ NPeak.qRecv j + 3 / 100) ∧
      (waterFill NSpillSouthGrid 0 = 0 ∧ waterFill NSpillSouthGrid 2 = 0 ∧
        waterFill NSpillSouthGrid 3 = 0) ∧
      (spillbackActiveIncoming NPeakHighDemand (fun _ _ ↦ False) (spillbackActiveOutgoing εEast) =
          ({0, 3} : Set (Fin 4)) ∧
        (∀ i ∈ ({0, 3} : Set (Fin 4)), ∑ j, NSpillEast.turn i j = 1) ∧
        waterFill NSpillEast 1 = 0 ∧ waterFill NSpillEast 2 = 0 ∧
        waterFill NSpillEast 0 = 33 / 70 ∧
        ∑ i', waterFillFlow NSpillEast i' 1 = NPeakHighDemand.qRecv 1 + 3 / 100) := by
  intro NUnsat NPeak NPeakDemandInv NPeakHighDemand NPost εSouth conflictsSouth NSpillSouth
    NSpillSouthGrid εEast NSpillEast
  have hunif : ∀ (s e : ℝ) (hs : 0 ≤ s) (he : 0 ≤ e) (hs1 : s ≤ 1)
      (hqr : ∀ j, s ≤ (sec412RoadIntersection s e hs he).qRecv j) (i : Fin 4),
      waterFill (sec412RoadIntersection s e hs he) i = s := by
    intro s e hs he hs1 hqr i
    let N := sec412RoadIntersection s e hs he
    have hcap : ∀ i', linkDemandCap N i' = s := fun i' ↦ by
      rw [sec412RoadIntersection_linkDemandCap, min_eq_left hs1]
    refine (waterFill_eq_linkDemandCap_of_sum_le N (fun j ↦ ?_) i).trans (hcap i)
    simp_rw [hcap, ← Finset.sum_mul]
    change (∑ i', fourWayRoadTurnRatio i' j) * s ≤ N.qRecv j
    rw [sum_fourWayRoadTurnRatio_col_eq_one j, one_mul]; exact hqr j
  have hUnSat : ∀ i : Fin 4, waterFill NUnsat i = 1 / 5 := hunif (1 / 5) (3 / 10)
    (by norm_num) (by norm_num) (by norm_num) fun j ↦ by
      fin_cases j <;> simp [sec412RoadIntersection] <;> norm_num
  have hPost : ∀ i : Fin 4, waterFill NPost i = 3 / 10 := hunif (3 / 10) 1
    (by norm_num) (by norm_num) (by norm_num) fun j ↦ by
      fin_cases j <;> simp [sec412RoadIntersection] <;> norm_num
  have hPostFun : waterFill NPost = fun _ ↦ 3 / 10 := funext hPost
  have hPostSupInv :
      waterFill (sec412RoadIntersection (3 / 10) 2 (by norm_num) (by norm_num)) =
        waterFill NPost := by
    refine waterFill_supply_invariant rfl rfl rfl (fun j ↦ ?_) (fun j ↦ ?_)
    · fin_cases j <;> simp [NPost, sec412RoadIntersection]
    · fin_cases j
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · right; rw [Fin.sum_univ_four]
        simp only [Fin.isValue, waterFillFlow_apply, hPostFun]
        norm_num [NPost, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  obtain ⟨hP0, hP1, hP2, hP3⟩ :=
    sec412RoadIntersection_step4_eval (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hH0, hH1, hH2, hH3⟩ :=
    sec412RoadIntersection_step4_eval 1 (by norm_num) (by norm_num) (by norm_num)
  have hSupS : ∑ i, waterFillFlow NPeak i 1 = 3 / 10 := by
    rw [Fin.sum_univ_four]; simp only [waterFillFlow_apply]
    change NPeak.turn 0 1 * waterFill NPeak 0 + NPeak.turn 1 1 * waterFill NPeak 1 +
      NPeak.turn 2 1 * waterFill NPeak 2 + NPeak.turn 3 1 * waterFill NPeak 3 = 3 / 10
    rw [hP0, hP1, hP2, hP3]; norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hSupE : ∑ i, waterFillFlow NPeak i 3 = 3 / 10 := by
    rw [Fin.sum_univ_four]; simp only [waterFillFlow_apply]
    change NPeak.turn 0 3 * waterFill NPeak 0 + NPeak.turn 1 3 * waterFill NPeak 1 +
      NPeak.turn 2 3 * waterFill NPeak 2 + NPeak.turn 3 3 * waterFill NPeak 3 = 3 / 10
    rw [hP0, hP1, hP2, hP3]; norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hHF_sub : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      waterFill NPeak i < linkDemandCap NPeak i ∧
        ∃ j, 0 < NPeak.turn i j ∧ ∑ i', waterFillFlow NPeak i' j = NPeak.qRecv j := by
    intro i hi
    have hlt : waterFill NPeak i < linkDemandCap NPeak i := by
      rw [sec412RoadIntersection_linkDemandCap]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hP0]; norm_num
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hP1]; norm_num
        · rw [Finset.mem_singleton.mp hi, hP2]; norm_num
    exact ⟨hlt, waterFill_holding_free NPeak hlt⟩
  have hDemInv : waterFill NPeakDemandInv = waterFill NPeak := by
    refine waterFill_demand_invariant rfl rfl rfl (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> simp [NPeakDemandInv, NPeak, sec412RoadIntersection] <;> norm_num
    · fin_cases i
      · exact Or.inr (hHF_sub 0 (by simp)).1
      · exact Or.inr (hHF_sub 1 (by simp)).1
      · exact Or.inr (hHF_sub 2 (by simp)).1
      · exact Or.inl (by simp [NPeakDemandInv, NPeak, sec412RoadIntersection])
  have hS0 : (0 : Fin 4) ∉
      spillbackActiveIncoming NPeak (fun _ _ ↦ False) (spillbackActiveOutgoing εSouth) := by
    intro h; have h1 := (h 1 (by simp [εSouth])).1
    norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h1
  have hS2 : (2 : Fin 4) ∉
      spillbackActiveIncoming NPeak (fun _ _ ↦ False) (spillbackActiveOutgoing εSouth) := by
    intro h; have h1 := (h 1 (by simp [εSouth])).1
    norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h1
  have hSG0 : (0 : Fin 4) ∉
      spillbackActiveIncoming NPeak conflictsSouth (spillbackActiveOutgoing εSouth) := by
    intro h; have h1 := (h 1 (by simp [εSouth])).1
    norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h1
  have hSG2 : (2 : Fin 4) ∉
      spillbackActiveIncoming NPeak conflictsSouth (spillbackActiveOutgoing εSouth) := by
    intro h; have h1 := (h 1 (by simp [εSouth])).1
    norm_num [NPeak, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h1
  have hSG3 : (3 : Fin 4) ∉
      spillbackActiveIncoming NPeak conflictsSouth (spillbackActiveOutgoing εSouth) := by
    intro h; exact (h 1 (by simp [εSouth])).2 ⟨rfl, rfl⟩
  have hIEast :
      spillbackActiveIncoming NPeakHighDemand (fun _ _ ↦ False) (spillbackActiveOutgoing εEast) =
        ({0, 3} : Set (Fin 4)) := by
    ext i; fin_cases i <;> constructor
    · intro _; simp
    · intro _ j hj
      have hj3 : j = 3 := by by_contra hne; exact hj (by simp [εEast, hne])
      subst hj3; simp [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def]
    · intro h; have h3 := (h 3 (by simp [εEast])).1
      norm_num [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h3
    · intro h; simp at h
    · intro h; have h3 := (h 3 (by simp [εEast])).1
      norm_num [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def] at h3
    · intro h; simp at h
    · intro _; simp
    · intro _ j hj
      have hj3 : j = 3 := by by_contra hne; exact hj (by simp [εEast, hne])
      subst hj3; simp [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hEastRow : ∀ i ∈ ({0, 3} : Set (Fin 4)), ∑ j, NSpillEast.turn i j = 1 := by
    intro i hi
    have hi' : i ∈ spillbackActiveIncoming NPeakHighDemand (fun _ _ ↦ False)
        (spillbackActiveOutgoing εEast) := hIEast.symm ▸ hi
    rw [sum_spillbackActiveIntersection_turn_of_mem _ _ _ _ hi']
    exact sum_fourWayRoadTurnRatio_eq_one i
  have hE1 : waterFill NSpillEast 1 = 0 :=
    waterFill_spillbackActive_of_notMem NPeakHighDemand _ εEast _ (by rw [hIEast]; simp)
  have hE2 : waterFill NSpillEast 2 = 0 :=
    waterFill_spillbackActive_of_notMem NPeakHighDemand _ εEast _ (by rw [hIEast]; simp)
  have h0_mem : (0 : Fin 4) ∈ spillbackActiveIncoming NPeakHighDemand (fun _ _ ↦ False)
      (spillbackActiveOutgoing εEast) := by rw [hIEast]; simp
  have h3_mem : (3 : Fin 4) ∈ spillbackActiveIncoming NPeakHighDemand (fun _ _ ↦ False)
      (spillbackActiveOutgoing εEast) := by rw [hIEast]; simp
  have hcapE0 : linkDemandCap NSpillEast 0 = 1 := by
    rw [linkDemandCap_spillbackActive_of_mem _ _ _ _ h0_mem, sec412RoadIntersection_linkDemandCap,
      min_self]
  have hcapE3 : linkDemandCap NSpillEast 3 = 1 := by
    rw [linkDemandCap_spillbackActive_of_mem _ _ _ _ h3_mem, sec412RoadIntersection_linkDemandCap,
      min_self]
  have htE0 : ∀ j, NSpillEast.turn 0 j = fourWayRoadTurnRatio 0 j :=
    spillbackActiveIntersection_turn_of_mem NPeakHighDemand _ εEast _ h0_mem
  have htE3 : ∀ j, NSpillEast.turn 3 j = fourWayRoadTurnRatio 3 j :=
    spillbackActiveIntersection_turn_of_mem NPeakHighDemand _ εEast _ h3_mem
  have hE_flow1 : ∑ i', waterFillFlow NSpillEast i' 1 = (7 / 10 : ℝ) * waterFill NSpillEast 0 := by
    rw [Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, hE1, hE2, htE0 1, htE3 1]
    norm_num [fourWayRoadTurnRatio_def]
  have hE0_le : waterFill NSpillEast 0 ≤ 33 / 70 := by
    have hs := waterFill_spillbackActive_supply_feasible NPeakHighDemand (fun _ _ ↦ False) εEast
      (by norm_num : (0 : ℝ) ≤ 3 / 100) (j := 1) (by simp [εEast])
    have hqr1 : NPeakHighDemand.qRecv 1 = 3 / 10 := rfl
    change ∑ i', waterFillFlow NSpillEast i' 1 ≤ NPeakHighDemand.qRecv 1 + 3 / 100 at hs
    rw [hE_flow1, hqr1] at hs; linarith
  have hE0_eq : waterFill NSpillEast 0 = 33 / 70 := by
    refine le_antisymm hE0_le (le_of_not_gt fun hlt ↦ ?_)
    have hlt1 : waterFill NSpillEast 0 < linkDemandCap NSpillEast 0 := by linarith [hcapE0]
    obtain ⟨j, _, hjpos, hexh⟩ :=
      waterFill_spillbackActive_holding_free NPeakHighDemand _ εEast _ hlt1
    change ∑ i', waterFillFlow NSpillEast i' j = NPeakHighDemand.qRecv j + 3 / 100 at hexh
    have hE3_le : waterFill NSpillEast 3 ≤ 1 :=
      (waterFill_le_demandCap NSpillEast 3).trans_eq hcapE3
    rcases fin4_eq j with rfl | rfl | rfl | rfl
    · norm_num [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def] at hjpos
    · have hqr1 : NPeakHighDemand.qRecv 1 = 3 / 10 := rfl
      rw [hE_flow1, hqr1] at hexh; linarith
    · have hqr2 : NPeakHighDemand.qRecv 2 = 1 := rfl
      rw [Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply, waterFillFlow_apply,
        waterFillFlow_apply, hE1, hE2, htE0 2, htE3 2, hqr2] at hexh
      norm_num [fourWayRoadTurnRatio_def] at hexh; linarith
    · norm_num [NPeakHighDemand, sec412RoadIntersection, fourWayRoadTurnRatio_def] at hjpos
  have hE_sat1 : ∑ i', waterFillFlow NSpillEast i' 1 = NPeakHighDemand.qRecv 1 + 3 / 100 := by
    have hqr1 : NPeakHighDemand.qRecv 1 = 3 / 10 := rfl
    rw [hE_flow1, hE0_eq, hqr1]; norm_num
  exact ⟨hUnSat, ⟨hP0, hP1, hP2, hP3⟩, ⟨hSupS, hSupE⟩, hHF_sub, hDemInv, ⟨hH0, hH1, hH2, hH3⟩,
    hPostFun, hPostSupInv,
    ⟨waterFill_spillbackActive_of_notMem _ _ _ _ hS0,
      waterFill_spillbackActive_of_notMem _ _ _ _ hS2,
      fun j hj ↦ waterFill_spillbackActive_supply_feasible _ _ _ _ hj⟩,
    ⟨waterFill_spillbackActive_of_notMem _ _ _ _ hSG0,
      waterFill_spillbackActive_of_notMem _ _ _ _ hSG2,
      waterFill_spillbackActive_of_notMem _ _ _ _ hSG3⟩,
    ⟨hIEast, hEastRow, hE1, hE2, hE0_eq, hE_sat1⟩⟩

/-- Queue-dissipation regime (`2400` s–`2600` s) on `sec412RoadIntersection` (`0 = N, 1 = S,
2 = W, 3 = E`, queued incoming demands `qSend = 1`, South bottleneck `qRecv 1 = 3 / 10`) when East
outgoing (`j = 3`) has tramway priority (`Otram = {3}`, prioritizing incoming approaches
`incomingToOutgoing N {3} = {1, 2}`, South and West):
* Under single-stage symmetric `waterFill`, South's `3 / 10` bottleneck caps both North (`0`) and
  West (`2`) at `3 / 10` (leaving East outgoing inflow at `51 / 100 < 1` even when East supply is
  `1`).
* Under two-stage `tramPriorityWaterFill · {3}` at full East recovery (`eastSupply = 1`), South
  (`1`) and West (`2`) rise to `1` and saturate East outgoing supply `1`, exhausting South's
  `3 / 10` supply so North's (`0`) outflow drops strictly from `3 / 10` to `0`.
* Under partial East recovery (`eastSupply = 4 / 5`), South (`1`) and West (`2`) rise to
  `4 / 5 > 3 / 10`, leaving residual South supply `3 / 50 > 0` and strictly reducing North's (`0`)
  outflow from `3 / 10` to `3 / 35` (`0 < 3 / 35 < 3 / 10`). -/
theorem sec412RoadIntersection_tramPriority_dissipation :
    let NFull := sec412RoadIntersection 1 1 (by norm_num) (by norm_num)
    let NPart := sec412RoadIntersection 1 (4 / 5) (by norm_num) (by norm_num)
    let Otram : Set (Fin 4) := {3}
    incomingToOutgoing NFull Otram = ({1, 2} : Set (Fin 4)) ∧
      incomingToOutgoing NPart Otram = ({1, 2} : Set (Fin 4)) ∧
      (waterFill NFull 0 = 3 / 10 ∧ waterFill NFull 2 = 3 / 10 ∧
        ∑ i, waterFillFlow NFull i 3 = 51 / 100) ∧
      (waterFill NPart 0 = 3 / 10 ∧ waterFill NPart 2 = 3 / 10) ∧
      (tramPriorityWaterFill NFull Otram 1 = 1 ∧ tramPriorityWaterFill NFull Otram 2 = 1 ∧
        ∑ i, tramPriorityWaterFillFlow NFull Otram i 3 = 1 ∧
        (residualIntersection NFull ({1, 2} : Set (Fin 4))).qRecv 1 = 0 ∧
        tramPriorityWaterFill NFull Otram 0 = 0 ∧
        tramPriorityWaterFill NFull Otram 0 < waterFill NFull 0) ∧
      (tramPriorityWaterFill NPart Otram 1 = 4 / 5 ∧ tramPriorityWaterFill NPart Otram 2 = 4 / 5 ∧
        (residualIntersection NPart ({1, 2} : Set (Fin 4))).qRecv 1 = 3 / 50 ∧
        tramPriorityWaterFill NPart Otram 0 = 3 / 35 ∧
        0 < tramPriorityWaterFill NPart Otram 0 ∧
        tramPriorityWaterFill NPart Otram 0 < waterFill NPart 0) := by
  intro NFull NPart Otram
  have hP_eq : ∀ (e : ℝ) (he : 0 ≤ e),
      incomingToOutgoing (sec412RoadIntersection 1 e (by norm_num) he) Otram =
        ({1, 2} : Set (Fin 4)) := fun e he ↦ by
    ext i; fin_cases i <;> simp [Otram, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hSym : ∀ (e : ℝ) (he : 0 ≤ e) (he45 : 4 / 5 ≤ e) (he1 : e ≤ 1),
      let Ne := sec412RoadIntersection 1 e (by norm_num) he
      waterFill Ne 0 = 3 / 10 ∧ waterFill Ne 1 = 1 ∧
        waterFill Ne 2 = 3 / 10 ∧ waterFill Ne 3 = 1 := by
    intro e he he45 he1 Ne
    have hd : ∀ i, linkDemandCap Ne i = 1 := fun i ↦ by
      rw [sec412RoadIntersection_linkDemandCap, min_self]
    have hact_univ : ∀ j, activeTurnSum Ne Finset.univ j = 1 := fun j ↦ by
      rw [activeTurnSum_def]; exact sum_fourWayRoadTurnRatio_col_eq_one j
    obtain ⟨hJ0, hJ1, hJ2, hJ3⟩ :=
      sec412RoadIntersection_turnPos_sets (by norm_num : (0 : ℝ) ≤ 1) he
    change {j | 0 < Ne.turn 0 j} = {1, 2} at hJ0
    change {j | 0 < Ne.turn 1 j} = {0, 3} at hJ1
    change {j | 0 < Ne.turn 2 j} = {1, 3} at hJ2
    change {j | 0 < Ne.turn 3 j} = {0, 2} at hJ3
    have hcap1 : ∀ i, stepLinkCap Ne (linkDemandCap Ne) Finset.univ Ne.qRecv i =
        if i = 0 ∨ i = 2 then 3 / 10 else if i = 1 then e else 1 := fun i ↦ by
      rw [stepLinkCap_def]; simp_rw [hd, hact_univ, div_one]
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · rw [hJ0, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ne, sec412RoadIntersection]; norm_num
      · rw [hJ1, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ne, sec412RoadIntersection, min_eq_right he1]
      · rw [hJ2, Set.image_pair, sInf_insert_pair_eq_min]
        simp [Ne, sec412RoadIntersection,
          min_eq_left ((by norm_num : (3 / 10 : ℝ) ≤ 4 / 5).trans he45)]; norm_num
      · rw [hJ3, Set.image_pair, sInf_insert_pair_eq_min]; simp [Ne, sec412RoadIntersection]
    have htwo := waterFill_eq_of_two_rounds Ne {0, 2} {1, 3} (by simp) (by simp)
      (fun i ↦ by fin_cases i <;> decide)
      (c₁ := 3 / 10) (c₂ := 1)
      (fun i hi ↦ by rw [hcap1 i]; fin_cases i <;> simp_all)
      (fun i hi ↦ by rw [hcap1 i]; fin_cases i <;> simp_all <;> linarith)
      (fun i hi ↦ ?_)
    · exact ⟨htwo.1 0 (by simp), htwo.2 1 (by simp), htwo.1 2 (by simp), htwo.2 3 (by simp)⟩
    · have ha0 : activeTurnSum Ne {1, 3} 0 = 1 := by
        simp [activeTurnSum_def, Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]; norm_num
      have ha2 : activeTurnSum Ne {1, 3} 2 = 7 / 10 := by
        simp [activeTurnSum_def, Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have ha3 : activeTurnSum Ne {1, 3} 3 = 3 / 10 := by
        simp [activeTurnSum_def, Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have hr0 : (Ne.qRecv 0 - ∑ i' ∈ ({0, 2} : Finset (Fin 4)), Ne.turn i' 0 * (3 / 10)) /
          activeTurnSum Ne {1, 3} 0 = 1 := by
        rw [ha0]; norm_num [Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have hr2 : (Ne.qRecv 2 - ∑ i' ∈ ({0, 2} : Finset (Fin 4)), Ne.turn i' 2 * (3 / 10)) /
          activeTurnSum Ne {1, 3} 2 = 91 / 70 := by
        rw [ha2]; norm_num [Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have hr3 : 1 ≤ (Ne.qRecv 3 - ∑ i' ∈ ({0, 2} : Finset (Fin 4)), Ne.turn i' 3 * (3 / 10)) /
          activeTurnSum Ne {1, 3} 3 := by
        rw [ha3]
        have hsum3 : ∑ i' ∈ ({0, 2} : Finset (Fin 4)), Ne.turn i' 3 * (3 / 10) = 21 / 100 := by
          norm_num [Ne, sec412RoadIntersection, fourWayRoadTurnRatio_def]
        have hqr3 : Ne.qRecv 3 = e := by simp [Ne, sec412RoadIntersection]
        rw [hsum3, hqr3]; linarith
      rcases Finset.mem_insert.mp hi with rfl | hi3
      · rw [stepLinkCap_def, hd 1, hJ1, Set.image_pair, sInf_insert_pair_eq_min, hr0]
        exact min_eq_left (le_min le_rfl hr3)
      · rw [Finset.mem_singleton.mp hi3, stepLinkCap_def, hd 3, hJ3, Set.image_pair,
          sInf_insert_pair_eq_min, hr0, hr2]
        norm_num
  obtain ⟨hF0, hF1, hF2, hF3⟩ := hSym 1 (by norm_num) (by norm_num) le_rfl
  change waterFill NFull 0 = 3 / 10 at hF0; change waterFill NFull 1 = 1 at hF1
  change waterFill NFull 2 = 3 / 10 at hF2; change waterFill NFull 3 = 1 at hF3
  obtain ⟨hP0, _, hP2, _⟩ := hSym (4 / 5) (by norm_num) le_rfl (by norm_num)
  change waterFill NPart 0 = 3 / 10 at hP0; change waterFill NPart 2 = 3 / 10 at hP2
  have htFull : NFull.turn = fourWayRoadTurnRatio := rfl
  have htPart : NPart.turn = fourWayRoadTurnRatio := rfl
  have hFullIn3 : ∑ i, waterFillFlow NFull i 3 = 51 / 100 := by
    rw [Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, hF0, hF1, hF2, hF3, htFull]
    norm_num [fourWayRoadTurnRatio_def]
  let P12 : Set (Fin 4) := {1, 2}
  have hStage1Full : ∀ i, waterFill (restrictIncoming NFull P12) i =
      if i ∈ P12 then 1 else 0 := by
    have hcap : ∀ i, linkDemandCap (restrictIncoming NFull P12) i = if i ∈ P12 then 1 else 0 := by
      intro i; by_cases hi : i ∈ P12
      · rw [ite_eq_left hi, linkDemandCap_restrictIncoming_of_mem NFull P12 hi,
          sec412RoadIntersection_linkDemandCap, min_self]
      · rw [ite_eq_right hi, linkDemandCap_restrictIncoming_of_notMem NFull P12 hi]
    intro i; refine (waterFill_eq_linkDemandCap_of_sum_le _ (fun j ↦ ?_) i).trans (hcap i)
    rw [Fin.sum_univ_four]; simp only [Fin.isValue, hcap, P12]
    fin_cases j <;> norm_num [NFull, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hResFull1 : (residualIntersection NFull P12).qRecv 1 = 0 := by
    rw [residualIntersection_qRecv, Fin.sum_univ_four]
    simp only [Fin.isValue, waterFillFlow_apply, restrictIncoming_turn, hStage1Full, P12]
    norm_num [NFull, sec412RoadIntersection, fourWayRoadTurnRatio_def]
  have hStage2Full0 : waterFill (residualIntersection NFull P12) 0 = 0 := by
    refine le_antisymm ?_ (waterFill_nonneg _ 0)
    have hs := waterFill_supply_feasible (residualIntersection NFull P12) 1
    have h1z : waterFill (residualIntersection NFull P12) 1 = 0 :=
      waterFill_residualIntersection_of_mem NFull P12 (by simp [P12])
    have h2z : waterFill (residualIntersection NFull P12) 2 = 0 :=
      waterFill_residualIntersection_of_mem NFull P12 (by simp [P12])
    have h3nn : 0 ≤ waterFillFlow (residualIntersection NFull P12) 3 1 :=
      waterFillFlow_nonneg _ 3 1
    rw [hResFull1, Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, waterFillFlow_apply, residualIntersection_turn, htFull, h1z, h2z] at hs
    rw [waterFillFlow_apply, residualIntersection_turn, htFull] at h3nn
    norm_num [fourWayRoadTurnRatio_def] at hs h3nn; linarith
  have htpFull1 : tramPriorityWaterFill NFull Otram 1 = 1 := by
    rw [tramPriorityWaterFill_def, hP_eq 1 (by norm_num),
      priorityWaterFill_of_mem NFull P12 (by simp [P12]), hStage1Full 1]; simp [P12]
  have htpFull2 : tramPriorityWaterFill NFull Otram 2 = 1 := by
    rw [tramPriorityWaterFill_def, hP_eq 1 (by norm_num),
      priorityWaterFill_of_mem NFull P12 (by simp [P12]), hStage1Full 2]; simp [P12]
  have htpFull0 : tramPriorityWaterFill NFull Otram 0 = 0 := by
    rw [tramPriorityWaterFill_def, hP_eq 1 (by norm_num),
      priorityWaterFill_of_notMem NFull P12 (by simp [P12]), hStage2Full0]
  have htpFullIn3 : ∑ i, tramPriorityWaterFillFlow NFull Otram i 3 = 1 := by
    rw [Fin.sum_univ_four, tramPriorityWaterFillFlow_apply, tramPriorityWaterFillFlow_apply,
      tramPriorityWaterFillFlow_apply, tramPriorityWaterFillFlow_apply, htpFull0, htpFull1,
      htpFull2, htFull]
    norm_num [fourWayRoadTurnRatio_def]
  let NPart₁ := restrictIncoming NPart P12
  obtain ⟨_, hJP1, hJP2, _⟩ := sec412RoadIntersection_turnPos_sets (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 4 / 5)
  change {j | 0 < NPart.turn 1 j} = {0, 3} at hJP1
  change {j | 0 < NPart.turn 2 j} = {1, 3} at hJP2
  have hcapP1 : ∀ i, linkDemandCap NPart₁ i = if i ∈ P12 then 1 else 0 := fun i ↦ by
    by_cases hi : i ∈ P12
    · rw [ite_eq_left hi, linkDemandCap_restrictIncoming_of_mem NPart P12 hi,
        sec412RoadIntersection_linkDemandCap, min_self]
    · rw [ite_eq_right hi, linkDemandCap_restrictIncoming_of_notMem NPart P12 hi]
  have hStage1Part :
      waterFill NPart₁ 0 = 0 ∧ waterFill NPart₁ 1 = 4 / 5 ∧
        waterFill NPart₁ 2 = 4 / 5 ∧ waterFill NPart₁ 3 = 0 := by
    have hact_univ : ∀ j, activeTurnSum NPart₁ Finset.univ j = 1 := fun j ↦ by
      rw [activeTurnSum_def]; exact sum_fourWayRoadTurnRatio_col_eq_one j
    have htP1 : NPart₁.turn = NPart.turn := rfl
    have hqrP1 : NPart₁.qRecv = NPart.qRecv := rfl
    have hstep1 : ∀ i, stepLinkCap NPart₁ (linkDemandCap NPart₁) Finset.univ NPart₁.qRecv i =
        if i = 1 then 4 / 5 else if i = 2 then 3 / 10 else 0 := fun i ↦ by
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · exact (stepLinkCap_eq_zero_of_eq_zero (by simp [hcapP1, P12])).trans (by simp)
      · rw [stepLinkCap_def, htP1, hqrP1, hJP1, Set.image_pair]
        simp_rw [hact_univ, div_one]; rw [hcapP1 1, sInf_insert_pair_eq_min]
        simp [P12, NPart, sec412RoadIntersection]; norm_num
      · rw [stepLinkCap_def, htP1, hqrP1, hJP2, Set.image_pair]
        simp_rw [hact_univ, div_one]; rw [hcapP1 2, sInf_insert_pair_eq_min]
        simp [P12, NPart, sec412RoadIntersection]; norm_num
      · exact (stepLinkCap_eq_zero_of_eq_zero (by simp [hcapP1, P12])).trans (by simp)
    have htwo := waterFill_eq_of_two_rounds NPart₁ {0, 3} {1, 2} (by simp) (by simp)
      (fun i ↦ by fin_cases i <;> decide)
      (c₁ := 0) (c₂ := 4 / 5)
      (fun i hi ↦ by rw [hstep1 i]; fin_cases i <;> simp_all)
      (fun i hi ↦ by rw [hstep1 i]; fin_cases i <;> simp_all)
      (fun i hi ↦ ?_)
    · exact ⟨htwo.1 0 (by simp), htwo.2 1 (by simp), htwo.2 2 (by simp), htwo.1 3 (by simp)⟩
    · have hr_eq : (fun j ↦ NPart₁.qRecv j -
          ∑ i' ∈ ({0, 3} : Finset (Fin 4)), NPart₁.turn i' j * 0) = NPart.qRecv := by
        ext j; simp [hqrP1]
      rw [hr_eq]
      have ha0 : activeTurnSum NPart₁ {1, 2} 0 = 7 / 10 := by
        simp [activeTurnSum_def, NPart₁, NPart, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have ha1 : activeTurnSum NPart₁ {1, 2} 1 = 3 / 10 := by
        simp [activeTurnSum_def, NPart₁, NPart, sec412RoadIntersection, fourWayRoadTurnRatio_def]
      have ha3 : activeTurnSum NPart₁ {1, 2} 3 = 1 := by
        simp [activeTurnSum_def, NPart₁, NPart, sec412RoadIntersection, fourWayRoadTurnRatio_def]
        norm_num
      rcases Finset.mem_insert.mp hi with rfl | hi2
      · rw [stepLinkCap_def, htP1, hcapP1 1, hJP1, Set.image_pair,
          sInf_insert_pair_eq_min, ha0, ha3]
        simp [P12, NPart, sec412RoadIntersection]; norm_num
      · rw [Finset.mem_singleton.mp hi2, stepLinkCap_def, htP1, hcapP1 2, hJP2,
          Set.image_pair, sInf_insert_pair_eq_min, ha1, ha3]
        simp [P12, NPart, sec412RoadIntersection]; norm_num
  have hResPart1 : (residualIntersection NPart P12).qRecv 1 = 3 / 50 := by
    have hqr1 : NPart.qRecv 1 = 3 / 10 := rfl
    rw [residualIntersection_qRecv, Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, waterFillFlow_apply]
    change NPart.qRecv 1 - (NPart.turn 0 1 * waterFill NPart₁ 0 +
      NPart.turn 1 1 * waterFill NPart₁ 1 + NPart.turn 2 1 * waterFill NPart₁ 2 +
      NPart.turn 3 1 * waterFill NPart₁ 3) = 3 / 50
    rw [hStage1Part.1, hStage1Part.2.1, hStage1Part.2.2.1, hStage1Part.2.2.2, hqr1, htPart]
    norm_num [fourWayRoadTurnRatio_def]
  have hResPart2 : (residualIntersection NPart P12).qRecv 2 = 1 := by
    have hqr2 : NPart.qRecv 2 = 1 := rfl
    rw [residualIntersection_qRecv, Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, waterFillFlow_apply]
    change NPart.qRecv 2 - (NPart.turn 0 2 * waterFill NPart₁ 0 +
      NPart.turn 1 2 * waterFill NPart₁ 1 + NPart.turn 2 2 * waterFill NPart₁ 2 +
      NPart.turn 3 2 * waterFill NPart₁ 3) = 1
    rw [hStage1Part.1, hStage1Part.2.1, hStage1Part.2.2.1, hStage1Part.2.2.2, hqr2, htPart]
    norm_num [fourWayRoadTurnRatio_def]
  let NPart₂ := residualIntersection NPart P12
  have htP2 : NPart₂.turn = fourWayRoadTurnRatio := rfl
  have hP2_flow1 : ∑ i', waterFillFlow NPart₂ i' 1 = (7 / 10 : ℝ) * waterFill NPart₂ 0 := by
    have h1z : waterFill NPart₂ 1 = 0 :=
      waterFill_residualIntersection_of_mem NPart P12 (by simp [P12])
    have h2z : waterFill NPart₂ 2 = 0 :=
      waterFill_residualIntersection_of_mem NPart P12 (by simp [P12])
    rw [Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply, waterFillFlow_apply,
      waterFillFlow_apply, h1z, h2z, htP2]
    norm_num [fourWayRoadTurnRatio_def]
  have hStage2Part0_le : waterFill NPart₂ 0 ≤ 3 / 35 := by
    have hs := waterFill_supply_feasible NPart₂ 1
    change ∑ i', waterFillFlow NPart₂ i' 1 ≤ (residualIntersection NPart P12).qRecv 1 at hs
    rw [hP2_flow1, hResPart1] at hs; linarith
  have hStage2Part0 : waterFill NPart₂ 0 = 3 / 35 := by
    refine le_antisymm hStage2Part0_le (le_of_not_gt fun hlt ↦ ?_)
    have hcap0 : linkDemandCap NPart₂ 0 = 1 := by
      rw [linkDemandCap_residualIntersection_of_notMem NPart P12 (by simp [P12]),
        sec412RoadIntersection_linkDemandCap, min_self]
    have hcap3 : linkDemandCap NPart₂ 3 = 1 := by
      rw [linkDemandCap_residualIntersection_of_notMem NPart P12 (by simp [P12]),
        sec412RoadIntersection_linkDemandCap, min_self]
    have h3_le : waterFill NPart₂ 3 ≤ 1 := (waterFill_le_demandCap NPart₂ 3).trans_eq hcap3
    obtain ⟨j, hjpos, hexh⟩ := waterFill_holding_free NPart₂ (by linarith : waterFill NPart₂ 0 < _)
    rw [htP2] at hjpos
    change ∑ i', waterFillFlow NPart₂ i' j = (residualIntersection NPart P12).qRecv j at hexh
    rcases fin4_eq j with rfl | rfl | rfl | rfl
    · norm_num [fourWayRoadTurnRatio_def] at hjpos
    · rw [hP2_flow1, hResPart1] at hexh; linarith
    · have h1z : waterFill NPart₂ 1 = 0 :=
        waterFill_residualIntersection_of_mem NPart P12 (by simp [P12])
      have h2z : waterFill NPart₂ 2 = 0 :=
        waterFill_residualIntersection_of_mem NPart P12 (by simp [P12])
      rw [Fin.sum_univ_four, waterFillFlow_apply, waterFillFlow_apply, waterFillFlow_apply,
        waterFillFlow_apply, h1z, h2z, htP2, hResPart2] at hexh
      norm_num [fourWayRoadTurnRatio_def] at hexh; linarith
    · norm_num [fourWayRoadTurnRatio_def] at hjpos
  have htpPart1 : tramPriorityWaterFill NPart Otram 1 = 4 / 5 := by
    rw [tramPriorityWaterFill_def, hP_eq (4 / 5) (by norm_num),
      priorityWaterFill_of_mem NPart P12 (by simp [P12]), hStage1Part.2.1]
  have htpPart2 : tramPriorityWaterFill NPart Otram 2 = 4 / 5 := by
    rw [tramPriorityWaterFill_def, hP_eq (4 / 5) (by norm_num),
      priorityWaterFill_of_mem NPart P12 (by simp [P12]), hStage1Part.2.2.1]
  have htpPart0 : tramPriorityWaterFill NPart Otram 0 = 3 / 35 := by
    rw [tramPriorityWaterFill_def, hP_eq (4 / 5) (by norm_num),
      priorityWaterFill_of_notMem NPart P12 (by simp [P12]), hStage2Part0]
  exact ⟨hP_eq 1 (by norm_num), hP_eq (4 / 5) (by norm_num),
    ⟨hF0, hF2, hFullIn3⟩, ⟨hP0, hP2⟩,
    ⟨htpFull1, htpFull2, htpFullIn3, hResFull1, htpFull0, by rw [htpFull0, hF0]; norm_num⟩,
    ⟨htpPart1, htpPart2, hResPart1, htpPart0, by rw [htpPart0]; norm_num,
      by rw [htpPart0, hP0]; norm_num⟩⟩

/-- Scheduled binary tramway turning indicators `e i j τ ∈ {0, 1}` on `[0, 7]` representing two
bidirectional tram lines (`0 = N`, `1 = S`, `2 = W`, `3 = E`): Line 1 (`480` s interval, `3`
departures per `1440` s) runs `N ↔ E`, Line 2 (`360` s interval, `4` departures per `1440` s)
runs `W ↔ E`, and South (`1`) routes trivially with zero tram demand. -/
noncomputable def sec412TramTurnIndicator (i j : Fin 4) (τ : ℝ) : ℝ :=
  if i = 0 then (if j = 3 then 1 else 0)
  else if i = 1 then (if j = 1 then 1 else 0)
  else if i = 2 then (if j = 3 then 1 else 0)
  else if τ ≤ 3 then (if j = 0 then 1 else 0) else (if j = 2 then 1 else 0)

/-- Unfolding equation for `sec412TramTurnIndicator`. -/
theorem sec412TramTurnIndicator_def (i j : Fin 4) (τ : ℝ) :
    sec412TramTurnIndicator i j τ =
      if i = 0 then (if j = 3 then 1 else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else if i = 2 then (if j = 3 then 1 else 0)
      else if τ ≤ 3 then (if j = 0 then 1 else 0) else (if j = 2 then 1 else 0) :=
  rfl

private lemma intervalIntegrable_ite_le_three_zero_seven (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 3 then a else b) volume 0 7 := by
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 3 then a else b) volume 0 3 :=
    (intervalIntegrable_const (c := a)).congr fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hτ; exact (ite_eq_left hτ.2).symm
  have h2 : IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 3 then a else b) volume 3 7 :=
    (intervalIntegrable_const (c := b)).congr fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (3 : ℝ) ≤ 7)] at hτ
      exact (ite_eq_right (not_le_of_gt hτ.1)).symm
  exact h1.trans h2

private lemma integral_ite_le_three_zero_seven (a b : ℝ) :
    (∫ τ in (0 : ℝ)..7, (if τ ≤ 3 then a else b)) = 3 * a + 4 * b := by
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 3 then a else b) volume 0 3 :=
    (intervalIntegrable_const (c := a)).congr fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hτ; exact (ite_eq_left hτ.2).symm
  have h2 : IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 3 then a else b) volume 3 7 :=
    (intervalIntegrable_const (c := b)).congr fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (3 : ℝ) ≤ 7)] at hτ
      exact (ite_eq_right (not_le_of_gt hτ.1)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have heq1 : (∫ τ in (0 : ℝ)..3, (if τ ≤ 3 then a else b)) = ∫ _ in (0 : ℝ)..3, a :=
    intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hτ; exact ite_eq_left hτ.2
  have heq2 : (∫ τ in (3 : ℝ)..7, (if τ ≤ 3 then a else b)) = ∫ _ in (3 : ℝ)..7, b :=
    intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun _ hτ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (3 : ℝ) ≤ 7)] at hτ
      exact ite_eq_right (not_le_of_gt hτ.1)
  rw [heq1, heq2, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]; ring

/-- Integrability of `sec412TramTurnIndicator i j` on `[0, 7]`. -/
theorem intervalIntegrable_sec412TramTurnIndicator (i j : Fin 4) :
    IntervalIntegrable (sec412TramTurnIndicator i j) volume 0 7 := by
  by_cases hi0 : i = 0
  · rw [show sec412TramTurnIndicator i j = fun _ ↦ if j = 3 then (1 : ℝ) else 0 by
      ext τ; rw [sec412TramTurnIndicator_def, ite_eq_left hi0]]; exact intervalIntegrable_const
  · by_cases hi1 : i = 1
    · rw [show sec412TramTurnIndicator i j = fun _ ↦ if j = 1 then (1 : ℝ) else 0 by
        ext τ; rw [sec412TramTurnIndicator_def, ite_eq_right hi0, ite_eq_left hi1]]
      exact intervalIntegrable_const
    · by_cases hi2 : i = 2
      · rw [show sec412TramTurnIndicator i j = fun _ ↦ if j = 3 then (1 : ℝ) else 0 by
          ext τ
          rw [sec412TramTurnIndicator_def, ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2]]
        exact intervalIntegrable_const
      · rw [show sec412TramTurnIndicator i j = fun τ ↦
            if τ ≤ 3 then (if j = 0 then (1 : ℝ) else 0) else (if j = 2 then 1 else 0) by
          ext τ
          rw [sec412TramTurnIndicator_def, ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2]]
        exact intervalIntegrable_ite_le_three_zero_seven _ _

/-- Nonnegativity of `sec412TramTurnIndicator i j τ`. -/
theorem sec412TramTurnIndicator_nonneg (i j : Fin 4) (τ : ℝ) :
    0 ≤ sec412TramTurnIndicator i j τ := by
  rw [sec412TramTurnIndicator_def]; split_ifs <;> norm_num

/-- Integrated tramway intersection linear program built via `TramwayLP.ofIntegratedRatio` from
`sec412TramTurnIndicator` over `[0, 7]`, with `sendBound` `(3, 0, 4, 7)` (two-line tram counts on
`N, S, W, E`) and `recvBound` `(5, 1, 5, 7)`. -/
noncomputable def sec412TramwayLP : TramwayLP (Fin 4) (Fin 4) :=
  TramwayLP.ofIntegratedRatio
    (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 4 else 7)
    (fun j ↦ if j = 1 then 1 else if j = 3 then 7 else 5)
    sec412TramTurnIndicator 7
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    intervalIntegrable_sec412TramTurnIndicator (fun i j τ _ ↦ sec412TramTurnIndicator_nonneg i j τ)

/-- Unfolding equation for `sec412TramwayLP`. -/
theorem sec412TramwayLP_def :
    sec412TramwayLP =
      TramwayLP.ofIntegratedRatio
        (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 4 else 7)
        (fun j ↦ if j = 1 then 1 else if j = 3 then 7 else 5)
        sec412TramTurnIndicator 7
        (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
        intervalIntegrable_sec412TramTurnIndicator
        (fun i j τ _ ↦ sec412TramTurnIndicator_nonneg i j τ) :=
  rfl

/-- Exact integrated tramway turning proportions in `sec412TramwayLP`: `N → E` (`1`), `W → E` (`1`),
`E → N` (`3 / 7`), `E → W` (`4 / 7`), and `S → S` (`1`). -/
theorem sec412TramwayLP_turnRatio_eq (i j : Fin 4) :
    sec412TramwayLP.turnRatio i j =
      if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 1) then 1
      else if i = 3 ∧ j = 0 then 3 / 7
      else if i = 3 ∧ j = 2 then 4 / 7
      else 0 := by
  rw [sec412TramwayLP_def, TramwayLP.ofIntegratedRatio_turnRatio]
  have hsum : ∀ i' τ, ∑ j' : Fin 4, sec412TramTurnIndicator i' j' τ = 1 := fun i' τ ↦ by
    fin_cases i' <;> rw [Fin.sum_univ_four] <;> simp only [Fin.isValue]
    · simp [sec412TramTurnIndicator_def]
    · simp [sec412TramTurnIndicator_def]
    · simp [sec412TramTurnIndicator_def]
    · by_cases h : τ ≤ 3 <;> simp [sec412TramTurnIndicator_def, h]
  have hden : ∀ i', (∫ τ in (0 : ℝ)..7, ∑ j', sec412TramTurnIndicator i' j' τ) = 7 := fun i' ↦ by
    simp_rw [hsum i', intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num
  have hnum : (∫ τ in (0 : ℝ)..7, sec412TramTurnIndicator i j τ) =
      if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 1) then 7
      else if i = 3 ∧ j = 0 then 3
      else if i = 3 ∧ j = 2 then 4
      else 0 := by
    by_cases hi0 : i = 0
    · subst hi0; simp only [sec412TramTurnIndicator_def, ↓reduceIte,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      by_cases hj3 : j = 3 <;> simp [hj3]
    · by_cases hi1 : i = 1
      · subst hi1; simp only [sec412TramTurnIndicator_def, hi0, ↓reduceIte,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        by_cases hj1 : j = 1 <;> simp [hj1]
      · by_cases hi2 : i = 2
        · subst hi2; simp only [sec412TramTurnIndicator_def, hi0, hi1, ↓reduceIte,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          by_cases hj3 : j = 3 <;> simp [hj3]
        · have hi3 : i = 3 := by fin_cases i <;> simp_all
          subst hi3
          rw [show (fun τ ↦ sec412TramTurnIndicator 3 j τ) = fun τ ↦
              if τ ≤ 3 then (if j = 0 then (1 : ℝ) else 0) else (if j = 2 then 1 else 0) by
            ext τ; rw [sec412TramTurnIndicator_def]; rfl, integral_ite_le_three_zero_seven]
          by_cases hj0 : j = 0 <;> by_cases hj2 : j = 2 <;> simp [hj0, hj2]
  by_cases hpos : 0 < ∫ τ in (0 : ℝ)..7, sec412TramTurnIndicator i j τ
  · rw [tramwayIntegratedRatio_of_pos hpos, hnum, hden]; split_ifs <;> norm_num
  · rw [tramwayIntegratedRatio_of_nonpos (le_of_not_gt hpos)]; rw [hnum] at hpos; symm
    split_ifs at hpos ⊢
    · norm_num at hpos
    · norm_num at hpos
    · norm_num at hpos
    · rfl

/-- Flow conservation on `sec412TramwayLP` via `tramwayLP_conservation`. -/
theorem sec412TramwayLP_conservation (x : Fin 4 → ℝ) :
    ∑ j, tramwayInflow sec412TramwayLP x j = ∑ i, x i := by
  refine tramwayLP_conservation sec412TramwayLP (fun i ↦ ?_) x
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp only [Fin.isValue, sec412TramwayLP_turnRatio_eq] <;> norm_num

/-- Tramway merging and feasibility on `sec412TramwayLP`: Eastbound outgoing inflow (`j = 3`)
merges the North (`i = 0`) and West (`i = 2`) tram flows (`x 0 + x 2`), and the scheduled demand
vector `(3, 0, 4, 7)` is feasible and attains the maximum total tramway outflow `14`. -/
theorem sec412TramwayLP_merging_east :
    (∀ x : Fin 4 → ℝ, tramwayInflow sec412TramwayLP x 3 = x 0 + x 2) ∧
      (fun i : Fin 4 ↦ if i = 0 then (3 : ℝ) else if i = 1 then 0 else if i = 2 then 4 else 7) ∈
        tramwayLPFeasible sec412TramwayLP ∧
      IsMaxOn tramwayTotalFlow (tramwayLPFeasible sec412TramwayLP)
        (fun i : Fin 4 ↦ if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 4 else 7) := by
  have hmerge : ∀ x : Fin 4 → ℝ, tramwayInflow sec412TramwayLP x 3 = x 0 + x 2 := fun x ↦ by
    rw [tramwayInflow_def, Fin.sum_univ_four]; simp [sec412TramwayLP_turnRatio_eq]
  let xOpt : Fin 4 → ℝ :=
    fun i ↦ if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 4 else 7
  have hmem : xOpt ∈ tramwayLPFeasible sec412TramwayLP := by
    rw [mem_tramwayLPFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xOpt], fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [sec412TramwayLP_def, TramwayLP.ofIntegratedRatio_sendBound]
    · rw [tramwayInflow_def, Fin.sum_univ_four,
        show sec412TramwayLP.recvBound j = if j = 1 then 1 else if j = 3 then 7 else 5 by
          rw [sec412TramwayLP_def, TramwayLP.ofIntegratedRatio_recvBound]]
      fin_cases j <;> simp [xOpt, sec412TramwayLP_turnRatio_eq] <;> norm_num
  refine ⟨hmerge, hmem, fun y hy ↦ ?_⟩
  change tramwayTotalFlow y ≤ tramwayTotalFlow xOpt
  rw [mem_tramwayLPFeasible_iff] at hy
  rw [tramwayTotalFlow_def, tramwayTotalFlow_def, Fin.sum_univ_four, Fin.sum_univ_four]
  have hy0 : y 0 ≤ 3 := by simpa [sec412TramwayLP_def] using hy.2.1 0
  have hy1 : y 1 ≤ 0 := by simpa [sec412TramwayLP_def] using hy.2.1 1
  have hy2 : y 2 ≤ 4 := by simpa [sec412TramwayLP_def] using hy.2.1 2
  have hy3 : y 3 ≤ 7 := by simpa [sec412TramwayLP_def] using hy.2.1 3
  simp only [xOpt]; norm_num at *; linarith

/-! ### Piecewise-continuous validation metric benchmark witness -/

/-- Shifted piecewise-continuous cumulative inflow curve `t ↦ tableOneCumulativeDemand (t - δ)`
representing a small arrival-lag perturbation (e.g., cycle-averaged vs discrete-phase offset). -/
noncomputable def shiftedPiecewiseInflow (δ t : ℝ) : ℝ :=
  tableOneCumulativeDemand (t - δ)

/-- Unfolding equation for `shiftedPiecewiseInflow`. -/
theorem shiftedPiecewiseInflow_def (δ t : ℝ) :
    shiftedPiecewiseInflow δ t = tableOneCumulativeDemand (t - δ) := rfl

/-- Continuity of `shiftedPiecewiseInflow δ` for every shift `δ`. -/
theorem continuous_shiftedPiecewiseInflow (δ : ℝ) : Continuous (shiftedPiecewiseInflow δ) :=
  continuous_tableOneCumulativeDemand.comp (continuous_id.sub continuous_const)

/-- Concrete acceptance witness on the `3600` s piecewise demand horizon comparing
`shiftedPiecewiseInflow 5` against `tableOneCumulativeDemand`: the normalized $L^2$ deviation is
at most `1 / 540 < 1 / 100` (`< 1%`) and the average hourly flow GEH statistic is strictly below
`4`. -/
theorem shiftedPiecewise_benchmark_acceptance :
    normalizedDeviation (shiftedPiecewiseInflow 5) tableOneCumulativeDemand 3600 1080 ≤ 1 / 540 ∧
      normalizedDeviation (shiftedPiecewiseInflow 5) tableOneCumulativeDemand 3600 1080 <
        1 / 100 ∧
      gehStatistic (shiftedPiecewiseInflow 5 3600) (tableOneCumulativeDemand 3600) < 4 := by
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 3600,
      |shiftedPiecewiseInflow 5 t - tableOneCumulativeDemand t| ≤ 2 := fun t _ ↦ by
    rw [shiftedPiecewiseInflow_def, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (tableOneCumulativeDemand_mono (by linarith)))]
    linarith [tableOneCumulativeDemand_lipschitz (a := t - 5) (b := t) (by linarith)]
  have hdev : normalizedDeviation (shiftedPiecewiseInflow 5) tableOneCumulativeDemand 3600 1080 ≤
      1 / 540 := by
    have hle := normalizedDeviation_le_of_abs_sub_le_of_continuousOn
      (T := 3600) (Q := 1080) (ε := 2) (by norm_num) (by norm_num)
      (continuous_shiftedPiecewiseInflow 5).continuousOn
      continuous_tableOneCumulativeDemand.continuousOn hbound
    linarith
  have hqM : shiftedPiecewiseInflow 5 3600 = 2157 / 2 := by
    rw [shiftedPiecewiseInflow_def,
      tableOneCumulativeDemand_of_mem_Icc_three (by norm_num) (by norm_num)]; norm_num
  have hqB : tableOneCumulativeDemand 3600 = 1080 := tableOneCumulativeDemand_of_ge le_rfl
  have hgeh : gehStatistic (shiftedPiecewiseInflow 5 3600) (tableOneCumulativeDemand 3600) < 4 := by
    rw [hqM, hqB, gehStatistic_lt_four_iff (by norm_num)]; norm_num
  exact ⟨hdev, hdev.trans_lt (by norm_num), hgeh⟩


end Papers.arxiv_2607_07152
