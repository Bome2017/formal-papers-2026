module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Kang, "Learning Structural Hardness
   for Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural
   Networks", arXiv:2602.14772v1, https://arxiv.org/abs/2602.14772v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_14772.Equivalence
public import Papers.arxiv_2602_14772.WhaleFishTrap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses for `arXiv:2602.14772v1`

Unconditional, non-degenerate, intended-domain joint-hypothesis witnesses confirming non-vacuity
of every headline theorem in `Papers.arxiv_2602_14772`:

- `sixItemThreeFishPartition`, `nonvacuity_kStar_greedy_ratio`,
  `nonvacuity_kStar_single_occupancy_nonunit`, `witness_figure1b_whale_fish_trap`:
  concrete 6-item, 3-fish whale-fish traps (non-singleton size-2 fish bundles) witnessing Theorem 1
  (`thm:greedy_ratio`, `main.tex:210-217`) and Figure 1(b) / Table 2 Standard (`v_w = 100`,
  `v_f = 40`, `main.tex:91`, `main.tex:252`).
- `nonvacuity_wdp_mwis_unit` and `nonvacuity_single_occupancy_nonunit`: concrete 4-item, 4-bid
  unit WDP instance with conflict graph `cycleGraph 4` and non-uniform values `![3, 1, 4, 2]`,
  plus a strictly non-unit `IsSingleOccupancy` witness (`cap = 3`, `demand = 2`) witnessing
  Theorem 2 (`thm:wdp_mwis`, `main.tex:693-700`).
- `nonvacuity_domain_invariance` and `witness_unweighted_mis_cycle4`: concrete Domain Invariance
  (Corollary 3, `main.tex:709-711`) and unweighted MIS (`main.tex:751-757`) witnesses on
  `SimpleGraph.cycleGraph 4`.
-/

public section

namespace Papers.arxiv_2602_14772

/-! ### Non-Vacuity Witnesses for Theorem 1 (`thm:greedy_ratio`) and Figure 1(b) -/

/-- A non-degenerate 6-item, 3-fish partition into three size-2 bundles `{0, 1}`, `{2, 3}`,
`{4, 5}`. -/
def sixItemThreeFishPartition : WhaleFishPartition (Fin 6) 3 where
  fishItems
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2, 3}
    | ⟨2, _⟩ => {4, 5}
  nonempty i := by
    fin_cases i <;> simp
  pairwiseDisjoint i j hne := by
    fin_cases i <;> fin_cases j <;> simp_all
  cover e := by
    fin_cases e
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨2, by simp⟩

/-- Joint non-vacuity witness for Theorem 1 (`greedy_competitive_ratio_kStar`) on the 6-item,
3-fish partition with `ε = 1 / 2`: every hypothesis holds jointly, greedy selects `{whale}` with
welfare `3 / 2`, optimal selects all 3 fish with welfare `3`, competitive ratio is `1 / 2`,
every item has bid density `2`, and the conflict graph equals `SimpleGraph.starGraph .whale`. -/
theorem nonvacuity_kStar_greedy_ratio :
    (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).IsDecreasingValueOrder
        (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).canonicalOrder ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).greedySelect
        (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).canonicalOrder =
        {WhaleFishBid.whale} ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).welfare
        ((kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).greedySelect
          (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).canonicalOrder) =
        3 / 2 ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).IsOptimalWDP
        (WhaleFishBid.allFish 3) ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).optWDP = 3 ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).greedyRatio
        (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).canonicalOrder =
        1 / 2 ∧
      (∀ e : Fin 6, (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).bidDensity e =
        2) ∧
      (kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)).conflictGraph =
        SimpleGraph.starGraph WhaleFishBid.whale := by
  set I := kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num)
  have hord : I.IsDecreasingValueOrder I.canonicalOrder := I.isDecreasingValueOrder_canonicalOrder
  have hmain :=
    greedy_competitive_ratio_kStar sixItemThreeFishPartition (ε := 1 / 2)
      (by norm_num) (by norm_num) hord
  refine ⟨hord, hmain.1, ?_, hmain.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hmain.2.1]; norm_num
  · rw [hmain.2.2.2.1]; norm_num
  · rw [hmain.2.2.2.2]; norm_num
  · intro e
    exact bidDensity_kStarInstance sixItemThreeFishPartition (1 / 2) (by norm_num) e
  · exact conflictGraph_kStarInstance_eq_starGraph sixItemThreeFishPartition (1 / 2) (by norm_num)

/-- Strict non-unit joint non-vacuity witness for
`greedy_competitive_ratio_kStar_of_isSingleOccupancy`:
a 6-item, 3-fish trap with `cap = 3`, `demand = 2`, and `ε = 1 / 2` satisfying `IsSingleOccupancy`
and `¬ IsUnitInstance`, where greedy selects `{whale}` with welfare `3 / 2`, optimal selects all 3
fish with welfare `3`, and competitive ratio equals `1 / 2`. -/
theorem nonvacuity_kStar_single_occupancy_nonunit :
    ∃ I : WDPInstance (Fin 6) (WhaleFishBid 3),
      I.IsSingleOccupancy ∧
        ¬ I.IsUnitInstance ∧
        I.greedySelect I.canonicalOrder = {WhaleFishBid.whale} ∧
        I.welfare (I.greedySelect I.canonicalOrder) = 3 / 2 ∧
        I.IsOptimalWDP (WhaleFishBid.allFish 3) ∧
        I.optWDP = 3 ∧
        I.greedyRatio I.canonicalOrder = 1 / 2 := by
  let I : WDPInstance (Fin 6) (WhaleFishBid 3) :=
    { cap := fun _ ↦ 3
      cap_pos := fun _ ↦ by norm_num
      items
        | .whale => Finset.univ
        | .fish i => sixItemThreeFishPartition.fishItems i
      value
        | .whale => 1 + (1 : ℝ) / 2
        | .fish _ => 1
      value_pos := fun b ↦ by cases b <;> norm_num
      demand := fun _ ↦ 2
      demand_pos := fun _ ↦ by norm_num }
  have hso : I.IsSingleOccupancy := by
    refine ⟨fun b e _ ↦ by simp only [I]; norm_num, fun b₁ b₂ _ ⟨e, he₁, he₂⟩ ↦ ?_⟩
    exact ⟨e, he₁, he₂, by simp only [I]; norm_num⟩
  have hnotUnit : ¬ I.IsUnitInstance := by
    intro hu
    have h0 : I.cap 0 = 1 := (I.hasUnitCapacities_iff.mp hu.unit_cap) 0
    simp only [I] at h0
    norm_num at h0
  have hmain :=
    greedy_competitive_ratio_kStar_of_isSingleOccupancy sixItemThreeFishPartition hso rfl
      (fun _ ↦ rfl) (ε := 1 / 2) (by norm_num) (by norm_num) rfl (fun _ ↦ rfl)
      I.isDecreasingValueOrder_canonicalOrder
  refine ⟨I, hso, hnotUnit, hmain.1, ?_, hmain.2.2.1, ?_, ?_⟩
  · rw [hmain.2.1]; norm_num
  · rw [hmain.2.2.2.1]; norm_num
  · rw [hmain.2.2.2.2]; norm_num

/-- Figure 1(b) and Table 2 Standard (`main.tex:91`, `main.tex:252`): with `k = 3` fish of value
`40` and a whale of value `100`, greedy achieves welfare `100`, optimal achieves `120`, giving
competitive ratio `5 / 6` and optimality gap `1 / 6`. -/
theorem witness_figure1b_whale_fish_trap :
    ∀ order : List (WhaleFishBid 3),
      (whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
        (by norm_num)).IsDecreasingValueOrder order →
      (whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
        (by norm_num)).welfare
        ((whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
          (by norm_num)).greedySelect order) = 100 ∧
      (whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
        (by norm_num)).optWDP = 120 ∧
      (whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
        (by norm_num)).greedyRatio order = 5 / 6 ∧
      (whaleFishInstance sixItemThreeFishPartition 100 40 (by norm_num)
        (by norm_num)).greedyOptGap order = 1 / 6 := by
  intro order hord
  have hgr :=
    greedySelect_whaleFishInstance sixItemThreeFishPartition (vw := 100) (vf := 40)
      (by norm_num) (by norm_num) (by norm_num) hord
  have hopt :=
    (isOptimalWDP_allFish_whaleFishInstance sixItemThreeFishPartition (vw := 100) (vf := 40)
      (by norm_num) (by norm_num) (by norm_num)).2
  have hratio :=
    greedyRatio_whaleFishInstance sixItemThreeFishPartition (vw := 100) (vf := 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hord
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgr, WDPInstance.welfare_singleton, whaleFishInstance_value_whale]
  · rw [hopt]; norm_num
  · rw [hratio.1]; norm_num
  · rw [hratio.2]; norm_num

/-! ### Non-Vacuity Witnesses for Theorem 2 (`thm:wdp_mwis`) and Corollary 1 -/

/-- Positive vertex weight vector `![3, 1, 4, 2]` on `Fin 4`. -/
def cycle4Weights : Fin 4 → ℝ := ![3, 1, 4, 2]

/-- Positivity of `cycle4Weights`. -/
theorem cycle4Weights_pos (v : Fin 4) : 0 < cycle4Weights v := by
  fin_cases v <;> simp [cycle4Weights]

/-- `{0, 2}` is a maximum-weight independent set of `(cycleGraph 4, ![3, 1, 4, 2])` with weight
`7`. -/
private theorem isMaxWeightIndepSet_cycle4 :
    IsMaxWeightIndepSet (SimpleGraph.cycleGraph 4) cycle4Weights {0, 2} ∧
      vertexWeight cycle4Weights {0, 2} = 7 := by
  have hind : (SimpleGraph.cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
    · exact hne rfl
  have hwt : vertexWeight cycle4Weights {0, 2} = 7 := by
    rw [vertexWeight_eq_sum]
    rw [Finset.sum_pair (by decide)]
    simp [cycle4Weights]
    norm_num
  refine ⟨⟨hind, fun T hT ↦ ?_⟩, hwt⟩
  rw [hwt, vertexWeight_eq_sum]
  have h01 : ¬ ((0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T) := fun ⟨h0, h1⟩ ↦
    hT h0 h1 (by decide) (by decide)
  have h12 : ¬ ((1 : Fin 4) ∈ T ∧ (2 : Fin 4) ∈ T) := fun ⟨h1, h2⟩ ↦
    hT h1 h2 (by decide) (by decide)
  have h23 : ¬ ((2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T) := fun ⟨h2, h3⟩ ↦
    hT h2 h3 (by decide) (by decide)
  have h30 : ¬ ((3 : Fin 4) ∈ T ∧ (0 : Fin 4) ∈ T) := fun ⟨h3, h0⟩ ↦
    hT h3 h0 (by decide) (by decide)
  have hsum :
      ∑ v ∈ T, cycle4Weights v =
        (if (0 : Fin 4) ∈ T then (3 : ℝ) else 0) +
        (if (1 : Fin 4) ∈ T then (1 : ℝ) else 0) +
        (if (2 : Fin 4) ∈ T then (4 : ℝ) else 0) +
        (if (3 : Fin 4) ∈ T then (2 : ℝ) else 0) := by
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext x; simp
    have hsum' :
        ∑ v ∈ T, cycle4Weights v = ∑ v : Fin 4, if v ∈ T then cycle4Weights v else 0 := by
      rw [← Finset.sum_filter, hfilt]
    rw [hsum', Fin.sum_univ_four]
    simp [cycle4Weights]
  rw [hsum]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp_all <;> linarith

/-- Joint non-vacuity witness for Theorem 2 (`wdp_mwis_equivalence`): a 4-item, 4-bid unit WDP
instance with overlapping bundles `{0, 3}, {0, 1}, {1, 2}, {2, 3}` and non-uniform values
`![3, 1, 4, 2]` whose conflict graph is `cycleGraph 4` and whose optimal WDP and MWIS values both
equal `7` (attained by `{0, 2}`). -/
theorem nonvacuity_wdp_mwis_unit :
    ∃ I : WDPInstance (Fin 4) (Fin 4),
      I.IsUnitInstance ∧
        I.conflictGraph = SimpleGraph.cycleGraph 4 ∧
        I.IsOptimalWDP {0, 2} ∧
        I.optWDP = 7 ∧
        optMWIS I.conflictGraph I.value = 7 := by
  let I : WDPInstance (Fin 4) (Fin 4) :=
    { cap := fun _ ↦ 1
      cap_pos := fun _ ↦ zero_lt_one
      items
        | ⟨0, _⟩ => {0, 3}
        | ⟨1, _⟩ => {0, 1}
        | ⟨2, _⟩ => {1, 2}
        | ⟨3, _⟩ => {2, 3}
      value := cycle4Weights
      value_pos := cycle4Weights_pos
      demand := fun _ ↦ 1
      demand_pos := fun _ ↦ zero_lt_one }
  have hunit : I.IsUnitInstance :=
    ⟨(I.hasUnitCapacities_iff).mpr fun _ ↦ rfl, (I.hasUnitDemands_iff).mpr fun _ ↦ rfl⟩
  have hgraph : I.conflictGraph = SimpleGraph.cycleGraph 4 := by
    ext u v
    rw [WDPInstance.conflictGraph_adj_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hmwis : IsMaxWeightIndepSet I.conflictGraph I.value {0, 2} := by
    rw [hgraph]
    exact isMaxWeightIndepSet_cycle4.1
  have hoptMWIS : optMWIS I.conflictGraph I.value = 7 := by
    rw [← hmwis.vertexWeight_eq_optMWIS]
    exact isMaxWeightIndepSet_cycle4.2
  have hoptWDP : I.optWDP = 7 := by
    rw [I.wdp_mwis_equivalence hunit, hoptMWIS]
  have hoptAlloc : I.IsOptimalWDP {0, 2} :=
    (I.isOptimalWDP_iff_isMaxWeightIndepSet_of_isSingleOccupancy hunit.isSingleOccupancy _).mpr
      hmwis
  exact ⟨I, hunit, hgraph, hoptAlloc, hoptWDP, hoptMWIS⟩

/-- Strict generality witness for `wdp_mwis_equivalence_of_isSingleOccupancy`: a non-unit WDP
instance (`cap = 3`, `demand = 2`, values `![5, 4]`) satisfying `IsSingleOccupancy` and
`¬ IsUnitInstance` with `optWDP = optMWIS = 5`. -/
theorem nonvacuity_single_occupancy_nonunit :
    ∃ I : WDPInstance (Fin 2) (Fin 2),
      I.IsSingleOccupancy ∧
        ¬ I.IsUnitInstance ∧
        I.optWDP = optMWIS I.conflictGraph I.value ∧
        I.optWDP = 5 := by
  let I : WDPInstance (Fin 2) (Fin 2) :=
    { cap := fun _ ↦ 3
      cap_pos := fun _ ↦ by norm_num
      items := fun _ ↦ Finset.univ
      value := ![5, 4]
      value_pos := fun b ↦ by fin_cases b <;> norm_num
      demand := fun _ ↦ 2
      demand_pos := fun _ ↦ by norm_num }
  have hso : I.IsSingleOccupancy := by
    refine ⟨fun b e _ ↦ by simp only [I]; norm_num, fun b₁ b₂ _ ⟨e, he₁, he₂⟩ ↦ ?_⟩
    exact ⟨e, he₁, he₂, by simp only [I]; norm_num⟩
  have hnotUnit : ¬ I.IsUnitInstance := by
    intro hu
    have h0 : I.cap 0 = 1 := (I.hasUnitCapacities_iff.mp hu.unit_cap) 0
    simp only [I] at h0
    norm_num at h0
  have heq : I.optWDP = optMWIS I.conflictGraph I.value :=
    I.wdp_mwis_equivalence_of_isSingleOccupancy hso
  have hopt : I.IsOptimalWDP {0} := by
    have h0feas : I.IsFeasible {0} :=
      (I.isFeasible_singleton_iff 0).mpr fun e _ ↦ by simp only [I]; norm_num
    refine ⟨h0feas, fun T hT ↦ ?_⟩
    have hTind : I.conflictGraph.IsIndepSet (T : Set (Fin 2)) :=
      (I.isFeasible_iff_isIndepSet_of_isSingleOccupancy hso T).mp hT
    have hcard : T.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hne
      exact hTind ha hb hne
        ((I.conflictGraph_adj_iff a b).mpr ⟨hne, 0, by simp [I], by simp [I]⟩)
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨x, hx⟩
    have hle : I.welfare T ≤ I.value x := by
      simpa [WDPInstance.welfare_singleton] using I.welfare_mono hx
    rw [I.welfare_singleton]
    have hxle : I.value x ≤ I.value 0 := by
      fin_cases x <;> norm_num [I]
    exact hle.trans hxle
  have hoptVal : I.optWDP = 5 := by
    rw [← hopt.welfare_eq_optWDP, I.welfare_singleton]
    simp [I]
  exact ⟨I, hso, hnotUnit, heq, hoptVal⟩

/-- Joint non-vacuity witness for Corollary 3 (`domain_invariance`) on
`(cycleGraph 4, ![3, 1, 4, 2])` with a concrete optimal WDP solver returning `{0, 2}`: verifies
unit capacities/demands, `conflictGraph = cycleGraph 4`, `optWDP = optMWIS = 7`, exact optimality
transfer, and unit approximation ratio. -/
theorem nonvacuity_domain_invariance :
    (mwisToWDP (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos).IsUnitInstance ∧
      (mwisToWDP (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos).conflictGraph =
        SimpleGraph.cycleGraph 4 ∧
      (mwisToWDP (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos).optWDP = 7 ∧
      optMWIS (SimpleGraph.cycleGraph 4) cycle4Weights = 7 ∧
      (SimpleGraph.cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      IsMaxWeightIndepSet (SimpleGraph.cycleGraph 4) cycle4Weights {0, 2} ∧
      vertexWeight cycle4Weights {0, 2} / optMWIS (SimpleGraph.cycleGraph 4) cycle4Weights = 1 := by
  have hmwis := isMaxWeightIndepSet_cycle4
  have hoptMWIS : optMWIS (SimpleGraph.cycleGraph 4) cycle4Weights = 7 := by
    rw [← hmwis.1.vertexWeight_eq_optMWIS, hmwis.2]
  have hoptWDP :
      (mwisToWDP (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos).optWDP = 7 := by
    rw [optWDP_mwisToWDP, hoptMWIS]
  refine ⟨mwisToWDP_isUnitInstance (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos,
    conflictGraph_mwisToWDP (SimpleGraph.cycleGraph 4) cycle4Weights cycle4Weights_pos,
    hoptWDP, hoptMWIS, hmwis.1.isIndepSet, hmwis.1, ?_⟩
  rw [hmwis.2, hoptMWIS]
  norm_num

/-- Concrete witness for the unweighted MIS extension (`optWDP_mwisToWDP_const_one`, Appendix F,
`main.tex:751-757`) on `SimpleGraph.cycleGraph 4`: `optWDP = indepNum = 2`. -/
theorem witness_unweighted_mis_cycle4 :
    (mwisToWDP (SimpleGraph.cycleGraph 4) (fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one).optWDP = 2 ∧
      ((SimpleGraph.cycleGraph 4).indepNum : ℝ) = 2 := by
  have hind : (SimpleGraph.cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    isMaxWeightIndepSet_cycle4.1.isIndepSet
  have hcard : (SimpleGraph.cycleGraph 4).indepNum = 2 := by
    apply le_antisymm
    · obtain ⟨S, hS⟩ := (SimpleGraph.cycleGraph 4).exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      have h01 : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := fun ⟨h0, h1⟩ ↦
        hS.isIndepSet h0 h1 (by decide) (by simp [SimpleGraph.cycleGraph_adj])
      have h23 : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := fun ⟨h2, h3⟩ ↦
        hS.isIndepSet h2 h3 (by decide) (by simp [SimpleGraph.cycleGraph_adj])
      have hsum :
          S.card =
            (if (0 : Fin 4) ∈ S then 1 else 0) +
            (if (1 : Fin 4) ∈ S then 1 else 0) +
            (if (2 : Fin 4) ∈ S then 1 else 0) +
            (if (3 : Fin 4) ∈ S then 1 else 0) := by
        have hfilt : Finset.univ.filter (· ∈ S) = S := by ext x; simp
        have hcard' : S.card = ∑ v : Fin 4, if v ∈ S then 1 else 0 := by
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hcard', Fin.sum_univ_four]
      rw [hsum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp_all
    · have hle := hind.card_le_indepNum
      simpa using hle
  have hcast : ((SimpleGraph.cycleGraph 4).indepNum : ℝ) = 2 := by
    exact_mod_cast hcard
  exact ⟨by rw [optWDP_mwisToWDP_const_one, hcast], hcast⟩

end Papers.arxiv_2602_14772
