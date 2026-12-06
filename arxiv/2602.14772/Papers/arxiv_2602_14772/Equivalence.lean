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

public import Papers.arxiv_2602_14772.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# WDP–MWIS Equivalence and Domain Invariance

Formalization of Theorem 2 (`thm:wdp_mwis`, `main.tex:693-707`), Corollary 3 (Domain Invariance,
`main.tex:709-711`), and the unweighted MIS specialization (Appendix F, `main.tex:751-757`) from
Sungwoo Kang, *Learning Structural Hardness for Combinatorial Auctions: Instance-Dependent
Algorithm Selection via Graph Neural Networks* (`arXiv:2602.14772v1`).

## Main results

- `WDPInstance.isFeasible_iff_isIndepSet_iff_isSingleOccupancy`: exact necessary-and-sufficient
  characterization of when WDP feasibility coincides with independence in `I.conflictGraph`.
- `WDPInstance.wdp_mwis_equivalence_of_isSingleOccupancy`:
  `I.optWDP = optMWIS I.conflictGraph I.value` under `I.IsSingleOccupancy`.
- `WDPInstance.wdp_mwis_equivalence`: Theorem 2 (`thm:wdp_mwis`, `main.tex:693-700`) for
  unit-capacity, unit-demand WDP instances (`I.IsUnitInstance`).
- `WDPInstance.wdp_mwis_equivalence_of_hasUnitCapacities_half_lt_demand_le_one`: sharp unit-capacity
  corollary when `1 / 2 < I.demand b ≤ 1`.
- `wdp_mwis_unit_cap_fractional_demand_counterexample` and
  `wdp_mwis_unit_cap_oversized_demand_counterexample`: counterexamples showing that unit item
  capacities (`I.HasUnitCapacities`) without unit bid demands do not imply
  `I.optWDP = optMWIS I.conflictGraph I.value`.
- `mwisToWDP`, `conflictGraph_mwisToWDP`, `optWDP_mwisToWDP`, `domain_invariance`,
  `domain_invariance_approx`, `optWDP_mwisToWDP_const_one`: Corollary 3 (Domain Invariance,
  `main.tex:709-711`) converting any MWIS instance `(G, w)` into an equivalent unit-capacity,
  unit-demand WDP instance whose conflict graph equals `G`.
-/

public section

namespace Papers.arxiv_2602_14772

open Cslib.GameTheory.CombinatorialAuction

/-! ### Theorem 2: WDP–MWIS Equivalence (`thm:wdp_mwis`, `main.tex:693-707`) -/

namespace WDPInstance

variable {E B : Type*}

/-- Under `IsSingleOccupancy`, a bid subset `S` is a feasible WDP allocation iff it is an
independent set in the bid conflict graph `I.conflictGraph`. -/
theorem isFeasible_iff_isIndepSet_of_isSingleOccupancy {I : WDPInstance E B}
    (h : I.IsSingleOccupancy) (S : Finset B) :
    I.IsFeasible S ↔ I.conflictGraph.IsIndepSet (S : Set B) := by
  classical
  constructor
  · intro hS b₁ hb₁ b₂ hb₂ hne hadj
    obtain ⟨e, he₁, he₂, hcap⟩ :=
      h.pair_exceeds b₁ b₂ hne ((I.conflictGraph_adj_iff b₁ b₂).mp hadj).2
    have hsub : ({b₁, b₂} : Finset B) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hb₁
      · exact hb₂
    have hpair : I.itemLoad ({b₁, b₂} : Finset B) e = I.demand b₁ + I.demand b₂ := by
      simp [I.itemLoad_pair_of_ne hne e, he₁, he₂]
    have hle : I.itemLoad ({b₁, b₂} : Finset B) e ≤ I.cap e :=
      (I.itemLoad_mono hsub e).trans (hS.load_le e)
    linarith
  · intro hInd
    rw [I.isFeasible_iff]
    intro e
    rw [I.itemLoad_eq_sum_filter]
    set F : Finset B := S.filter fun b ↦ e ∈ I.items b
    have hsub : (F : Set B).Subsingleton := by
      intro b₁ hb₁ b₂ hb₂
      by_contra hne
      simp only [F, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      exact hInd hb₁.1 hb₂.1 hne ((I.conflictGraph_adj_iff b₁ b₂).mpr ⟨hne, e, hb₁.2, hb₂.2⟩)
    rcases Set.Subsingleton.eq_empty_or_singleton hsub with hempty | ⟨b, hsing⟩
    · have hF : F = ∅ := Finset.coe_eq_empty.mp hempty
      rw [hF, Finset.sum_empty]
      exact le_of_lt (I.cap_pos e)
    · have hF : F = {b} := by
        ext x
        simpa [Finset.mem_singleton] using Set.ext_iff.mp hsing x
      have hbmem : b ∈ F := by simp [hF]
      have hbe : e ∈ I.items b := (Finset.mem_filter.mp hbmem).2
      rw [hF, Finset.sum_singleton]
      exact h.single_feasible b e hbe

/-- Exact characterization: WDP feasibility coincides with conflict-graph independence across all
bid subsets `S` if and only if `I` satisfies `IsSingleOccupancy`. -/
theorem isFeasible_iff_isIndepSet_iff_isSingleOccupancy (I : WDPInstance E B) :
    (∀ S : Finset B, I.IsFeasible S ↔ I.conflictGraph.IsIndepSet (S : Set B)) ↔
      I.IsSingleOccupancy := by
  classical
  constructor
  · intro hEquiv
    refine ⟨fun b e he ↦ ?_, fun b₁ b₂ hne ⟨e₀, he₀₁, he₀₂⟩ ↦ ?_⟩
    · have hfeas : I.IsFeasible {b} :=
        (hEquiv {b}).mpr (by simp [SimpleGraph.IsIndepSet])
      exact (I.isFeasible_singleton_iff b).mp hfeas e he
    · have hnotInd : ¬ I.conflictGraph.IsIndepSet (({b₁, b₂} : Finset B) : Set B) := by
        intro hInd
        exact hInd (by simp) (by simp) hne
          ((I.conflictGraph_adj_iff b₁ b₂).mpr ⟨hne, e₀, he₀₁, he₀₂⟩)
      have hnotFeas : ¬ I.IsFeasible ({b₁, b₂} : Finset B) := fun hf ↦
        hnotInd ((hEquiv {b₁, b₂}).mp hf)
      rw [I.isFeasible_iff] at hnotFeas
      push Not at hnotFeas
      obtain ⟨e, hegt⟩ := hnotFeas
      rw [I.itemLoad_pair_of_ne hne e] at hegt
      have hsingle₁ : ∀ e' ∈ I.items b₁, I.demand b₁ ≤ I.cap e' :=
        (I.isFeasible_singleton_iff b₁).mp
          ((hEquiv {b₁}).mpr (by simp [SimpleGraph.IsIndepSet]))
      have hsingle₂ : ∀ e' ∈ I.items b₂, I.demand b₂ ≤ I.cap e' :=
        (I.isFeasible_singleton_iff b₂).mp
          ((hEquiv {b₂}).mpr (by simp [SimpleGraph.IsIndepSet]))
      by_cases h₁ : e ∈ I.items b₁ <;> by_cases h₂ : e ∈ I.items b₂
      · exact ⟨e, h₁, h₂, by simpa [h₁, h₂] using hegt⟩
      · have hle := hsingle₁ e h₁
        simp only [h₁, h₂, ↓reduceIte, add_zero] at hegt
        linarith
      · have hle := hsingle₂ e h₂
        simp only [h₁, h₂, ↓reduceIte, zero_add] at hegt
        linarith
      · simp only [h₁, h₂, ↓reduceIte, add_zero] at hegt
        linarith [I.cap_pos e]
  · intro h S
    exact I.isFeasible_iff_isIndepSet_of_isSingleOccupancy h S

/-- Under unit item capacities and unit bid demands (`IsUnitInstance`), WDP feasibility coincides
with independence in the bid conflict graph (`main.tex:703-705`). -/
theorem isFeasible_iff_isIndepSet_of_isUnitInstance {I : WDPInstance E B} (h : I.IsUnitInstance)
    (S : Finset B) : I.IsFeasible S ↔ I.conflictGraph.IsIndepSet (S : Set B) :=
  I.isFeasible_iff_isIndepSet_of_isSingleOccupancy h.isSingleOccupancy S

/-- Under unit item capacities and unit bid demands, WDP feasibility coincides with compatibility
in `CslibFrontier`'s single-minded combinatorial auction formulation. -/
theorem isFeasible_iff_singleMinded_isCompatible_of_isUnitInstance {I : WDPInstance E B}
    (h : I.IsUnitInstance) (S : Finset B) :
    I.IsFeasible S ↔ SingleMinded.IsCompatible I.toSingleMindedProfile S := by
  rw [I.isFeasible_iff_isIndepSet_of_isUnitInstance h,
    I.isIndepSet_conflictGraph_iff_isCompatible]

/-- Under `IsSingleOccupancy`, optimal WDP allocations coincide with maximum-weight independent
sets of `(I.conflictGraph, I.value)`. -/
theorem isOptimalWDP_iff_isMaxWeightIndepSet_of_isSingleOccupancy {I : WDPInstance E B}
    (h : I.IsSingleOccupancy) (S : Finset B) :
    I.IsOptimalWDP S ↔ IsMaxWeightIndepSet I.conflictGraph I.value S := by
  rw [I.isOptimalWDP_iff, isMaxWeightIndepSet_iff]
  refine and_congr (I.isFeasible_iff_isIndepSet_of_isSingleOccupancy h S) ?_
  constructor
  · intro hmax T hT
    simpa only [← I.welfare_eq_vertexWeight] using
      hmax T ((I.isFeasible_iff_isIndepSet_of_isSingleOccupancy h T).mpr hT)
  · intro hmax T hT
    simpa only [I.welfare_eq_vertexWeight] using
      hmax T ((I.isFeasible_iff_isIndepSet_of_isSingleOccupancy h T).mp hT)

/-- Generalized WDP–MWIS Equivalence: under `IsSingleOccupancy`,
$\mathrm{OPT}_{\mathrm{WDP}}(\mathcal{I}) = \mathrm{OPT}_{\mathrm{MWIS}}(G_\mathcal{I}, v)$. -/
theorem wdp_mwis_equivalence_of_isSingleOccupancy [Fintype B] {I : WDPInstance E B}
    (h : I.IsSingleOccupancy) : I.optWDP = optMWIS I.conflictGraph I.value := by
  obtain ⟨S, hSopt, hSeq⟩ := I.exists_isOptimalWDP
  have hSmwis : IsMaxWeightIndepSet I.conflictGraph I.value S :=
    (I.isOptimalWDP_iff_isMaxWeightIndepSet_of_isSingleOccupancy h S).mp hSopt
  rw [← hSeq, I.welfare_eq_vertexWeight, hSmwis.vertexWeight_eq_optMWIS]

/-- **Theorem 2 (WDP–MWIS Equivalence, `thm:wdp_mwis`, `main.tex:693-700`)**: for any finite WDP
instance with unit item capacities ($C_e = 1$) and unit bid demands ($c_b = 1$), the optimal WDP
welfare equals the maximum-weight independent set weight of the bid conflict graph
$G_\mathcal{I}$ with vertex weights $v$. -/
theorem wdp_mwis_equivalence [Fintype B] {I : WDPInstance E B} (h : I.IsUnitInstance) :
    I.optWDP = optMWIS I.conflictGraph I.value :=
  I.wdp_mwis_equivalence_of_isSingleOccupancy h.isSingleOccupancy

/-- Under unit item capacities (`HasUnitCapacities`) and bid demands satisfying
`1 / 2 < demand b ≤ 1`, single-occupancy holds, so `optWDP = optMWIS`. -/
theorem wdp_mwis_equivalence_of_hasUnitCapacities_half_lt_demand_le_one [Fintype B]
    {I : WDPInstance E B} (hcap : I.HasUnitCapacities)
    (hdem : ∀ b : B, (1 : ℝ) / 2 < I.demand b ∧ I.demand b ≤ 1) :
    I.optWDP = optMWIS I.conflictGraph I.value := by
  refine I.wdp_mwis_equivalence_of_isSingleOccupancy ⟨?_, ?_⟩
  · intro b e _
    rw [I.hasUnitCapacities_iff.mp hcap e]
    exact (hdem b).2
  · intro b₁ b₂ _ ⟨e, he₁, he₂⟩
    refine ⟨e, he₁, he₂, ?_⟩
    rw [I.hasUnitCapacities_iff.mp hcap e]
    linarith [(hdem b₁).1, (hdem b₂).1]

end WDPInstance

/-! ### Formalization Note Counterexamples for `thm:wdp_mwis` (`main.tex:693-707`) -/

/-- Counterexample showing that unit item capacities (`HasUnitCapacities`) alone do not imply
`I.optWDP = optMWIS I.conflictGraph I.value`: with 2 unit-capacity items and 2 unit-value bids
each demanding `1/2` of both items, both bids fit jointly (`optWDP = 2`) while they conflict in
`I.conflictGraph` (`optMWIS = 1`). -/
theorem wdp_mwis_unit_cap_fractional_demand_counterexample :
    ∃ I : WDPInstance (Fin 2) (Fin 2),
      I.HasUnitCapacities ∧
        I.optWDP = 2 ∧
        optMWIS I.conflictGraph I.value = 1 ∧
        I.optWDP ≠ optMWIS I.conflictGraph I.value := by
  let I : WDPInstance (Fin 2) (Fin 2) :=
    { cap := fun _ ↦ 1
      cap_pos := fun _ ↦ by norm_num
      items := fun _ ↦ Finset.univ
      value := fun _ ↦ 1
      value_pos := fun _ ↦ by norm_num
      demand := fun _ ↦ (1 : ℝ) / 2
      demand_pos := fun _ ↦ by norm_num }
  have hoptWDP : I.optWDP = 2 := by
    have hunivFeas : I.IsFeasible Finset.univ := by
      rw [I.isFeasible_iff]
      intro e
      rw [I.itemLoad_eq_sum_filter]
      have hfilt : (Finset.univ.filter fun b : Fin 2 ↦ e ∈ I.items b) = Finset.univ := by
        ext b; simp [I]
      rw [hfilt]
      simp only [Fin.sum_univ_two, I]
      norm_num
    have hunivOpt : I.IsOptimalWDP Finset.univ :=
      ⟨hunivFeas, fun T _ ↦ I.welfare_mono (Finset.subset_univ T)⟩
    rw [← hunivOpt.welfare_eq_optWDP, I.welfare_eq_sum]
    simp only [Fin.sum_univ_two, I]
    norm_num
  have hoptMWIS : optMWIS I.conflictGraph I.value = 1 := by
    have hsingMWIS : IsMaxWeightIndepSet I.conflictGraph I.value {0} := by
      refine ⟨by simp [SimpleGraph.IsIndepSet], fun T hT ↦ ?_⟩
      have hcard : T.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        by_contra hne
        exact hT ha hb hne
          ((I.conflictGraph_adj_iff a b).mpr ⟨hne, 0, by simp [I], by simp [I]⟩)
      have hw : vertexWeight I.value T = (T.card : ℝ) := by
        simpa [I] using vertexWeight_const_one T
      rw [hw, vertexWeight_singleton]
      have hle : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa [I] using hle
    rw [← hsingMWIS.vertexWeight_eq_optMWIS, vertexWeight_singleton]
  refine ⟨I, (I.hasUnitCapacities_iff).mpr fun _ ↦ rfl, hoptWDP, hoptMWIS, ?_⟩
  rw [hoptWDP, hoptMWIS]
  norm_num

/-- Second counterexample showing that unit item capacities alone do not imply WDP–MWIS
equivalence: with 2 unit-capacity items and 2 unit-value bids each demanding `2 > 1` on both
items, only `∅` is feasible (`optWDP = 0`) whereas singletons are independent (`optMWIS = 1`). -/
theorem wdp_mwis_unit_cap_oversized_demand_counterexample :
    ∃ I : WDPInstance (Fin 2) (Fin 2),
      I.HasUnitCapacities ∧
        I.optWDP = 0 ∧
        optMWIS I.conflictGraph I.value = 1 ∧
        I.optWDP ≠ optMWIS I.conflictGraph I.value := by
  let I : WDPInstance (Fin 2) (Fin 2) :=
    { cap := fun _ ↦ 1
      cap_pos := fun _ ↦ by norm_num
      items := fun _ ↦ Finset.univ
      value := fun _ ↦ 1
      value_pos := fun _ ↦ by norm_num
      demand := fun _ ↦ 2
      demand_pos := fun _ ↦ by norm_num }
  have hoptWDP : I.optWDP = 0 := by
    have hemptyOpt : I.IsOptimalWDP ∅ := by
      refine ⟨I.isFeasible_empty, fun T hT ↦ ?_⟩
      have hTempty : T = ∅ := by
        by_contra hne
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hle : I.itemLoad {b} 0 ≤ I.cap 0 :=
          (I.itemLoad_mono (Finset.singleton_subset_iff.mpr hb) 0).trans (hT.load_le 0)
        rw [I.itemLoad_singleton_of_mem (by simp [I])] at hle
        simp only [I] at hle
        linarith
      rw [hTempty]
    rw [← hemptyOpt.welfare_eq_optWDP, I.welfare_empty]
  have hoptMWIS : optMWIS I.conflictGraph I.value = 1 := by
    have hsingMWIS : IsMaxWeightIndepSet I.conflictGraph I.value {0} := by
      refine ⟨by simp [SimpleGraph.IsIndepSet], fun T hT ↦ ?_⟩
      have hcard : T.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        by_contra hne
        exact hT ha hb hne
          ((I.conflictGraph_adj_iff a b).mpr ⟨hne, 0, by simp [I], by simp [I]⟩)
      have hw : vertexWeight I.value T = (T.card : ℝ) := by
        simpa [I] using vertexWeight_const_one T
      rw [hw, vertexWeight_singleton]
      have hle : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa [I] using hle
    rw [← hsingMWIS.vertexWeight_eq_optMWIS, vertexWeight_singleton]
  refine ⟨I, (I.hasUnitCapacities_iff).mpr fun _ ↦ rfl, hoptWDP, hoptMWIS, ?_⟩
  rw [hoptWDP, hoptMWIS]
  norm_num

/-! ### Corollary 3: Domain Invariance (`main.tex:709-711`) and MIS (`main.tex:751-757`) -/

section DomainInvariance

variable {V : Type*}

/-- Convert an MWIS instance `(G, w)` with positive vertex weights `w` into a unit-capacity,
unit-demand WDP instance (`main.tex:709-711`): each vertex `v : V` becomes a bid with value `w v`
and unit demand, and each undirected edge `e ∈ G.edgeSet` becomes a shared virtual item of unit
capacity requested by its two incident vertices. -/
noncomputable def mwisToWDP (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] : WDPInstance ↥G.edgeSet V where
  cap _ := 1
  cap_pos _ := zero_lt_one
  items v := by
    classical
    exact Finset.univ.filter fun e : ↥G.edgeSet ↦ v ∈ e.1
  value := w
  value_pos := hw
  demand _ := 1
  demand_pos _ := zero_lt_one

theorem mem_items_mwisToWDP_iff (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] (v : V) (e : ↥G.edgeSet) :
    e ∈ (mwisToWDP G w hw).items v ↔ v ∈ e.1 := by
  classical
  simp [mwisToWDP]

/-- The WDP instance constructed by `mwisToWDP` has unit item capacities and unit bid demands. -/
theorem mwisToWDP_isUnitInstance (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] : (mwisToWDP G w hw).IsUnitInstance :=
  ⟨((mwisToWDP G w hw).hasUnitCapacities_iff).mpr fun _ ↦ rfl,
    ((mwisToWDP G w hw).hasUnitDemands_iff).mpr fun _ ↦ rfl⟩

/-- The conflict graph of `mwisToWDP G w hw` is literally equal to `G`. -/
theorem conflictGraph_mwisToWDP (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] : (mwisToWDP G w hw).conflictGraph = G := by
  ext u v
  rw [WDPInstance.conflictGraph_adj_iff]
  constructor
  · rintro ⟨hne, e, hu, hv⟩
    rw [mem_items_mwisToWDP_iff] at hu hv
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact G.mem_edgeSet.mp heMem
      · exact (G.mem_edgeSet.mp heMem).symm
      · exact absurd rfl hne
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, ?_, ?_⟩
    · rw [mem_items_mwisToWDP_iff]; exact Sym2.mem_mk_left u v
    · rw [mem_items_mwisToWDP_iff]; exact Sym2.mem_mk_right u v

/-- Feasible WDP allocations on `mwisToWDP G w hw` are precisely independent sets of `G`. -/
theorem isFeasible_mwisToWDP_iff (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] (S : Finset V) :
    (mwisToWDP G w hw).IsFeasible S ↔ G.IsIndepSet (S : Set V) := by
  rw [(mwisToWDP G w hw).isFeasible_iff_isIndepSet_of_isUnitInstance
      (mwisToWDP_isUnitInstance G w hw),
    conflictGraph_mwisToWDP]

/-- WDP welfare on `mwisToWDP G w hw` equals MWIS vertex weight under `w`. -/
theorem welfare_mwisToWDP (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] (S : Finset V) :
    (mwisToWDP G w hw).welfare S = vertexWeight w S := by
  rw [WDPInstance.welfare_eq_vertexWeight]
  rfl

/-- Optimal WDP allocations on `mwisToWDP G w hw` are precisely maximum-weight independent sets
of `(G, w)`. -/
theorem isOptimalWDP_mwisToWDP_iff (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] (S : Finset V) :
    (mwisToWDP G w hw).IsOptimalWDP S ↔ IsMaxWeightIndepSet G w S := by
  rw [(mwisToWDP G w hw).isOptimalWDP_iff_isMaxWeightIndepSet_of_isSingleOccupancy
      (mwisToWDP_isUnitInstance G w hw).isSingleOccupancy,
    conflictGraph_mwisToWDP]
  rfl

/-- The optimal WDP welfare of `mwisToWDP G w hw` equals `optMWIS G w`. -/
theorem optWDP_mwisToWDP [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] : (mwisToWDP G w hw).optWDP = optMWIS G w := by
  rw [(mwisToWDP G w hw).wdp_mwis_equivalence (mwisToWDP_isUnitInstance G w hw),
    conflictGraph_mwisToWDP]
  rfl

/-- **Corollary 3 (Domain Invariance, `main.tex:709-711`)**: any WDP solver (such as a trained
GNN allocator) applied without modification to `mwisToWDP G w hw` solves the MWIS instance `(G, w)`
with identical feasibility, objective value, optimality, and approximation ratio. -/
theorem domain_invariance [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    [Fintype ↥G.edgeSet] (solver : WDPInstance ↥G.edgeSet V → Finset V) :
    (G.IsIndepSet (solver (mwisToWDP G w hw) : Set V) ↔
        (mwisToWDP G w hw).IsFeasible (solver (mwisToWDP G w hw))) ∧
      vertexWeight w (solver (mwisToWDP G w hw)) =
        (mwisToWDP G w hw).welfare (solver (mwisToWDP G w hw)) ∧
      (IsMaxWeightIndepSet G w (solver (mwisToWDP G w hw)) ↔
        (mwisToWDP G w hw).IsOptimalWDP (solver (mwisToWDP G w hw))) ∧
      vertexWeight w (solver (mwisToWDP G w hw)) / optMWIS G w =
        (mwisToWDP G w hw).welfare (solver (mwisToWDP G w hw)) / (mwisToWDP G w hw).optWDP := by
  refine ⟨(isFeasible_mwisToWDP_iff G w hw _).symm, (welfare_mwisToWDP G w hw _).symm,
    (isOptimalWDP_mwisToWDP_iff G w hw _).symm, ?_⟩
  rw [welfare_mwisToWDP, optWDP_mwisToWDP]

/-- Quantitative approximation transfer for Corollary 3 (`main.tex:709-711`): any feasible
`α`-approximate WDP solver applied to `mwisToWDP G w hw` yields an `α`-approximate MWIS solution
for `(G, w)`. -/
theorem domain_invariance_approx [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v : V, 0 < w v) [Fintype ↥G.edgeSet]
    (solver : WDPInstance ↥G.edgeSet V → Finset V) {α : ℝ}
    (hfeas : (mwisToWDP G w hw).IsFeasible (solver (mwisToWDP G w hw)))
    (happrox : α * (mwisToWDP G w hw).optWDP ≤
      (mwisToWDP G w hw).welfare (solver (mwisToWDP G w hw))) :
    G.IsIndepSet (solver (mwisToWDP G w hw) : Set V) ∧
      α * optMWIS G w ≤ vertexWeight w (solver (mwisToWDP G w hw)) := by
  refine ⟨(isFeasible_mwisToWDP_iff G w hw _).mp hfeas, ?_⟩
  rwa [← optWDP_mwisToWDP G w hw, ← welfare_mwisToWDP G w hw]

/-- Unweighted MIS specialization (Appendix F, `main.tex:751-757`): setting all vertex weights to
`1` yields `(mwisToWDP G (fun _ ↦ 1) _).optWDP = (G.indepNum : ℝ)`. -/
theorem optWDP_mwisToWDP_const_one [Fintype V] (G : SimpleGraph V) [Fintype ↥G.edgeSet] :
    (mwisToWDP G (fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one).optWDP = (G.indepNum : ℝ) := by
  rw [optWDP_mwisToWDP, optMWIS_const_one_eq_indepNum]

end DomainInvariance

end Papers.arxiv_2602_14772
