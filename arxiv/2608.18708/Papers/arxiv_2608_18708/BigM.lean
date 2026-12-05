module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18708.Reformulations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact


/-!
# Uniform KKT Multiplier Bounds and Big-$M$ MINLP Equivalences

This module defines explicit uniform demand, arc-cost, multiplier, and Big-$M$ bounds over the
uncertainty set `𝒰`, proves uniform KKT multiplier bounds for UE and SO equilibria, and proves
exact equivalence between the lower-level / upper-level congestion models and their Big-$M$ MINLP
reformulations.

## Main declarations

- `Papers.arxiv_2608_18708.totalDemandBound`, `Papers.arxiv_2608_18708.ueArcCostBound`,
  `Papers.arxiv_2608_18708.soArcCostBound`, `Papers.arxiv_2608_18708.originDemandBound`,
  `Papers.arxiv_2608_18708.comFlowBound`, `Papers.arxiv_2608_18708.ueTauBound`,
  `Papers.arxiv_2608_18708.soTauBound`, `Papers.arxiv_2608_18708.ueBigM`,
  `Papers.arxiv_2608_18708.soBigM`: explicit valid Big-$M$ bounds and nonnegativity/dominance
  theorems.
- `Papers.arxiv_2608_18708.exists_isUeKkt_bounded_of_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.exists_isSoKkt_bounded_of_isSystemOptimum`: uniform KKT multiplier
  bounds across `𝒰`.
- `Papers.arxiv_2608_18708.isUeKkt_of_isUeMinlp`,
  `Papers.arxiv_2608_18708.isSoKkt_of_isSoMinlp`,
  `Papers.arxiv_2608_18708.exists_isUeMinlp_of_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.exists_isSoMinlp_of_isSystemOptimum`,
  `Papers.arxiv_2608_18708.mem_ueFlowSet_iff_exists_isUeMinlp`,
  `Papers.arxiv_2608_18708.mem_soFlowSet_iff_exists_isSoMinlp`,
  `Papers.arxiv_2608_18708.isUpperOptimal_ue_iff_exists_isUeMinlpOptimal`,
  `Papers.arxiv_2608_18708.isUpperOptimal_so_iff_exists_isSoMinlpOptimal`: Big-$M$ MINLP
  reformulation equivalences.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `formulations.tex`: `\label{eq:user-equi:big-m-ref}`, and Section `\label{sec:big-m}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset

section BigMBounds

section DemandAndCostBounds
variable {V : Type*}

/-- Uniform upper bound on total demand `∑_{k ∈ K} d_k` across the uncertainty set `𝒰`. -/
noncomputable def totalDemandBound (N : TrafficNetwork V) : ℝ :=
  sSup ((fun d : ↥N.commodities → ℝ ↦ ∑ k : ↥N.commodities, d k) '' N.uncertainty)

/-- Definitional unfolding of `totalDemandBound`. -/
lemma totalDemandBound_def (N : TrafficNetwork V) :
    totalDemandBound N =
      sSup ((fun d : ↥N.commodities → ℝ ↦ ∑ k : ↥N.commodities, d k) '' N.uncertainty) := by
  rw [totalDemandBound]

/-- Uniform upper bound on UE arc cost `c_a(z)` over `z ∈ [0, totalDemandBound N]`. -/
noncomputable def ueArcCostBound (N : TrafficNetwork V) (a : Arc N.graph) : ℝ :=
  sSup (N.cost a '' Set.Icc 0 (totalDemandBound N))

/-- Definitional unfolding of `ueArcCostBound`. -/
lemma ueArcCostBound_def (N : TrafficNetwork V) (a : Arc N.graph) :
    ueArcCostBound N a = sSup (N.cost a '' Set.Icc 0 (totalDemandBound N)) := by
  rw [ueArcCostBound]

/-- Uniform upper bound on SO marginal cost `c_a(z) + z c'_a(z)` over
`z ∈ [0, totalDemandBound N]`. -/
noncomputable def soArcCostBound (N : TrafficNetwork V) (a : Arc N.graph) : ℝ :=
  sSup ((fun z : ℝ ↦ N.cost a z + z * derivWithin (N.cost a) (Set.Ici 0) z) ''
    Set.Icc 0 (totalDemandBound N))

/-- Definitional unfolding of `soArcCostBound`. -/
lemma soArcCostBound_def (N : TrafficNetwork V) (a : Arc N.graph) :
    soArcCostBound N a =
      sSup ((fun z : ℝ ↦ N.cost a z + z * derivWithin (N.cost a) (Set.Ici 0) z) ''
        Set.Icc 0 (totalDemandBound N)) := by
  rw [soArcCostBound]

/-- Every demand `d ∈ N.uncertainty` satisfies `∑ k, d k ≤ totalDemandBound N`. -/
theorem sum_demand_le_totalDemandBound {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty) :
    ∑ k : ↥N.commodities, d k ≤ totalDemandBound N := by
  rw [totalDemandBound_def]
  have hcont : Continuous fun d' : ↥N.commodities → ℝ ↦ ∑ k : ↥N.commodities, d' k :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k
  exact le_csSup (hunc.isCompact.image hcont).bddAbove ⟨d, hd, rfl⟩

/-- `totalDemandBound N` is nonnegative under `HasUncertaintyAssumptions`. -/
theorem totalDemandBound_nonneg {N : TrafficNetwork V} (hunc : HasUncertaintyAssumptions N) :
    0 ≤ totalDemandBound N := by
  obtain ⟨d₀, hd₀⟩ := hunc.nonempty
  exact (Finset.sum_nonneg fun k _ ↦ hunc.nonneg hd₀ k).trans
    (sum_demand_le_totalDemandBound hunc hd₀)

/-- Every `z ∈ [0, totalDemandBound N]` satisfies `N.cost a z ≤ ueArcCostBound N a`. -/
theorem cost_le_ueArcCostBound {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) {z : ℝ} (hz0 : 0 ≤ z)
    (hzB : z ≤ totalDemandBound N) :
    N.cost a z ≤ ueArcCostBound N a := by
  rw [ueArcCostBound_def]
  have hcont : ContinuousOn (N.cost a) (Set.Icc 0 (totalDemandBound N)) :=
    (hreg.contDiffOn a).continuousOn.mono fun _ hw ↦ hw.1
  exact le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨z, ⟨hz0, hzB⟩, rfl⟩

/-- Every `z ∈ [0, totalDemandBound N]` satisfies
`c_a(z) + z c'_a(z) ≤ soArcCostBound N a`. -/
theorem soMarginalCost_le_soArcCostBound {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) {z : ℝ} (hz0 : 0 ≤ z)
    (hzB : z ≤ totalDemandBound N) :
    N.cost a z + z * derivWithin (N.cost a) (Set.Ici 0) z ≤ soArcCostBound N a := by
  rw [soArcCostBound_def]
  have hderivCont : ContinuousOn (derivWithin (N.cost a) (Set.Ici 0)) (Set.Ici 0) :=
    (hreg.contDiffOn a).continuousOn_derivWithin (uniqueDiffOn_Ici 0) (le_refl 1)
  have hcont : ContinuousOn
      (fun w : ℝ ↦ N.cost a w + w * derivWithin (N.cost a) (Set.Ici 0) w)
      (Set.Icc 0 (totalDemandBound N)) :=
    ((hreg.contDiffOn a).continuousOn.add
      (continuous_id.continuousOn.mul hderivCont)).mono fun _ hw ↦ hw.1
  exact le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨z, ⟨hz0, hzB⟩, rfl⟩

end DemandAndCostBounds

section OriginDemandBounds
variable {V : Type*} [DecidableEq V]

/-- Uniform upper bound on origin-`s` demand `∑_{k ∈ K_s} d_k` across `𝒰`. -/
noncomputable def originDemandBound (N : TrafficNetwork V) (s : ↥N.origins) : ℝ :=
  sSup ((fun d : ↥N.commodities → ℝ ↦
    ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) '' N.uncertainty)

/-- Definitional unfolding of `originDemandBound`. -/
lemma originDemandBound_def (N : TrafficNetwork V) (s : ↥N.origins) :
    originDemandBound N s =
      sSup ((fun d : ↥N.commodities → ℝ ↦
        ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) '' N.uncertainty) := by
  rw [originDemandBound]

/-- Every `d ∈ N.uncertainty` satisfies `∑_{k ∈ K_s} d_k ≤ originDemandBound N s`. -/
theorem sum_origin_demand_le_originDemandBound {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (s : ↥N.origins)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty) :
    (∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) ≤ originDemandBound N s := by
  rw [originDemandBound_def]
  have hcont : Continuous fun d' : ↥N.commodities → ℝ ↦
      ∑ k : ↥N.commodities, if k.1.1 = s.1 then d' k else 0 := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    split_ifs
    · exact continuous_apply k
    · exact continuous_const
  exact le_csSup (hunc.isCompact.image hcont).bddAbove ⟨d, hd, rfl⟩

/-- `originDemandBound N s` is nonnegative under `HasUncertaintyAssumptions`. -/
theorem originDemandBound_nonneg {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (s : ↥N.origins) :
    0 ≤ originDemandBound N s := by
  obtain ⟨d₀, hd₀⟩ := hunc.nonempty
  have h0 : 0 ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d₀ k else 0 :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hunc.nonneg hd₀ k; exact le_rfl]
  exact h0.trans (sum_origin_demand_le_originDemandBound hunc s hd₀)

/-- Explicit valid flow Big-$M$ constants `N^s_a` for both UE and SO MINLP reformulations. -/
noncomputable def comFlowBound (N : TrafficNetwork V) (s : ↥N.origins) (_ : Arc N.graph) : ℝ :=
  originDemandBound N s

/-- Definitional unfolding of `comFlowBound`. -/
lemma comFlowBound_def (N : TrafficNetwork V) (s : ↥N.origins) (a : Arc N.graph) :
    comFlowBound N s a = originDemandBound N s := by
  rw [comFlowBound]

/-- Nonnegativity of `comFlowBound N`. -/
theorem comFlowBound_nonneg {N : TrafficNetwork V} (hunc : HasUncertaintyAssumptions N)
    (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ comFlowBound N s a := by
  rw [comFlowBound_def]
  exact originDemandBound_nonneg hunc s

end OriginDemandBounds

section TauAndBigMDefs
variable {V : Type*} [Fintype V]

/-- Uniform upper bound on nonnegative UE KKT dual multipliers `τ^s_v`. -/
noncomputable def ueTauBound (N : TrafficNetwork V) : ℝ := by
  classical exact ∑ a : Arc N.graph, ueArcCostBound N a

/-- Definitional unfolding of `ueTauBound` when `N.graph.Adj` is decidable. -/
lemma ueTauBound_def (N : TrafficNetwork V) [DecidableRel N.graph.Adj] :
    ueTauBound N = ∑ a : Arc N.graph, ueArcCostBound N a := by
  rw [ueTauBound]; convert rfl

/-- Uniform upper bound on nonnegative SO KKT dual multipliers `τ^s_v`. -/
noncomputable def soTauBound (N : TrafficNetwork V) : ℝ := by
  classical exact ∑ a : Arc N.graph, soArcCostBound N a

/-- Definitional unfolding of `soTauBound` when `N.graph.Adj` is decidable. -/
lemma soTauBound_def (N : TrafficNetwork V) [DecidableRel N.graph.Adj] :
    soTauBound N = ∑ a : Arc N.graph, soArcCostBound N a := by
  rw [soTauBound]; convert rfl

/-- Explicit valid Big-$M$ constants `M^s_a` for the UE MINLP reformulation (`eq:minlp-ref:ue`). -/
noncomputable def ueBigM (N : TrafficNetwork V)
    (_ : ↥N.origins) (a : Arc N.graph) : ℝ :=
  ueArcCostBound N a + ueTauBound N

/-- Definitional unfolding of `ueBigM`. -/
lemma ueBigM_def (N : TrafficNetwork V)
    (s : ↥N.origins) (a : Arc N.graph) :
    ueBigM N s a = ueArcCostBound N a + ueTauBound N := by
  rw [ueBigM]

/-- Explicit valid Big-$M$ constants `M^s_a` for the SO MINLP reformulation (`eq:minlp-ref:so`). -/
noncomputable def soBigM (N : TrafficNetwork V)
    (_ : ↥N.origins) (a : Arc N.graph) : ℝ :=
  soArcCostBound N a + soTauBound N

/-- Definitional unfolding of `soBigM`. -/
lemma soBigM_def (N : TrafficNetwork V)
    (s : ↥N.origins) (a : Arc N.graph) :
    soBigM N s a = soArcCostBound N a + soTauBound N := by
  rw [soBigM]

/-- Nonnegativity of `ueTauBound N`. -/
theorem ueTauBound_nonneg {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N) :
    0 ≤ ueTauBound N := by
  classical
  rw [ueTauBound_def]
  exact Finset.sum_nonneg fun a _ ↦
    (hreg.pos a le_rfl).le.trans
      (cost_le_ueArcCostBound hreg a le_rfl (totalDemandBound_nonneg hunc))

/-- Nonnegativity of `soTauBound N`. -/
theorem soTauBound_nonneg {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N) :
    0 ≤ soTauBound N := by
  classical
  rw [soTauBound_def]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have h0 : 0 ≤ N.cost a 0 + 0 * derivWithin (N.cost a) (Set.Ici 0) 0 := by
    rw [zero_mul, add_zero]
    exact (hreg.pos a le_rfl).le
  exact h0.trans (soMarginalCost_le_soArcCostBound hreg a le_rfl (totalDemandBound_nonneg hunc))

/-- Nonnegativity of `ueBigM N`. -/
theorem ueBigM_nonneg {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ ueBigM N s a := by
  rw [ueBigM_def]
  exact add_nonneg
    ((hreg.pos a le_rfl).le.trans
      (cost_le_ueArcCostBound hreg a le_rfl (totalDemandBound_nonneg hunc)))
    (ueTauBound_nonneg hunc hreg)

/-- Nonnegativity of `soBigM N`. -/
theorem soBigM_nonneg {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ soBigM N s a := by
  rw [soBigM_def]
  have h0 : 0 ≤ N.cost a 0 + 0 * derivWithin (N.cost a) (Set.Ici 0) 0 := by
    rw [zero_mul, add_zero]
    exact (hreg.pos a le_rfl).le
  exact add_nonneg
    (h0.trans (soMarginalCost_le_soArcCostBound hreg a le_rfl (totalDemandBound_nonneg hunc)))
    (soTauBound_nonneg hunc hreg)

end TauAndBigMDefs

section UniformKktBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every UE solution for `d ∈ N.uncertainty` admits KKT multipliers uniformly bounded in
`[0, ueTauBound N]`. -/
theorem exists_isUeKkt_bounded_of_isUserEquilibrium
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) :
    ∃ τ : ↥N.origins → V → ℝ, IsUeKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v ∧ τ s v ≤ ueTauBound N := by
  classical
  have hd0 : ∀ k, 0 ≤ d k := hunc.nonneg hd
  have hsum : ∑ a : Arc N.graph, N.cost a (f a) ≤ ueTauBound N := by
    rw [ueTauBound_def]
    refine Finset.sum_le_sum fun a _ ↦ cost_le_ueArcCostBound hreg a
      (hue.feasible.arcFlow_nonneg a) ?_
    exact (hue.arcFlow_le hreg hd0 a).trans (sum_demand_le_totalDemandBound hunc hd)
  exact exists_isUeKkt_of_isUserEquilibrium hreg hd0 hue hsum

/-- Every SO solution for `d ∈ N.uncertainty` admits KKT multipliers uniformly bounded in
`[0, soTauBound N]`. -/
theorem exists_isSoKkt_bounded_of_isSystemOptimum
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) :
    ∃ τ : ↥N.origins → V → ℝ, IsSoKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v ∧ τ s v ≤ soTauBound N := by
  classical
  have hd0 : ∀ k, 0 ≤ d k := hunc.nonneg hd
  have hsum : ∑ a : Arc N.graph,
      (N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a)) ≤ soTauBound N := by
    rw [soTauBound_def]
    refine Finset.sum_le_sum fun a _ ↦ soMarginalCost_le_soArcCostBound hreg a
      (hso.feasible.arcFlow_nonneg a) ?_
    exact (hso.arcFlow_le hreg hd0 a).trans (sum_demand_le_totalDemandBound hunc hd)
  exact exists_isSoKkt_of_isSystemOptimum hreg hd0 hso hsum

end UniformKktBounds

end BigMBounds

section MinlpEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every feasible UE Big-$M$ MINLP point projects to a demand in `N.uncertainty` and a UE KKT
solution, unconditionally for any constants `Mval, Nval`. -/
theorem isUeKkt_of_isUeMinlp {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ}
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} {y : ↥N.origins → Arc N.graph → ℝ}
    (h : IsUeMinlp N Mval Nval d f x τ y) :
    d ∈ N.uncertainty ∧ IsUeKkt N d f x τ := by
  refine ⟨h.mem_uncertainty, isUeKkt_iff.mpr ⟨h.feasible, fun s a ↦ ?_⟩⟩
  refine ⟨h.reducedCost_nonneg s a, ?_⟩
  rcases h.binary s a with hy0 | hy1
  · have hx0 : x s a = 0 := by
      have hle := h.comFlow_le s a
      rw [hy0, mul_zero] at hle
      exact le_antisymm hle (h.feasible.comFlow_nonneg s a)
    rw [hx0, mul_zero]
  · have hrc0 : ueReducedCost N f τ s a = 0 := by
      have hle := h.reducedCost_le s a
      rw [hy1, sub_self, mul_zero] at hle
      exact le_antisymm hle (h.reducedCost_nonneg s a)
    rw [hrc0, zero_mul]

/-- Every feasible SO Big-$M$ MINLP point projects to a demand in `N.uncertainty` and an SO KKT
solution, unconditionally for any constants `Mval, Nval`. -/
theorem isSoKkt_of_isSoMinlp {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ}
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} {y : ↥N.origins → Arc N.graph → ℝ}
    (h : IsSoMinlp N Mval Nval d f x τ y) :
    d ∈ N.uncertainty ∧ IsSoKkt N d f x τ := by
  refine ⟨h.mem_uncertainty, isSoKkt_iff.mpr ⟨h.feasible, fun s a ↦ ?_⟩⟩
  refine ⟨h.reducedCost_nonneg s a, ?_⟩
  rcases h.binary s a with hy0 | hy1
  · have hx0 : x s a = 0 := by
      have hle := h.comFlow_le s a
      rw [hy0, mul_zero] at hle
      exact le_antisymm hle (h.feasible.comFlow_nonneg s a)
    rw [hx0, mul_zero]
  · have hrc0 : soReducedCost N f τ s a = 0 := by
      have hle := h.reducedCost_le s a
      rw [hy1, sub_self, mul_zero] at hle
      exact le_antisymm hle (h.reducedCost_nonneg s a)
    rw [hrc0, zero_mul]

/-- Any UE solution for `d ∈ N.uncertainty` extends to a feasible UE MINLP point for any constants
`Mval ≥ ueBigM N` and `Nval ≥ comFlowBound N`. -/
theorem exists_isUeMinlp_of_isUserEquilibrium
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, ueBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) :
    ∃ τ y, IsUeMinlp N Mval Nval d f x τ y := by
  classical
  obtain ⟨τ, hkkt, hτ_bounds⟩ := exists_isUeKkt_bounded_of_isUserEquilibrium hunc hreg hd hue
  let y : ↥N.origins → Arc N.graph → ℝ := fun s a ↦ if 0 < x s a then 1 else 0
  refine ⟨τ, y, isUeMinlp_iff.mpr ⟨hd, hue.feasible, fun s a ↦ ?_, fun s a ↦ ?_, fun s a ↦ ?_⟩⟩
  · exact Optimization.isBinary_ite (0 < x s a)
  · refine ⟨hkkt.reducedCost_nonneg s a, ?_⟩
    by_cases hpos : 0 < x s a
    · have hy1 : y s a = 1 := by simp [y, hpos]
      have hrc0 : ueReducedCost N f τ s a = 0 :=
        (mul_eq_zero.mp (hkkt.comp_slack s a)).resolve_right hpos.ne'
      rw [hy1, sub_self, mul_zero, hrc0]
    · have hy0 : y s a = 0 := by simp [y, hpos]
      rw [hy0, sub_zero, mul_one, ueReducedCost_def]
      have hcost : N.cost a (f a) ≤ ueArcCostBound N a :=
        cost_le_ueArcCostBound hreg a (hue.feasible.arcFlow_nonneg a)
          ((hue.arcFlow_le hreg (hunc.nonneg hd) a).trans (sum_demand_le_totalDemandBound hunc hd))
      have hτ1 := (hτ_bounds s a.1.1).2
      have hτ2 := (hτ_bounds s a.1.2).1
      have hbig : ueBigM N s a ≤ Mval s a := hM s a
      rw [ueBigM_def] at hbig
      linarith
  · by_cases hpos : 0 < x s a
    · have hy1 : y s a = 1 := by simp [y, hpos]
      rw [hy1, mul_one]
      have hx_le := (hue.comFlow_le hreg (hunc.nonneg hd) s a).trans
        (sum_origin_demand_le_originDemandBound hunc s hd)
      have hbig : comFlowBound N s a ≤ Nval s a := hN s a
      rw [comFlowBound_def] at hbig
      exact hx_le.trans hbig
    · have hx0 : x s a = 0 := le_antisymm (not_lt.mp hpos) (hue.feasible.comFlow_nonneg s a)
      have hy0 : y s a = 0 := by simp [y, hpos]
      rw [hx0, hy0, mul_zero]

/-- Any SO solution for `d ∈ N.uncertainty` extends to a feasible SO MINLP point for any constants
`Mval ≥ soBigM N` and `Nval ≥ comFlowBound N`. -/
theorem exists_isSoMinlp_of_isSystemOptimum
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, soBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) :
    ∃ τ y, IsSoMinlp N Mval Nval d f x τ y := by
  classical
  obtain ⟨τ, hkkt, hτ_bounds⟩ := exists_isSoKkt_bounded_of_isSystemOptimum hunc hreg hd hso
  let y : ↥N.origins → Arc N.graph → ℝ := fun s a ↦ if 0 < x s a then 1 else 0
  refine ⟨τ, y, isSoMinlp_iff.mpr ⟨hd, hso.feasible, fun s a ↦ ?_, fun s a ↦ ?_, fun s a ↦ ?_⟩⟩
  · exact Optimization.isBinary_ite (0 < x s a)
  · refine ⟨hkkt.reducedCost_nonneg s a, ?_⟩
    by_cases hpos : 0 < x s a
    · have hy1 : y s a = 1 := by simp [y, hpos]
      have hrc0 : soReducedCost N f τ s a = 0 :=
        (mul_eq_zero.mp (hkkt.comp_slack s a)).resolve_right hpos.ne'
      rw [hy1, sub_self, mul_zero, hrc0]
    · have hy0 : y s a = 0 := by simp [y, hpos]
      rw [hy0, sub_zero, mul_one, soReducedCost_def]
      have hcost : N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a) ≤
          soArcCostBound N a :=
        soMarginalCost_le_soArcCostBound hreg a (hso.feasible.arcFlow_nonneg a)
          ((hso.arcFlow_le hreg (hunc.nonneg hd) a).trans (sum_demand_le_totalDemandBound hunc hd))
      have hτ1 := (hτ_bounds s a.1.1).2
      have hτ2 := (hτ_bounds s a.1.2).1
      have hbig : soBigM N s a ≤ Mval s a := hM s a
      rw [soBigM_def] at hbig
      linarith
  · by_cases hpos : 0 < x s a
    · have hy1 : y s a = 1 := by simp [y, hpos]
      rw [hy1, mul_one]
      have hx_le := (hso.comFlow_le hreg (hunc.nonneg hd) s a).trans
        (sum_origin_demand_le_originDemandBound hunc s hd)
      have hbig : comFlowBound N s a ≤ Nval s a := hN s a
      rw [comFlowBound_def] at hbig
      exact hx_le.trans hbig
    · have hx0 : x s a = 0 := le_antisymm (not_lt.mp hpos) (hso.feasible.comFlow_nonneg s a)
      have hy0 : y s a = 0 := by simp [y, hpos]
      rw [hx0, hy0, mul_zero]

/-- Characterization of `f ∈ ueFlowSet N d` via Big-$M$ MINLP feasibility (`eq:minlp-ref:ue`). -/
theorem mem_ueFlowSet_iff_exists_isUeMinlp
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, ueBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty) {f : Arc N.graph → ℝ} :
    f ∈ ueFlowSet N d ↔ ∃ x τ y, IsUeMinlp N Mval Nval d f x τ y := by
  rw [mem_ueFlowSet_iff]
  constructor
  · rintro ⟨x, hue⟩
    obtain ⟨τ, y, hminlp⟩ := exists_isUeMinlp_of_isUserEquilibrium hunc hreg hM hN hd hue
    exact ⟨x, τ, y, hminlp⟩
  · rintro ⟨x, τ, y, hminlp⟩
    exact ⟨x, isUserEquilibrium_of_isUeKkt hreg (isUeKkt_of_isUeMinlp hminlp).2⟩

/-- Characterization of `f ∈ soFlowSet N d` via Big-$M$ MINLP feasibility (`eq:minlp-ref:so`). -/
theorem mem_soFlowSet_iff_exists_isSoMinlp
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, soBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty) {f : Arc N.graph → ℝ} :
    f ∈ soFlowSet N d ↔ ∃ x τ y, IsSoMinlp N Mval Nval d f x τ y := by
  rw [mem_soFlowSet_iff]
  constructor
  · rintro ⟨x, hso⟩
    obtain ⟨τ, y, hminlp⟩ := exists_isSoMinlp_of_isSystemOptimum hunc hreg hM hN hd hso
    exact ⟨x, τ, y, hminlp⟩
  · rintro ⟨x, τ, y, hminlp⟩
    exact ⟨x, isSystemOptimum_of_isSoKkt hreg (isSoKkt_of_isSoMinlp hminlp).2⟩

/-- Exact equivalence between upper-level UE optimality (`eq:upper-level-problem`) and UE MINLP
optimality (`eq:minlp-ref:ue`). -/
theorem isUpperOptimal_ue_iff_exists_isUeMinlpOptimal
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, ueBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} :
    IsUpperOptimal N (ueFlowSet N) d f ↔
      ∃ x τ y, IsUeMinlpOptimal N Mval Nval d f x τ y := by
  constructor
  · intro hopt
    obtain ⟨x, hue⟩ := (mem_ueFlowSet_iff).mp hopt.mem_flows
    obtain ⟨τ, y, hminlp⟩ :=
      exists_isUeMinlp_of_isUserEquilibrium hunc hreg hM hN hopt.mem_uncertainty hue
    refine ⟨x, τ, y, isUeMinlpOptimal_iff.mpr ⟨hminlp, fun d' f' x' τ' y' h' ↦ ?_⟩⟩
    obtain ⟨hd', hkkt'⟩ := isUeKkt_of_isUeMinlp h'
    exact hopt.le_latency hd'
      ((mem_ueFlowSet_iff).mpr ⟨x', isUserEquilibrium_of_isUeKkt hreg hkkt'⟩)
  · rintro ⟨x, τ, y, hopt⟩
    obtain ⟨hd, hkkt⟩ := isUeKkt_of_isUeMinlp hopt.minlp
    refine isUpperOptimal_iff.mpr ⟨hd,
      (mem_ueFlowSet_iff).mpr ⟨x, isUserEquilibrium_of_isUeKkt hreg hkkt⟩,
      fun d' hd' f' hf' ↦ ?_⟩
    obtain ⟨x', τ', y', h'⟩ := (mem_ueFlowSet_iff_exists_isUeMinlp hunc hreg hM hN hd').mp hf'
    exact hopt.le_latency h'

/-- Exact equivalence between upper-level SO optimality (`eq:upper-level-problem`) and SO MINLP
optimality (`eq:minlp-ref:so`). -/
theorem isUpperOptimal_so_iff_exists_isSoMinlpOptimal
    {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    (hM : ∀ s a, soBigM N s a ≤ Mval s a) (hN : ∀ s a, comFlowBound N s a ≤ Nval s a)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} :
    IsUpperOptimal N (soFlowSet N) d f ↔
      ∃ x τ y, IsSoMinlpOptimal N Mval Nval d f x τ y := by
  constructor
  · intro hopt
    obtain ⟨x, hso⟩ := (mem_soFlowSet_iff).mp hopt.mem_flows
    obtain ⟨τ, y, hminlp⟩ :=
      exists_isSoMinlp_of_isSystemOptimum hunc hreg hM hN hopt.mem_uncertainty hso
    refine ⟨x, τ, y, isSoMinlpOptimal_iff.mpr ⟨hminlp, fun d' f' x' τ' y' h' ↦ ?_⟩⟩
    obtain ⟨hd', hkkt'⟩ := isSoKkt_of_isSoMinlp h'
    exact hopt.le_latency hd'
      ((mem_soFlowSet_iff).mpr ⟨x', isSystemOptimum_of_isSoKkt hreg hkkt'⟩)
  · rintro ⟨x, τ, y, hopt⟩
    obtain ⟨hd, hkkt⟩ := isSoKkt_of_isSoMinlp hopt.minlp
    refine isUpperOptimal_iff.mpr ⟨hd,
      (mem_soFlowSet_iff).mpr ⟨x, isSystemOptimum_of_isSoKkt hreg hkkt⟩,
      fun d' hd' f' hf' ↦ ?_⟩
    obtain ⟨x', τ', y', h'⟩ := (mem_soFlowSet_iff_exists_isSoMinlp hunc hreg hM hN hd').mp hf'
    exact hopt.le_latency h'

end MinlpEquivalence

end Papers.arxiv_2608_18708
