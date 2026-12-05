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

public import Papers.arxiv_2608_18708.Wardrop

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import TauCeti.Combinatorics.Network.Decomposition


/-!
# Flow Feasibility, Acyclicity, and Bounded Optimal Existence

This module proves feasibility of multi-commodity flows under network connectivity, path–cycle
decomposition upper bounds for acyclic flows, strict objective improvement under positive-cycle
subtraction, acyclicity of all optimal User Equilibrium (UE) and System Optimum (SO) flows, and
existence of uniformly bounded UE and SO solutions.

## Main declarations

- `Papers.arxiv_2608_18708.exists_feasibleFlow_of_isCommodityConnected`: existence of a feasible
  multi-commodity flow under `IsCommodityConnected` and nonnegative demands.
- `Papers.arxiv_2608_18708.comFlow_le_sum_demand_of_isAcyclic`,
  `Papers.arxiv_2608_18708.arcFlow_le_sum_demand_of_isAcyclic`: acyclic flow bounds via
  `TauCeti.PathCycleDecomposition`.
- `Papers.arxiv_2608_18708.exists_isPath_mem_arrows_of_comFlow_pos_of_isAcyclic`: every
  positive-flow arc in an acyclic feasible flow lies on a positive-flow simple dipath from the
  corresponding origin.
- `Papers.arxiv_2608_18708.isAcyclic_of_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.isAcyclic_of_isSystemOptimum`: acyclicity of optimal UE and SO
  origin-aggregated flows under `HasRegularCosts`.
- `Papers.arxiv_2608_18708.IsUserEquilibrium.comFlow_le`,
  `Papers.arxiv_2608_18708.IsUserEquilibrium.arcFlow_le`,
  `Papers.arxiv_2608_18708.IsSystemOptimum.comFlow_le`,
  `Papers.arxiv_2608_18708.IsSystemOptimum.arcFlow_le`: unconditional flow bounds for optimal
  UE and SO solutions.
- `Papers.arxiv_2608_18708.exists_userEquilibrium_bounded`,
  `Papers.arxiv_2608_18708.exists_systemOptimum_bounded`,
  `Papers.arxiv_2608_18708.ueFlowSet_nonempty`,
  `Papers.arxiv_2608_18708.soFlowSet_nonempty`: existence of bounded optimal UE and SO solutions.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `formulations.tex`: `\label{prop:existence-flow-bounds}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset MeasureTheory

section FlowHelpers

section DemandHelpers
variable {V : Type*} [DecidableEq V]

private lemma sum_origins_sum_demand_eq (N : TrafficNetwork V) (d : ↥N.commodities → ℝ) :
    ∑ s : ↥N.origins, (∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) =
      ∑ k : ↥N.commodities, d k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : k.1.1 ∈ N.origins := (N.commodities_subset k.2).1
  rw [Finset.sum_eq_single ⟨k.1.1, hs⟩]
  · simp
  · intro s _ hne
    have hne' : k.1.1 ≠ s.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    simp [hne']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma netDemand_self_nonneg (N : TrafficNetwork V) {d : ↥N.commodities → ℝ}
    (hd : ∀ k, 0 ≤ d k) (s : V) : 0 ≤ netDemand N d s s := by
  simp only [netDemand_def, ↓reduceIte, sub_nonneg]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases h1 : k.1 = (s, s)
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> [exact hd k; exact le_rfl]

private lemma netDemand_self_le (N : TrafficNetwork V) {d : ↥N.commodities → ℝ}
    (hd : ∀ k, 0 ≤ d k) (s : V) :
    netDemand N d s s ≤ ∑ k : ↥N.commodities, if k.1.1 = s then d k else 0 := by
  simp only [netDemand_def, ↓reduceIte]
  exact sub_le_self _ <| Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact hd k; exact le_rfl]

end DemandHelpers

section CostIntegralHelpers
variable {V : Type*}

private lemma continuousOn_cost_of_hasRegularCosts {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) :
    ContinuousOn (N.cost a) (Set.Ici 0) :=
  (hreg.contDiffOn a).continuousOn

private lemma continuous_cost_maxZero {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) : Continuous fun ξ : ℝ ↦ N.cost a (max ξ 0) :=
  (continuousOn_cost_of_hasRegularCosts hreg a).comp_continuous
    (continuous_id.max continuous_const) fun ξ ↦ le_max_right ξ 0

private lemma intervalIntegrable_cost_of_nonneg {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable (N.cost a) volume u v := by
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_cost_of_hasRegularCosts hreg a).mono fun ξ hξ ↦
    (le_min hu hv).trans hξ.1

private lemma ueIntegral_eq_maxZero {N : TrafficNetwork V} (a : Arc N.graph) {z : ℝ}
    (hz : 0 ≤ z) :
    ∫ ξ in (0 : ℝ)..z, N.cost a ξ = ∫ ξ in (0 : ℝ)..z, N.cost a (max ξ 0) := by
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [Set.uIcc_of_le hz] at hξ
  simp [max_eq_left hξ.1]

private lemma continuousOn_ueIntegral {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) :
    ContinuousOn (fun z : ℝ ↦ ∫ ξ in (0 : ℝ)..z, N.cost a ξ) (Set.Ici 0) := by
  have hcont : Continuous fun z : ℝ ↦ ∫ ξ in (0 : ℝ)..z, N.cost a (max ξ 0) :=
    intervalIntegral.continuous_primitive
      (fun u v ↦ (continuous_cost_maxZero hreg a).intervalIntegrable u v) 0
  exact hcont.continuousOn.congr fun z hz ↦ ueIntegral_eq_maxZero a hz

private lemma ueIntegral_le_of_le {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ ξ in (0 : ℝ)..u, N.cost a ξ ≤ ∫ ξ in (0 : ℝ)..v, N.cost a ξ := by
  have hv : 0 ≤ v := hu.trans huv
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_cost_of_nonneg hreg a le_rfl hv)
    (intervalIntegrable_cost_of_nonneg hreg a le_rfl hu)]
  exact intervalIntegral.integral_nonneg huv fun ξ hξ ↦ (hreg.pos a (hu.trans hξ.1)).le

private lemma ueIntegral_lt_of_lt {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∫ ξ in (0 : ℝ)..u, N.cost a ξ < ∫ ξ in (0 : ℝ)..v, N.cost a ξ := by
  have hv : 0 ≤ v := hu.trans huv.le
  rw [← sub_pos, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_cost_of_nonneg hreg a le_rfl hv)
    (intervalIntegrable_cost_of_nonneg hreg a le_rfl hu)]
  refine intervalIntegral.integral_pos huv
    ((continuousOn_cost_of_hasRegularCosts hreg a).mono fun ξ hξ ↦ hu.trans hξ.1)
    (fun ξ hξ ↦ (hreg.pos a (hu.trans hξ.1.le)).le)
    ⟨u, Set.left_mem_Icc.mpr huv.le, hreg.pos a hu⟩

end CostIntegralHelpers

section ObjectiveHelpers
variable {V : Type*} [Fintype V]

private lemma continuousOn_ueObjective {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) :
    ContinuousOn (ueObjective N) {f : Arc N.graph → ℝ | ∀ a, 0 ≤ f a} := by
  classical
  have hfun : ueObjective N = fun f ↦ ∑ a : Arc N.graph, ∫ ξ in (0 : ℝ)..f a, N.cost a ξ := by
    ext f
    exact ueObjective_def N f
  rw [hfun]
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
  exact (continuousOn_ueIntegral hreg a).comp (continuous_apply a).continuousOn
    fun f hf ↦ hf a

private lemma continuousOn_soObjective {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) :
    ContinuousOn (soObjective N) {f : Arc N.graph → ℝ | ∀ a, 0 ≤ f a} := by
  classical
  have hfun : soObjective N = fun f ↦ ∑ a : Arc N.graph, N.cost a (f a) * f a := by
    ext f
    exact soObjective_def N f
  rw [hfun]
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
  have hca : ContinuousOn (fun f : Arc N.graph → ℝ ↦ N.cost a (f a))
      {f : Arc N.graph → ℝ | ∀ b, 0 ≤ f b} :=
    (continuousOn_cost_of_hasRegularCosts hreg a).comp (continuous_apply a).continuousOn
      fun f hf ↦ hf a
  exact hca.mul (continuous_apply a).continuousOn

private lemma ueObjective_le_of_le {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) {f f' : Arc N.graph → ℝ}
    (hf' : ∀ a, 0 ≤ f' a) (hle : ∀ a, f' a ≤ f a) :
    ueObjective N f' ≤ ueObjective N f := by
  classical
  rw [ueObjective_def, ueObjective_def]
  exact Finset.sum_le_sum fun a _ ↦ ueIntegral_le_of_le hreg a (hf' a) (hle a)

private lemma soObjective_le_of_le {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) {f f' : Arc N.graph → ℝ}
    (hf' : ∀ a, 0 ≤ f' a) (hle : ∀ a, f' a ≤ f a) :
    soObjective N f' ≤ soObjective N f := by
  classical
  rw [soObjective_def, soObjective_def]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hc : N.cost a (f' a) ≤ N.cost a (f a) :=
    hreg.monotoneOn a (hf' a) ((hf' a).trans (hle a)) (hle a)
  exact mul_le_mul hc (hle a) (hf' a) (hreg.pos a ((hf' a).trans (hle a))).le

end ObjectiveHelpers

end FlowHelpers

section FeasibleFlowExistence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under commodity connectivity (`as:graph`) and nonnegative demands `d ≥ 0`, there exists at
least one feasible flow `(f, x)` satisfying `IsFeasibleFlow N d f x`. -/
theorem exists_feasibleFlow_of_isCommodityConnected
    {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ∃ f x, IsFeasibleFlow N d f x := by
  classical
  have hwalk : ∀ k : ↥N.commodities,
      ∃ p : TauCeti.ArrowWalk N.graph.AdjHom k.1.1 k.1.2, p.IsPath := fun k ↦ by
    obtain ⟨w⟩ := (isCommodityConnected_iff_nonempty_arrowWalk.mp hconn) k.1 k.2
    obtain ⟨p, hp, _⟩ := w.exists_isPath_arrows_subset
    exact ⟨p, hp⟩
  choose p _ using hwalk
  let xAssign : ↥N.origins → TauCeti.Assignment N.graph.AdjHom ℝ := fun s ↦
    ∑ k : ↥N.commodities,
      if k.1.1 = s.1 then (⟨k.1.1, k.1.2, p k, d k⟩ :
        TauCeti.WeightedWalk N.graph.AdjHom ℝ).assignment else 0
  let x : ↥N.origins → Arc N.graph → ℝ := fun s a ↦ xAssign s ⟨a.2⟩
  let f : Arc N.graph → ℝ := fun a ↦ ∑ s : ↥N.origins, x s a
  have hx_nonneg : ∀ s a, 0 ≤ x s a := fun s a ↦ by
    dsimp only [x, xAssign]
    simp only [Finset.sum_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · rw [TauCeti.WeightedWalk.assignment_def]
      exact TauCeti.walkAssignment_nonneg (p k) (hd k) _ _ ⟨a.2⟩
    · exact le_rfl
  refine ⟨f, x, ?_⟩
  rw [isFeasibleFlow_iff]
  refine ⟨fun a ↦ Finset.sum_nonneg fun s _ ↦ hx_nonneg s a, hx_nonneg, fun _ ↦ rfl,
    fun s v ↦ ?_⟩
  have hto : toAssignment N.graph (x s) = xAssign s := by
    funext u w e
    simp [x, toAssignment_apply]
  rw [outFlow_sub_inFlow_eq_neg_excessAt, hto]
  have hexc : TauCeti.excessAt (xAssign s) v =
      ∑ k : ↥N.commodities, if k.1.1 = s.1 then
        (if v = k.1.2 then d k else 0) - (if v = k.1.1 then d k else 0) else 0 := by
    have hsum := congrFun (map_sum (TauCeti.excessHom N.graph.AdjHom ℝ) (fun k : ↥N.commodities ↦
      if k.1.1 = s.1 then (⟨k.1.1, k.1.2, p k, d k⟩ :
        TauCeti.WeightedWalk N.graph.AdjHom ℝ).assignment else 0) Finset.univ) v
    simp only [Finset.sum_apply, TauCeti.excessHom_apply] at hsum
    rw [show xAssign s = ∑ k : ↥N.commodities, _ from rfl, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hks : k.1.1 = s.1
    · simp [hks, TauCeti.WeightedWalk.assignment_def, TauCeti.excessAt_walkAssignment]
    · simp [hks, TauCeti.excessAt_zero]
  rw [hexc, netDemand_def, ← Finset.sum_neg_distrib]
  have hsplit : (∑ k : ↥N.commodities, -(if k.1.1 = s.1 then
      (if v = k.1.2 then d k else 0) - (if v = k.1.1 then d k else 0) else 0)) =
      (∑ k : ↥N.commodities, if k.1.1 = s.1 then (if v = k.1.1 then d k else 0) else 0) -
        ∑ k : ↥N.commodities, if k.1.1 = s.1 then (if v = k.1.2 then d k else 0) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  · by_cases hvs : v = s.1
    · simp only [hvs, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1.1 = s.1
      · simp [hk]
      · simp [hk]
    · simp only [hvs, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk1 : k.1.1 = s.1
        · simp [hk1, hvs]
        · simp [hk1]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with ⟨⟨u, w⟩, _⟩
    by_cases hu : u = s.1 <;> by_cases hw : v = w <;> simp [hu, hw, eq_comm]

end FeasibleFlowExistence

section DecompositionAndAcyclicity

private lemma list_sum_nonpos {l : List ℝ} (hl : ∀ r ∈ l, r ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.sum_cons]
    exact add_nonpos (hl r List.mem_cons_self)
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

private lemma arrowWalk_isPath_cast {V : Type*} {Q : V → V → Type*} {u u' v : V}
    (h : u = u') (w : TauCeti.ArrowWalk Q u v) (hw : w.IsPath) :
    ∃ w' : TauCeti.ArrowWalk Q u' v, w'.IsPath ∧ w'.arrows = w.arrows := by
  subst h
  exact ⟨w, hw, rfl⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma path_source_eq_of_decomp
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k) (s : ↥N.origins)
    (D : TauCeti.PathCycleDecomposition (toAssignment N.graph (x s)))
    {p : TauCeti.WeightedWalk N.graph.AdjHom ℝ} (hp : p ∈ D.paths) :
    p.source = s.1 := by
  by_contra hne
  have hnonneg : 0 ≤ TauCeti.excessAt (toAssignment N.graph (x s)) p.source := by
    rw [hf.excessAt_eq_neg_netDemand s p.source, neg_nonneg]
    exact netDemand_nonpos_of_ne N hd hne
  exact D.source_ne_of_mem_paths hp hnonneg rfl

private lemma sum_weight_paths_le_origin_demand
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k) (s : ↥N.origins)
    (D : TauCeti.PathCycleDecomposition (toAssignment N.graph (x s))) :
    (D.paths.map TauCeti.WeightedWalk.weight).sum ≤
      ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 := by
  have hfilt : (D.paths.filter fun p ↦ p.source = s.1) = D.paths :=
    List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (path_source_eq_of_decomp hf hd s D hp)
  have hsum := D.sum_weight_filter_source_eq_negPart s.1
  have hneg : TauCeti.excessAt (toAssignment N.graph (x s)) s.1 ≤ 0 := by
    rw [hf.excessAt_eq_neg_netDemand s s.1, neg_nonpos]
    exact netDemand_self_nonneg N hd s.1
  rw [hfilt, negPart_eq_neg.mpr hneg, hf.excessAt_eq_neg_netDemand s s.1, neg_neg] at hsum
  rw [hsum]
  exact netDemand_self_le N hd s.1

private lemma pathAssignment_le_origin_demand
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k) (s : ↥N.origins)
    (D : TauCeti.PathCycleDecomposition (toAssignment N.graph (x s))) (a : Arc N.graph) :
    D.pathAssignment ⟨a.2⟩ ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 := by
  rw [D.pathAssignment_def]
  simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
  have hle : (D.paths.map fun p ↦ p.assignment ⟨a.2⟩).sum ≤
      (D.paths.map TauCeti.WeightedWalk.weight).sum := by
    refine List.sum_le_sum fun p hp ↦ ?_
    rw [TauCeti.WeightedWalk.assignment_def]
    exact TauCeti.walkAssignment_le (D.isPath_walk p hp).nodup_arrows
      (D.weight_pos_of_mem_paths p hp).le ⟨a.2⟩
  exact hle.trans (sum_weight_paths_le_origin_demand hf hd s D)

omit [DecidableEq V] in
private lemma cycles_eq_nil_of_isAcyclic
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {g : Arc N.graph → ℝ} (hacyc : (toAssignment N.graph g).IsAcyclic)
    (D : TauCeti.PathCycleDecomposition (toAssignment N.graph g)) :
    D.cycles = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦ ?_
  exact (isAcyclic_toAssignment_iff.mp hacyc) c.walk (D.isCycle_walk c hc) fun e he ↦
    D.pos_of_mem_arrows_of_mem_cycles hc he

/-- For any feasible flow whose origin component `x s` is acyclic, every arc flow `x s a` is
bounded above by the total demand originating at `s`. -/
theorem comFlow_le_sum_demand_of_isAcyclic
    {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k)
    {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic) (a : Arc N.graph) :
    x s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 := by
  classical
  obtain ⟨D, _⟩ := TauCeti.exists_pathCycleDecomposition (⊤ : AddSubgroup ℝ)
    (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)) fun _ _ _ ↦ AddSubgroup.mem_top _
  have hcyc : D.cycles = [] := cycles_eq_nil_of_isAcyclic hacyc D
  have hpath : D.pathAssignment = toAssignment N.graph (x s) := by
    have hadd := D.pathAssignment_add_cycleAssignment
    rw [D.cycleAssignment_def, hcyc, List.map_nil, List.sum_nil, add_zero] at hadd
    exact hadd
  have hbound := pathAssignment_le_origin_demand hf hd s D a
  rwa [hpath, toAssignment_apply] at hbound

/-- For any feasible flow all of whose origin components `x s` are acyclic, every aggregate arc
flow `f a` is bounded above by the total demand across all commodities. -/
theorem arcFlow_le_sum_demand_of_isAcyclic
    {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k)
    (hacyc : ∀ s : ↥N.origins, (toAssignment N.graph (x s)).IsAcyclic) (a : Arc N.graph) :
    f a ≤ ∑ k : ↥N.commodities, d k := by
  rw [hf.flow_eq_sum a, ← sum_origins_sum_demand_eq N d]
  exact Finset.sum_le_sum fun s _ ↦ comFlow_le_sum_demand_of_isAcyclic hf hd (hacyc s) a

/-- Every arc carrying strictly positive origin flow `x s a > 0` in an acyclic feasible flow lies
on a simple directed path from `s.1` whose arrows all carry strictly positive `x s`-flow. -/
theorem exists_isPath_mem_arrows_of_comFlow_pos_of_isAcyclic
    {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hd : ∀ k, 0 ≤ d k)
    {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {a : Arc N.graph} (ha : 0 < x s a) :
    ∃ (t : V) (p : TauCeti.ArrowWalk N.graph.AdjHom s.1 t),
      p.IsPath ∧ ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.arrows ∧
        ∀ e ∈ p.arrows, 0 < x s ⟨(e.1, e.2.1), e.2.2.down⟩ := by
  classical
  obtain ⟨D, _⟩ := TauCeti.exists_pathCycleDecomposition (⊤ : AddSubgroup ℝ)
    (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)) fun _ _ _ ↦ AddSubgroup.mem_top _
  have hcyc : D.cycles = [] := cycles_eq_nil_of_isAcyclic hacyc D
  have hpath : D.pathAssignment = toAssignment N.graph (x s) := by
    have hadd := D.pathAssignment_add_cycleAssignment
    rw [D.cycleAssignment_def, hcyc, List.map_nil, List.sum_nil, add_zero] at hadd
    exact hadd
  have hpos_sum : 0 < (D.paths.map fun p ↦ p.assignment ⟨a.2⟩).sum := by
    have heq : (D.paths.map fun p ↦ p.assignment ⟨a.2⟩).sum = x s a := by
      calc (D.paths.map fun p ↦ p.assignment ⟨a.2⟩).sum
          = D.pathAssignment ⟨a.2⟩ := by
              simp only [D.pathAssignment_def, Pi.list_sum_apply, List.map_map, Function.comp_def]
        _ = toAssignment N.graph (x s) ⟨a.2⟩ := by rw [hpath]
        _ = x s a := rfl
    exact heq ▸ ha
  have hsome : ∃ p ∈ D.paths, 0 < p.assignment ⟨a.2⟩ := by
    by_contra hnot
    push Not at hnot
    have hle : (D.paths.map fun p ↦ p.assignment ⟨a.2⟩).sum ≤ 0 :=
      list_sum_nonpos fun r hr ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact hnot p hp
    linarith
  obtain ⟨p, hp, hpa⟩ := hsome
  have hmem : ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.walk.arrows := by
    by_contra hnm
    rw [TauCeti.WeightedWalk.assignment_def,
      TauCeti.walkAssignment_eq_zero_of_notMem p.walk p.weight hnm] at hpa
    exact lt_irrefl 0 hpa
  obtain ⟨q, hq, hq_arrows⟩ := arrowWalk_isPath_cast
    (path_source_eq_of_decomp hf hd s D hp) p.walk (D.isPath_walk p hp)
  refine ⟨p.target, q, hq, hq_arrows ▸ hmem, fun e he ↦ ?_⟩
  have hle := D.assignment_le_of_mem_paths hp e.1 e.2.1 e.2.2
  rw [D.assignment_apply_of_mem_arrows hp (hq_arrows ▸ he), toAssignment_apply] at hle
  exact (D.weight_pos_of_mem_paths p hp).trans_le hle

private lemma exists_cycle_sub_feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) {s₀ : ↥N.origins}
    {v : V} {c : TauCeti.ArrowWalk N.graph.AdjHom v v} (hc : c.IsCycle)
    (hpos : ∀ e ∈ c.arrows, 0 < x s₀ ⟨(e.1, e.2.1), e.2.2.down⟩) :
    ∃ f' x', IsFeasibleFlow N d f' x' ∧ (∀ a, f' a ≤ f a) ∧ ∃ a₀, f' a₀ < f a₀ := by
  classical
  let g := toAssignment N.graph (x s₀)
  let ε : ℝ := c.bottleneck g hc.arrows_ne_nil
  have hε_pos : 0 < ε := TauCeti.ArrowWalk.lt_bottleneck_iff.mpr fun e he ↦ by
    simpa [g, toAssignment_apply] using hpos e he
  have hle_g : TauCeti.walkAssignment c ε ≤ g :=
    TauCeti.walkAssignment_bottleneck_le (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s₀))
      hc.nodup_arrows hc.arrows_ne_nil
  have hnonneg_c : 0 ≤ TauCeti.walkAssignment c ε := TauCeti.walkAssignment_nonneg c hε_pos.le
  let x' : ↥N.origins → Arc N.graph → ℝ := fun s a ↦
    if s = s₀ then x s a - TauCeti.walkAssignment c ε ⟨a.2⟩ else x s a
  let f' : Arc N.graph → ℝ := fun a ↦ ∑ s : ↥N.origins, x' s a
  have hx'_nonneg : ∀ s a, 0 ≤ x' s a := fun s a ↦ by
    dsimp [x']
    split_ifs with hs
    · subst hs
      exact sub_nonneg.mpr (hle_g a.1.1 a.1.2 ⟨a.2⟩)
    · exact hf.comFlow_nonneg s a
  have hf'_feas : IsFeasibleFlow N d f' x' := by
    rw [isFeasibleFlow_iff]
    refine ⟨fun a ↦ Finset.sum_nonneg fun s _ ↦ hx'_nonneg s a, hx'_nonneg, fun _ ↦ rfl,
      fun s w ↦ ?_⟩
    by_cases hs : s = s₀
    · subst hs
      have hto : toAssignment N.graph (x' s) = g - TauCeti.walkAssignment c ε := by
        funext u y e
        simp [x', g, toAssignment_apply]
      rw [outFlow_sub_inFlow_eq_neg_excessAt, hto, TauCeti.excessAt_sub,
        (TauCeti.isCirculation_iff _).mp (TauCeti.isCirculation_walkAssignment c ε) w, sub_zero,
        ← outFlow_sub_inFlow_eq_neg_excessAt]
      exact hf.flow_conservation s w
    · have hto : x' s = x s := funext fun a ↦ by simp [x', hs]
      rw [hto]
      exact hf.flow_conservation s w
  have hf'_eq : ∀ a, f' a = f a - TauCeti.walkAssignment c ε ⟨a.2⟩ := fun a ↦ by
    rw [hf.flow_eq_sum a]
    have hsplit : ∀ s : ↥N.origins, x' s a =
        x s a - if s = s₀ then TauCeti.walkAssignment c ε ⟨a.2⟩ else 0 := fun s ↦ by
      dsimp [x']
      split_ifs <;> ring
    dsimp [f']
    simp [hsplit, Finset.sum_sub_distrib]
  obtain ⟨⟨u, w, e⟩, he⟩ := List.exists_mem_of_ne_nil c.arrows hc.arrows_ne_nil
  let a₀ : Arc N.graph := ⟨(u, w), e.down⟩
  have hlt : f' a₀ < f a₀ := by
    rw [hf'_eq a₀]
    have hwalk : TauCeti.walkAssignment c ε ⟨a₀.2⟩ = ε := by
      change TauCeti.walkAssignment c ε e = ε
      exact TauCeti.walkAssignment_eq_of_mem hc.nodup_arrows ε he
    rw [hwalk]
    linarith
  exact ⟨f', x', hf'_feas, fun a ↦ by
    rw [hf'_eq a]
    exact sub_le_self _ (hnonneg_c a.1.1 a.1.2 ⟨a.2⟩), ⟨a₀, hlt⟩⟩

/-- Every origin-aggregated flow `x s` in a User Equilibrium solution is acyclic under
`HasRegularCosts`. -/
theorem isAcyclic_of_isUserEquilibrium
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) (s : ↥N.origins) :
    (toAssignment N.graph (x s)).IsAcyclic := by
  classical
  rw [isAcyclic_toAssignment_iff]
  intro v c hc hpos
  obtain ⟨f', x', hf', hle, a₀, hlt⟩ := exists_cycle_sub_feasible hue.feasible hc hpos
  have hobj_lt : ueObjective N f' < ueObjective N f := by
    rw [ueObjective_def, ueObjective_def]
    exact Finset.sum_lt_sum
      (fun a _ ↦ ueIntegral_le_of_le hreg a (hf'.arcFlow_nonneg a) (hle a))
      ⟨a₀, Finset.mem_univ a₀, ueIntegral_lt_of_lt hreg a₀ (hf'.arcFlow_nonneg a₀) hlt⟩
  exact (hue.le_objective hf').not_gt hobj_lt

/-- Every origin-aggregated flow `x s` in a System Optimum solution is acyclic under
`HasRegularCosts`. -/
theorem isAcyclic_of_isSystemOptimum
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) (s : ↥N.origins) :
    (toAssignment N.graph (x s)).IsAcyclic := by
  classical
  rw [isAcyclic_toAssignment_iff]
  intro v c hc hpos
  obtain ⟨f', x', hf', hle, a₀, hlt⟩ := exists_cycle_sub_feasible hso.feasible hc hpos
  have hobj_lt : soObjective N f' < soObjective N f := by
    rw [soObjective_def, soObjective_def]
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · exact mul_le_mul (hreg.monotoneOn a (hf'.arcFlow_nonneg a)
        ((hf'.arcFlow_nonneg a).trans (hle a)) (hle a))
        (hle a) (hf'.arcFlow_nonneg a) (hreg.pos a ((hf'.arcFlow_nonneg a).trans (hle a))).le
    · exact mul_lt_mul'
        (hreg.monotoneOn a₀ (hf'.arcFlow_nonneg a₀)
          ((hf'.arcFlow_nonneg a₀).trans hlt.le) hlt.le)
        hlt (hf'.arcFlow_nonneg a₀) (hreg.pos a₀ ((hf'.arcFlow_nonneg a₀).trans hlt.le))
  exact (hso.le_objective hf').not_gt hobj_lt

/-- Any User Equilibrium origin flow `x s a` is bounded by the total demand originating at `s`. -/
theorem IsUserEquilibrium.comFlow_le
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) (s : ↥N.origins) (a : Arc N.graph) :
    x s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 :=
  comFlow_le_sum_demand_of_isAcyclic hue.feasible hd (isAcyclic_of_isUserEquilibrium hreg hue s) a

/-- Any User Equilibrium arc flow `f a` is bounded by the total demand across all commodities. -/
theorem IsUserEquilibrium.arcFlow_le
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) (a : Arc N.graph) :
    f a ≤ ∑ k : ↥N.commodities, d k :=
  arcFlow_le_sum_demand_of_isAcyclic hue.feasible hd (isAcyclic_of_isUserEquilibrium hreg hue) a

/-- Any System Optimum origin flow `x s a` is bounded by the total demand originating at `s`. -/
theorem IsSystemOptimum.comFlow_le
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) (s : ↥N.origins) (a : Arc N.graph) :
    x s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 :=
  comFlow_le_sum_demand_of_isAcyclic hso.feasible hd (isAcyclic_of_isSystemOptimum hreg hso s) a

/-- Any System Optimum arc flow `f a` is bounded by the total demand across all commodities. -/
theorem IsSystemOptimum.arcFlow_le
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) (a : Arc N.graph) :
    f a ≤ ∑ k : ↥N.commodities, d k :=
  arcFlow_le_sum_demand_of_isAcyclic hso.feasible hd (isAcyclic_of_isSystemOptimum hreg hso) a

end DecompositionAndAcyclicity

section BoundedExistence
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma peel_cycles_feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) :
    ∃ f' x', IsFeasibleFlow N d f' x' ∧ (∀ a, f' a ≤ f a) ∧
      (∀ s a, x' s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) ∧
      (∀ a, f' a ≤ ∑ k : ↥N.commodities, d k) := by
  classical
  have hdecomp : ∀ s : ↥N.origins,
      ∃ D : TauCeti.PathCycleDecomposition (toAssignment N.graph (x s)), True := fun s ↦ by
    obtain ⟨D, _⟩ := TauCeti.exists_pathCycleDecomposition (⊤ : AddSubgroup ℝ)
      (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)) fun _ _ _ ↦ AddSubgroup.mem_top _
    exact ⟨D, trivial⟩
  choose D _ using hdecomp
  let x' : ↥N.origins → Arc N.graph → ℝ := fun s a ↦ (D s).pathAssignment ⟨a.2⟩
  let f' : Arc N.graph → ℝ := fun a ↦ ∑ s : ↥N.origins, x' s a
  have hx'_nonneg : ∀ s a, 0 ≤ x' s a :=
    fun s a ↦ (D s).pathAssignment_nonneg a.1.1 a.1.2 ⟨a.2⟩
  have hf'_feas : IsFeasibleFlow N d f' x' := by
    rw [isFeasibleFlow_iff]
    refine ⟨fun a ↦ Finset.sum_nonneg fun s _ ↦ hx'_nonneg s a, hx'_nonneg, fun _ ↦ rfl,
      fun s v ↦ ?_⟩
    have hto : toAssignment N.graph (x' s) = (D s).pathAssignment := by
      funext u w e
      simp [x', toAssignment_apply]
    rw [outFlow_sub_inFlow_eq_neg_excessAt, hto, (D s).excessAt_pathAssignment v,
      ← outFlow_sub_inFlow_eq_neg_excessAt]
    exact hf.flow_conservation s v
  have hx'_le_x : ∀ s a, x' s a ≤ x s a := fun s a ↦
    (D s).pathAssignment_le a.1.1 a.1.2 ⟨a.2⟩
  have hf'_le_f : ∀ a, f' a ≤ f a := fun a ↦ by
    rw [hf.flow_eq_sum a]
    exact Finset.sum_le_sum fun s _ ↦ hx'_le_x s a
  have hx'_le_d : ∀ s a, x' s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 :=
    fun s a ↦ pathAssignment_le_origin_demand hf hd s (D s) a
  have hf'_le_d : ∀ a, f' a ≤ ∑ k : ↥N.commodities, d k := fun a ↦ by
    rw [← sum_origins_sum_demand_eq N d]
    exact Finset.sum_le_sum fun s _ ↦ hx'_le_d s a
  exact ⟨f', x', hf'_feas, hf'_le_f, hx'_le_d, hf'_le_d⟩

private def boundedFlowPolytope (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) :
    Set ((Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ)) :=
  {p | IsFeasibleFlow N d p.1 p.2 ∧
    (∀ s a, p.2 s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) ∧
    (∀ a, p.1 a ≤ ∑ k : ↥N.commodities, d k)}

private lemma isCompact_boundedFlowPolytope (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) :
    IsCompact (boundedFlowPolytope N d) := by
  classical
  let fHi : Arc N.graph → ℝ := fun _ ↦ ∑ k : ↥N.commodities, d k
  let xHi : ↥N.origins → Arc N.graph → ℝ :=
    fun s _ ↦ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0
  let box : Set ((Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ)) :=
    Set.Icc 0 fHi ×ˢ Set.Icc 0 xHi
  have hbox_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hbox_closed : IsClosed box := hbox_compact.isClosed
  have heq : boundedFlowPolytope N d = box ∩
      ((⋂ a : Arc N.graph, {p | p.1 a = ∑ s : ↥N.origins, p.2 s a}) ∩
       ⋂ s : ↥N.origins, ⋂ v : V,
         {p | outFlow N.graph (p.2 s) v - inFlow N.graph (p.2 s) v = netDemand N d s.1 v}) := by
    ext ⟨f, x⟩
    simp only [boundedFlowPolytope, box, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_iInter, Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply, isFeasibleFlow_iff]
    constructor
    · rintro ⟨⟨hf0, hx0, hsum, hcons⟩, hx_le, hf_le⟩
      exact ⟨⟨⟨hf0, hf_le⟩, ⟨hx0, hx_le⟩⟩, hsum, hcons⟩
    · rintro ⟨⟨⟨hf0, hf_le⟩, ⟨hx0, hx_le⟩⟩, hsum, hcons⟩
      exact ⟨⟨hf0, hx0, hsum, hcons⟩, hx_le, hf_le⟩
  rw [heq]
  refine hbox_compact.of_isClosed_subset (hbox_closed.inter (IsClosed.inter ?_ ?_))
    Set.inter_subset_left
  · refine isClosed_iInter fun a ↦ ?_
    exact isClosed_eq (continuous_apply a |>.comp continuous_fst)
      (continuous_finsetSum Finset.univ fun s _ ↦
        (continuous_apply a).comp ((continuous_apply s).comp continuous_snd))
  · refine isClosed_iInter fun s ↦ isClosed_iInter fun v ↦ ?_
    have hout : Continuous fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
        outFlow N.graph (p.2 s) v := by
      have hfun : (fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
          outFlow N.graph (p.2 s) v) =
          fun p ↦ ∑ a : Arc N.graph, if a.1.1 = v then p.2 s a else 0 := by
        ext p; exact outFlow_def N.graph (p.2 s) v
      rw [hfun]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      split_ifs
      · exact (continuous_apply a).comp ((continuous_apply s).comp continuous_snd)
      · exact continuous_const
    have hin : Continuous fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
        inFlow N.graph (p.2 s) v := by
      have hfun : (fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
          inFlow N.graph (p.2 s) v) =
          fun p ↦ ∑ a : Arc N.graph, if a.1.2 = v then p.2 s a else 0 := by
        ext p; exact inFlow_def N.graph (p.2 s) v
      rw [hfun]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      split_ifs
      · exact (continuous_apply a).comp ((continuous_apply s).comp continuous_snd)
      · exact continuous_const
    exact isClosed_eq (hout.sub hin) continuous_const

private lemma nonempty_boundedFlowPolytope {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (boundedFlowPolytope N d).Nonempty := by
  obtain ⟨f₀, x₀, hf₀⟩ := exists_feasibleFlow_of_isCommodityConnected hconn hd
  obtain ⟨f', x', hf', _, hx_le, hf_le⟩ := peel_cycles_feasible hd hf₀
  exact ⟨(f', x'), hf', hx_le, hf_le⟩

/-- Under commodity connectivity (`as:graph`), nonnegative demand `d ≥ 0`, and regular costs
(`as:cont-cost`), the UE problem (`eq:user-equi`) admits a bounded optimal solution
(`prop:existence-flow-bounds`). -/
theorem exists_userEquilibrium_bounded
    {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ∃ f x, IsUserEquilibrium N d f x ∧
      (∀ s a, x s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) ∧
      (∀ a, f a ≤ ∑ k : ↥N.commodities, d k) := by
  have hcont : ContinuousOn (fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
      ueObjective N p.1) (boundedFlowPolytope N d) :=
    (continuousOn_ueObjective hreg).comp continuous_fst.continuousOn
      fun p hp ↦ hp.1.arcFlow_nonneg
  obtain ⟨⟨f, x⟩, hmem, hmin⟩ :=
    (isCompact_boundedFlowPolytope N d).exists_isMinOn
      (nonempty_boundedFlowPolytope hconn hd) hcont
  refine ⟨f, x, isUserEquilibrium_iff.mpr ⟨hmem.1, fun f' x' hf' ↦ ?_⟩, hmem.2.1, hmem.2.2⟩
  obtain ⟨f'', x'', hf'', hf''_le, hx''_d, hf''_d⟩ := peel_cycles_feasible hd hf'
  have hmin_f'' : ueObjective N f ≤ ueObjective N f'' :=
    hmin (a := (f'', x'')) ⟨hf'', hx''_d, hf''_d⟩
  exact hmin_f''.trans (ueObjective_le_of_le hreg hf''.arcFlow_nonneg hf''_le)

/-- Under commodity connectivity (`as:graph`), nonnegative demand `d ≥ 0`, and regular costs
(`as:cont-cost`), the SO problem (`eq:system-opt`) admits a bounded optimal solution
(`prop:existence-flow-bounds`). -/
theorem exists_systemOptimum_bounded
    {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ∃ f x, IsSystemOptimum N d f x ∧
      (∀ s a, x s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) ∧
      (∀ a, f a ≤ ∑ k : ↥N.commodities, d k) := by
  have hcont : ContinuousOn (fun p : (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ↦
      soObjective N p.1) (boundedFlowPolytope N d) :=
    (continuousOn_soObjective hreg).comp continuous_fst.continuousOn
      fun p hp ↦ hp.1.arcFlow_nonneg
  obtain ⟨⟨f, x⟩, hmem, hmin⟩ :=
    (isCompact_boundedFlowPolytope N d).exists_isMinOn
      (nonempty_boundedFlowPolytope hconn hd) hcont
  refine ⟨f, x, isSystemOptimum_iff.mpr ⟨hmem.1, fun f' x' hf' ↦ ?_⟩, hmem.2.1, hmem.2.2⟩
  obtain ⟨f'', x'', hf'', hf''_le, hx''_d, hf''_d⟩ := peel_cycles_feasible hd hf'
  have hmin_f'' : soObjective N f ≤ soObjective N f'' :=
    hmin (a := (f'', x'')) ⟨hf'', hx''_d, hf''_d⟩
  exact hmin_f''.trans (soObjective_le_of_le hreg hf''.arcFlow_nonneg hf''_le)

/-- Nonemptiness of `ueFlowSet N d` under commodity connectivity, nonnegative demands, and regular
costs. -/
theorem ueFlowSet_nonempty
    {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (ueFlowSet N d).Nonempty := by
  obtain ⟨f, x, hue, _⟩ := exists_userEquilibrium_bounded hconn hreg hd
  exact ⟨f, (mem_ueFlowSet_iff).mpr ⟨x, hue⟩⟩

/-- Nonemptiness of `soFlowSet N d` under commodity connectivity, nonnegative demands, and regular
costs. -/
theorem soFlowSet_nonempty
    {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (soFlowSet N d).Nonempty := by
  obtain ⟨f, x, hso, _⟩ := exists_systemOptimum_bounded hconn hreg hd
  exact ⟨f, (mem_soFlowSet_iff).mpr ⟨x, hso⟩⟩

end BoundedExistence

end Papers.arxiv_2608_18708
