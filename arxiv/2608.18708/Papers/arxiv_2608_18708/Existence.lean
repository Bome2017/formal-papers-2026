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

public import Papers.arxiv_2608_18708.BigM
public import Papers.arxiv_2608_18708.Reformulations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact


/-!
# Existence of Optimal Upper-Level Congestion Solutions

This module proves compactness of the demand–equilibrium flow graphs `(d, f)` with `d ∈ 𝒰` and
`f ∈ F(d)` via the bounded KKT characterizations and establishes existence of optimal upper-level
solutions (`thm:existence-of-sols`) for both User Equilibrium (UE) and System Optimum (SO) models.

## Main declarations

- `Papers.arxiv_2608_18708.exists_isUpperOptimal_ue`: existence of an optimal upper-level
  solution under User Equilibrium (`thm:existence-of-sols`).
- `Papers.arxiv_2608_18708.exists_isUpperOptimal_so`: existence of an optimal upper-level
  solution under System Optimum (`thm:existence-of-sols`).

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `formulations.tex`: `\label{thm:existence-of-sols}` and Section
  `\label{sec:existence-of-solutions}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset

section KktTupleHelpers
variable {V : Type*}

private abbrev KktTuple (N : TrafficNetwork V) :=
  (↥N.commodities → ℝ) × (Arc N.graph → ℝ) × (↥N.origins → Arc N.graph → ℝ) ×
    (↥N.origins → V → ℝ)

private lemma continuous_kkt_f {N : TrafficNetwork V}
    (a : Arc N.graph) : Continuous fun q : KktTuple N ↦ q.2.1 a :=
  (continuous_apply a).comp (continuous_fst.comp continuous_snd)

private lemma continuous_kkt_x {N : TrafficNetwork V}
    (s : ↥N.origins) (a : Arc N.graph) : Continuous fun q : KktTuple N ↦ q.2.2.1 s a :=
  (continuous_apply a).comp ((continuous_apply s).comp
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private lemma continuous_kkt_tau {N : TrafficNetwork V}
    (s : ↥N.origins) (v : V) : Continuous fun q : KktTuple N ↦ q.2.2.2 s v :=
  (continuous_apply v).comp ((continuous_apply s).comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))

end KktTupleHelpers

section ExistenceOfSolutions
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isClosed_flowBox_feasible (N : TrafficNetwork V)
    {box : Set (KktTuple N)} (hbox : IsClosed box) :
    IsClosed (box ∩
      ((⋂ a : Arc N.graph, {q : KktTuple N | q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a}) ∩
       ⋂ s : ↥N.origins, ⋂ v : V,
         {q : KktTuple N |
           outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
             netDemand N q.1 s.1 v})) := by
  classical
  refine hbox.inter (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun a ↦ ?_
    exact isClosed_eq (continuous_kkt_f a)
      (continuous_finsetSum Finset.univ fun s _ ↦ continuous_kkt_x s a)
  · refine isClosed_iInter fun s ↦ isClosed_iInter fun v ↦ ?_
    have hout : Continuous fun q : KktTuple N ↦ outFlow N.graph (q.2.2.1 s) v := by
      have hfun : (fun q : KktTuple N ↦ outFlow N.graph (q.2.2.1 s) v) =
          fun q ↦ ∑ a : Arc N.graph, if a.1.1 = v then q.2.2.1 s a else 0 := by
        ext q; exact outFlow_def N.graph (q.2.2.1 s) v
      rw [hfun]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      split_ifs <;> [exact continuous_kkt_x s a; exact continuous_const]
    have hin : Continuous fun q : KktTuple N ↦ inFlow N.graph (q.2.2.1 s) v := by
      have hfun : (fun q : KktTuple N ↦ inFlow N.graph (q.2.2.1 s) v) =
          fun q ↦ ∑ a : Arc N.graph, if a.1.2 = v then q.2.2.1 s a else 0 := by
        ext q; exact inFlow_def N.graph (q.2.2.1 s) v
      rw [hfun]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      split_ifs <;> [exact continuous_kkt_x s a; exact continuous_const]
    have hnet : Continuous fun q : KktTuple N ↦ netDemand N q.1 s.1 v := by
      have hfun : (fun q : KktTuple N ↦ netDemand N q.1 s.1 v) = fun q ↦
          (if v = s.1 then ∑ k : ↥N.commodities, if k.1.1 = s.1 then q.1 k else 0 else 0) -
            ∑ k : ↥N.commodities, if k.1 = (s.1, v) then q.1 k else 0 := by
        ext q; exact netDemand_def N q.1 s.1 v
      rw [hfun]
      refine Continuous.sub ?_ ?_
      · split_ifs
        · refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
          split_ifs <;> [exact (continuous_apply k).comp continuous_fst; exact continuous_const]
        · exact continuous_const
      · refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
        split_ifs <;> [exact (continuous_apply k).comp continuous_fst; exact continuous_const]
    exact isClosed_eq (hout.sub hin) hnet

private lemma isCompact_kktBox_of_continuousOn {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (τBound : ℝ)
    (rc : KktTuple N → ↥N.origins → Arc N.graph → ℝ)
    (hrc_cont : ∀ s a, ContinuousOn (fun q ↦ rc q s a)
      (N.uncertainty ×ˢ Set.Icc (0 : Arc N.graph → ℝ) (fun _ ↦ totalDemandBound N) ×ˢ
        Set.Icc (0 : ↥N.origins → Arc N.graph → ℝ) (fun _ _ ↦ totalDemandBound N) ×ˢ
        Set.Icc (0 : ↥N.origins → V → ℝ) (fun _ _ ↦ τBound))) :
    IsCompact {q : KktTuple N |
      q ∈ N.uncertainty ×ˢ Set.Icc (0 : Arc N.graph → ℝ) (fun _ ↦ totalDemandBound N) ×ˢ
          Set.Icc (0 : ↥N.origins → Arc N.graph → ℝ) (fun _ _ ↦ totalDemandBound N) ×ˢ
          Set.Icc (0 : ↥N.origins → V → ℝ) (fun _ _ ↦ τBound) ∧
        (∀ a, q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a) ∧
        (∀ s v, outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
          netDemand N q.1 s.1 v) ∧
        ∀ s a, 0 ≤ rc q s a ∧ rc q s a * q.2.2.1 s a = 0} := by
  let box : Set (KktTuple N) :=
    N.uncertainty ×ˢ Set.Icc (0 : Arc N.graph → ℝ) (fun _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → Arc N.graph → ℝ) (fun _ _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → V → ℝ) (fun _ _ ↦ τBound)
  have hbox_compact : IsCompact box :=
    hunc.isCompact.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hbox_closed : IsClosed box := hbox_compact.isClosed
  have heq : {q : KktTuple N | q ∈ box ∧
      (∀ a, q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a) ∧
      (∀ s v, outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
        netDemand N q.1 s.1 v) ∧
      ∀ s a, 0 ≤ rc q s a ∧ rc q s a * q.2.2.1 s a = 0} =
      (box ∩
        ((⋂ a : Arc N.graph, {q : KktTuple N | q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a}) ∩
         ⋂ s : ↥N.origins, ⋂ v : V,
           {q : KktTuple N |
             outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
               netDemand N q.1 s.1 v})) ∩
      ((⋂ s : ↥N.origins, ⋂ a : Arc N.graph,
          box ∩ (fun q : KktTuple N ↦ rc q s a) ⁻¹' Set.Ici 0) ∩
       (⋂ s : ↥N.origins, ⋂ a : Arc N.graph,
          box ∩ (fun q : KktTuple N ↦ rc q s a * q.2.2.1 s a) ⁻¹' {0})) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq, hsum, hcons, hrc⟩
      exact ⟨⟨hq, hsum, hcons⟩, fun s a ↦ ⟨hq, (hrc s a).1⟩, fun s a ↦ ⟨hq, (hrc s a).2⟩⟩
    · rintro ⟨⟨hq, hsum, hcons⟩, hnonneg, hcomp⟩
      exact ⟨hq, hsum, hcons, fun s a ↦ ⟨(hnonneg s a).2, (hcomp s a).2⟩⟩
  rw [heq]
  refine hbox_compact.of_isClosed_subset ?_ (Set.inter_subset_left.trans Set.inter_subset_left)
  refine (isClosed_flowBox_feasible N hbox_closed).inter (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ ?_
    exact (hrc_cont s a).preimage_isClosed_of_isClosed hbox_closed isClosed_Ici
  · refine isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ ?_
    exact ((hrc_cont s a).mul (continuous_kkt_x s a).continuousOn).preimage_isClosed_of_isClosed
      hbox_closed isClosed_singleton

private lemma isCompact_ueFlowGraph {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N) :
    IsCompact {p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) |
      p.1 ∈ N.uncertainty ∧ p.2 ∈ ueFlowSet N p.1} := by
  let box : Set (KktTuple N) :=
    N.uncertainty ×ˢ Set.Icc (0 : Arc N.graph → ℝ) (fun _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → Arc N.graph → ℝ) (fun _ _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → V → ℝ) (fun _ _ ↦ ueTauBound N)
  have hrc_cont : ∀ s a,
      ContinuousOn (fun q : KktTuple N ↦ ueReducedCost N q.2.1 q.2.2.2 s a) box := fun s a ↦ by
    have hfun : (fun q : KktTuple N ↦ ueReducedCost N q.2.1 q.2.2.2 s a) =
        fun q ↦ N.cost a (q.2.1 a) + q.2.2.2 s a.1.1 - q.2.2.2 s a.1.2 := by
      ext q; exact ueReducedCost_def N q.2.1 q.2.2.2 s a
    rw [hfun]
    have hcost : ContinuousOn (fun q : KktTuple N ↦ N.cost a (q.2.1 a)) box :=
      (hreg.contDiffOn a).continuousOn.comp (continuous_kkt_f a).continuousOn
        fun q hq ↦ hq.2.1.1 a
    exact (hcost.add (continuous_kkt_tau s a.1.1).continuousOn).sub
      (continuous_kkt_tau s a.1.2).continuousOn
  let kktBox : Set (KktTuple N) := {q | q ∈ box ∧
    (∀ a, q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a) ∧
    (∀ s v, outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
      netDemand N q.1 s.1 v) ∧
    ∀ s a, 0 ≤ ueReducedCost N q.2.1 q.2.2.2 s a ∧
      ueReducedCost N q.2.1 q.2.2.2 s a * q.2.2.1 s a = 0}
  have hkkt_compact : IsCompact kktBox := isCompact_kktBox_of_continuousOn hunc (ueTauBound N)
    (fun q s a ↦ ueReducedCost N q.2.1 q.2.2.2 s a) hrc_cont
  have himg : (fun q : KktTuple N ↦ (q.1, q.2.1)) '' kktBox =
      {p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) |
        p.1 ∈ N.uncertainty ∧ p.2 ∈ ueFlowSet N p.1} := by
    ext ⟨d, f⟩
    simp only [Set.mem_image, kktBox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨d', f', x', τ'⟩, ⟨hq, hsum, hcons, hrc⟩, heq⟩
      have hd_eq : d' = d := congrArg Prod.fst heq
      have hf_eq : f' = f := congrArg Prod.snd heq
      subst hd_eq hf_eq
      have hkkt : IsUeKkt N d' f' x' τ' :=
        isUeKkt_iff.mpr ⟨isFeasibleFlow_iff.mpr ⟨hq.2.1.1, hq.2.2.1.1, hsum, hcons⟩, hrc⟩
      exact ⟨hq.1, (mem_ueFlowSet_iff).mpr ⟨x', isUserEquilibrium_of_isUeKkt hreg hkkt⟩⟩
    · rintro ⟨hd, hf⟩
      obtain ⟨x, hue⟩ := (mem_ueFlowSet_iff).mp hf
      obtain ⟨τ, hkkt, hτ⟩ := exists_isUeKkt_bounded_of_isUserEquilibrium hunc hreg hd hue
      have hd0 := hunc.nonneg hd
      refine ⟨(d, f, x, τ), ⟨⟨hd, ⟨hue.feasible.arcFlow_nonneg, fun a ↦
          (hue.arcFlow_le hreg hd0 a).trans (sum_demand_le_totalDemandBound hunc hd)⟩,
        ⟨hue.feasible.comFlow_nonneg, fun s a ↦
          (hue.comFlow_le hreg hd0 s a).trans
            ((Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact hd0 k]).trans
              (sum_demand_le_totalDemandBound hunc hd))⟩,
        ⟨fun s v ↦ (hτ s v).1, fun s v ↦ (hτ s v).2⟩⟩, hkkt.feasible.flow_eq_sum,
        hkkt.feasible.flow_conservation, fun s a ↦
          ⟨hkkt.reducedCost_nonneg s a, hkkt.comp_slack s a⟩⟩, rfl⟩
  rw [← himg]
  exact hkkt_compact.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

private lemma isCompact_soFlowGraph {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N) :
    IsCompact {p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) |
      p.1 ∈ N.uncertainty ∧ p.2 ∈ soFlowSet N p.1} := by
  let box : Set (KktTuple N) :=
    N.uncertainty ×ˢ Set.Icc (0 : Arc N.graph → ℝ) (fun _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → Arc N.graph → ℝ) (fun _ _ ↦ totalDemandBound N) ×ˢ
      Set.Icc (0 : ↥N.origins → V → ℝ) (fun _ _ ↦ soTauBound N)
  have hrc_cont : ∀ s a,
      ContinuousOn (fun q : KktTuple N ↦ soReducedCost N q.2.1 q.2.2.2 s a) box := fun s a ↦ by
    have hfun : (fun q : KktTuple N ↦ soReducedCost N q.2.1 q.2.2.2 s a) =
        fun q ↦ N.cost a (q.2.1 a) +
          q.2.1 a * derivWithin (N.cost a) (Set.Ici 0) (q.2.1 a) +
          q.2.2.2 s a.1.1 - q.2.2.2 s a.1.2 := by
      ext q; exact soReducedCost_def N q.2.1 q.2.2.2 s a
    rw [hfun]
    have hcost : ContinuousOn (fun q : KktTuple N ↦ N.cost a (q.2.1 a)) box :=
      (hreg.contDiffOn a).continuousOn.comp (continuous_kkt_f a).continuousOn
        fun q hq ↦ hq.2.1.1 a
    have hderiv : ContinuousOn
        (fun q : KktTuple N ↦ derivWithin (N.cost a) (Set.Ici 0) (q.2.1 a)) box :=
      ((hreg.contDiffOn a).continuousOn_derivWithin (uniqueDiffOn_Ici 0) (le_refl 1)).comp
        (continuous_kkt_f a).continuousOn fun q hq ↦ hq.2.1.1 a
    exact ((hcost.add ((continuous_kkt_f a).continuousOn.mul hderiv)).add
      (continuous_kkt_tau s a.1.1).continuousOn).sub (continuous_kkt_tau s a.1.2).continuousOn
  let kktBox : Set (KktTuple N) := {q | q ∈ box ∧
    (∀ a, q.2.1 a = ∑ s : ↥N.origins, q.2.2.1 s a) ∧
    (∀ s v, outFlow N.graph (q.2.2.1 s) v - inFlow N.graph (q.2.2.1 s) v =
      netDemand N q.1 s.1 v) ∧
    ∀ s a, 0 ≤ soReducedCost N q.2.1 q.2.2.2 s a ∧
      soReducedCost N q.2.1 q.2.2.2 s a * q.2.2.1 s a = 0}
  have hkkt_compact : IsCompact kktBox := isCompact_kktBox_of_continuousOn hunc (soTauBound N)
    (fun q s a ↦ soReducedCost N q.2.1 q.2.2.2 s a) hrc_cont
  have himg : (fun q : KktTuple N ↦ (q.1, q.2.1)) '' kktBox =
      {p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) |
        p.1 ∈ N.uncertainty ∧ p.2 ∈ soFlowSet N p.1} := by
    ext ⟨d, f⟩
    simp only [Set.mem_image, kktBox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨d', f', x', τ'⟩, ⟨hq, hsum, hcons, hrc⟩, heq⟩
      have hd_eq : d' = d := congrArg Prod.fst heq
      have hf_eq : f' = f := congrArg Prod.snd heq
      subst hd_eq hf_eq
      have hkkt : IsSoKkt N d' f' x' τ' :=
        isSoKkt_iff.mpr ⟨isFeasibleFlow_iff.mpr ⟨hq.2.1.1, hq.2.2.1.1, hsum, hcons⟩, hrc⟩
      exact ⟨hq.1, (mem_soFlowSet_iff).mpr ⟨x', isSystemOptimum_of_isSoKkt hreg hkkt⟩⟩
    · rintro ⟨hd, hf⟩
      obtain ⟨x, hso⟩ := (mem_soFlowSet_iff).mp hf
      obtain ⟨τ, hkkt, hτ⟩ := exists_isSoKkt_bounded_of_isSystemOptimum hunc hreg hd hso
      have hd0 := hunc.nonneg hd
      refine ⟨(d, f, x, τ), ⟨⟨hd, ⟨hso.feasible.arcFlow_nonneg, fun a ↦
          (hso.arcFlow_le hreg hd0 a).trans (sum_demand_le_totalDemandBound hunc hd)⟩,
        ⟨hso.feasible.comFlow_nonneg, fun s a ↦
          (hso.comFlow_le hreg hd0 s a).trans
            ((Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact hd0 k]).trans
              (sum_demand_le_totalDemandBound hunc hd))⟩,
        ⟨fun s v ↦ (hτ s v).1, fun s v ↦ (hτ s v).2⟩⟩, hkkt.feasible.flow_eq_sum,
        hkkt.feasible.flow_conservation, fun s a ↦
          ⟨hkkt.reducedCost_nonneg s a, hkkt.comp_slack s a⟩⟩, rfl⟩
  rw [← himg]
  exact hkkt_compact.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- Existence of an optimal solution to the upper-level congestion model (`eq:upper-level-problem`)
under User Equilibrium (`thm:existence-of-sols`). -/
theorem exists_isUpperOptimal_ue {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hunc : HasUncertaintyAssumptions N)
    (hlat : HasContinuousLatency N) (hreg : HasRegularCosts N) :
    ∃ d f, IsUpperOptimal N (ueFlowSet N) d f := by
  let S : Set ((↥N.commodities → ℝ) × (Arc N.graph → ℝ)) :=
    {p | p.1 ∈ N.uncertainty ∧ p.2 ∈ ueFlowSet N p.1}
  have hne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hunc.nonempty
    obtain ⟨f₀, hf₀⟩ := ueFlowSet_nonempty hconn hreg (hunc.nonneg hd₀)
    exact ⟨(d₀, f₀), hd₀, hf₀⟩
  have hcont : ContinuousOn (fun p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) ↦
      N.latency p.2) S :=
    hlat.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ by
      obtain ⟨x, hue⟩ := (mem_ueFlowSet_iff).mp hp.2
      exact hue.feasible.arcFlow_nonneg
  obtain ⟨⟨d, f⟩, hmem, hmax⟩ := (isCompact_ueFlowGraph hunc hreg).exists_isMaxOn hne hcont
  exact ⟨d, f, isUpperOptimal_iff.mpr ⟨hmem.1, hmem.2, fun d' hd' f' hf' ↦
    hmax (a := (d', f')) ⟨hd', hf'⟩⟩⟩

/-- Existence of an optimal solution to the upper-level congestion model (`eq:upper-level-problem`)
under System Optimum (`thm:existence-of-sols`). -/
theorem exists_isUpperOptimal_so {N : TrafficNetwork V}
    (hconn : IsCommodityConnected N) (hunc : HasUncertaintyAssumptions N)
    (hlat : HasContinuousLatency N) (hreg : HasRegularCosts N) :
    ∃ d f, IsUpperOptimal N (soFlowSet N) d f := by
  let S : Set ((↥N.commodities → ℝ) × (Arc N.graph → ℝ)) :=
    {p | p.1 ∈ N.uncertainty ∧ p.2 ∈ soFlowSet N p.1}
  have hne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hunc.nonempty
    obtain ⟨f₀, hf₀⟩ := soFlowSet_nonempty hconn hreg (hunc.nonneg hd₀)
    exact ⟨(d₀, f₀), hd₀, hf₀⟩
  have hcont : ContinuousOn (fun p : (↥N.commodities → ℝ) × (Arc N.graph → ℝ) ↦
      N.latency p.2) S :=
    hlat.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ by
      obtain ⟨x, hso⟩ := (mem_soFlowSet_iff).mp hp.2
      exact hso.feasible.arcFlow_nonneg
  obtain ⟨⟨d, f⟩, hmem, hmax⟩ := (isCompact_soFlowGraph hunc hreg).exists_isMaxOn hne hcont
  exact ⟨d, f, isUpperOptimal_iff.mpr ⟨hmem.1, hmem.2, fun d' hd' f' hf' ↦
    hmax (a := (d', f')) ⟨hd', hf'⟩⟩⟩

end ExistenceOfSolutions

end Papers.arxiv_2608_18708
