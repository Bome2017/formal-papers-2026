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

public import Papers.arxiv_2608_18708.GraphPartitioning
public import Papers.arxiv_2608_18708.ModelingDetails
public import Papers.arxiv_2608_18708.Reformulations

import Mathlib.Topology.Order.IntermediateValue


/-!
# Worked Examples: Congestion Ratio `< 1` and Articulation-Node Block-Cut Decomposition

This module formalizes the two remaining worked examples of `arXiv:2608.18708` (see
`Papers.arxiv_2608_18708.CongestionParadox` for `ex:paradox` and the 4-vertex joint witness):

1. **`ex:cr-less-than-one` (`problem-statement.tex:269-305`,
   `Tikz-figures/ex-CR_lower_than_1.tex`)**:
   the 3-node, 3-arc, single-commodity network (`k = (2, 1)` in 1-based numbering, `(1, 0)` on
   `Fin 3`) with demand interval `[30, 50]`, BPR travel costs `c_a(z) = 1 + 0.15 (z / 20)^4`, and
   total utilization latency `L(f) = ∑_a f_a / 20`. Using the Intermediate Value Theorem and KKT
   optimality (`isUserEquilibrium_of_isUeKkt`, `isSystemOptimum_of_isSoKkt`) together with
   first-order convexity (`ueObjective_sub_ge`, `soObjective_sub_ge`), we construct the worst-case
   UE flow (`f_{a_1}^{UE} ∈ [33.2, 33.3]`, `L(f^{UE}) ≤ 3.34`) and SO flow
   (`f_{a_1}^{SO} ∈ [28.3, 28.4]`, `L(f^{SO}) ≥ 3.58`) at `d = 50` and prove
   `congestionRatio crNetwork fUE fSO < 1`.
2. **`ex:articulation-nodes` (`tightening.tex:91-114`, `Tikz-figures/ex-articulation-nodes.tex`)**:
   the 11-vertex, 14-edge undirected graph (`Fin 11` corresponding to `{1, ..., 11}`) with
   exact characterization of its three articulation nodes (`1, 5, 9` ↔ `0, 4, 8`), its four
   nontrivial `2`-connected triangle blocks (`B_1, B_2, B_3, B_4`) and two trivial bridge blocks
   (`B_5, B_6`), and its block-cut tree (`BlockCutTree anGraph`).

## Main declarations

- `Papers.arxiv_2608_18708.crGraph`, `Papers.arxiv_2608_18708.crNetwork`,
  `Papers.arxiv_2608_18708.cr_standing_assumptions`,
  `Papers.arxiv_2608_18708.ex_cr_less_than_one`.
- `Papers.arxiv_2608_18708.anGraph`, `Papers.arxiv_2608_18708.anB1`,
  `Papers.arxiv_2608_18708.anB2`, `Papers.arxiv_2608_18708.anB3`,
  `Papers.arxiv_2608_18708.anB4`, `Papers.arxiv_2608_18708.anB5`,
  `Papers.arxiv_2608_18708.anB6`,
  `Papers.arxiv_2608_18708.anGraph_isArticulationNode_iff`,
  `Papers.arxiv_2608_18708.anGraph_isBlock_iff`,
  `Papers.arxiv_2608_18708.anGraph_blockCutTree_isTree`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `problem-statement.tex`: `\label{ex:cr-less-than-one}` and `Tikz-figures/ex-CR_lower_than_1.tex`.
- `tightening.tex`: `\label{ex:articulation-nodes}` and `Tikz-figures/ex-articulation-nodes.tex`.

## Formalization Notes

- At `problem-statement.tex:288`, the prose writes `L(f^{UE}) = 33.2` (repeating `f_{a_1}^{UE}`),
  whereas the displayed ratio at `problem-statement.tex:298` correctly uses
  `L(f^{UE}) = (33.2 + 16.8 + 16.8) / 20 = 3.34` and `CR = 3.34 / 3.58 ≈ 0.93 < 1`.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset Relation Set

/-! ### Example `ex:cr-less-than-one`: Congestion Ratio Strictly Below `1` -/

section CongestionRatioExample

/-- Directed graph of `ex:cr-less-than-one` on 3 vertices (`0 ↔ 1`, `1 ↔ 2`, `2 ↔ 3`) with arcs
`a_1 = (1, 0)`, `a_2 = (1, 2)`, and `a_3 = (2, 0)` (`Tikz-figures/ex-CR_lower_than_1.tex`). -/
abbrev crGraph : Digraph (Fin 3) where
  Adj i j := (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

/-- Local decidable adjacency instance for `crGraph`. -/
local instance instDecidableRelCrGraphAdj : DecidableRel crGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))

/-- Direct arc `a_1 = (1, 0)` of `crGraph`. -/
abbrev crArc10 : Arc crGraph := ⟨(1, 0), by decide⟩

/-- First two-hop arc `a_2 = (1, 2)` of `crGraph`. -/
abbrev crArc12 : Arc crGraph := ⟨(1, 2), by decide⟩

/-- Second two-hop arc `a_3 = (2, 0)` of `crGraph`. -/
abbrev crArc20 : Arc crGraph := ⟨(2, 0), by decide⟩

private lemma crArc_cases (a : Arc crGraph) :
    a = crArc10 ∨ a = crArc12 ∨ a = crArc20 := by
  rcases a with ⟨⟨i, j⟩, hadj⟩
  fin_cases i <;> fin_cases j <;> simp at hadj <;> simp [crArc10, crArc12, crArc20]

private lemma sum_crArcs {M : Type*} [AddCommMonoid M] (g : Arc crGraph → M) :
    ∑ a : Arc crGraph, g a = g crArc10 + g crArc12 + g crArc20 := by
  have huniv : (Finset.univ : Finset (Arc crGraph)) = {crArc10, crArc12, crArc20} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact crArc_cases a
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- Commodity set `{(1, 0)}` of `ex:cr-less-than-one`. -/
abbrev crCommodities : Finset (Fin 3 × Fin 3) := {(1, 0)}

/-- Unique commodity `(1, 0)` of `ex:cr-less-than-one`. -/
abbrev crComm : ↥crCommodities := ⟨(1, 0), by decide⟩

/-- Origin set `{1}` of `ex:cr-less-than-one`. -/
abbrev crOrigins : Finset (Fin 3) := {1}

/-- Unique origin `1` of `ex:cr-less-than-one`. -/
abbrev crOrig : ↥crOrigins := ⟨1, by decide⟩

private lemma sum_crComms {M : Type*} [AddCommMonoid M] (g : ↥crCommodities → M) :
    ∑ k : ↥crCommodities, g k = g crComm :=
  Finset.sum_eq_single crComm
    (fun k _ hk ↦ False.elim (hk (Subtype.ext (Finset.mem_singleton.mp k.2))))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

private lemma sum_crOrigs {M : Type*} [AddCommMonoid M] (g : ↥crOrigins → M) :
    ∑ s : ↥crOrigins, g s = g crOrig :=
  Finset.sum_eq_single crOrig
    (fun s _ hs ↦ False.elim (hs (Subtype.ext (Finset.mem_singleton.mp s.2))))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-- Traffic network of `ex:cr-less-than-one` (`problem-statement.tex:269-280`) with demand interval
`[30, 50]`, total utilization latency `L(f) = ∑_a f_a / 20`, and BPR travel costs
`c_a(z) = 1 + 0.15 (z / 20)^4`. -/
noncomputable abbrev crNetwork : TrafficNetwork (Fin 3) where
  graph := crGraph
  origins := crOrigins
  destinations := {0}
  commodities := crCommodities
  commodities_subset := by decide
  uncertainty := {d | d crComm ∈ Set.Icc 30 50}
  latency := sumRatioLatency (fun _ ↦ 20)
  cost _ z := bprNatFun 1 (3 / 20) 20 4 z

/-- Local decidable adjacency instance for `crNetwork.graph`. -/
local instance instDecidableRelCrNetworkAdj : DecidableRel crNetwork.graph.Adj :=
  instDecidableRelCrGraphAdj

/-- `crNetwork` satisfies all four standing assumptions (`as:graph`, `as:uncertainty-set`,
`as:latency-fun`, `as:cont-cost`). -/
theorem cr_standing_assumptions :
    IsCommodityConnected crNetwork ∧
      HasUncertaintyAssumptions crNetwork ∧
      HasContinuousLatency crNetwork ∧
      HasRegularCosts crNetwork := by
  have hu : ∀ _ : Arc crGraph, 0 < (20 : ℝ) := fun _ ↦ by norm_num
  have hc : ∀ _ : Arc crGraph, 0 < (1 : ℝ) := fun _ ↦ by norm_num
  have hconn : IsCommodityConnected crNetwork := by
    rw [isCommodityConnected_iff]
    intro k hk
    simp only [crCommodities, Finset.mem_singleton] at hk
    subst hk
    exact ReflTransGen.single (by decide)
  have hunc : HasUncertaintyAssumptions crNetwork := by
    rw [hasUncertaintyAssumptions_iff]
    let e : (↥crCommodities → ℝ) ≃ₜ ℝ :=
      { toFun := fun d ↦ d crComm
        invFun := fun r _ ↦ r
        left_inv := fun d ↦ funext fun k ↦ by
          rw [(Subtype.ext (Finset.mem_singleton.mp k.2) : k = crComm)]
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_apply crComm
        continuous_invFun := continuous_pi fun _ ↦ continuous_id }
    refine ⟨⟨fun _ ↦ 40, by simp [Set.mem_Icc]; norm_num⟩, ?_,
      e.isCompact_preimage.mpr isCompact_Icc, ?_⟩
    · intro d₁ hd₁ d₂ hd₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hd₁ hd₂ ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · intro d hd k
      rw [(Subtype.ext (Finset.mem_singleton.mp k.2) : k = crComm)]
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hd
      linarith
  have hlat := hasContinuousLatency_sumRatioLatency crNetwork hu rfl
  have hreg := hasRegularCosts_bprNatFun crNetwork hc (by norm_num) hu rfl
  exact ⟨hconn, hunc, hlat, hreg⟩

private noncomputable def crArcCost (z : ℝ) : ℝ := bprNatFun 1 (3 / 20) 20 4 z

private noncomputable def crMarginalCost (z : ℝ) : ℝ := 1 + (3 / 4) * (z / 20) ^ 4

private lemma crArcCost_eq (z : ℝ) : crArcCost z = 1 + (3 / 20) * (z / 20) ^ 4 := by
  simp only [crArcCost, bprNatFun_def, one_mul]

private lemma crMarginalCost_eq_derivWithin {z : ℝ} (hz : 0 ≤ z) :
    crNetwork.cost crArc10 z + z * derivWithin (crNetwork.cost crArc10) (Set.Ici 0) z =
      crMarginalCost z := by
  change bprNatFun 1 (3 / 20) 20 4 z +
      z * derivWithin (bprNatFun 1 (3 / 20) 20 4) (Set.Ici 0) z = crMarginalCost z
  rw [bprNatFun_soMarginalCost_eq_eval 1 (3 / 20) 20 4 hz,
    bprPoly_add_X_mul_derivative 1 (3 / 20) 20 (by decide)]
  simp only [crMarginalCost, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  ring

private lemma crPow4_strictMonoOn (c₀ a : ℝ) (ha : 0 < a) :
    StrictMonoOn (fun z : ℝ ↦ c₀ + a * (z / 20) ^ 4) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hpow : (x / 20) ^ 4 < (y / 20) ^ 4 :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy (by norm_num)) (div_nonneg hx (by norm_num))
      (by decide)
  linarith [mul_lt_mul_of_pos_left hpow ha]

private lemma crArcCost_strictMonoOn : StrictMonoOn crArcCost (Set.Ici 0) := by
  have heq : crArcCost = fun z ↦ 1 + (3 / 20) * (z / 20) ^ 4 := funext crArcCost_eq
  rw [heq]
  exact crPow4_strictMonoOn 1 (3 / 20) (by norm_num)

private lemma crMarginalCost_strictMonoOn : StrictMonoOn crMarginalCost (Set.Ici 0) :=
  crPow4_strictMonoOn 1 (3 / 4) (by norm_num)

private noncomputable def crSplitFlow (D t : ℝ) : Arc crGraph → ℝ := fun a ↦
  if a = crArc10 then t else D - t

private lemma crSplitFlow_isFeasibleFlow {d : ↥crCommodities → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (htD : t ≤ d crComm) :
    IsFeasibleFlow crNetwork d (crSplitFlow (d crComm) t) (fun _ ↦ crSplitFlow (d crComm) t) := by
  rw [isFeasibleFlow_iff (N := crNetwork)]
  refine ⟨fun a ↦ ?_, fun _ a ↦ ?_, fun a ↦ by rw [sum_crOrigs], fun s v ↦ ?_⟩
  · rcases crArc_cases a with rfl | rfl | rfl <;> simp [crSplitFlow] <;> linarith
  · rcases crArc_cases a with rfl | rfl | rfl <;> simp [crSplitFlow] <;> linarith
  · have hs : s = crOrig := Subtype.ext (Finset.mem_singleton.mp s.2)
    subst hs
    fin_cases v <;>
      simp only [outFlow_def, inFlow_def, sum_crArcs, netDemand_def, sum_crComms] <;>
      simp [crSplitFlow]

private lemma cr_feasible_eq_split {d : ↥crCommodities → ℝ}
    {f : Arc crGraph → ℝ} {x : ↥crOrigins → Arc crGraph → ℝ}
    (hf : IsFeasibleFlow crNetwork d f x) :
    0 ≤ f crArc10 ∧ f crArc10 ≤ d crComm ∧ f = crSplitFlow (d crComm) (f crArc10) := by
  have hc1 := hf.flow_conservation crOrig 1
  have hc2 := hf.flow_conservation crOrig 2
  simp only [outFlow_def, inFlow_def, sum_crArcs, netDemand_def, sum_crComms] at hc1 hc2
  norm_num at hc1 hc2
  have hf10 : f crArc10 = x crOrig crArc10 := by simpa only [sum_crOrigs] using hf.flow_eq_sum _
  have hf12 : f crArc12 = x crOrig crArc12 := by simpa only [sum_crOrigs] using hf.flow_eq_sum _
  have hf20 : f crArc20 = x crOrig crArc20 := by simpa only [sum_crOrigs] using hf.flow_eq_sum _
  refine ⟨hf.arcFlow_nonneg crArc10, ?_, ?_⟩
  · have := hf.arcFlow_nonneg crArc12
    linarith
  · ext a
    rcases crArc_cases a with rfl | rfl | rfl <;> simp [crSplitFlow] <;> linarith

private lemma crNetwork_latency_split (D t : ℝ) :
    crNetwork.latency (crSplitFlow D t) = (2 * D - t) / 20 := by
  change sumRatioLatency (fun _ ↦ 20) (crSplitFlow D t) = (2 * D - t) / 20
  rw [sumRatioLatency_def, sum_crArcs]
  simp only [crSplitFlow, ↓reduceIte, (by decide : crArc12 ≠ crArc10),
    (by decide : crArc20 ≠ crArc10)]
  ring

private lemma exists_cr_ue_split :
    ∃ tUE ∈ Set.Icc (33.2 : ℝ) 33.3, crArcCost tUE = 2 * crArcCost (50 - tUE) := by
  let g : ℝ → ℝ := fun t ↦ crArcCost t - 2 * crArcCost (50 - t)
  have hg_cont : Continuous g := by
    have hfun : g = fun t ↦
        (1 + (3 / 20) * (t / 20) ^ 4) - 2 * (1 + (3 / 20) * ((50 - t) / 20) ^ 4) :=
      funext fun t ↦ by simp only [g, crArcCost_eq]
    rw [hfun]; fun_prop
  obtain ⟨tUE, htUE, hzero⟩ := intermediate_value_Icc (by norm_num : (33.2 : ℝ) ≤ 33.3)
    hg_cont.continuousOn
    (⟨by simp only [g, crArcCost_eq]; norm_num, by simp only [g, crArcCost_eq]; norm_num⟩ :
      (0 : ℝ) ∈ Set.Icc (g 33.2) (g 33.3))
  exact ⟨tUE, htUE, sub_eq_zero.mp hzero⟩

private lemma exists_cr_so_split :
    ∃ tSO ∈ Set.Icc (28.3 : ℝ) 28.4, crMarginalCost tSO = 2 * crMarginalCost (50 - tSO) := by
  let g : ℝ → ℝ := fun t ↦ crMarginalCost t - 2 * crMarginalCost (50 - t)
  have hg_cont : Continuous g := by dsimp [g, crMarginalCost]; fun_prop
  obtain ⟨tSO, htSO, hzero⟩ := intermediate_value_Icc (by norm_num : (28.3 : ℝ) ≤ 28.4)
    hg_cont.continuousOn
    (⟨by simp only [g, crMarginalCost]; norm_num, by simp only [g, crMarginalCost]; norm_num⟩ :
      (0 : ℝ) ∈ Set.Icc (g 28.3) (g 28.4))
  exact ⟨tSO, htSO, sub_eq_zero.mp hzero⟩

private lemma cr_delta_bounds {c : ℝ → ℝ} (hc : StrictMonoOn c (Set.Ici 0))
    {t₀ D T : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀50 : t₀ ≤ 50)
    (hD50 : D ≤ 50) (hT0 : 0 ≤ T) (hgt : 50 - t₀ < D - T) :
    let δ := ((D - T) - (50 - t₀)) / 2
    0 < δ ∧ 0 ≤ T + δ ∧ T + δ ≤ D ∧ c (T + δ) < c t₀ ∧ c (50 - t₀) < c (D - (T + δ)) := by
  intro δ
  have hs50 : 0 ≤ 50 - t₀ := sub_nonneg.mpr ht₀50
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlo : 0 ≤ T + δ := by linarith
  have hhi : T + δ ≤ D := by dsimp [δ]; linarith
  have hgt' : 50 - t₀ < D - (T + δ) := by dsimp [δ]; linarith
  have hlt' : T + δ < t₀ := by linarith
  exact ⟨hδ, hlo, hhi, hc hlo ht₀0 hlt', hc hs50 (sub_nonneg.mpr hhi) hgt'⟩

private lemma cr_delta_contradiction {c : ℝ → ℝ} {D T δ objT objδ : ℝ}
    (hobj : objT ≤ objδ)
    (hsub : c (T + δ) * (T - (T + δ)) + c (D - (T + δ)) * (D - T - (D - (T + δ))) +
      c (D - (T + δ)) * (D - T - (D - (T + δ))) ≤ objT - objδ)
    (hlt : c (T + δ) < 2 * c (D - (T + δ))) (hδ : 0 < δ) : False := by
  have hid : c (T + δ) * (T - (T + δ)) + c (D - (T + δ)) * (D - T - (D - (T + δ))) +
      c (D - (T + δ)) * (D - T - (D - (T + δ))) =
      (2 * c (D - (T + δ)) - c (T + δ)) * δ := by ring
  rw [hid] at hsub
  have hpos : 0 < (2 * c (D - (T + δ)) - c (T + δ)) * δ := mul_pos (by linarith) hδ
  linarith

/-- **Example `ex:cr-less-than-one` (`problem-statement.tex:269-305`)**: at worst-case demand
`d = 50`, there exist a User Equilibrium flow `fUE` (`fUE a_1 ∈ [33.2, 33.3]`, `L(fUE) ≤ 3.34`) and
a System Optimum flow `fSO` (`fSO a_1 ∈ [28.3, 28.4]`, `L(fSO) ≥ 3.58`) that are upper-optimal over
`𝒰 = [30, 50]` and satisfy `CR = L(fUE) / L(fSO) < 1`. -/
theorem ex_cr_less_than_one :
    ∃ (d50 : ↥crCommodities → ℝ) (fUE fSO : Arc crGraph → ℝ),
      d50 crComm = 50 ∧
      IsUpperOptimal crNetwork (ueFlowSet crNetwork) d50 fUE ∧
      IsUpperOptimal crNetwork (soFlowSet crNetwork) d50 fSO ∧
      fUE crArc10 ∈ Set.Icc (33.2 : ℝ) 33.3 ∧
      fSO crArc10 ∈ Set.Icc (28.3 : ℝ) 28.4 ∧
      crNetwork.latency fUE ≤ 3.34 ∧
      3.58 ≤ crNetwork.latency fSO ∧
      congestionRatio crNetwork fUE fSO < 1 := by
  have hreg := cr_standing_assumptions.2.2.2
  obtain ⟨tUE, htUE, heqUE⟩ := exists_cr_ue_split
  obtain ⟨tSO, htSO, heqSO⟩ := exists_cr_so_split
  let d50 : ↥crCommodities → ℝ := fun _ ↦ 50
  let fUE : Arc crGraph → ℝ := crSplitFlow 50 tUE
  let fSO : Arc crGraph → ℝ := crSplitFlow 50 tSO
  have hd50_mem : d50 ∈ crNetwork.uncertainty := by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, d50]; norm_num
  have hfeasUE : IsFeasibleFlow crNetwork d50 fUE (fun _ ↦ fUE) :=
    crSplitFlow_isFeasibleFlow (by linarith [htUE.1]) (by linarith [htUE.2])
  have hfeasSO : IsFeasibleFlow crNetwork d50 fSO (fun _ ↦ fSO) :=
    crSplitFlow_isFeasibleFlow (by linarith [htSO.1]) (by linarith [htSO.2])
  have hue_sol : IsUserEquilibrium crNetwork d50 fUE (fun _ ↦ fUE) := by
    refine isUserEquilibrium_of_isUeKkt hreg (τ := fun _ v ↦
      if v = 1 then 0 else if v = 2 then crArcCost (50 - tUE) else 2 * crArcCost (50 - tUE)) ?_
    rw [isUeKkt_iff (N := crNetwork)]
    refine ⟨hfeasUE, fun s a ↦ ?_⟩
    rw [ueReducedCost_def]
    rcases crArc_cases a with rfl | rfl | rfl <;>
      simp only [fUE, crSplitFlow, ↓reduceIte, (by decide : crArc12 ≠ crArc10),
        (by decide : crArc20 ≠ crArc10), zero_ne_one, (by decide : (2 : Fin 3) ≠ 1),
        (by decide : (0 : Fin 3) ≠ 2)] <;>
      change 0 ≤ crArcCost _ + _ - _ ∧ (crArcCost _ + _ - _) * _ = 0
    · have h0 : crArcCost tUE + 0 - 2 * crArcCost (50 - tUE) = 0 := by linarith
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
    · have h0 : crArcCost (50 - tUE) + 0 - crArcCost (50 - tUE) = 0 := by ring
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
    · have h0 : crArcCost (50 - tUE) + crArcCost (50 - tUE) - 2 * crArcCost (50 - tUE) = 0 := by
        ring
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
  have hso_sol : IsSystemOptimum crNetwork d50 fSO (fun _ ↦ fSO) := by
    refine isSystemOptimum_of_isSoKkt hreg (τ := fun _ v ↦
      if v = 1 then 0 else if v = 2 then crMarginalCost (50 - tSO) else
        2 * crMarginalCost (50 - tSO)) ?_
    rw [isSoKkt_iff (N := crNetwork)]
    refine ⟨hfeasSO, fun s a ↦ ?_⟩
    rw [soReducedCost_def]
    rcases crArc_cases a with rfl | rfl | rfl <;>
      simp only [fSO, crSplitFlow, ↓reduceIte, (by decide : crArc12 ≠ crArc10),
        (by decide : crArc20 ≠ crArc10), zero_ne_one, (by decide : (2 : Fin 3) ≠ 1),
        (by decide : (0 : Fin 3) ≠ 2)]
    · rw [crMarginalCost_eq_derivWithin (by linarith [htSO.1])]
      have h0 : crMarginalCost tSO + 0 - 2 * crMarginalCost (50 - tSO) = 0 := by linarith
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
    · rw [crMarginalCost_eq_derivWithin (by linarith [htSO.2])]
      have h0 : crMarginalCost (50 - tSO) + 0 - crMarginalCost (50 - tSO) = 0 := by ring
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
    · rw [crMarginalCost_eq_derivWithin (by linarith [htSO.2])]
      have h0 : crMarginalCost (50 - tSO) + crMarginalCost (50 - tSO) -
          2 * crMarginalCost (50 - tSO) = 0 := by ring
      rw [h0]; exact ⟨le_rfl, zero_mul _⟩
  have hupUE : IsUpperOptimal crNetwork (ueFlowSet crNetwork) d50 fUE := by
    rw [isUpperOptimal_iff (N := crNetwork)]
    refine ⟨hd50_mem, (mem_ueFlowSet_iff (N := crNetwork)).mpr ⟨_, hue_sol⟩, fun d' hd' f' hf' ↦ ?_⟩
    obtain ⟨x', hue'⟩ := (mem_ueFlowSet_iff (N := crNetwork)).mp hf'
    obtain ⟨ht'0, ht'D, hf'_eq⟩ := cr_feasible_eq_split (d := d') hue'.feasible
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hd'
    have hD50 : (d' : ↥crCommodities → ℝ) crComm ≤ 50 := hd'.2
    have hs'_le : (d' : ↥crCommodities → ℝ) crComm - f' crArc10 ≤ 50 - tUE := by
      by_contra hgt
      push Not at hgt
      set D := (d' : ↥crCommodities → ℝ) crComm
      set T := f' crArc10
      set δ := ((D - T) - (50 - tUE)) / 2
      obtain ⟨hδ, hlo, hhi, hc1, hc2⟩ := cr_delta_bounds crArcCost_strictMonoOn
        (by linarith [htUE.1]) (by linarith [htUE.2]) hD50 ht'0 hgt
      have hfeas'' := crSplitFlow_isFeasibleFlow (d := d') (t := T + δ) hlo hhi
      have hobj_le := hue'.le_objective hfeas''
      have hsub := ueObjective_sub_ge hreg hfeas''.arcFlow_nonneg hue'.feasible.arcFlow_nonneg
      rw [sum_crArcs, hf'_eq] at hsub
      simp only [crSplitFlow, ↓reduceIte, (by decide : crArc12 ≠ crArc10),
        (by decide : crArc20 ≠ crArc10)] at hsub
      have hlt : crArcCost (T + δ) < 2 * crArcCost (D - (T + δ)) := by
        dsimp [D, T, δ] at *; linarith
      exact cr_delta_contradiction (hf'_eq ▸ hobj_le) hsub hlt hδ
    rw [hf'_eq, crNetwork_latency_split, show fUE = crSplitFlow (d50 crComm) tUE from rfl,
      crNetwork_latency_split]
    dsimp [d50]; linarith
  have hupSO : IsUpperOptimal crNetwork (soFlowSet crNetwork) d50 fSO := by
    rw [isUpperOptimal_iff (N := crNetwork)]
    refine ⟨hd50_mem, (mem_soFlowSet_iff (N := crNetwork)).mpr ⟨_, hso_sol⟩, fun d' hd' f' hf' ↦ ?_⟩
    obtain ⟨x', hso'⟩ := (mem_soFlowSet_iff (N := crNetwork)).mp hf'
    obtain ⟨ht'0, ht'D, hf'_eq⟩ := cr_feasible_eq_split (d := d') hso'.feasible
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hd'
    have hD50 : (d' : ↥crCommodities → ℝ) crComm ≤ 50 := hd'.2
    have hs'_le : (d' : ↥crCommodities → ℝ) crComm - f' crArc10 ≤ 50 - tSO := by
      by_contra hgt
      push Not at hgt
      set D := (d' : ↥crCommodities → ℝ) crComm
      set T := f' crArc10
      set δ := ((D - T) - (50 - tSO)) / 2
      obtain ⟨hδ, hlo, hhi, hmc1, hmc2⟩ := cr_delta_bounds crMarginalCost_strictMonoOn
        (by linarith [htSO.1]) (by linarith [htSO.2]) hD50 ht'0 hgt
      have hfeas'' := crSplitFlow_isFeasibleFlow (d := d') (t := T + δ) hlo hhi
      have hobj_le := hso'.le_objective hfeas''
      have hsub := soObjective_sub_ge hreg hfeas''.arcFlow_nonneg hso'.feasible.arcFlow_nonneg
      rw [sum_crArcs, hf'_eq] at hsub
      simp only [crSplitFlow, ↓reduceIte, (by decide : crArc12 ≠ crArc10),
        (by decide : crArc20 ≠ crArc10)] at hsub
      rw [crMarginalCost_eq_derivWithin hlo,
        crMarginalCost_eq_derivWithin (sub_nonneg.mpr hhi)] at hsub
      exact cr_delta_contradiction (hf'_eq ▸ hobj_le) hsub (by linarith [hmc1, hmc2, heqSO]) hδ
    rw [hf'_eq, crNetwork_latency_split, show fSO = crSplitFlow (d50 crComm) tSO from rfl,
      crNetwork_latency_split]
    dsimp [d50]; linarith
  have hL_ue : crNetwork.latency fUE ≤ 3.34 := by
    change crNetwork.latency (crSplitFlow 50 tUE) ≤ 3.34
    rw [crNetwork_latency_split]; linarith [htUE.1]
  have hL_so : 3.58 ≤ crNetwork.latency fSO := by
    change 3.58 ≤ crNetwork.latency (crSplitFlow 50 tSO)
    rw [crNetwork_latency_split]; linarith [htSO.2]
  have hcr : congestionRatio crNetwork fUE fSO < 1 := by
    rw [congestionRatio_def, div_lt_one (by linarith)]; linarith
  exact ⟨d50, fUE, fSO, rfl, hupUE, hupSO,
    by simp [fUE, crSplitFlow, htUE.1, htUE.2],
    by simp [fSO, crSplitFlow, htSO.1, htSO.2],
    hL_ue, hL_so, hcr⟩

end CongestionRatioExample

/-! ### Example `ex:articulation-nodes`: Articulation Nodes, Blocks, and Block-Cut Tree -/

section ArticulationNodesExample

/-- Edge set `E = {e_1, ..., e_{14}}` of `ex:articulation-nodes` (`tightening.tex:91-114`,
`Tikz-figures/ex-articulation-nodes.tex`) on `Fin 11` (`0..10` corresponding to `1..11`). -/
abbrev anEdges : Finset (Sym2 (Fin 11)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4), s(4, 5), s(5, 6), s(4, 6),
   s(4, 8), s(4, 7), s(7, 8), s(8, 9), s(8, 10)}

/-- Undirected simple graph `\underline{G} = (V, E)` of `ex:articulation-nodes` on `Fin 11`. -/
abbrev anGraph : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun u v ↦ s(u, v) ∈ anEdges

/-- Local decidable adjacency instance for `anGraph`. -/
local instance instDecidableRelAnGraphAdj : DecidableRel anGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (s(u, v) ∈ anEdges ∨ s(v, u) ∈ anEdges)))

/-- Block `B_1 = {1, 2, 3}` (`{0, 1, 2}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB1 : Set (Fin 11) := {0, 1, 2}

/-- Block `B_2 = {1, 4, 5}` (`{0, 3, 4}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB2 : Set (Fin 11) := {0, 3, 4}

/-- Block `B_3 = {5, 6, 7}` (`{4, 5, 6}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB3 : Set (Fin 11) := {4, 5, 6}

/-- Block `B_4 = {5, 8, 9}` (`{4, 7, 8}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB4 : Set (Fin 11) := {4, 7, 8}

/-- Trivial bridge block `B_5 = {9, 10}` (`{8, 9}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB5 : Set (Fin 11) := {8, 9}

/-- Trivial bridge block `B_6 = {9, 11}` (`{8, 10}` on `Fin 11`) of `ex:articulation-nodes`. -/
abbrev anB6 : Set (Fin 11) := {8, 10}

/-- `anGraph` is connected. -/
theorem anGraph_connected : anGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  have h04 : anGraph.Reachable 0 4 := (by decide : anGraph.Adj 0 4).reachable
  have h08 : anGraph.Reachable 0 8 := h04.trans (by decide : anGraph.Adj 4 8).reachable
  fin_cases v <;> first
    | exact SimpleGraph.Reachable.rfl
    | exact (by decide : anGraph.Adj 0 _).reachable
    | exact h04.trans (by decide : anGraph.Adj 4 _).reachable
    | exact h08.trans (by decide : anGraph.Adj 8 _).reachable

private lemma anGraph_walk_visits_source_of_sep {S : Set (Fin 11)} {w : Fin 11}
    (hsep : ∀ u ∈ S, ∀ v ∉ S, anGraph.Adj u v → u = w)
    {x y : Fin 11} (p : anGraph.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    w ∈ p.support := by
  classical
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ S
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih hb hy)
    · have haw : a = w := hsep a hx b hb hadj
      subst haw
      exact SimpleGraph.Walk.start_mem_support _

private lemma anGraph_walk_visits_target_of_sep {S : Set (Fin 11)} {w : Fin 11}
    (hsep : ∀ u ∈ S, ∀ v ∉ S, anGraph.Adj u v → v = w)
    {x y : Fin 11} (p : anGraph.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    w ∈ p.support := by
  classical
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ S
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih hb hy)
    · have hbw : b = w := hsep a hx b hb hadj
      subst hbw
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support

private lemma mem_support_of_mem_support_map {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G →g G') {u v : V} (q : G.Walk u v) {w : W}
    (hw : w ∈ (q.map f).support) : ∃ y ∈ q.support, f y = w := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨_, List.mem_singleton.mpr rfl, hw.symm⟩
  | @cons a b c hadj r ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨a, List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy, hyw⟩ := ih hw
      exact ⟨y, List.mem_cons_of_mem _ hy, hyw⟩

private lemma anGraph_isNontrivialBlock_triangle {a b c : Fin 11}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hab : anGraph.Adj a b) (hac : anGraph.Adj a c) (hbc : anGraph.Adj b c)
    (hmax_sep : ∀ z ∉ ({a, b, c} : Set (Fin 11)),
      ∃ u ∈ ({a, b, c} : Set (Fin 11)), ∃ w ∈ ({a, b, c} : Set (Fin 11)),
        u ≠ w ∧ ∀ p : anGraph.Walk u z, w ∈ p.support) :
    IsNontrivialBlock anGraph {a, b, c} := by
  rw [isNontrivialBlock_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isBlock_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨a, by simp⟩, fun v ↦ ?_⟩
      rcases v with ⟨v, hv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact (SimpleGraph.induce_adj.mpr hab).reachable
      · exact (SimpleGraph.induce_adj.mpr hac).reachable
    · intro v
      refine SimpleGraph.not_isCutVertex_induce_of_exists_walk
        (fun x hx u hu w hw hux hwx ↦ ?_) v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hw
      by_cases huw : u = w
      · subst huw
        exact ⟨SimpleGraph.Walk.nil, fun y hy ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          subst hy; exact ⟨hu, hux⟩⟩
      · have hadj : anGraph.Adj u w := by
          rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
            first
            | exact False.elim (huw rfl)
            | exact hab
            | exact hab.symm
            | exact hac
            | exact hac.symm
            | exact hbc
            | exact hbc.symm
        refine ⟨hadj.toWalk, fun y hy ↦ ?_⟩
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨hu, hux⟩
        · exact ⟨hw, hwx⟩
    · intro C hconn hnocut hsub
      apply Set.Subset.antisymm hsub
      intro z hz
      by_contra hzB
      obtain ⟨u, huB, w, hwB, huw, hw_sep⟩ := hmax_sep z hzB
      have huC : u ∈ C := @hsub u huB
      have hwC : w ∈ C := @hsub w hwB
      have huw_ne : (⟨u, huC⟩ : C) ≠ ⟨w, hwC⟩ := ne_of_apply_ne Subtype.val huw
      have hzw_ne : (⟨z, hz⟩ : C) ≠ ⟨w, hwC⟩ :=
        ne_of_apply_ne Subtype.val fun hzw ↦ hzB ((show z = w from hzw) ▸ hwB)
      have hcut : (anGraph.induce C).IsCutVertex ⟨w, hwC⟩ := by
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
        refine ⟨⟨u, huC⟩, ⟨z, hz⟩, huw_ne, hzw_ne, hconn.preconnected _ _, fun q ↦ ?_⟩
        obtain ⟨y, hy, hyw⟩ := mem_support_of_mem_support_map _ q
          (hw_sep (q.map (SimpleGraph.Embedding.induce C).toHom))
        exact (Subtype.ext hyw : y = ⟨w, hwC⟩) ▸ hy
      exact hnocut ⟨w, hwC⟩ hcut
  · rw [Set.encard_eq_three.mpr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩]

private lemma anGraph_isTrivialBlock_leaf {c leaf : Fin 11}
    (hcl : anGraph.Adj c leaf) (huniq : ∀ x, anGraph.Adj x leaf → x = c) :
    IsTrivialBlock anGraph {c, leaf} := by
  refine isTrivialBlock_iff_exists_isBridge.mpr ⟨c, leaf, hcl, ?_, rfl⟩
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  have hmem : ∀ {u v : Fin 11} (q : anGraph.Walk u v), u ≠ leaf → v = leaf →
      s(c, leaf) ∈ q.edges := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact False.elim (hu hv)
    | @cons x y z hadj r ih =>
      intro _ hv
      by_cases hy : y = leaf
      · subst hy
        have hxc : x = c := huniq x hadj
        subst hxc
        simp
      · rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ (ih hy hv)
  exact hmem p hcl.ne rfl

private lemma anGraph_sep_B1 : ∀ u ∈ anB1, ∀ v ∉ anB1, anGraph.Adj u v → u = 0 := by decide

private lemma anGraph_sep_12 :
    ∀ u ∈ ({1, 2} : Finset (Fin 11)), ∀ v ∉ ({1, 2} : Finset (Fin 11)),
      anGraph.Adj u v → v = 0 := by decide

private lemma anGraph_sep_01234 :
    ∀ u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 11)), ∀ v ∉ ({0, 1, 2, 3, 4} : Finset (Fin 11)),
      anGraph.Adj u v → u = 4 := by decide

private lemma anGraph_sep_B3 : ∀ u ∈ anB3, ∀ v ∉ anB3, anGraph.Adj u v → u = 4 := by decide

private lemma anGraph_sep_910 :
    ∀ u ∈ ({9, 10} : Finset (Fin 11)), ∀ v ∉ ({9, 10} : Finset (Fin 11)),
      anGraph.Adj u v → v = 8 := by decide

private lemma anGraph_sep_012356 :
    ∀ u ∈ ({0, 1, 2, 3, 5, 6} : Finset (Fin 11)),
      ∀ v ∉ ({0, 1, 2, 3, 5, 6} : Finset (Fin 11)), anGraph.Adj u v → v = 4 := by decide

/-- The four nontrivial `2`-connected blocks `B_1, B_2, B_3, B_4` and two trivial bridge blocks
`B_5, B_6` of `ex:articulation-nodes` (`tightening.tex:97-110`). -/
theorem anGraph_blocks :
    IsNontrivialBlock anGraph anB1 ∧ IsTwoConnected (anGraph.induce anB1) ∧
      IsNontrivialBlock anGraph anB2 ∧ IsTwoConnected (anGraph.induce anB2) ∧
      IsNontrivialBlock anGraph anB3 ∧ IsTwoConnected (anGraph.induce anB3) ∧
      IsNontrivialBlock anGraph anB4 ∧ IsTwoConnected (anGraph.induce anB4) ∧
      IsTrivialBlock anGraph anB5 ∧ IsTrivialBlock anGraph anB6 := by
  have hB1 : IsNontrivialBlock anGraph anB1 :=
    anGraph_isNontrivialBlock_triangle (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun z hz ↦
      ⟨1, by simp, 0, by simp, by decide, fun p ↦ anGraph_walk_visits_source_of_sep (S := anB1)
        (fun u hu v hv hadj ↦ anGraph_sep_B1 u (by simpa using hu) v (by simpa using hv) hadj)
        p (by simp) hz⟩
  have hB2 : IsNontrivialBlock anGraph anB2 :=
    anGraph_isNontrivialBlock_triangle (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun z hz ↦ by
      by_cases hz12 : z ∈ ({1, 2} : Finset (Fin 11))
      · refine ⟨3, by simp, 0, by simp, by decide, fun p ↦ ?_⟩
        have hrev := anGraph_walk_visits_target_of_sep
          (S := (({1, 2} : Finset (Fin 11)) : Set (Fin 11))) (w := 0)
          (fun u hu v hv hadj ↦ anGraph_sep_12 u hu v hv hadj)
          p.reverse hz12 (by simp)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
        exact hrev
      · refine ⟨3, by simp, 4, by simp, by decide, fun p ↦ ?_⟩
        refine anGraph_walk_visits_source_of_sep
          (S := (({0, 1, 2, 3, 4} : Finset (Fin 11)) : Set (Fin 11))) (w := 4)
          (fun u hu v hv hadj ↦ anGraph_sep_01234 u hu v hv hadj)
          p (by simp) (fun hmem ↦ ?_)
        fin_cases z <;> simp at hmem hz hz12
  have hB3 : IsNontrivialBlock anGraph anB3 :=
    anGraph_isNontrivialBlock_triangle (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun z hz ↦
      ⟨5, by simp, 4, by simp, by decide, fun p ↦ anGraph_walk_visits_source_of_sep (S := anB3)
        (fun u hu v hv hadj ↦ anGraph_sep_B3 u (by simpa using hu) v (by simpa using hv) hadj)
        p (by simp) hz⟩
  have hB4 : IsNontrivialBlock anGraph anB4 :=
    anGraph_isNontrivialBlock_triangle (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun z hz ↦ by
      by_cases hz910 : z ∈ ({9, 10} : Finset (Fin 11))
      · refine ⟨7, by simp, 8, by simp, by decide, fun p ↦ ?_⟩
        have hrev := anGraph_walk_visits_target_of_sep
          (S := (({9, 10} : Finset (Fin 11)) : Set (Fin 11))) (w := 8)
          (fun u hu v hv hadj ↦ anGraph_sep_910 u hu v hv hadj)
          p.reverse hz910 (by simp)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
        exact hrev
      · refine ⟨7, by simp, 4, by simp, by decide, fun p ↦ ?_⟩
        have hz_left : z ∈ (({0, 1, 2, 3, 5, 6} : Finset (Fin 11)) : Set (Fin 11)) := by
          fin_cases z <;> simp_all
        have hrev := anGraph_walk_visits_target_of_sep
          (S := (({0, 1, 2, 3, 5, 6} : Finset (Fin 11)) : Set (Fin 11))) (w := 4)
          (fun u hu v hv hadj ↦ anGraph_sep_012356 u hu v hv hadj)
          p.reverse hz_left (by simp)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
        exact hrev
  have hB5 : IsTrivialBlock anGraph anB5 := anGraph_isTrivialBlock_leaf (by decide) (by decide)
  have hB6 : IsTrivialBlock anGraph anB6 := anGraph_isTrivialBlock_leaf (by decide) (by decide)
  exact ⟨hB1, hB1.isTwoConnected, hB2, hB2.isTwoConnected,
    hB3, hB3.isTwoConnected, hB4, hB4.isTwoConnected, hB5, hB6⟩

/-- Exact characterization of the three articulation nodes `c_1 = 1`, `c_2 = 5`, `c_3 = 9`
(`0, 4, 8` on `Fin 11`) of `ex:articulation-nodes` (`tightening.tex:96`). -/
theorem anGraph_isArticulationNode_iff (v : Fin 11) :
    IsArticulationNode anGraph v ↔ v = 0 ∨ v = 4 ∨ v = 8 := by
  obtain ⟨hB1, _, hB2, _, hB3, _, hB4, _, hB5, _⟩ := anGraph_blocks
  constructor
  · intro hv
    by_contra hnot
    push Not at hnot
    obtain ⟨hv0, hv4, hv8⟩ := hnot
    rw [isArticulationNode_iff_exists_not_reachable_induce_compl] at hv
    obtain ⟨u, w, hu, hw, _, hnot_reach⟩ := hv
    apply hnot_reach
    have hreach0 : ∀ z : Fin 11, (hz : z ≠ v) →
        (anGraph.induce {v}ᶜ).Reachable ⟨z, hz⟩ ⟨0, hv0.symm⟩ := by
      intro z hz
      have step : ∀ {a b : Fin 11} (ha : a ≠ v) (hb : b ≠ v), anGraph.Adj a b →
          (anGraph.induce {v}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        fun _ _ hadj ↦ (SimpleGraph.induce_adj.mpr hadj).reachable
      fin_cases z <;> first
        | exact SimpleGraph.Reachable.rfl
        | exact step hz hv0.symm (by decide)
        | exact (step hz hv4.symm (by decide)).trans (step hv4.symm hv0.symm (by decide))
        | exact ((step hz hv8.symm (by decide)).trans (step hv8.symm hv4.symm (by decide))).trans
            (step hv4.symm hv0.symm (by decide))
    exact (hreach0 u hu).trans (hreach0 w hw).symm
  · have ne_sets : ∀ {S T : Set (Fin 11)} {x : Fin 11}, x ∈ S → x ∉ T → S ≠ T :=
      fun hxS hxT hST ↦ hxT (hST ▸ hxS)
    rintro (rfl | rfl | rfl)
    · exact isArticulationNode_of_mem_inter_blocks (isNontrivialBlock_iff.mp hB1).1
        (isNontrivialBlock_iff.mp hB2).1 (ne_sets (x := 1) (by simp) (by simp)) (by simp) (by simp)
    · exact isArticulationNode_of_mem_inter_blocks (isNontrivialBlock_iff.mp hB2).1
        (isNontrivialBlock_iff.mp hB3).1 (ne_sets (x := 0) (by simp) (by simp)) (by simp) (by simp)
    · exact isArticulationNode_of_mem_inter_blocks (isNontrivialBlock_iff.mp hB4).1
        (isTrivialBlock_iff.mp hB5).1 (ne_sets (x := 4) (by simp) (by simp)) (by simp) (by simp)

private lemma anGraph_adj_mem_block :
    ∀ u v : Fin 11, anGraph.Adj u v →
      (u ∈ anB1 ∧ v ∈ anB1) ∨ (u ∈ anB2 ∧ v ∈ anB2) ∨ (u ∈ anB3 ∧ v ∈ anB3) ∨
        (u ∈ anB4 ∧ v ∈ anB4) ∨ (u ∈ anB5 ∧ v ∈ anB5) ∨ (u ∈ anB6 ∧ v ∈ anB6) := by
  decide

/-- Exact classification of all six blocks `B_1, ..., B_6` of `ex:articulation-nodes`
(`tightening.tex:97-107`). -/
theorem anGraph_isBlock_iff (B : Set (Fin 11)) :
    anGraph.IsBlock B ↔
      B = anB1 ∨ B = anB2 ∨ B = anB3 ∨ B = anB4 ∨ B = anB5 ∨ B = anB6 := by
  obtain ⟨hB1, _, hB2, _, hB3, _, hB4, _, hB5, hB6⟩ := anGraph_blocks
  constructor
  · intro hB
    have hnoiso : ∀ v : Fin 11, ¬anGraph.IsIsolated v := by
      intro v hviso
      fin_cases v <;> first
        | exact hviso 1 (by decide)
        | exact hviso 0 (by decide)
        | exact hviso 4 (by decide)
        | exact hviso 8 (by decide)
    obtain ⟨u, huB⟩ := hB.nonempty
    obtain ⟨w, hwB, huw⟩ := (hB.nontrivial_of_not_isIsolated huB (hnoiso u)).exists_ne u
    have hreach := (hB.connected.preconnected ⟨u, huB⟩ ⟨w, hwB⟩).some
    cases hreach with
    | nil => exact False.elim (huw rfl)
    | @cons _ z _ hadj _ =>
      have hzB : z.1 ∈ B := z.2
      have hadj' : anGraph.Adj u z.1 := SimpleGraph.induce_adj.mp hadj
      have huniq := existsUnique_isBlock_of_adj hadj'
      have pair_sub : ∀ {S : Set (Fin 11)}, u ∈ S → z.1 ∈ S → ({u, z.1} : Set (Fin 11)) ⊆ S := by
        intro S huS hzS x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact huS
        · rw [Set.mem_singleton_iff.mp hx]; exact hzS
      have hsub := pair_sub huB hzB
      rcases anGraph_adj_mem_block u z.1 hadj' with
        ⟨hu1, hz1⟩ | ⟨hu2, hz2⟩ | ⟨hu3, hz3⟩ | ⟨hu4, hz4⟩ | ⟨hu5, hz5⟩ | ⟨hu6, hz6⟩
      · exact Or.inl (huniq.unique ⟨hB, hsub⟩
          ⟨(isNontrivialBlock_iff.mp hB1).1, pair_sub hu1 hz1⟩)
      · exact Or.inr (Or.inl (huniq.unique ⟨hB, hsub⟩
          ⟨(isNontrivialBlock_iff.mp hB2).1, pair_sub hu2 hz2⟩))
      · exact Or.inr (Or.inr (Or.inl (huniq.unique ⟨hB, hsub⟩
          ⟨(isNontrivialBlock_iff.mp hB3).1, pair_sub hu3 hz3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (huniq.unique ⟨hB, hsub⟩
          ⟨(isNontrivialBlock_iff.mp hB4).1, pair_sub hu4 hz4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (huniq.unique ⟨hB, hsub⟩
          ⟨(isTrivialBlock_iff.mp hB5).1, pair_sub hu5 hz5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (huniq.unique ⟨hB, hsub⟩
          ⟨(isTrivialBlock_iff.mp hB6).1, pair_sub hu6 hz6⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (isNontrivialBlock_iff.mp hB1).1
    · exact (isNontrivialBlock_iff.mp hB2).1
    · exact (isNontrivialBlock_iff.mp hB3).1
    · exact (isNontrivialBlock_iff.mp hB4).1
    · exact (isTrivialBlock_iff.mp hB5).1
    · exact (isTrivialBlock_iff.mp hB6).1

/-- The block-cut incidence graph `BlockCutTree anGraph` of `ex:articulation-nodes` is a tree
(`tightening.tex:110-111`, `Tikz-figures/ex-articulation-nodes.tex` (b)), and its block-cut
incidences match Figure `fig:graph_an` (b). -/
theorem anGraph_blockCutTree_isTree :
    (BlockCutTree anGraph).IsTree ∧
      ∀ (B : anGraph.BlockVertex) (v : anGraph.CutVertex),
        (BlockCutTree anGraph).Adj (.inl B) (.inr v) ↔ (v : Fin 11) ∈ (B : Set (Fin 11)) :=
  ⟨(blockCutTree_isTree_iff anGraph).mpr anGraph_connected,
    blockCutTree_adj_block_cutVertex anGraph⟩

end ArticulationNodesExample

end Papers.arxiv_2608_18708
