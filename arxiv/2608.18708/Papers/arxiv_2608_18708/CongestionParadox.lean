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

public import Papers.arxiv_2608_18708.BlockCutPaths
public import Papers.arxiv_2608_18708.Existence
public import Papers.arxiv_2608_18708.ModelingDetails

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


/-!
# Demand-Increase Congestion Paradox and Joint Intended-Domain Witness

This module formalizes:
1. **`ex:paradox` (`modeling-details.tex:221-246`, `Tikz-figures/paradox.tex`)**: the 3-node
   Braess-type congestion paradox (Cominetti et al., 2024, Example 3) showing that increasing the
   travel demand of commodity `(1, 2)` from `1` to `4` (while keeping `(2, 3)` at `100` and `(1, 3)`
   at `20`) strictly reduces the unique User Equilibrium maximum-utilization congestion from `103`
   to `102`.
2. **Joint intended-domain non-vacuity witness**: a non-degenerate 4-vertex, 2-block (3-cycle block
   `{0, 1, 2}` plus bridge block `{2, 3}` meeting at cut vertex `2`), 2-origin, 3-commodity
   network with degree-4 BPR costs (`α = 0.15`), budgeted uncertainty (`Γ = 2`), and maximum
   utilization latency, jointly satisfying all four standing assumptions (`IsCommodityConnected`,
   `HasUncertaintyAssumptions`, `HasContinuousLatency`, `HasRegularCosts`), instantiating
   `exists_isUpperOptimal_ue` and `exists_isUpperOptimal_so` (`thm:existence-of-sols`),
   `isUpperOptimal_ue_iff_exists_isUeMinlpOptimal` and
   `isUpperOptimal_so_iff_exists_isSoMinlpOptimal` (`eq:minlp-ref:ue`, `eq:minlp-ref:so`), and
   block-cut tightened flow bounds (`prop:tightened-flow-bounds`, forcing `x^{1}_{(2, 3)} = 0` and
   `f_{(2, 3)} ≤ d_{(0, 3)}` for every optimal UE and SO solution).

## Main declarations

- `Papers.arxiv_2608_18708.paradoxGraph`, `Papers.arxiv_2608_18708.paradoxNetwork`,
  `Papers.arxiv_2608_18708.paradoxBaseDemand`, `Papers.arxiv_2608_18708.paradoxHighDemand`,
  `Papers.arxiv_2608_18708.paradox_base_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.paradox_base_unique`,
  `Papers.arxiv_2608_18708.paradox_high_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.paradox_high_unique`,
  `Papers.arxiv_2608_18708.ex_paradox_latency_decreases`.
- `Papers.arxiv_2608_18708.witnessGraph`, `Papers.arxiv_2608_18708.witnessNetwork`,
  `Papers.arxiv_2608_18708.witness_standing_assumptions`,
  `Papers.arxiv_2608_18708.witness_blocks_and_cutVertex`,
  `Papers.arxiv_2608_18708.witness_tightened_bounds_and_existence`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `modeling-details.tex`: `\label{ex:paradox}` and `Tikz-figures/paradox.tex`.
- `formulations.tex`: `\label{thm:existence-of-sols}`,
  `\label{eq:minlp-ref:so}`.
- `tightening.tex`: `\label{prop:tightened-flow-bounds}`.

## Formalization Notes

- In `ex:paradox` (`modeling-details.tex:221-246`), the linear costs `c_{(1,2)}(z) = z` and
  `c_{(2,3)}(z) = z` take value `0` at `z = 0`, whereas `as:cont-cost` (`problem-statement.tex:162`)
  writes codomain `ℝ_{> 0}` (`0 < c_a(0)`). The Beckmann integral minimization (`eq:user-equi`) and
  KKT conditions (`eq:user-equi:kkt`) hold verbatim because `c_a` is continuous and monotone on
  `[0, ∞)`.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset MeasureTheory Relation Set

/-! ### Example `ex:paradox`: Demand Increase Reducing UE Congestion -/

section ParadoxExample

/-- Directed graph of `ex:paradox` on 3 vertices (`0 ↔ 1`, `1 ↔ 2`, `2 ↔ 3`) with arcs
`(0, 1)`, `(1, 2)`, and `(0, 2)` (`Tikz-figures/paradox.tex`). -/
abbrev paradoxGraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2)

/-- Local decidable adjacency instance for `paradoxGraph`. -/
local instance instDecidableRelParadoxGraphAdj : DecidableRel paradoxGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2)))

/-- Arc `(0, 1)` (corresponding to `(1, 2)` in `ex:paradox`). -/
abbrev paradoxArc01 : Arc paradoxGraph := ⟨(0, 1), by decide⟩

/-- Arc `(1, 2)` (corresponding to `(2, 3)` in `ex:paradox`). -/
abbrev paradoxArc12 : Arc paradoxGraph := ⟨(1, 2), by decide⟩

/-- Arc `(0, 2)` (corresponding to `(1, 3)` in `ex:paradox`). -/
abbrev paradoxArc02 : Arc paradoxGraph := ⟨(0, 2), by decide⟩

private lemma paradoxArc_cases (a : Arc paradoxGraph) :
    a = paradoxArc01 ∨ a = paradoxArc12 ∨ a = paradoxArc02 := by
  rcases a with ⟨⟨i, j⟩, hadj⟩
  fin_cases i <;> fin_cases j <;> simp at hadj <;>
    simp [paradoxArc01, paradoxArc12, paradoxArc02]

private lemma sum_paradoxArcs {M : Type*} [AddCommMonoid M] (g : Arc paradoxGraph → M) :
    ∑ a : Arc paradoxGraph, g a = g paradoxArc01 + g paradoxArc12 + g paradoxArc02 := by
  have huniv : (Finset.univ : Finset (Arc paradoxGraph)) =
      {paradoxArc01, paradoxArc12, paradoxArc02} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact paradoxArc_cases a
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- Commodity set `K = {(0, 1), (1, 2), (0, 2)}` of `ex:paradox`. -/
abbrev paradoxCommodities : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (0, 2)}

/-- Commodity `(0, 1)` in `paradoxCommodities`. -/
abbrev paradoxComm01 : ↥paradoxCommodities := ⟨(0, 1), by decide⟩

/-- Commodity `(1, 2)` in `paradoxCommodities`. -/
abbrev paradoxComm12 : ↥paradoxCommodities := ⟨(1, 2), by decide⟩

/-- Commodity `(0, 2)` in `paradoxCommodities`. -/
abbrev paradoxComm02 : ↥paradoxCommodities := ⟨(0, 2), by decide⟩

private lemma paradoxComm_cases (k : ↥paradoxCommodities) :
    k = paradoxComm01 ∨ k = paradoxComm12 ∨ k = paradoxComm02 := by
  rcases k with ⟨⟨i, j⟩, hk⟩
  fin_cases i <;> fin_cases j <;> simp at hk <;>
    simp [paradoxComm01, paradoxComm12, paradoxComm02]

private lemma sum_paradoxComms {M : Type*} [AddCommMonoid M] (g : ↥paradoxCommodities → M) :
    ∑ k : ↥paradoxCommodities, g k = g paradoxComm01 + g paradoxComm12 + g paradoxComm02 := by
  have huniv : (Finset.univ : Finset ↥paradoxCommodities) =
      {paradoxComm01, paradoxComm12, paradoxComm02} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact paradoxComm_cases k
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- Origin set `S = {0, 1}` of `ex:paradox`. -/
abbrev paradoxOrigins : Finset (Fin 3) := {0, 1}

/-- Origin `0` in `paradoxOrigins`. -/
abbrev paradoxOrig0 : ↥paradoxOrigins := ⟨0, by decide⟩

/-- Origin `1` in `paradoxOrigins`. -/
abbrev paradoxOrig1 : ↥paradoxOrigins := ⟨1, by decide⟩

private lemma paradoxOrig_cases (s : ↥paradoxOrigins) :
    s = paradoxOrig0 ∨ s = paradoxOrig1 := by
  rcases s with ⟨v, hv⟩
  fin_cases v <;> simp at hv <;> simp [paradoxOrig0, paradoxOrig1]

private lemma sum_paradoxOrigs {M : Type*} [AddCommMonoid M] (g : ↥paradoxOrigins → M) :
    ∑ s : ↥paradoxOrigins, g s = g paradoxOrig0 + g paradoxOrig1 := by
  have huniv : (Finset.univ : Finset ↥paradoxOrigins) = {paradoxOrig0, paradoxOrig1} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact paradoxOrig_cases s
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Local nonempty arc instance for `paradoxGraph`. -/
local instance instNonemptyParadoxArc : Nonempty (Arc paradoxGraph) := ⟨paradoxArc01⟩

/-- Traffic network of `ex:paradox` (`modeling-details.tex:221-246`) with unit capacities `u_a = 1`,
maximum utilization latency `maxRatioLatency`, and arc costs `c_{(0,1)}(z) = z`,
`c_{(1,2)}(z) = z`, `c_{(0,2)}(z) = z + 90`. -/
noncomputable abbrev paradoxNetwork : TrafficNetwork (Fin 3) where
  graph := paradoxGraph
  origins := paradoxOrigins
  destinations := {1, 2}
  commodities := paradoxCommodities
  commodities_subset := by decide
  uncertainty := {d | d paradoxComm01 ∈ Set.Icc 1 4 ∧
    d paradoxComm12 = 100 ∧ d paradoxComm02 = 20}
  latency := maxRatioLatency (fun _ ↦ 1)
  cost a z := if a.1 = (0, 2) then z + 90 else z

/-- Local decidable adjacency instance for `paradoxNetwork.graph`. -/
local instance instDecidableRelParadoxNetworkAdj : DecidableRel paradoxNetwork.graph.Adj :=
  instDecidableRelParadoxGraphAdj

/-- Base demand vector `d = (1, 100, 20)` in `ex:paradox`. -/
def paradoxBaseDemand : ↥paradoxCommodities → ℝ := fun k ↦
  if k = paradoxComm01 then 1 else if k = paradoxComm12 then 100 else 20

/-- Increased demand vector `d' = (4, 100, 20)` in `ex:paradox`. -/
def paradoxHighDemand : ↥paradoxCommodities → ℝ := fun k ↦
  if k = paradoxComm01 then 4 else if k = paradoxComm12 then 100 else 20

/-- Base equilibrium arc flow `f = (4, 103, 17)` in `ex:paradox`. -/
def paradoxBaseFlow : Arc paradoxGraph → ℝ := fun a ↦
  if a = paradoxArc01 then 4 else if a = paradoxArc12 then 103 else 17

/-- Base equilibrium origin-aggregated flow `x` in `ex:paradox`. -/
def paradoxBaseComFlow : ↥paradoxOrigins → Arc paradoxGraph → ℝ := fun s a ↦
  if s = paradoxOrig0 then
    (if a = paradoxArc01 then 4 else if a = paradoxArc12 then 3 else 17)
  else
    (if a = paradoxArc12 then 100 else 0)

/-- Increased-demand equilibrium arc flow `f' = (6, 102, 18)` in `ex:paradox`. -/
def paradoxHighFlow : Arc paradoxGraph → ℝ := fun a ↦
  if a = paradoxArc01 then 6 else if a = paradoxArc12 then 102 else 18

/-- Increased-demand equilibrium origin-aggregated flow `x'` in `ex:paradox`. -/
def paradoxHighComFlow : ↥paradoxOrigins → Arc paradoxGraph → ℝ := fun s a ↦
  if s = paradoxOrig0 then
    (if a = paradoxArc01 then 6 else if a = paradoxArc12 then 2 else 18)
  else
    (if a = paradoxArc12 then 100 else 0)

private lemma paradoxNetwork_ueObjective_eq (f : Arc paradoxGraph → ℝ) :
    ueObjective paradoxNetwork f =
      (f paradoxArc01 ^ 2) / 2 + (f paradoxArc12 ^ 2) / 2 +
        ((f paradoxArc02 ^ 2) / 2 + 90 * f paradoxArc02) := by
  rw [ueObjective_def, sum_paradoxArcs]
  have h01 : (∫ ξ in (0 : ℝ)..f paradoxArc01, paradoxNetwork.cost paradoxArc01 ξ) =
      (f paradoxArc01 ^ 2) / 2 := by
    have hc : paradoxNetwork.cost paradoxArc01 = fun ξ : ℝ ↦ ξ := funext fun _ ↦ by simp
    rw [hc, integral_id]
    ring
  have h12 : (∫ ξ in (0 : ℝ)..f paradoxArc12, paradoxNetwork.cost paradoxArc12 ξ) =
      (f paradoxArc12 ^ 2) / 2 := by
    have hc : paradoxNetwork.cost paradoxArc12 = fun ξ : ℝ ↦ ξ := funext fun _ ↦ by simp
    rw [hc, integral_id]
    ring
  have h02 : (∫ ξ in (0 : ℝ)..f paradoxArc02, paradoxNetwork.cost paradoxArc02 ξ) =
      (f paradoxArc02 ^ 2) / 2 + 90 * f paradoxArc02 := by
    have hc : paradoxNetwork.cost paradoxArc02 = fun ξ : ℝ ↦ ξ + 90 := funext fun _ ↦ by simp
    rw [hc, intervalIntegral.integral_add (f := fun ξ : ℝ ↦ ξ) (g := fun _ : ℝ ↦ (90 : ℝ))
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h01, h12, h02]

private lemma paradox_feasible_relations {d : ↥paradoxCommodities → ℝ}
    {f : Arc paradoxGraph → ℝ} {x : ↥paradoxOrigins → Arc paradoxGraph → ℝ}
    (hf : IsFeasibleFlow paradoxNetwork d f x) :
    f paradoxArc01 + f paradoxArc02 = d paradoxComm01 + d paradoxComm02 ∧
      f paradoxArc12 - f paradoxArc01 = d paradoxComm12 - d paradoxComm01 := by
  have hx0_v0 := hf.flow_conservation paradoxOrig0 0
  have hx0_v1 := hf.flow_conservation paradoxOrig0 1
  have hx1_v0 := hf.flow_conservation paradoxOrig1 0
  have hx1_v1 := hf.flow_conservation paradoxOrig1 1
  simp only [outFlow_def, inFlow_def, sum_paradoxArcs, netDemand_def, sum_paradoxComms]
    at hx0_v0 hx0_v1 hx1_v0 hx1_v1
  norm_num at hx0_v0 hx0_v1 hx1_v0 hx1_v1
  have hx1_01_le : x paradoxOrig1 paradoxArc01 ≤ 0 := by
    have := hf.comFlow_nonneg paradoxOrig1 paradoxArc02
    linarith
  have hx1_01 : x paradoxOrig1 paradoxArc01 = 0 :=
    le_antisymm hx1_01_le (hf.comFlow_nonneg paradoxOrig1 paradoxArc01)
  have hf01 : f paradoxArc01 = x paradoxOrig0 paradoxArc01 + x paradoxOrig1 paradoxArc01 := by
    have := hf.flow_eq_sum paradoxArc01
    simpa only [sum_paradoxOrigs] using this
  have hf12 : f paradoxArc12 = x paradoxOrig0 paradoxArc12 + x paradoxOrig1 paradoxArc12 := by
    have := hf.flow_eq_sum paradoxArc12
    simpa only [sum_paradoxOrigs] using this
  have hf02 : f paradoxArc02 = x paradoxOrig0 paradoxArc02 + x paradoxOrig1 paradoxArc02 := by
    have := hf.flow_eq_sum paradoxArc02
    simpa only [sum_paradoxOrigs] using this
  constructor <;> linarith

private lemma paradox_check_feasible {d : ↥paradoxCommodities → ℝ}
    {f : Arc paradoxGraph → ℝ} {x : ↥paradoxOrigins → Arc paradoxGraph → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hx0 : ∀ s a, 0 ≤ x s a)
    (hsum : ∀ a, f a = x paradoxOrig0 a + x paradoxOrig1 a)
    (hcons : ∀ s v, outFlow paradoxGraph (x s) v - inFlow paradoxGraph (x s) v =
      netDemand paradoxNetwork d s.1 v) :
    IsFeasibleFlow paradoxNetwork d f x := by
  rw [isFeasibleFlow_iff (N := paradoxNetwork)]
  refine ⟨hf0, hx0, fun a ↦ ?_, hcons⟩
  rw [sum_paradoxOrigs]
  exact hsum a

/-- Base flow `(f, x) = ((4, 103, 17), x)` is a User Equilibrium for
`paradoxBaseDemand = (1, 100, 20)` (`modeling-details.tex:228-231`). -/
theorem paradox_base_isUserEquilibrium :
    IsUserEquilibrium paradoxNetwork paradoxBaseDemand paradoxBaseFlow paradoxBaseComFlow := by
  rw [isUserEquilibrium_iff (N := paradoxNetwork)]
  refine ⟨paradox_check_feasible ?_ ?_ ?_ ?_, fun f' x' hf' ↦ ?_⟩
  · intro a
    rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxBaseFlow]
  · intro s a
    rcases paradoxOrig_cases s with rfl | rfl <;> rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxBaseComFlow]
  · intro a
    rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxBaseFlow, paradoxBaseComFlow]; norm_num
  · intro s v
    rcases paradoxOrig_cases s with rfl | rfl <;> fin_cases v <;>
      simp only [outFlow_def, inFlow_def, sum_paradoxArcs, netDemand_def, sum_paradoxComms] <;>
      simp [paradoxBaseComFlow, paradoxBaseDemand] <;> norm_num
  · obtain ⟨h1, h2⟩ := paradox_feasible_relations hf'
    have hd1 : paradoxBaseDemand paradoxComm01 = 1 := by simp [paradoxBaseDemand]
    have hd2 : paradoxBaseDemand paradoxComm12 = 100 := by simp [paradoxBaseDemand]
    have hd3 : paradoxBaseDemand paradoxComm02 = 20 := by simp [paradoxBaseDemand]
    rw [hd1, hd3] at h1
    rw [hd1, hd2] at h2
    rw [paradoxNetwork_ueObjective_eq, paradoxNetwork_ueObjective_eq]
    have hb01 : paradoxBaseFlow paradoxArc01 = 4 := by simp [paradoxBaseFlow]
    have hb12 : paradoxBaseFlow paradoxArc12 = 103 := by simp [paradoxBaseFlow]
    have hb02 : paradoxBaseFlow paradoxArc02 = 17 := by simp [paradoxBaseFlow]
    rw [hb01, hb12, hb02]
    have hsq : 0 ≤ (f' paradoxArc01 - 4) ^ 2 := sq_nonneg _
    nlinarith

/-- Uniqueness of the User Equilibrium arc flow `paradoxBaseFlow = (4, 103, 17)` under
`paradoxBaseDemand = (1, 100, 20)`. -/
theorem paradox_base_unique {f' : Arc paradoxGraph → ℝ}
    {x' : ↥paradoxOrigins → Arc paradoxGraph → ℝ}
    (hue : IsUserEquilibrium paradoxNetwork paradoxBaseDemand f' x') :
    f' = paradoxBaseFlow := by
  have hle1 := paradox_base_isUserEquilibrium.le_objective hue.feasible
  have hle2 := hue.le_objective paradox_base_isUserEquilibrium.feasible
  obtain ⟨h1, h2⟩ := paradox_feasible_relations hue.feasible
  have hd1 : paradoxBaseDemand paradoxComm01 = 1 := by simp [paradoxBaseDemand]
  have hd2 : paradoxBaseDemand paradoxComm12 = 100 := by simp [paradoxBaseDemand]
  have hd3 : paradoxBaseDemand paradoxComm02 = 20 := by simp [paradoxBaseDemand]
  rw [hd1, hd3] at h1
  rw [hd1, hd2] at h2
  rw [paradoxNetwork_ueObjective_eq, paradoxNetwork_ueObjective_eq] at hle1 hle2
  have hb01 : paradoxBaseFlow paradoxArc01 = 4 := by simp [paradoxBaseFlow]
  have hb12 : paradoxBaseFlow paradoxArc12 = 103 := by simp [paradoxBaseFlow]
  have hb02 : paradoxBaseFlow paradoxArc02 = 17 := by simp [paradoxBaseFlow]
  rw [hb01, hb12, hb02] at hle1 hle2
  have hsq0 : (f' paradoxArc01 - 4) ^ 2 = 0 := by nlinarith [sq_nonneg (f' paradoxArc01 - 4)]
  have hf01 : f' paradoxArc01 = 4 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  ext a
  rcases paradoxArc_cases a with rfl | rfl | rfl
  · rw [hf01, hb01]
  · rw [hb12]; linarith
  · rw [hb02]; linarith

/-- Increased-demand flow `(f', x') = ((6, 102, 18), x')` is a User Equilibrium for
`paradoxHighDemand = (4, 100, 20)` (`modeling-details.tex:238-242`). -/
theorem paradox_high_isUserEquilibrium :
    IsUserEquilibrium paradoxNetwork paradoxHighDemand paradoxHighFlow paradoxHighComFlow := by
  rw [isUserEquilibrium_iff (N := paradoxNetwork)]
  refine ⟨paradox_check_feasible ?_ ?_ ?_ ?_, fun f' x' hf' ↦ ?_⟩
  · intro a
    rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxHighFlow]
  · intro s a
    rcases paradoxOrig_cases s with rfl | rfl <;> rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxHighComFlow]
  · intro a
    rcases paradoxArc_cases a with rfl | rfl | rfl <;>
      simp [paradoxHighFlow, paradoxHighComFlow]; norm_num
  · intro s v
    rcases paradoxOrig_cases s with rfl | rfl <;> fin_cases v <;>
      simp only [outFlow_def, inFlow_def, sum_paradoxArcs, netDemand_def, sum_paradoxComms] <;>
      simp [paradoxHighComFlow, paradoxHighDemand] <;> norm_num
  · obtain ⟨h1, h2⟩ := paradox_feasible_relations hf'
    have hd1 : paradoxHighDemand paradoxComm01 = 4 := by simp [paradoxHighDemand]
    have hd2 : paradoxHighDemand paradoxComm12 = 100 := by simp [paradoxHighDemand]
    have hd3 : paradoxHighDemand paradoxComm02 = 20 := by simp [paradoxHighDemand]
    rw [hd1, hd3] at h1
    rw [hd1, hd2] at h2
    rw [paradoxNetwork_ueObjective_eq, paradoxNetwork_ueObjective_eq]
    have hh01 : paradoxHighFlow paradoxArc01 = 6 := by simp [paradoxHighFlow]
    have hh12 : paradoxHighFlow paradoxArc12 = 102 := by simp [paradoxHighFlow]
    have hh02 : paradoxHighFlow paradoxArc02 = 18 := by simp [paradoxHighFlow]
    rw [hh01, hh12, hh02]
    have hsq : 0 ≤ (f' paradoxArc01 - 6) ^ 2 := sq_nonneg _
    nlinarith

/-- Uniqueness of the User Equilibrium arc flow `paradoxHighFlow = (6, 102, 18)` under
`paradoxHighDemand = (4, 100, 20)`. -/
theorem paradox_high_unique {f' : Arc paradoxGraph → ℝ}
    {x' : ↥paradoxOrigins → Arc paradoxGraph → ℝ}
    (hue : IsUserEquilibrium paradoxNetwork paradoxHighDemand f' x') :
    f' = paradoxHighFlow := by
  have hle1 := paradox_high_isUserEquilibrium.le_objective hue.feasible
  have hle2 := hue.le_objective paradox_high_isUserEquilibrium.feasible
  obtain ⟨h1, h2⟩ := paradox_feasible_relations hue.feasible
  have hd1 : paradoxHighDemand paradoxComm01 = 4 := by simp [paradoxHighDemand]
  have hd2 : paradoxHighDemand paradoxComm12 = 100 := by simp [paradoxHighDemand]
  have hd3 : paradoxHighDemand paradoxComm02 = 20 := by simp [paradoxHighDemand]
  rw [hd1, hd3] at h1
  rw [hd1, hd2] at h2
  rw [paradoxNetwork_ueObjective_eq, paradoxNetwork_ueObjective_eq] at hle1 hle2
  have hh01 : paradoxHighFlow paradoxArc01 = 6 := by simp [paradoxHighFlow]
  have hh12 : paradoxHighFlow paradoxArc12 = 102 := by simp [paradoxHighFlow]
  have hh02 : paradoxHighFlow paradoxArc02 = 18 := by simp [paradoxHighFlow]
  rw [hh01, hh12, hh02] at hle1 hle2
  have hsq0 : (f' paradoxArc01 - 6) ^ 2 = 0 := by nlinarith [sq_nonneg (f' paradoxArc01 - 6)]
  have hf01 : f' paradoxArc01 = 6 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  ext a
  rcases paradoxArc_cases a with rfl | rfl | rfl
  · rw [hf01, hh01]
  · rw [hh12]; linarith
  · rw [hh02]; linarith

/-- **Example `ex:paradox` (`modeling-details.tex:221-246`)**: increasing commodity `(1, 2)` demand
from `1` to `4` strictly decreases the User Equilibrium maximum-utilization congestion from `103`
to `102`. -/
theorem ex_paradox_latency_decreases :
    paradoxBaseDemand ∈ paradoxNetwork.uncertainty ∧
      paradoxHighDemand ∈ paradoxNetwork.uncertainty ∧
      (∀ k, paradoxBaseDemand k ≤ paradoxHighDemand k) ∧
      paradoxBaseDemand paradoxComm01 < paradoxHighDemand paradoxComm01 ∧
      paradoxNetwork.latency paradoxBaseFlow = 103 ∧
      paradoxNetwork.latency paradoxHighFlow = 102 ∧
      paradoxNetwork.latency paradoxHighFlow < paradoxNetwork.latency paradoxBaseFlow := by
  have hbase_mem : paradoxBaseDemand ∈ paradoxNetwork.uncertainty := by
    simp only [Set.mem_ofPred_eq, paradoxBaseDemand]
    norm_num
  have hhigh_mem : paradoxHighDemand ∈ paradoxNetwork.uncertainty := by
    simp only [Set.mem_ofPred_eq, paradoxHighDemand]
    norm_num
  have hle : ∀ k, paradoxBaseDemand k ≤ paradoxHighDemand k := fun k ↦ by
    rcases paradoxComm_cases k with rfl | rfl | rfl <;>
      simp [paradoxBaseDemand, paradoxHighDemand]
  have hlt : paradoxBaseDemand paradoxComm01 < paradoxHighDemand paradoxComm01 := by
    simp [paradoxBaseDemand, paradoxHighDemand]
  have hL_base : paradoxNetwork.latency paradoxBaseFlow = 103 := by
    change maxRatioLatency (fun _ ↦ 1) paradoxBaseFlow = 103
    refine le_antisymm (maxRatioLatency_le fun a ↦ ?_) ?_
    · rcases paradoxArc_cases a with rfl | rfl | rfl <;>
        simp [paradoxBaseFlow] <;> norm_num
    · have h12 := le_maxRatioLatency (fun _ ↦ 1) paradoxBaseFlow paradoxArc12
      simp only [paradoxBaseFlow, div_one] at h12
      norm_num at h12
      exact h12
  have hL_high : paradoxNetwork.latency paradoxHighFlow = 102 := by
    change maxRatioLatency (fun _ ↦ 1) paradoxHighFlow = 102
    refine le_antisymm (maxRatioLatency_le fun a ↦ ?_) ?_
    · rcases paradoxArc_cases a with rfl | rfl | rfl <;>
        simp [paradoxHighFlow] <;> norm_num
    · have h12 := le_maxRatioLatency (fun _ ↦ 1) paradoxHighFlow paradoxArc12
      simp only [paradoxHighFlow, div_one] at h12
      norm_num at h12
      exact h12
  exact ⟨hbase_mem, hhigh_mem, hle, hlt, hL_base, hL_high, by linarith⟩

end ParadoxExample

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Directed graph on 4 vertices (`0, 1, 2, 3`) with triangle block `{0, 1, 2}` (arcs `(0, 1)`,
`(1, 2)`, `(0, 2)`) joined at cut vertex `2` to bridge block `{2, 3}` (arc `(2, 3)`). -/
abbrev witnessGraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

/-- Local decidable adjacency instance for `witnessGraph`. -/
local instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)))

/-- Arc `(0, 1)` of `witnessGraph`. -/
abbrev witnessArc01 : Arc witnessGraph := ⟨(0, 1), by decide⟩

/-- Arc `(1, 2)` of `witnessGraph`. -/
abbrev witnessArc12 : Arc witnessGraph := ⟨(1, 2), by decide⟩

/-- Arc `(0, 2)` of `witnessGraph`. -/
abbrev witnessArc02 : Arc witnessGraph := ⟨(0, 2), by decide⟩

/-- Bridge arc `(2, 3)` of `witnessGraph`. -/
abbrev witnessArc23 : Arc witnessGraph := ⟨(2, 3), by decide⟩

/-- Local nonempty arc instance for `witnessGraph`. -/
local instance instNonemptyWitnessArc : Nonempty (Arc witnessGraph) := ⟨witnessArc01⟩

/-- Commodity set `{(0, 2), (0, 3), (1, 2)}` of `witnessNetwork` across two origins `{0, 1}`. -/
abbrev witnessCommodities : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 2)}

/-- Commodity `(0, 2)` in `witnessCommodities`. -/
abbrev witnessComm02 : ↥witnessCommodities := ⟨(0, 2), by decide⟩

/-- Commodity `(0, 3)` in `witnessCommodities`. -/
abbrev witnessComm03 : ↥witnessCommodities := ⟨(0, 3), by decide⟩

/-- Commodity `(1, 2)` in `witnessCommodities`. -/
abbrev witnessComm12 : ↥witnessCommodities := ⟨(1, 2), by decide⟩

private lemma sum_witnessArcs {M : Type*} [AddCommMonoid M] (g : Arc witnessGraph → M) :
    ∑ a : Arc witnessGraph, g a =
      g witnessArc01 + g witnessArc12 + g witnessArc02 + g witnessArc23 := by
  have huniv : (Finset.univ : Finset (Arc witnessGraph)) =
      {witnessArc01, witnessArc12, witnessArc02, witnessArc23} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases a with ⟨⟨i, j⟩, hadj⟩
    fin_cases i <;> fin_cases j <;> simp at hadj <;>
      simp [witnessArc01, witnessArc12, witnessArc02, witnessArc23]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc]

private lemma sum_witnessComms {M : Type*} [AddCommMonoid M] (g : ↥witnessCommodities → M) :
    ∑ k : ↥witnessCommodities, g k = g witnessComm02 + g witnessComm03 + g witnessComm12 := by
  have huniv : (Finset.univ : Finset ↥witnessCommodities) =
      {witnessComm02, witnessComm03, witnessComm12} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases k with ⟨⟨i, j⟩, hk⟩
    fin_cases i <;> fin_cases j <;> simp at hk <;>
      simp [witnessComm02, witnessComm03, witnessComm12]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

private lemma sum_witnessOrigs {M : Type*} [AddCommMonoid M]
    (g : ↥({0, 1} : Finset (Fin 4)) → M) :
    ∑ s : ↥({0, 1} : Finset (Fin 4)), g s = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset ↥({0, 1} : Finset (Fin 4))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases s with ⟨v, hv⟩
    fin_cases v <;> simp at hv <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Nominal demand vector `(2, 2, 2)` for `witnessCommodities`. -/
def witnessNominalDemand : ↥witnessCommodities → ℝ := fun _ ↦ 2

/-- Deviation vector `(1, 1, 1)` for `witnessCommodities`. -/
def witnessDeviation : ↥witnessCommodities → ℝ := fun _ ↦ 1

/-- Non-degenerate 4-vertex, 2-block, 2-origin, 3-commodity traffic network with degree-4 BPR
travel costs (`α = 0.15`), budgeted uncertainty (`Γ = 2`), and maximum utilization latency. -/
noncomputable abbrev witnessNetwork : TrafficNetwork (Fin 4) where
  graph := witnessGraph
  origins := {0, 1}
  destinations := {2, 3}
  commodities := witnessCommodities
  commodities_subset := by decide
  uncertainty := budgetedUncertainty witnessNominalDemand witnessDeviation 2
  latency := maxRatioLatency (fun _ ↦ 2)
  cost _ z := bprNatFun 1 (3 / 20) 2 4 z

/-- Local decidable adjacency instance for `witnessNetwork.graph`. -/
local instance instDecidableRelWitnessNetworkAdj : DecidableRel witnessNetwork.graph.Adj :=
  instDecidableRelWitnessGraphAdj

/-- `witnessNetwork` satisfies all four standing assumptions (`as:graph`, `as:uncertainty-set`,
`as:latency-fun`, `as:cont-cost`). -/
theorem witness_standing_assumptions :
    IsCommodityConnected witnessNetwork ∧
      HasUncertaintyAssumptions witnessNetwork ∧
      HasContinuousLatency witnessNetwork ∧
      HasRegularCosts witnessNetwork := by
  have hu : ∀ _ : Arc witnessGraph, 0 < (2 : ℝ) := fun _ ↦ by norm_num
  have hc : ∀ _ : Arc witnessGraph, 0 < (1 : ℝ) := fun _ ↦ by norm_num
  have hconn : IsCommodityConnected witnessNetwork := by
    rw [isCommodityConnected_iff]
    intro k hk
    simp only [witnessCommodities, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ReflTransGen.single (by decide)
    · exact (ReflTransGen.single (by decide : witnessGraph.Adj 0 2)).trans
        (ReflTransGen.single (by decide : witnessGraph.Adj 2 3))
    · exact ReflTransGen.single (by decide)
  have hunc := hasUncertaintyAssumptions_budgetedUncertainty witnessNetwork
    (dBar := witnessNominalDemand) (δ := witnessDeviation) (Γ := 2)
    (by norm_num) (fun _ ↦ by simp [witnessDeviation])
    (fun _ ↦ by simp [witnessDeviation, witnessNominalDemand]) rfl
  have hlat := hasContinuousLatency_maxRatioLatency witnessNetwork hu rfl
  have hreg := hasRegularCosts_bprNatFun witnessNetwork hc (by norm_num) hu rfl
  exact ⟨hconn, hunc, hlat, hreg⟩

private lemma witness_undir_adj (u v : Fin 4) :
    (underlyingSimpleGraph witnessGraph).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rw [underlyingSimpleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

private lemma witness_walk_visits_two {u v : Fin 4}
    (p : (underlyingSimpleGraph witnessGraph).Walk u v) (hu : u ≠ 3) (hv : v = 3) :
    (2 : Fin 4) ∈ p.support := by
  induction p with
  | nil => exact False.elim (hu hv)
  | @cons a b c hadj q ih =>
    by_cases hb3 : b = 3
    · have ha2 : a = 2 := by
        rw [witness_undir_adj] at hadj
        fin_cases a <;> fin_cases b <;> simp_all
      subst ha2
      exact SimpleGraph.Walk.start_mem_support _
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih hb3 hv)

private lemma witness_walk_mem_edges_23 {u v : Fin 4}
    (p : (underlyingSimpleGraph witnessGraph).Walk u v) (hu : u ≠ 3) (hv : v = 3) :
    s(2, 3) ∈ p.edges := by
  induction p with
  | nil => exact False.elim (hu hv)
  | @cons a b c hadj q ih =>
    by_cases hb3 : b = 3
    · have ha2 : a = 2 := by
        rw [witness_undir_adj] at hadj
        fin_cases a <;> fin_cases b <;> simp_all
      subst ha2 hb3
      simp
    · rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_of_mem _ (ih hb3 hv)

/-- In `underlyingSimpleGraph witnessGraph`, `{0, 1, 2}` is a nontrivial `2`-connected block,
`{2, 3}` is a trivial bridge block, and vertex `2` is an articulation node separating them. -/
theorem witness_blocks_and_cutVertex :
    let H := underlyingSimpleGraph witnessGraph
    IsNontrivialBlock H ({0, 1, 2} : Set (Fin 4)) ∧
      IsTrivialBlock H ({2, 3} : Set (Fin 4)) ∧
      IsArticulationNode H 2 := by
  intro H
  have hadj23 : H.Adj 2 3 := (witness_undir_adj 2 3).mpr (by decide)
  have hbridge23 : H.IsBridge s(2, 3) := by
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    exact witness_walk_mem_edges_23 p (show (2 : Fin 4) ≠ 3 by decide) rfl
  have hB2 : IsTrivialBlock H ({2, 3} : Set (Fin 4)) :=
    isTrivialBlock_iff_exists_isBridge.mpr ⟨2, 3, hadj23, hbridge23, rfl⟩
  have hB1_block : H.IsBlock ({0, 1, 2} : Set (Fin 4)) := by
    rw [SimpleGraph.isBlock_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨0, by simp⟩, fun v ↦ ?_⟩
      rcases v with ⟨v, hv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact (SimpleGraph.induce_adj.mpr ((witness_undir_adj 0 1).mpr (by decide))).reachable
      · exact (SimpleGraph.induce_adj.mpr ((witness_undir_adj 0 2).mpr (by decide))).reachable
    · intro v
      refine SimpleGraph.not_isCutVertex_induce_of_exists_walk
        (fun x hx a ha b hb hax hbx ↦ ?_) v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ha hb
      by_cases hab_eq : a = b
      · subst hab_eq
        exact ⟨SimpleGraph.Walk.nil, fun y hy ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          subst hy; exact ⟨ha, hax⟩⟩
      · have hab : H.Adj a b := by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first
            | exact False.elim (hab_eq rfl)
            | exact (witness_undir_adj _ _).mpr (by decide)
        refine ⟨hab.toWalk, fun y hy ↦ ?_⟩
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨ha, hax⟩
        · exact ⟨hb, hbx⟩
    · intro C hconn hnocut hsub
      apply Set.Subset.antisymm hsub
      intro x hx
      by_contra hxB
      have hx3 : x = 3 := by
        fin_cases x <;> simp_all
      subst hx3
      have h02_ne : (⟨0, hsub (by simp)⟩ : C) ≠ ⟨2, hsub (by simp)⟩ :=
        ne_of_apply_ne Subtype.val (show (0 : Fin 4) ≠ 2 by decide)
      have h32_ne : (⟨3, hx⟩ : C) ≠ ⟨2, hsub (by simp)⟩ :=
        ne_of_apply_ne Subtype.val (show (3 : Fin 4) ≠ 2 by decide)
      have hcut2 : (H.induce C).IsCutVertex ⟨2, hsub (by simp)⟩ := by
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
        refine ⟨⟨0, hsub (by simp)⟩, ⟨3, hx⟩, h02_ne, h32_ne,
          hconn.preconnected _ _, fun q ↦ ?_⟩
        have h2q := witness_walk_visits_two (q.map (SimpleGraph.Embedding.induce C).toHom)
          (show (0 : Fin 4) ≠ 3 by decide) rfl
        rw [SimpleGraph.Walk.support_map, List.mem_map] at h2q
        obtain ⟨z, hz, hz2⟩ := h2q
        exact (Subtype.ext hz2 : z = ⟨2, hsub (by simp)⟩) ▸ hz
      exact hnocut ⟨2, hsub (by simp)⟩ hcut2
  have hB1 : IsNontrivialBlock H ({0, 1, 2} : Set (Fin 4)) := by
    rw [isNontrivialBlock_iff]
    refine ⟨hB1_block, ?_⟩
    have hcard : ({0, 1, 2} : Set (Fin 4)).encard = 3 :=
      Set.encard_eq_three.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
    rw [hcard]
  have hcut : IsArticulationNode H 2 :=
    isArticulationNode_of_mem_inter_blocks hB1_block (isTrivialBlock_iff.mp hB2).1
      (fun h ↦ by
        have h0 : (0 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) := by simp
        rw [h] at h0
        simp at h0)
      (by simp) (by simp)
  exact ⟨hB1, hB2, hcut⟩

/-- **Joint intended-domain non-vacuity witness**: instantiates `thm:existence-of-sols`
(`exists_isUpperOptimal_ue` and `exists_isUpperOptimal_so`), the Big-$M$ MINLP reformulation
equivalences (`isUpperOptimal_ue_iff_exists_isUeMinlpOptimal` and
`isUpperOptimal_so_iff_exists_isSoMinlpOptimal`), and block-cut tightened flow bounds
(`prop:tightened-flow-bounds`: for every UE or SO solution `(f, x)` at `d ∈ 𝒰`, the origin-`1`
flow on bridge arc `(2, 3)` vanishes identically `x^1_{(2,3)} = 0` and `f_{(2,3)} ≤ d_{(0,3)}`). -/
theorem witness_tightened_bounds_and_existence :
    (∃ dUE fUE, IsUpperOptimal witnessNetwork (ueFlowSet witnessNetwork) dUE fUE ∧
      ∃ x τ y, IsUeMinlpOptimal witnessNetwork (ueBigM witnessNetwork)
        (comFlowBound witnessNetwork) dUE fUE x τ y) ∧
    (∃ dSO fSO, IsUpperOptimal witnessNetwork (soFlowSet witnessNetwork) dSO fSO ∧
      ∃ x τ y, IsSoMinlpOptimal witnessNetwork (soBigM witnessNetwork)
        (comFlowBound witnessNetwork) dSO fSO x τ y) ∧
    (∀ {d f x}, d ∈ witnessNetwork.uncertainty →
      (IsUserEquilibrium witnessNetwork d f x ∨ IsSystemOptimum witnessNetwork d f x) →
      x ⟨1, by decide⟩ witnessArc23 = 0 ∧ f witnessArc23 ≤ d witnessComm03) := by
  obtain ⟨hconn, hunc, hlat, hreg⟩ := witness_standing_assumptions
  obtain ⟨dUE, fUE, hoptUE⟩ := exists_isUpperOptimal_ue hconn hunc hlat hreg
  obtain ⟨xUE, τUE, yUE, hminlpUE⟩ :=
    (isUpperOptimal_ue_iff_exists_isUeMinlpOptimal hunc hreg
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).mp hoptUE
  obtain ⟨dSO, fSO, hoptSO⟩ := exists_isUpperOptimal_so hconn hunc hlat hreg
  obtain ⟨xSO, τSO, ySO, hminlpSO⟩ :=
    (isUpperOptimal_so_iff_exists_isSoMinlpOptimal hunc hreg
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).mp hoptSO
  refine ⟨⟨dUE, fUE, hoptUE, xUE, τUE, yUE, hminlpUE⟩,
    ⟨dSO, fSO, hoptSO, xSO, τSO, ySO, hminlpSO⟩, fun {d f x} hd heq ↦ ?_⟩
  have hfeas : IsFeasibleFlow witnessNetwork d f x :=
    heq.elim IsUserEquilibrium.feasible IsSystemOptimum.feasible
  have hacyc1 : (toAssignment witnessGraph (x ⟨1, by decide⟩)).IsAcyclic :=
    heq.elim (fun h ↦ isAcyclic_of_isUserEquilibrium hreg h _)
      (fun h ↦ isAcyclic_of_isSystemOptimum hreg h _)
  have hx1_23 : x ⟨1, by decide⟩ witnessArc23 = 0 := by
    by_contra hne
    have hpos : 0 < x ⟨1, by decide⟩ witnessArc23 :=
      lt_of_le_of_ne (hfeas.comFlow_nonneg _ _) (Ne.symm hne)
    obtain ⟨k, p, hks, _, hp, ha_mem⟩ :=
      exists_commodity_isPath_of_pos_of_isAcyclic hfeas (hunc.nonneg hd) hacyc1 hpos
    have hk_eq : k = witnessComm12 := by
      apply Subtype.ext
      rcases k with ⟨⟨u, v⟩, hk⟩
      simp only [witnessCommodities, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hks ⊢
    subst hk_eq
    have hB1 : witnessGraph.toSimpleGraphInclusive.IsBlock ({0, 1, 2} : Set (Fin 4)) :=
      (isNontrivialBlock_iff.mp witness_blocks_and_cutVertex.1).1
    have hsub := partitions_paths_isPath hB1 (by simp) (by simp) hp
    have h3 : (3 : Fin 4) ∈ p.vertices := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun e ↦ e.2.1) ha_mem)
    have h3B := hsub 3 h3
    simp at h3B
  have hcons03 := hfeas.flow_conservation ⟨0, by decide⟩ 3
  have hcons13 := hfeas.flow_conservation ⟨1, by decide⟩ 3
  simp only [outFlow_def, inFlow_def, sum_witnessArcs, netDemand_def, sum_witnessComms]
    at hcons03 hcons13
  norm_num at hcons03 hcons13
  have hf_sum : f witnessArc23 =
      x ⟨0, by decide⟩ witnessArc23 + x ⟨1, by decide⟩ witnessArc23 := by
    have hs := hfeas.flow_eq_sum witnessArc23
    simpa only [sum_witnessOrigs] using hs
  refine ⟨hx1_23, ?_⟩
  linarith

end JointWitness

end Papers.arxiv_2608_18708
