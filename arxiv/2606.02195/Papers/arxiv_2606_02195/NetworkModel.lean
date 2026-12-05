module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Buchholz, Stephanie Riedmüller,
   Matthew Passage, Janina Zittel, "Benchmarking Realistic Synthetic Instances Against a
   Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin",
   arXiv:2606.02195, https://arxiv.org/abs/2606.02195. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Energy Network Model, Base Instance, Greedy Fuel Assignment, and Benchmarks

This module formalizes the directed-graph multi-energy network model, the concrete
two-production-site illustrative network, the greedy fuel-market assignment step, and the
benchmark instance configurations from Buchholz, Riedmüller, Passage, and Zittel
(`arXiv:2606.02195`).

1. **Multi-energy network carrier (`NodeRole`, `Resource`, `EnergyNetwork`)**:
   five functional node roles (`converter`, `storage`, `market`, `demand`, `balance`), five
   resource types (`fuel`, `heat`, `power`, `steam`, `emission`), and `EnergyNetwork V` coupling a
   Mathlib `Digraph V` with node roles and `Option Resource` arc labels, together with role and
   resource partition cardinality identities.
2. **Concrete two-production-site base instance (`ModelBaseVertex`, `modelBaseNetwork`)**:
   the 24-vertex, 36-arc network (with five bidirectional edges and omitting commented edges), site
   assignment `modelBaseSite`, exact role and resource-arc counts, nonemptiness of all five node
   roles, looplessness, and explicit `TauCeti.ArrowWalk` and `Relation.ReflTransGen` reachability
   witnesses.
3. **Greedy fuel-market assignment (`fuelWeight`, `fuelTargetBudget`, `fuelDeficit`,
   `greedyAssignTwo`)**:
   strictly decreasing fuel weights `w_i = m - i`, closed-form weight sums `m * (m + 1) / 2`,
   weight-proportional edge budgets and deficits, sum-of-deficit identities, pigeonhole negative
   deficit existence when assigned edges fall below `2 * |C|`, and step/iterated greedy updates.
4. **Benchmark configurations (`BenchmarkConfig`, `BenchmarkGroup`, `ucInstanceConfig`)**:
   structural parameters for the real-world reference (`B--VG2`) and the 100 synthetic instances
   (`uc_000`..`uc_099`), 4-hour temporal horizon counts `21900 = 10 * 365 * 6` and
   `54750 = 25 * 365 * 6`, storage splits, and positive fuel-weight sums for `2, 4, 6` fuel
   markets.

## Main declarations

- `NodeRole`, `Resource`, `EnergyNetwork`, `EnergyNetwork.ofArcResource`,
  `EnergyNetwork.roleNodes`, `EnergyNetwork.rolePartition_card_sum`,
  `EnergyNetwork.resourceArcs`, `EnergyNetwork.sum_card_resourceArcs_eq_arcCount`
- `ModelBaseVertex`, `modelBaseRole`, `modelBaseSite`, `modelBaseArcResource`,
  `modelBaseNetwork`, `modelBase_arcCount`, `modelBase_roleNodes_nonempty`,
  `fuelGasToDemand1Walk`, `pump3ToDemand2Walk`, `fuelGasToDemand2Walk`,
  `fuelGasToEmissionWalk`, `hbal3ToStorageWalk`, `storageToHbal3Walk`
- `fuelWeight`, `sum_fuelWeight_eq`, `fuelTargetBudget`, `sum_fuelTargetBudget_eq`,
  `fuelDeficit`, `sum_fuelDeficit_eq`, `exists_fuelDeficit_neg_of_sum_deg_lt`,
  `assignPairDeg`, `greedyAssignTwo`, `greedyAssignTwo_sum_deg`,
  `greedyAssignTwo_sum_deficit`, `greedyAssignSequence`
- `BenchmarkConfig`, `BenchmarkGroup`, `benchmarkConfig`, `ucInstanceConfig`,
  `timeSteps_10yr`, `timeSteps_25yr`, `benchmarkConfig_fuelMarkets_valid`

## Source correspondence

- `main.tex`:
  - Section 2: `NodeRole`, `Resource`, `EnergyNetwork`.
  - Section 3.2: pump classification as electric heat-transport converters.
  - Section 3.3, Step 5: `fuelWeight`, `fuelTargetBudget`, `fuelDeficit`,
    `greedyAssignTwo`, `greedyAssignSequence`.
  - Section 5.1 & Table `tab:instance_characteristics`: `BenchmarkConfig`, `BenchmarkGroup`,
    `benchmarkConfig`, `ucInstanceConfig`, `timeSteps_10yr`, `timeSteps_25yr`.
- `figures/model_base.tex`:
  - `ModelBaseVertex`, `modelBaseRole`, `modelBaseSite`, `modelBaseArcResource`,
    `modelBaseNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2606_02195

/-! ### Section 1: Multi-Energy Network Structure -/

/-- Functional roles fulfilled by asset vertices in a multi-energy network. -/
inductive NodeRole where
  /-- Conversion unit (e.g., heating plant, CHP, power-to-heat, or electric transport pump). -/
  | converter
  /-- Thermal or resource storage unit. -/
  | storage
  /-- Import or export market node (fuels, electricity, or emission certificates). -/
  | market
  /-- Sink node specifying resource demand. -/
  | demand
  /-- Balance node collecting and distributing resource flows. -/
  | balance
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `NodeRole` and `Fin 5`. -/
def nodeRoleEquivFin : NodeRole ≃ Fin 5 where
  toFun
    | .converter => 0 | .storage => 1 | .market => 2 | .demand => 3 | .balance => 4
  invFun
    | ⟨0, _⟩ => .converter | ⟨1, _⟩ => .storage | ⟨2, _⟩ => .market
    | ⟨3, _⟩ => .demand | ⟨4, _⟩ => .balance
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype NodeRole := Fintype.ofEquiv (Fin 5) nodeRoleEquivFin.symm

/-- There are exactly five functional node roles. -/
theorem card_nodeRole : Fintype.card NodeRole = 5 :=
  (Fintype.card_congr nodeRoleEquivFin).trans (Fintype.card_fin 5)

/-- Resource types flowing along directed arcs of a multi-energy network. -/
inductive Resource where
  /-- Chemical fuel (e.g., natural gas, synthetic gas, biomethane, biomass). -/
  | fuel
  /-- Thermal district heating energy. -/
  | heat
  /-- Electrical power. -/
  | power
  /-- Steam. -/
  | steam
  /-- Greenhouse gas emissions / CO₂ certificates. -/
  | emission
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `Resource` and `Fin 5`. -/
def resourceEquivFin : Resource ≃ Fin 5 where
  toFun
    | .fuel => 0 | .heat => 1 | .power => 2 | .steam => 3 | .emission => 4
  invFun
    | ⟨0, _⟩ => .fuel | ⟨1, _⟩ => .heat | ⟨2, _⟩ => .power
    | ⟨3, _⟩ => .steam | ⟨4, _⟩ => .emission
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Resource := Fintype.ofEquiv (Fin 5) resourceEquivFin.symm

/-- There are exactly five resource types. -/
theorem card_resource : Fintype.card Resource = 5 :=
  (Fintype.card_congr resourceEquivFin).trans (Fintype.card_fin 5)

/-- A directed multi-energy network `G = (V, A)` equipped with node functional roles and resource
labels on every directed arc. -/
@[ext]
structure EnergyNetwork (V : Type*) where
  /-- Underlying directed graph `G = (V, A)`. -/
  graph : Digraph V
  /-- Functional role of each asset vertex. -/
  role : V → NodeRole
  /-- Resource transported along each directed pair, or `none` if no arc is present. -/
  arcResource : V → V → Option Resource
  /-- Adjacency in `graph` coincides with presence of a resource label. -/
  adj_iff_arcResource : ∀ u v : V, graph.Adj u v ↔ (arcResource u v).isSome

namespace EnergyNetwork

/-- Construct an `EnergyNetwork V` directly from a role assignment and an `Option Resource` arc
map. -/
def ofArcResource {V : Type*} (role : V → NodeRole)
    (arcResource : V → V → Option Resource) : EnergyNetwork V where
  graph := ⟨fun u v ↦ (arcResource u v).isSome⟩
  role := role
  arcResource := arcResource
  adj_iff_arcResource _ _ := Iff.rfl

/-- Definitional characterization of adjacency in `EnergyNetwork.ofArcResource`. -/
@[simp, grind =]
theorem ofArcResource_adj {V : Type*} (role : V → NodeRole)
    (arcResource : V → V → Option Resource) (u v : V) :
    (ofArcResource role arcResource).graph.Adj u v ↔ (arcResource u v).isSome :=
  Iff.rfl

/-- A pair labeled by `some res` is an arc of `N.graph`. -/
theorem adj_of_arcResource_eq_some {V : Type*} (N : EnergyNetwork V) {u v : V}
    {res : Resource} (h : N.arcResource u v = some res) : N.graph.Adj u v :=
  (N.adj_iff_arcResource u v).mpr (by simp [h])

/-- A pair `(u, v)` carries `none` if and only if it is not an arc of `N.graph`. -/
theorem arcResource_eq_none_iff_not_adj {V : Type*} (N : EnergyNetwork V) (u v : V) :
    N.arcResource u v = none ↔ ¬ N.graph.Adj u v := by
  cases h : N.arcResource u v <;> simp [N.adj_iff_arcResource, h]

section FinitePartition

variable {V : Type*} [Fintype V] (N : EnergyNetwork V)

/-- The `Finset` of vertices in `N` having functional role `r`. -/
def roleNodes (r : NodeRole) : Finset V :=
  Finset.univ.filter fun v ↦ N.role v = r

/-- Definitional unfolding of `EnergyNetwork.roleNodes`. -/
lemma roleNodes_def (r : NodeRole) :
    N.roleNodes r = Finset.univ.filter fun v ↦ N.role v = r := rfl

/-- Membership characterization for `EnergyNetwork.roleNodes`. -/
@[simp, grind =]
theorem mem_roleNodes_iff {r : NodeRole} {v : V} : v ∈ N.roleNodes r ↔ N.role v = r := by
  simp [roleNodes]

/-- Distinct node roles determine disjoint vertex sets. -/
theorem disjoint_roleNodes {r₁ r₂ : NodeRole} (h : r₁ ≠ r₂) :
    Disjoint (N.roleNodes r₁) (N.roleNodes r₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact h (((N.mem_roleNodes_iff).mp hv₁).symm.trans ((N.mem_roleNodes_iff).mp hv₂))

/-- The role sets form a pairwise disjoint family over all `NodeRole` values. -/
theorem pairwiseDisjoint_roleNodes :
    (Set.univ : Set NodeRole).PairwiseDisjoint N.roleNodes := fun _ _ _ _ h ↦
  N.disjoint_roleNodes h

/-- The union of `N.roleNodes r` over all `r : NodeRole` is `Finset.univ`. -/
theorem biUnion_roleNodes_eq_univ [DecidableEq V] :
    (Finset.univ : Finset NodeRole).biUnion N.roleNodes = Finset.univ := by
  ext v; simp

/-- The cardinalities of the five role sets sum to `Fintype.card V`. -/
theorem rolePartition_card_sum :
    ∑ r : NodeRole, (N.roleNodes r).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun r₁ _ r₂ _ h ↦ N.disjoint_roleNodes h),
    N.biUnion_roleNodes_eq_univ, Finset.card_univ]

/-- The `Finset` of directed arcs carrying resource `res`. -/
def resourceArcs (res : Resource) : Finset (V × V) :=
  Finset.univ.filter fun p ↦ N.arcResource p.1 p.2 = some res

/-- Definitional unfolding of `EnergyNetwork.resourceArcs`. -/
lemma resourceArcs_def (res : Resource) :
    N.resourceArcs res = Finset.univ.filter fun p ↦ N.arcResource p.1 p.2 = some res := rfl

/-- Membership characterization for `EnergyNetwork.resourceArcs`. -/
@[simp, grind =]
theorem mem_resourceArcs_iff {res : Resource} {p : V × V} :
    p ∈ N.resourceArcs res ↔ N.arcResource p.1 p.2 = some res := by
  simp [resourceArcs]

/-- Distinct resources have disjoint arc sets. -/
theorem disjoint_resourceArcs {res₁ res₂ : Resource} (h : res₁ ≠ res₂) :
    Disjoint (N.resourceArcs res₁) (N.resourceArcs res₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have heq : (some res₁ : Option Resource) = some res₂ :=
    ((N.mem_resourceArcs_iff).mp hp₁).symm.trans ((N.mem_resourceArcs_iff).mp hp₂)
  exact h (Option.some.inj heq)

/-- The count of `res`-labeled arcs decomposes as the row sum over source vertices. -/
theorem card_resourceArcs_eq_sum (res : Resource) :
    (N.resourceArcs res).card =
      ∑ u : V, #{v : V | N.arcResource u v = some res} := by
  classical
  rw [resourceArcs, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2))
    (fun p hp ↦ ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)

/-- Summing resource-arc counts across all five resources recovers `N.graph.arcCount`. -/
theorem sum_card_resourceArcs_eq_arcCount :
    ∑ res : Resource, (N.resourceArcs res).card = N.graph.arcCount := by
  classical
  let _ : DecidableRel N.graph.Adj :=
    fun u v ↦ decidable_of_iff (N.arcResource u v).isSome (N.adj_iff_arcResource u v).symm
  rw [Digraph.arcCount_eq_card_filter,
    ← Finset.card_biUnion (fun r₁ _ r₂ _ h ↦ N.disjoint_resourceArcs h)]
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_resourceArcs_iff,
    Finset.mem_filter, N.adj_iff_arcResource]
  cases h : N.arcResource p.1 p.2 <;> simp

end FinitePartition
end EnergyNetwork

/-! ### Section 2: Concrete Two-Production-Site Base Instance -/

/-- Vertices of the 24-node two-production-site illustrative district heating network. -/
inductive ModelBaseVertex where
  /-- First district heat demand node (`Demand 1`). -/
  | demand1
  /-- Second district heat demand node (`Demand 2`). -/
  | demand2
  /-- Local heat balance node at Production Site 1. -/
  | hbal1
  /-- Local heat balance node at Production Site 2. -/
  | hbal2
  /-- Upper heat balance node feeding `Demand 1` and storage. -/
  | hbal3
  /-- Upper heat balance node feeding `Demand 2`. -/
  | hbal4
  /-- Local power balance node at Production Site 1. -/
  | pbal1
  /-- Local power balance node at Production Site 2. -/
  | pbal2
  /-- Heating plant (`H1`) at Production Site 1. -/
  | heatingPlant1
  /-- Combined heat and power unit 1 (`CHP 1`) at Production Site 1. -/
  | chp1
  /-- Combined heat and power unit 2 (`CHP 2`) at Production Site 2. -/
  | chp2
  /-- Combined heat and power unit 3 (`CHP 3`) at Production Site 2. -/
  | chp3
  /-- Power-to-heat unit at Production Site 2. -/
  | p2h
  /-- Electric heat-transport pump connecting `hbal1` to `hbal3`. -/
  | pump1
  /-- Electric heat-transport pump connecting `hbal2` to `hbal4`. -/
  | pump2
  /-- Shared electric heat-transport pump coupling `hbal3` and `hbal4`. -/
  | pump3
  /-- Thermal storage unit coupled bidirectionally to `hbal3`. -/
  | storage
  /-- Natural gas fuel market node (`Fuel Market Gas`). -/
  | fuelGas
  /-- Synthetic gas fuel market node (`Fuel Market Syn Gas`). -/
  | fuelSynGas
  /-- Biomethane fuel market node (`Fuel Market Biomethane`). -/
  | fuelBiomethane
  /-- Biomass fuel market node (`Fuel Market Biomass`). -/
  | fuelBiomass
  /-- Emission certificate market node (`Emission`). -/
  | emission
  /-- Electricity import market node (`Power Import`). -/
  | powerImport
  /-- Electricity market node (`Power Market`). -/
  | powerMarket
  deriving DecidableEq, Repr

/-- Equivalence between `ModelBaseVertex` and `Fin 24`. -/
def modelBaseVertexEquivFin : ModelBaseVertex ≃ Fin 24 where
  toFun
    | .demand1 => 0 | .demand2 => 1 | .hbal1 => 2 | .hbal2 => 3
    | .hbal3 => 4 | .hbal4 => 5 | .pbal1 => 6 | .pbal2 => 7
    | .heatingPlant1 => 8 | .chp1 => 9 | .chp2 => 10 | .chp3 => 11
    | .p2h => 12 | .pump1 => 13 | .pump2 => 14 | .pump3 => 15
    | .storage => 16 | .fuelGas => 17 | .fuelSynGas => 18 | .fuelBiomethane => 19
    | .fuelBiomass => 20 | .emission => 21 | .powerImport => 22 | .powerMarket => 23
  invFun i :=
    match i.val with
    | 0 => .demand1 | 1 => .demand2 | 2 => .hbal1 | 3 => .hbal2
    | 4 => .hbal3 | 5 => .hbal4 | 6 => .pbal1 | 7 => .pbal2
    | 8 => .heatingPlant1 | 9 => .chp1 | 10 => .chp2 | 11 => .chp3
    | 12 => .p2h | 13 => .pump1 | 14 => .pump2 | 15 => .pump3
    | 16 => .storage | 17 => .fuelGas | 18 => .fuelSynGas | 19 => .fuelBiomethane
    | 20 => .fuelBiomass | 21 => .emission | 22 => .powerImport | _ => .powerMarket
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ModelBaseVertex := Fintype.ofEquiv (Fin 24) modelBaseVertexEquivFin.symm

/-- The concrete base network has exactly 24 vertices. -/
theorem card_modelBaseVertex : Fintype.card ModelBaseVertex = 24 :=
  (Fintype.card_congr modelBaseVertexEquivFin).trans (Fintype.card_fin 24)

/-- Functional role assignment on `ModelBaseVertex`. Electric heat-transport pumps (`pump1`,
`pump2`, `pump3`) are classified as `NodeRole.converter` because they convert electricity and
incoming heat into transported heat following converter-style characteristic curves. -/
def modelBaseRole : ModelBaseVertex → NodeRole
  | .demand1 | .demand2 => .demand
  | .hbal1 | .hbal2 | .hbal3 | .hbal4 | .pbal1 | .pbal2 => .balance
  | .heatingPlant1 | .chp1 | .chp2 | .chp3 | .p2h | .pump1 | .pump2 | .pump3 => .converter
  | .storage => .storage
  | .fuelGas | .fuelSynGas | .fuelBiomethane | .fuelBiomass
  | .emission | .powerImport | .powerMarket => .market

/-- Definitional characterization of `modelBaseRole`. -/
lemma modelBaseRole_def (v : ModelBaseVertex) :
    modelBaseRole v =
      match v with
      | .demand1 | .demand2 => .demand
      | .hbal1 | .hbal2 | .hbal3 | .hbal4 | .pbal1 | .pbal2 => .balance
      | .heatingPlant1 | .chp1 | .chp2 | .chp3 | .p2h | .pump1 | .pump2 | .pump3 => .converter
      | .storage => .storage
      | .fuelGas | .fuelSynGas | .fuelBiomethane | .fuelBiomass
      | .emission | .powerImport | .powerMarket => .market := rfl

/-- Predicate distinguishing the three electric heat-transport pumps from the five core
generation/conversion units. -/
def isModelBasePump : ModelBaseVertex → Bool
  | .pump1 | .pump2 | .pump3 => true
  | _ => false

/-- Production site assignment in the base network: `some 0` for Production Site 1
(`heatingPlant1`, `chp1`, `hbal1`, `pbal1`), `some 1` for Production Site 2
(`chp2`, `chp3`, `hbal2`, `pbal2`, `p2h`), and `none` for off-site nodes. -/
def modelBaseSite : ModelBaseVertex → Option (Fin 2)
  | .heatingPlant1 | .chp1 | .hbal1 | .pbal1 => some 0
  | .chp2 | .chp3 | .hbal2 | .pbal2 | .p2h => some 1
  | _ => none

/-- Directed resource-labeled arc relation for the base network, containing all 36 directed arcs
(including the five bidirectional pairs and excluding commented-out edges). -/
def modelBaseArcResource : ModelBaseVertex → ModelBaseVertex → Option Resource
  -- Heat flows (17 directed arcs)
  | .heatingPlant1, .hbal1 => some .heat
  | .chp1, .hbal1 => some .heat
  | .hbal1, .pump1 => some .heat
  | .pump1, .hbal3 => some .heat
  | .hbal3, .demand1 => some .heat
  | .chp2, .hbal2 => some .heat
  | .chp3, .hbal2 => some .heat
  | .p2h, .hbal2 => some .heat
  | .hbal2, .pump2 => some .heat
  | .pump2, .hbal4 => some .heat
  | .hbal4, .demand2 => some .heat
  | .hbal3, .pump3 => some .heat
  | .pump3, .hbal3 => some .heat
  | .pump3, .hbal4 => some .heat
  | .hbal4, .pump3 => some .heat
  | .hbal3, .storage => some .heat
  | .storage, .hbal3 => some .heat
  -- Power flows (12 directed arcs)
  | .chp1, .pbal1 => some .power
  | .chp2, .pbal2 => some .power
  | .chp3, .pbal2 => some .power
  | .pbal1, .powerMarket => some .power
  | .powerMarket, .pbal1 => some .power
  | .pbal2, .powerMarket => some .power
  | .powerMarket, .pbal2 => some .power
  | .pbal1, .pump1 => some .power
  | .pbal2, .pump2 => some .power
  | .powerImport, .p2h => some .power
  | .pbal1, .pump3 => some .power
  | .pbal2, .pump3 => some .power
  -- Fuel flows (6 directed arcs)
  | .fuelGas, .heatingPlant1 => some .fuel
  | .fuelGas, .chp1 => some .fuel
  | .fuelSynGas, .chp1 => some .fuel
  | .fuelGas, .chp2 => some .fuel
  | .fuelBiomethane, .chp2 => some .fuel
  | .fuelBiomass, .chp3 => some .fuel
  -- Emission flow (1 directed arc)
  | .fuelGas, .emission => some .emission
  -- No arc otherwise
  | _, _ => none

/-- The 24-vertex, 36-arc multi-energy base network `EnergyNetwork ModelBaseVertex`. -/
def modelBaseNetwork : EnergyNetwork ModelBaseVertex :=
  EnergyNetwork.ofArcResource modelBaseRole modelBaseArcResource

/-- Definitional unfolding of `modelBaseNetwork`. -/
lemma modelBaseNetwork_def :
    modelBaseNetwork = EnergyNetwork.ofArcResource modelBaseRole modelBaseArcResource := rfl

/-- Adjacency characterization for `modelBaseNetwork.graph`. -/
@[simp, grind =]
theorem modelBaseNetwork_adj (u v : ModelBaseVertex) :
    modelBaseNetwork.graph.Adj u v ↔ (modelBaseArcResource u v).isSome :=
  Iff.rfl

instance : DecidableRel modelBaseNetwork.graph.Adj := fun u v ↦
  decidable_of_iff ((modelBaseArcResource u v).isSome = true) (modelBaseNetwork_adj u v).symm

/-- Production Site 1 contains 4 nodes and Production Site 2 contains 5 nodes. -/
theorem modelBaseSite_cards :
    #{v : ModelBaseVertex | modelBaseSite v = some 0} = 4 ∧
      #{v : ModelBaseVertex | modelBaseSite v = some 1} = 5 := by
  decide

/-- Every non-pump converter belongs to a unique production site (`some 0` or `some 1`). -/
theorem modelBaseSite_isSome_of_coreConverter {v : ModelBaseVertex}
    (hrole : modelBaseNetwork.role v = .converter) (hpump : isModelBasePump v = false) :
    (modelBaseSite v).isSome = true := by
  cases v <;> simp_all [modelBaseNetwork, EnergyNetwork.ofArcResource, modelBaseRole,
    isModelBasePump, modelBaseSite]

/-- Exact node counts by functional role in `modelBaseNetwork`: 8 converters (5 core generation
units plus 3 electric heat-transport pumps), 1 storage unit, 7 markets, 2 demands, and 6 balance
nodes. -/
theorem modelBase_roleNodes_cards :
    (modelBaseNetwork.roleNodes .converter).card = 8 ∧
      (modelBaseNetwork.roleNodes .storage).card = 1 ∧
      (modelBaseNetwork.roleNodes .market).card = 7 ∧
      (modelBaseNetwork.roleNodes .demand).card = 2 ∧
      (modelBaseNetwork.roleNodes .balance).card = 6 := by
  decide

/-- Among the 8 converter-role nodes in `modelBaseNetwork`, 5 are core converters and 3 are
electric heat-transport pumps. -/
theorem modelBase_converter_split :
    #{v ∈ modelBaseNetwork.roleNodes .converter | isModelBasePump v = false} = 5 ∧
      #{v ∈ modelBaseNetwork.roleNodes .converter | isModelBasePump v = true} = 3 := by
  decide

/-- All five `NodeRole` vertex classes in `modelBaseNetwork` are nonempty. -/
theorem modelBase_roleNodes_nonempty (r : NodeRole) :
    (modelBaseNetwork.roleNodes r).Nonempty := by
  cases r <;> decide

private def modelBaseOutNeighbors : ModelBaseVertex → Finset ModelBaseVertex
  | .heatingPlant1 => {.hbal1}
  | .chp1 => {.hbal1, .pbal1}
  | .hbal1 => {.pump1}
  | .pump1 => {.hbal3}
  | .hbal3 => {.demand1, .pump3, .storage}
  | .chp2 => {.hbal2, .pbal2}
  | .chp3 => {.hbal2, .pbal2}
  | .p2h => {.hbal2}
  | .hbal2 => {.pump2}
  | .pump2 => {.hbal4}
  | .hbal4 => {.demand2, .pump3}
  | .pump3 => {.hbal3, .hbal4}
  | .storage => {.hbal3}
  | .pbal1 => {.powerMarket, .pump1, .pump3}
  | .pbal2 => {.powerMarket, .pump2, .pump3}
  | .powerMarket => {.pbal1, .pbal2}
  | .powerImport => {.p2h}
  | .fuelGas => {.heatingPlant1, .chp1, .chp2, .emission}
  | .fuelSynGas => {.chp1}
  | .fuelBiomethane => {.chp2}
  | .fuelBiomass => {.chp3}
  | .demand1 | .demand2 | .emission => ∅

private theorem modelBase_outDegree_eq (u : ModelBaseVertex) :
    modelBaseNetwork.graph.outDegree u = (modelBaseOutNeighbors u).card := by
  rw [Digraph.outDegree_eq_card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases u <;> cases v <;> decide

/-- The concrete base network has no self-loops. -/
theorem modelBase_isLoopless : modelBaseNetwork.graph.IsLoopless := by
  intro v
  cases v <;> decide

private theorem sum_modelBaseVertex_eq_sum_fin24 (f : ModelBaseVertex → ℕ) :
    ∑ u : ModelBaseVertex, f u = ∑ i : Fin 24, f (modelBaseVertexEquivFin.symm i) :=
  (Fintype.sum_equiv modelBaseVertexEquivFin.symm _ f fun _ ↦ rfl).symm

private theorem sum_fin24 (f : Fin 24 → ℕ) :
    ∑ i : Fin 24, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 +
      f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  iterate 23 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_one]
  rfl

/-- The concrete base network has exactly 36 directed arcs. -/
theorem modelBase_arcCount : modelBaseNetwork.graph.arcCount = 36 := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [modelBase_outDegree_eq]
  rw [sum_modelBaseVertex_eq_sum_fin24, sum_fin24]
  rfl

private def modelBaseHeatCount : ModelBaseVertex → ℕ
  | .heatingPlant1 | .chp1 | .hbal1 | .pump1 | .chp2 | .chp3 | .p2h | .hbal2 | .pump2
  | .storage => 1
  | .hbal4 | .pump3 => 2
  | .hbal3 => 3
  | _ => 0

private def modelBasePowerCount : ModelBaseVertex → ℕ
  | .chp1 | .chp2 | .chp3 | .powerImport => 1
  | .powerMarket => 2
  | .pbal1 | .pbal2 => 3
  | _ => 0

private def modelBaseFuelCount : ModelBaseVertex → ℕ
  | .fuelSynGas | .fuelBiomethane | .fuelBiomass => 1
  | .fuelGas => 3
  | _ => 0

private def modelBaseEmissionCount : ModelBaseVertex → ℕ
  | .fuelGas => 1
  | _ => 0

/-- Exact decomposition of the 36 arcs in `modelBaseNetwork` by resource: 17 heat arcs,
12 power arcs, 6 fuel arcs, 1 emission arc, and 0 steam arcs. -/
theorem modelBase_resourceArcs_cards :
    (modelBaseNetwork.resourceArcs .heat).card = 17 ∧
      (modelBaseNetwork.resourceArcs .power).card = 12 ∧
      (modelBaseNetwork.resourceArcs .fuel).card = 6 ∧
      (modelBaseNetwork.resourceArcs .emission).card = 1 ∧
      (modelBaseNetwork.resourceArcs .steam).card = 0 := by
  have hrow : ∀ (res : Resource) (cnt : ModelBaseVertex → ℕ),
      (∀ u : ModelBaseVertex, #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some res} =
        cnt u) →
      (modelBaseNetwork.resourceArcs res).card =
        ∑ i : Fin 24, cnt (modelBaseVertexEquivFin.symm i) := by
    intro res cnt hcnt
    rw [EnergyNetwork.card_resourceArcs_eq_sum]
    simp_rw [hcnt]
    exact sum_modelBaseVertex_eq_sum_fin24 cnt
  have hheat_row : ∀ u : ModelBaseVertex,
      #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some .heat} =
        modelBaseHeatCount u := fun u ↦ by cases u <;> decide
  have hpower_row : ∀ u : ModelBaseVertex,
      #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some .power} =
        modelBasePowerCount u := fun u ↦ by cases u <;> decide
  have hfuel_row : ∀ u : ModelBaseVertex,
      #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some .fuel} =
        modelBaseFuelCount u := fun u ↦ by cases u <;> decide
  have hemiss_row : ∀ u : ModelBaseVertex,
      #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some .emission} =
        modelBaseEmissionCount u := fun u ↦ by cases u <;> decide
  have hsteam_row : ∀ u : ModelBaseVertex,
      #{v : ModelBaseVertex | modelBaseNetwork.arcResource u v = some .steam} = 0 :=
    fun u ↦ by cases u <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrow .heat modelBaseHeatCount hheat_row, sum_fin24]; rfl
  · rw [hrow .power modelBasePowerCount hpower_row, sum_fin24]; rfl
  · rw [hrow .fuel modelBaseFuelCount hfuel_row, sum_fin24]; rfl
  · rw [hrow .emission modelBaseEmissionCount hemiss_row, sum_fin24]; rfl
  · rw [hrow .steam (fun _ ↦ 0) hsteam_row]; simp

/-- The commented-out TikZ arc `(pbal2, p2h)` is absent from `modelBaseNetwork`. -/
theorem modelBase_not_adj_pbal2_p2h : ¬ modelBaseNetwork.graph.Adj .pbal2 .p2h := by
  decide

/-- Directed walk witness from `fuelGas` to `demand1` via `heatingPlant1 -> hbal1 -> pump1 ->
hbal3 -> demand1`. -/
def fuelGasToDemand1Walk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .fuelGas .demand1 :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .hbal3 .demand1
    (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .pump1 .hbal3
      (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .hbal1 .pump1
        (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .heatingPlant1 .hbal1
          (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .fuelGas .heatingPlant1
            (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .fuelGas)
            ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩

/-- Vertex sequence of `fuelGasToDemand1Walk`. -/
theorem fuelGasToDemand1Walk_vertices :
    fuelGasToDemand1Walk.vertices =
      [.fuelGas, .heatingPlant1, .hbal1, .pump1, .hbal3, .demand1] := rfl

/-- Directed walk witness from `pump3` to `demand2` via `pump3 -> hbal4 -> demand2`. -/
def pump3ToDemand2Walk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .pump3 .demand2 :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .pump3 .hbal4 .demand2
    (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .pump3 .pump3 .hbal4
      (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .pump3)
      ⟨by decide⟩) ⟨by decide⟩

/-- Vertex sequence of `pump3ToDemand2Walk`. -/
theorem pump3ToDemand2Walk_vertices :
    pump3ToDemand2Walk.vertices = [.pump3, .hbal4, .demand2] := rfl

/-- Directed walk witness from `fuelGas` to `demand2` crossing the shared pump `pump3` via
`fuelGas -> heatingPlant1 -> hbal1 -> pump1 -> hbal3 -> pump3 -> hbal4 -> demand2`. -/
def fuelGasToDemand2Walk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .fuelGas .demand2 :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .hbal4 .demand2
    (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .pump3 .hbal4
      (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .hbal3 .pump3
        (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .pump1 .hbal3
          (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .hbal1 .pump1
            (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom
              .fuelGas .heatingPlant1 .hbal1
              (@TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom
                .fuelGas .fuelGas .heatingPlant1
                (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .fuelGas)
                ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩)
      ⟨by decide⟩) ⟨by decide⟩

/-- Vertex sequence of `fuelGasToDemand2Walk`. -/
theorem fuelGasToDemand2Walk_vertices :
    fuelGasToDemand2Walk.vertices =
      [.fuelGas, .heatingPlant1, .hbal1, .pump1, .hbal3, .pump3, .hbal4, .demand2] := rfl

/-- One-step directed walk witness from `fuelGas` to `emission`. -/
def fuelGasToEmissionWalk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .fuelGas .emission :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .fuelGas .fuelGas .emission
    (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .fuelGas) ⟨by decide⟩

/-- Directed walk witness from `hbal3` to `storage`. -/
def hbal3ToStorageWalk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .hbal3 .storage :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .hbal3 .hbal3 .storage
    (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .hbal3) ⟨by decide⟩

/-- Directed walk witness from `storage` to `hbal3`. -/
def storageToHbal3Walk :
    TauCeti.ArrowWalk modelBaseNetwork.graph.AdjHom .storage .hbal3 :=
  @TauCeti.ArrowWalk.cons _ modelBaseNetwork.graph.AdjHom .storage .storage .hbal3
    (@TauCeti.ArrowWalk.nil _ modelBaseNetwork.graph.AdjHom .storage) ⟨by decide⟩

/-- Reachability witnesses in `modelBaseNetwork.graph` via `Relation.ReflTransGen` and
bidirectional adjacency `hbal3 <-> storage`. -/
theorem modelBase_reachability :
    Relation.ReflTransGen modelBaseNetwork.graph.Adj .fuelGas .demand1 ∧
      Relation.ReflTransGen modelBaseNetwork.graph.Adj .pump3 .demand2 ∧
      Relation.ReflTransGen modelBaseNetwork.graph.Adj .fuelGas .demand2 ∧
      Relation.ReflTransGen modelBaseNetwork.graph.Adj .fuelGas .emission ∧
      (modelBaseNetwork.graph.Adj .hbal3 .storage ∧
        modelBaseNetwork.graph.Adj .storage .hbal3) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨fuelGasToDemand1Walk⟩
  · exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨pump3ToDemand2Walk⟩
  · exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨fuelGasToDemand2Walk⟩
  · exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨fuelGasToEmissionWalk⟩

/-! ### Section 3: Greedy Fuel-Market Assignment -/

/-- Decreasing fuel priority weight `w_i = m - i` for market index `i : Fin m`. -/
def fuelWeight (m : ℕ) (i : Fin m) : ℕ := m - i.val

/-- Definitional unfolding of `fuelWeight`. -/
lemma fuelWeight_def (m : ℕ) (i : Fin m) : fuelWeight m i = m - i.val := rfl

/-- Every fuel weight is strictly positive. -/
theorem fuelWeight_pos {m : ℕ} (i : Fin m) : 0 < fuelWeight m i :=
  Nat.sub_pos_of_lt i.isLt

/-- Fuel weights are strictly decreasing in the market index `i`. -/
theorem fuelWeight_strictAnti (m : ℕ) : StrictAnti (fuelWeight m) :=
  fun _ _ hij ↦ Nat.sub_lt_sub_left (by omega) hij

/-- Inductive step for the sum of fuel weights over `Fin (m + 1)`. -/
theorem sum_fuelWeight_succ (m : ℕ) :
    ∑ i : Fin (m + 1), fuelWeight (m + 1) i = (m + 1) + ∑ i : Fin m, fuelWeight m i := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [fuelWeight]

/-- Twice the sum of fuel weights equals `m * (m + 1)`. -/
theorem two_mul_sum_fuelWeight (m : ℕ) :
    2 * ∑ i : Fin m, fuelWeight m i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_fuelWeight_succ, Nat.mul_add, ih]; ring

/-- Closed form for the sum of fuel weights over `m` ordered fuel markets. -/
theorem sum_fuelWeight_eq (m : ℕ) :
    ∑ i : Fin m, fuelWeight m i = m * (m + 1) / 2 := by
  have h := two_mul_sum_fuelWeight m; omega

/-- The sum of fuel weights is strictly positive whenever `0 < m`. -/
theorem sum_fuelWeight_pos {m : ℕ} (hm : 0 < m) :
    0 < ∑ i : Fin m, fuelWeight m i := by
  rw [sum_fuelWeight_eq]
  exact Nat.div_pos (by nlinarith) (by decide)

/-- Real-valued sum of fuel weights is strictly positive whenever `0 < m`. -/
theorem sum_fuelWeight_real_pos {m : ℕ} (hm : 0 < m) :
    (0 : ℝ) < ∑ i : Fin m, (fuelWeight m i : ℝ) := by
  simpa using (Nat.cast_pos (α := ℝ)).mpr (sum_fuelWeight_pos hm)

/-- Weight-proportional target edge budget `2 * cCount * w_i / ∑_j w_j` for fuel market `i`. -/
noncomputable def fuelTargetBudget (m cCount : ℕ) (i : Fin m) : ℝ :=
  (2 * cCount : ℝ) * (fuelWeight m i : ℝ) / ∑ j : Fin m, (fuelWeight m j : ℝ)

/-- Definitional unfolding of `fuelTargetBudget`. -/
lemma fuelTargetBudget_def (m cCount : ℕ) (i : Fin m) :
    fuelTargetBudget m cCount i =
      (2 * cCount : ℝ) * (fuelWeight m i : ℝ) / ∑ j : Fin m, (fuelWeight m j : ℝ) := rfl

/-- Every target edge budget is nonnegative. -/
theorem fuelTargetBudget_nonneg (m cCount : ℕ) (i : Fin m) :
    0 ≤ fuelTargetBudget m cCount i := by
  unfold fuelTargetBudget; positivity

/-- When at least one converter exists, every market target budget is strictly positive. -/
theorem fuelTargetBudget_pos {m cCount : ℕ} (hc : 0 < cCount) (i : Fin m) :
    0 < fuelTargetBudget m cCount i := by
  unfold fuelTargetBudget
  have hden := sum_fuelWeight_real_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hw : (0 : ℝ) < (fuelWeight m i : ℝ) := Nat.cast_pos.mpr (fuelWeight_pos i)
  exact div_pos (by positivity) hden

/-- When `0 < cCount`, target edge budgets are strictly decreasing in market index `i`. -/
theorem fuelTargetBudget_strictAnti (m : ℕ) {cCount : ℕ} (hc : 0 < cCount) :
    StrictAnti (fuelTargetBudget m cCount) := by
  intro i j hij
  have hden := sum_fuelWeight_real_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hlt : (fuelWeight m j : ℝ) < (fuelWeight m i : ℝ) :=
    Nat.cast_lt.mpr (fuelWeight_strictAnti m hij)
  unfold fuelTargetBudget
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) hden

/-- Target edge budgets sum to `2 * cCount` whenever `0 < m`. -/
theorem sum_fuelTargetBudget_eq {m : ℕ} (hm : 0 < m) (cCount : ℕ) :
    ∑ i : Fin m, fuelTargetBudget m cCount i = 2 * (cCount : ℝ) := by
  unfold fuelTargetBudget
  rw [← Finset.sum_div, ← Finset.mul_sum,
    mul_div_cancel_right₀ _ (sum_fuelWeight_real_pos hm).ne']

/-- Deficit `deg i - fuelTargetBudget m cCount i` measuring over/under-representation of market
`i` relative to its target edge budget. -/
noncomputable def fuelDeficit (m cCount : ℕ) (deg : Fin m → ℕ) (i : Fin m) : ℝ :=
  (deg i : ℝ) - fuelTargetBudget m cCount i

/-- Definitional unfolding of `fuelDeficit`. -/
lemma fuelDeficit_def (m cCount : ℕ) (deg : Fin m → ℕ) (i : Fin m) :
    fuelDeficit m cCount deg i = (deg i : ℝ) - fuelTargetBudget m cCount i := rfl

/-- Sum of market deficits equals `(∑ i, deg i) - 2 * cCount` whenever `0 < m`. -/
theorem sum_fuelDeficit_eq {m : ℕ} (hm : 0 < m) (cCount : ℕ) (deg : Fin m → ℕ) :
    ∑ i : Fin m, fuelDeficit m cCount deg i = (∑ i : Fin m, (deg i : ℝ)) - 2 * (cCount : ℝ) := by
  simp_rw [fuelDeficit]
  rw [Finset.sum_sub_distrib, sum_fuelTargetBudget_eq hm cCount]

/-- When total assigned market out-degree equals `2 * cCount`, the deficits sum to zero. -/
theorem sum_fuelDeficit_eq_zero_of_sum_deg_eq {m : ℕ} (hm : 0 < m) (cCount : ℕ)
    {deg : Fin m → ℕ} (hdeg : ∑ i : Fin m, deg i = 2 * cCount) :
    ∑ i : Fin m, fuelDeficit m cCount deg i = 0 := by
  rw [sum_fuelDeficit_eq hm cCount deg]
  have hcast : (∑ i : Fin m, (deg i : ℝ)) = 2 * (cCount : ℝ) := by
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hdeg
  linarith

/-- Pigeonhole principle: if fewer than `2 * cCount` edges have been assigned, at least one fuel
market has strictly negative deficit. -/
theorem exists_fuelDeficit_neg_of_sum_deg_lt {m : ℕ} (hm : 0 < m) (cCount : ℕ)
    {deg : Fin m → ℕ} (hdeg : ∑ i : Fin m, deg i < 2 * cCount) :
    ∃ i : Fin m, fuelDeficit m cCount deg i < 0 := by
  have hcast : (∑ i : Fin m, (deg i : ℝ)) < 2 * (cCount : ℝ) := by
    simpa [Nat.cast_sum] using (Nat.cast_lt (α := ℝ)).mpr hdeg
  have hsum_neg : ∑ i : Fin m, fuelDeficit m cCount deg i < 0 := by
    rw [sum_fuelDeficit_eq hm cCount deg]; linarith
  by_contra hall
  push Not at hall
  have hnonneg : 0 ≤ ∑ i : Fin m, fuelDeficit m cCount deg i := Finset.sum_nonneg fun i _ ↦ hall i
  linarith

/-- Degree update adding one outgoing edge each from markets `i` and `j`. -/
def assignPairDeg {m : ℕ} (deg : Fin m → ℕ) (i j : Fin m) : Fin m → ℕ :=
  fun k ↦ deg k + (if k = i then 1 else 0) + (if k = j then 1 else 0)

/-- Evaluation of `assignPairDeg` on distinct endpoints `i ≠ j`. -/
theorem assignPairDeg_apply_of_ne {m : ℕ} (deg : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) :
    assignPairDeg deg i j i = deg i + 1 ∧
      assignPairDeg deg i j j = deg j + 1 ∧
      ∀ k, k ≠ i → k ≠ j → assignPairDeg deg i j k = deg k :=
  ⟨by simp [assignPairDeg, hij], by simp [assignPairDeg, hij.symm],
    fun k hki hkj ↦ by simp [assignPairDeg, hki, hkj]⟩

/-- Assigning two market-converter edges increases the total degree by 2. -/
theorem sum_assignPairDeg {m : ℕ} (deg : Fin m → ℕ) (i j : Fin m) :
    ∑ k : Fin m, assignPairDeg deg i j k = (∑ k : Fin m, deg k) + 2 := by
  simp_rw [assignPairDeg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Assigning two market-converter edges increases the total deficit by 2. -/
theorem sum_fuelDeficit_assignPairDeg {m : ℕ} (deg : Fin m → ℕ) (i j : Fin m) (cCount : ℕ) :
    ∑ k : Fin m, fuelDeficit m cCount (assignPairDeg deg i j) k =
      (∑ k : Fin m, fuelDeficit m cCount deg k) + 2 := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [sum_fuelDeficit_eq hm cCount, sum_fuelDeficit_eq hm cCount]
  have hdeg : (∑ k : Fin m, (assignPairDeg deg i j k : ℝ)) = (∑ k : Fin m, (deg k : ℝ)) + 2 := by
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (sum_assignPairDeg deg i j)
  linarith

private theorem univ_erase_nonempty {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Least-index fuel market achieving the minimum current deficit. -/
noncomputable def selectMinDeficit {m : ℕ} (hm : 0 < m) (cCount : ℕ) (deg : Fin m → ℕ) :
    Fin m := by
  classical
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmins : (Finset.univ.filter fun i ↦
      ∀ k : Fin m, fuelDeficit m cCount deg i ≤ fuelDeficit m cCount deg k).Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fuelDeficit m cCount deg) huniv
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun k ↦ hi₀ k (Finset.mem_univ k)⟩⟩
  exact (Finset.univ.filter fun i ↦
    ∀ k : Fin m, fuelDeficit m cCount deg i ≤ fuelDeficit m cCount deg k).min' hmins

/-- `selectMinDeficit` achieves the global minimum deficit over all `m` fuel markets. -/
theorem selectMinDeficit_le {m : ℕ} (hm : 0 < m) (cCount : ℕ) (deg : Fin m → ℕ) (k : Fin m) :
    fuelDeficit m cCount deg (selectMinDeficit hm cCount deg) ≤
      fuelDeficit m cCount deg k := by
  classical
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmins : (Finset.univ.filter fun i ↦
      ∀ j : Fin m, fuelDeficit m cCount deg i ≤ fuelDeficit m cCount deg j).Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fuelDeficit m cCount deg) huniv
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hmins)).2 k

/-- Least-index fuel market achieving the minimum current deficit among markets other than
`selectMinDeficit`. -/
noncomputable def selectSecondMinDeficit {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ) :
    Fin m := by
  classical
  let i₀ := selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg
  let rest := Finset.univ.erase i₀
  have hrest : rest.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hmins : (rest.filter fun j ↦
      ∀ k ∈ rest, fuelDeficit m cCount deg j ≤ fuelDeficit m cCount deg k).Nonempty := by
    obtain ⟨j₀, hj₀mem, hj₀⟩ := Finset.exists_min_image rest (fuelDeficit m cCount deg) hrest
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀mem, hj₀⟩⟩
  exact (rest.filter fun j ↦
    ∀ k ∈ rest, fuelDeficit m cCount deg j ≤ fuelDeficit m cCount deg k).min' hmins

/-- `selectSecondMinDeficit` is distinct from `selectMinDeficit`. -/
theorem selectSecondMinDeficit_ne {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ) :
    selectSecondMinDeficit hm cCount deg ≠
      selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg := by
  classical
  let i₀ := selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg
  let rest := Finset.univ.erase i₀
  have hmins : (rest.filter fun j ↦
      ∀ k ∈ rest, fuelDeficit m cCount deg j ≤ fuelDeficit m cCount deg k).Nonempty := by
    obtain ⟨j₀, hj₀mem, hj₀⟩ :=
      Finset.exists_min_image rest (fuelDeficit m cCount deg) (univ_erase_nonempty hm i₀)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀mem, hj₀⟩⟩
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.min'_mem _ hmins)).1).1

/-- `selectSecondMinDeficit` minimizes deficit among all markets distinct from
`selectMinDeficit`. -/
theorem selectSecondMinDeficit_le {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ)
    {k : Fin m} (hk : k ≠ selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg) :
    fuelDeficit m cCount deg (selectSecondMinDeficit hm cCount deg) ≤
      fuelDeficit m cCount deg k := by
  classical
  let i₀ := selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg
  let rest := Finset.univ.erase i₀
  have hmins : (rest.filter fun j ↦
      ∀ r ∈ rest, fuelDeficit m cCount deg j ≤ fuelDeficit m cCount deg r).Nonempty := by
    obtain ⟨j₀, hj₀mem, hj₀⟩ :=
      Finset.exists_min_image rest (fuelDeficit m cCount deg) (univ_erase_nonempty hm i₀)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀mem, hj₀⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hmins)).2 k
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- Greedy step assigning the two lowest-deficit distinct fuel markets to the next converter. -/
noncomputable def greedyAssignTwo {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ) :
    Fin m → ℕ :=
  assignPairDeg deg
    (selectMinDeficit (Nat.lt_of_lt_of_le (by decide) hm) cCount deg)
    (selectSecondMinDeficit hm cCount deg)

/-- One greedy assignment step increases total market out-degree by 2. -/
theorem greedyAssignTwo_sum_deg {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ) :
    ∑ k : Fin m, greedyAssignTwo hm cCount deg k = (∑ k : Fin m, deg k) + 2 :=
  sum_assignPairDeg deg _ _

/-- One greedy assignment step increases total market deficit by 2. -/
theorem greedyAssignTwo_sum_deficit {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) (deg : Fin m → ℕ) :
    ∑ k : Fin m, fuelDeficit m cCount (greedyAssignTwo hm cCount deg) k =
      (∑ k : Fin m, fuelDeficit m cCount deg k) + 2 :=
  sum_fuelDeficit_assignPairDeg deg _ _ cCount

/-- Iterated greedy market degree profile after assigning `t` converters starting from zero
degrees. -/
noncomputable def greedyAssignSequence {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) : ℕ → (Fin m → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 => greedyAssignTwo hm cCount (greedyAssignSequence hm cCount t)

/-- After `t` greedy converter steps, total assigned fuel-market degree is `2 * t`. -/
theorem sum_greedyAssignSequence {m : ℕ} (hm : 2 ≤ m) (cCount t : ℕ) :
    ∑ k : Fin m, greedyAssignSequence hm cCount t k = 2 * t := by
  induction t with
  | zero => simp [greedyAssignSequence]
  | succ t ih =>
    rw [greedyAssignSequence, greedyAssignTwo_sum_deg, ih]
    ring

/-- After assigning all `cCount` converters, the total fuel-market deficit vanishes exactly. -/
theorem sum_fuelDeficit_greedyAssignSequence_eq_zero {m : ℕ} (hm : 2 ≤ m) (cCount : ℕ) :
    ∑ k : Fin m, fuelDeficit m cCount (greedyAssignSequence hm cCount cCount) k = 0 :=
  sum_fuelDeficit_eq_zero_of_sum_deg_eq (Nat.lt_of_lt_of_le (by decide) hm) cCount
    (sum_greedyAssignSequence hm cCount cCount)

/-! ### Section 4: Benchmark Configurations -/

/-- Structural configuration record for the Berlin reference model and synthetic instance groups. -/
@[ext]
structure BenchmarkConfig where
  /-- Number of 4-hour time steps `|T|`. -/
  timeSteps : ℕ
  /-- Number of heat demand nodes. -/
  demandNodes : ℕ
  /-- Number of production sites. -/
  productionSites : ℕ
  /-- Number of converter units. -/
  converters : ℕ
  /-- Number of thermal storage units. -/
  storageUnits : ℕ
  /-- Number of fuel markets. -/
  fuelMarkets : ℕ
  deriving DecidableEq, Repr

/-- The eleven benchmark configuration groups (`B--VG2` and `uc_000`–`uc_099` deciles). -/
inductive BenchmarkGroup where
  /-- Real-world East-Berlin reference instance `B--VG2`. -/
  | bvg2
  /-- No-storage baseline synthetic group `uc_000` to `uc_009`. -/
  | uc000_009
  /-- Single-demand no-storage group `uc_010` to `uc_019`. -/
  | uc010_019
  /-- Three-site no-storage group `uc_020` to `uc_029`. -/
  | uc020_029
  /-- Ten-converter no-storage group `uc_030` to `uc_039`. -/
  | uc030_039
  /-- Ten-year, four-fuel-market no-storage group `uc_040` to `uc_049`. -/
  | uc040_049
  /-- With-storage baseline synthetic group `uc_050` to `uc_059`. -/
  | uc050_059
  /-- Five-demand with-storage group `uc_060` to `uc_069`. -/
  | uc060_069
  /-- Four-fuel-market with-storage group `uc_070` to `uc_079`. -/
  | uc070_079
  /-- Six-fuel-market with-storage group `uc_080` to `uc_089`. -/
  | uc080_089
  /-- Ten-year with-storage group `uc_090` to `uc_099`. -/
  | uc090_099
  deriving DecidableEq, Repr

/-- Structural parameters of each benchmark group. -/
def benchmarkConfig : BenchmarkGroup → BenchmarkConfig
  | .bvg2 => ⟨54750, 3, 5, 20, 0, 2⟩
  | .uc000_009 => ⟨54750, 3, 5, 20, 0, 2⟩
  | .uc010_019 => ⟨54750, 1, 5, 20, 0, 2⟩
  | .uc020_029 => ⟨54750, 3, 3, 20, 0, 2⟩
  | .uc030_039 => ⟨54750, 3, 5, 10, 0, 2⟩
  | .uc040_049 => ⟨21900, 3, 5, 20, 0, 4⟩
  | .uc050_059 => ⟨54750, 3, 5, 20, 1, 2⟩
  | .uc060_069 => ⟨54750, 5, 5, 20, 1, 2⟩
  | .uc070_079 => ⟨54750, 3, 5, 20, 1, 4⟩
  | .uc080_089 => ⟨54750, 3, 5, 20, 1, 6⟩
  | .uc090_099 => ⟨21900, 3, 5, 20, 1, 2⟩

/-- Group assignment for each of the 100 synthetic instances `uc_000`–`uc_099`. -/
def ucGroupOfFin (i : Fin 100) : BenchmarkGroup :=
  match i.val / 10 with
  | 0 => .uc000_009
  | 1 => .uc010_019
  | 2 => .uc020_029
  | 3 => .uc030_039
  | 4 => .uc040_049
  | 5 => .uc050_059
  | 6 => .uc060_069
  | 7 => .uc070_079
  | 8 => .uc080_089
  | _ => .uc090_099

/-- Structural configuration for each synthetic instance `uc_000`–`uc_099`. -/
def ucInstanceConfig (i : Fin 100) : BenchmarkConfig :=
  benchmarkConfig (ucGroupOfFin i)

/-- A 10-year horizon at 4-hour resolution (`6` steps/day) has `21900` time steps. -/
theorem timeSteps_10yr : 10 * 365 * 6 = 21900 := by norm_num

/-- A 25-year horizon at 4-hour resolution (`6` steps/day) has `54750` time steps. -/
theorem timeSteps_25yr : 25 * 365 * 6 = 54750 := by norm_num

/-- Every benchmark configuration has either the 10-year or 25-year 4-hour time-step count. -/
theorem benchmarkConfig_timeSteps_mem (g : BenchmarkGroup) :
    (benchmarkConfig g).timeSteps = 10 * 365 * 6 ∨
      (benchmarkConfig g).timeSteps = 25 * 365 * 6 := by
  cases g <;> simp [benchmarkConfig]

/-- The no-storage baseline synthetic group matches the `B--VG2` structural counts. -/
theorem uc000_009_eq_bvg2 : benchmarkConfig .uc000_009 = benchmarkConfig .bvg2 := rfl

private theorem ucInstance_storage_zero_iff (i : Fin 100) :
    (ucInstanceConfig i).storageUnits = 0 ↔ i.val < 50 := by
  rcases Nat.lt_or_ge i.val 50 with hlt | hge
  · have hq : i.val / 10 = 0 ∨ i.val / 10 = 1 ∨ i.val / 10 = 2 ∨
        i.val / 10 = 3 ∨ i.val / 10 = 4 := by omega
    rcases hq with h | h | h | h | h <;>
      simp [ucInstanceConfig, ucGroupOfFin, h, benchmarkConfig, hlt]
  · have hi := i.isLt
    have hq : i.val / 10 = 5 ∨ i.val / 10 = 6 ∨ i.val / 10 = 7 ∨
        i.val / 10 = 8 ∨ i.val / 10 = 9 := by omega
    rcases hq with h | h | h | h | h <;>
      simp [ucInstanceConfig, ucGroupOfFin, h, benchmarkConfig] <;> omega

private theorem ucInstance_storage_one_iff (i : Fin 100) :
    (ucInstanceConfig i).storageUnits = 1 ↔ 50 ≤ i.val := by
  rcases Nat.lt_or_ge i.val 50 with hlt | hge
  · have hq : i.val / 10 = 0 ∨ i.val / 10 = 1 ∨ i.val / 10 = 2 ∨
        i.val / 10 = 3 ∨ i.val / 10 = 4 := by omega
    rcases hq with h | h | h | h | h <;>
      simp [ucInstanceConfig, ucGroupOfFin, h, benchmarkConfig] <;> omega
  · have hi := i.isLt
    have hq : i.val / 10 = 5 ∨ i.val / 10 = 6 ∨ i.val / 10 = 7 ∨
        i.val / 10 = 8 ∨ i.val / 10 = 9 := by omega
    rcases hq with h | h | h | h | h <;>
      simp [ucInstanceConfig, ucGroupOfFin, h, benchmarkConfig, hge]

/-- Out of the 100 synthetic instances, 50 have 0 storage units and 50 have 1 storage unit. -/
theorem ucInstance_storage_split :
    #{i : Fin 100 | (ucInstanceConfig i).storageUnits = 0} = 50 ∧
      #{i : Fin 100 | (ucInstanceConfig i).storageUnits = 1} = 50 := by
  have h0 : #{i : Fin 100 | (ucInstanceConfig i).storageUnits = 0} =
      #{i : Fin 100 | i.val < 50} :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ ucInstance_storage_zero_iff i)
  have h1 : #{i : Fin 100 | (ucInstanceConfig i).storageUnits = 1} =
      #{i : Fin 100 | 50 ≤ i.val} :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ ucInstance_storage_one_iff i)
  rw [h0, h1]
  decide

/-- Every benchmark group uses `2`, `4`, or `6` fuel markets. -/
theorem benchmarkConfig_fuelMarkets_mem (g : BenchmarkGroup) :
    (benchmarkConfig g).fuelMarkets = 2 ∨
      (benchmarkConfig g).fuelMarkets = 4 ∨
      (benchmarkConfig g).fuelMarkets = 6 := by
  cases g <;> simp [benchmarkConfig]

/-- Fuel-weight sums for `2`, `4`, and `6` fuel markets equal `3`, `10`, and `21`. -/
theorem sum_fuelWeight_benchmark_cases :
    ∑ i : Fin 2, fuelWeight 2 i = 3 ∧
      ∑ i : Fin 4, fuelWeight 4 i = 10 ∧
      ∑ i : Fin 6, fuelWeight 6 i = 21 := by
  simp only [sum_fuelWeight_eq]
  norm_num

/-- Every benchmark configuration has at least two fuel markets and a positive fuel-weight sum. -/
theorem benchmarkConfig_fuelMarkets_valid (g : BenchmarkGroup) :
    2 ≤ (benchmarkConfig g).fuelMarkets ∧
      0 < ∑ i : Fin (benchmarkConfig g).fuelMarkets,
        fuelWeight (benchmarkConfig g).fuelMarkets i := by
  have hm : 2 ≤ (benchmarkConfig g).fuelMarkets := by
    cases g <;> simp [benchmarkConfig]
  exact ⟨hm, sum_fuelWeight_pos (Nat.lt_of_lt_of_le (by decide) hm)⟩

end Papers.arxiv_2606_02195
