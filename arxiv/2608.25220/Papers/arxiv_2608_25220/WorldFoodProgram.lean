module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.List
public import Papers.arxiv_2608_25220.Reformulations
import Mathlib.Analysis.Real.Cardinality

/-!
# World Food Program Formulations and Sub-Optimal Feasible-Region Separations

This module formalizes the path-based and node-based linear programming formulations of the World
Food Program (WFP) food-distribution problem on partitioned directed networks (`Digraph`), and
proves under standard Lean axioms that both sub-optimal feasible-region discrepancies—circulating
transshipment-cycle flows and unpenalized excess-demand shipping—separate the attained objective
value sets on instances where both formulations share optimal objective value `0`, obstructing any
algebraic `MILPReformulation` or polynomial-time `ReformulationConstruction` in either direction
under the identity parameter mapping.

## Main declarations

- `Papers.«arxiv-2608.25220».WFPInstance`, `Papers.«arxiv-2608.25220».WFPSimplePath`,
  `Papers.«arxiv-2608.25220».wfpInEdges`, `Papers.«arxiv-2608.25220».wfpOutEdges`: WFP network
  parameters, simple supplier-to-camp directed paths, and incoming/outgoing edge neighborhoods.
- `Papers.«arxiv-2608.25220».wfpInefficientFormulation`,
  `Papers.«arxiv-2608.25220».wfpEfficientFormulation`: path-based and node-based WFP formulations.
- `Papers.«arxiv-2608.25220».wfpCycleInstance`,
  `Papers.«arxiv-2608.25220».wfpCycleInstance_optimal_zero_and_attainedValues`: transshipment-cycle
  separation with shared optimal objective value `0`.
- `Papers.«arxiv-2608.25220».wfpExcessDemandInstance`,
  `Papers.«arxiv-2608.25220».wfpExcessDemandInstance_optimal_zero_and_attainedValues`:
  excess-demand shipping separation with shared optimal objective value `0`.
- `Papers.«arxiv-2608.25220».not_exists_milpReformulation_wfp_ineff_eff`,
  `Papers.«arxiv-2608.25220».not_exists_milpReformulation_wfp_eff_ineff`,
  `Papers.«arxiv-2608.25220».wfp_not_constructive_either_direction`,
  `Papers.«arxiv-2608.25220».wfp_not_reformulationConstruction_either_direction`: bidirectional
  non-reformulation theorems under `paramMap = id`.

## Source correspondence

- `formulations/wfp.tex` (`\label{eq:wfp-inefficient}`, `\label{eq:wfp-efficient}`):
  `WFPInstance`, `WFPSimplePath`, `endsAtCamp`, `listEdgeCost`, `pathCost`, `wfpInEdges`,
  `wfpOutEdges`, `wfpInefficientFormulation`, `wfpEfficientFormulation`.
- `appendix/6_invalid_reformulations.tex` (Section F.2.3):
  `wfpCycleInstance`, `wfpCycleInstance_optimal_zero_and_attainedValues`,
  `wfpExcessDemandInstance`, `wfpExcessDemandInstance_optimal_zero_and_attainedValues`,
  `not_exists_milpReformulation_wfp_ineff_eff`, `not_exists_milpReformulation_wfp_eff_ineff`,
  `wfp_not_constructive_either_direction`, `wfp_not_reformulationConstruction_either_direction`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

/-- Parameter instance for the World Food Program (WFP) food-distribution problem on a directed
network `Digraph (Fin numNodes)` whose vertices are partitioned into suppliers `suppliers`,
transshipment nodes `transshipment`, and beneficiary camps `camps`. -/
structure WFPInstance where
  /-- Number of food commodities `|K|`. -/
  numCommodities : ℕ
  /-- Number of tracked nutrients `|L|`. -/
  numNutrients : ℕ
  /-- Total number of network nodes `|N|`. -/
  numNodes : ℕ
  /-- Supplier nodes `N_S`. -/
  suppliers : Finset (Fin numNodes)
  /-- Transshipment nodes `N_T`. -/
  transshipment : Finset (Fin numNodes)
  /-- Beneficiary camp nodes `N_B`. -/
  camps : Finset (Fin numNodes)
  /-- Disjointness of supplier and transshipment node sets. -/
  disj_ST : Disjoint suppliers transshipment
  /-- Disjointness of supplier and beneficiary camp node sets. -/
  disj_SB : Disjoint suppliers camps
  /-- Disjointness of transshipment and beneficiary camp node sets. -/
  disj_TB : Disjoint transshipment camps
  /-- Partition completeness `N_S ∪ N_T ∪ N_B = N`. -/
  union_nodes : suppliers ∪ transshipment ∪ camps = Finset.univ
  /-- Directed transportation network `E` on `Fin numNodes`. -/
  network : Digraph (Fin numNodes)
  /-- Directed edges run only in `(N_S × N_T) ∪ (N_T × N_T) ∪ (N_T × N_B)`. -/
  edges_valid : ∀ i j : Fin numNodes, network.Adj i j →
    (i ∈ suppliers ∧ j ∈ transshipment) ∨
      (i ∈ transshipment ∧ j ∈ transshipment) ∨
      (i ∈ transshipment ∧ j ∈ camps)
  /-- Procurement cost `pc_k` per kg of commodity `k`. -/
  procCost : Fin numCommodities → ℝ
  /-- Nutrient content `nutval_{k, ℓ}` per kg of commodity `k` for nutrient `ℓ`. -/
  nutVal : Fin numCommodities → Fin numNutrients → ℝ
  /-- Per-person requirement `nutreq_ℓ` for nutrient `ℓ`. -/
  nutReq : Fin numNutrients → ℝ
  /-- Beneficiary demand `dem_j` at node `j`. -/
  demand : Fin numNodes → ℝ
  /-- Per-kg edge transportation cost `tc_{i, j, k}` on edge `(i, j)` for commodity `k`. -/
  transCost : Fin numNodes → Fin numNodes → Fin numCommodities → ℝ
  /-- Nonnegativity `tc_{i, j, k} ≥ 0` of per-edge transportation costs. -/
  transCost_nonneg : ∀ (i j : Fin numNodes) (k : Fin numCommodities), 0 ≤ transCost i j k

/-- A simple directed path in `p.network` from a supplier in `p.suppliers` to a beneficiary camp
in `p.camps`. -/
@[ext]
structure WFPSimplePath (p : WFPInstance) where
  /-- Ordered vertex list of the directed path. -/
  nodes : List (Fin p.numNodes)
  /-- Nonemptiness of `nodes`. -/
  ne_nil : nodes ≠ []
  /-- Vertex simplicity (no repeated nodes). -/
  nodup : nodes.Nodup
  /-- Directed-edge adjacency along consecutive vertices of `nodes`. -/
  isChain : nodes.IsChain p.network.Adj
  /-- Initial vertex lies in `p.suppliers`. -/
  head_mem : nodes.head ne_nil ∈ p.suppliers
  /-- Terminal vertex lies in `p.camps`. -/
  getLast_mem : nodes.getLast ne_nil ∈ p.camps

/-- Decidable equality on `WFPSimplePath p`, decided by equality of the underlying vertex list. -/
instance instDecidableEqWFPSimplePath (p : WFPInstance) : DecidableEq (WFPSimplePath p) :=
  fun q₁ q₂ ↦ decidable_of_iff (q₁.nodes = q₂.nodes) WFPSimplePath.ext_iff.symm

/-- Finite-type instance on simple supplier-to-camp paths `WFPSimplePath p`, inherited from
duplicate-free vertex lists `{l : List (Fin p.numNodes) // l.Nodup}`. -/
noncomputable instance instFintypeWFPSimplePath (p : WFPInstance) : Fintype (WFPSimplePath p) :=
  @Fintype.ofEquiv (WFPSimplePath p)
    { l : { l : List (Fin p.numNodes) // l.Nodup } //
      ∃ h : l.1 ≠ [],
        l.1.IsChain p.network.Adj ∧ l.1.head h ∈ p.suppliers ∧ l.1.getLast h ∈ p.camps }
    (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
    { toFun := fun s ↦
        ⟨s.1.1, s.2.choose, s.1.2, s.2.choose_spec.1, s.2.choose_spec.2.1,
          s.2.choose_spec.2.2⟩
      invFun := fun q ↦ ⟨⟨q.nodes, q.nodup⟩, ⟨q.ne_nil, q.isChain, q.head_mem, q.getLast_mem⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ WFPSimplePath.ext rfl }

/-- Camp-endpoint indicator `e_{j, q} ∈ {0, 1}` equal to `1` if simple path `q` terminates at node
`j` and `0` otherwise. -/
def endsAtCamp (p : WFPInstance) (j : Fin p.numNodes) (q : WFPSimplePath p) : ℝ :=
  if q.nodes.getLast q.ne_nil = j then 1 else 0

/-- Cumulative edge transportation cost of commodity `k` along consecutive vertices of a list. -/
def listEdgeCost {n K : ℕ} (tc : Fin n → Fin n → Fin K → ℝ) (k : Fin K) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => tc u v k + listEdgeCost tc k (v :: rest)

/-- Total per-kg shipping cost `c_{q, k}` of commodity `k` along simple path `q`. -/
def pathCost (p : WFPInstance) (q : WFPSimplePath p) (k : Fin p.numCommodities) : ℝ :=
  listEdgeCost p.transCost k q.nodes

/-- Incoming neighbor set `{i ∈ N | E_{i, j} = 1}` of node `j` in `p.network`. -/
noncomputable def wfpInEdges (p : WFPInstance) (j : Fin p.numNodes) : Finset (Fin p.numNodes) :=
  @Finset.filter (Fin p.numNodes) (fun i ↦ p.network.Adj i j) (Classical.decPred _) Finset.univ

/-- Outgoing neighbor set `{i ∈ N | E_{j, i} = 1}` of node `j` in `p.network`. -/
noncomputable def wfpOutEdges (p : WFPInstance) (j : Fin p.numNodes) : Finset (Fin p.numNodes) :=
  @Finset.filter (Fin p.numNodes) (fun i ↦ p.network.Adj j i) (Classical.decPred _) Finset.univ

/-- Path-based (inefficient) linear programming formulation of WFP with path-commodity flows `x`
over `WFPSimplePath p` and per-person ration sizes `R`. -/
noncomputable def wfpInefficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := WFPInstance
  VarSpace := fun p ↦
    (WFPSimplePath p → Fin p.numCommodities → ℝ) × (Fin p.numCommodities → ℝ)
  feasible := fun p ⟨x, R⟩ ↦
    (∀ j ∈ p.camps, ∀ k : Fin p.numCommodities,
      p.demand j * R k ≤ ∑ q : WFPSimplePath p, endsAtCamp p j q * x q k) ∧
    (∀ l : Fin p.numNutrients,
      p.nutReq l ≤ ∑ k : Fin p.numCommodities, p.nutVal k l * R k) ∧
    (∀ (q : WFPSimplePath p) (k : Fin p.numCommodities), 0 ≤ x q k) ∧
    (∀ k : Fin p.numCommodities, 0 ≤ R k)
  obj := fun p ⟨x, _⟩ ↦
    (∑ k : Fin p.numCommodities, p.procCost k * ∑ q : WFPSimplePath p, x q k) +
      ∑ q : WFPSimplePath p, ∑ k : Fin p.numCommodities, pathCost p q k * x q k

/-- Node-based (efficient) linear programming formulation of WFP with edge-commodity flows `F` on
`p.network` and per-person ration sizes `R`. -/
noncomputable def wfpEfficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := WFPInstance
  VarSpace := fun p ↦
    (Fin p.numNodes → Fin p.numNodes → Fin p.numCommodities → ℝ) × (Fin p.numCommodities → ℝ)
  feasible := fun p ⟨F, R⟩ ↦
    (∀ j ∈ p.transshipment, ∀ k : Fin p.numCommodities,
      (∑ i ∈ wfpInEdges p j, F i j k) = ∑ i ∈ wfpOutEdges p j, F j i k) ∧
    (∀ j ∈ p.camps, ∀ k : Fin p.numCommodities,
      p.demand j * R k ≤ ∑ i ∈ wfpInEdges p j, F i j k) ∧
    (∀ l : Fin p.numNutrients,
      p.nutReq l ≤ ∑ k : Fin p.numCommodities, p.nutVal k l * R k) ∧
    (∀ (i j : Fin p.numNodes) (k : Fin p.numCommodities), 0 ≤ F i j k) ∧
    (∀ k : Fin p.numCommodities, 0 ≤ R k)
  obj := fun p ⟨F, R⟩ ↦
    (∑ k : Fin p.numCommodities, p.procCost k * ∑ j ∈ p.camps, p.demand j * R k) +
      ∑ i : Fin p.numNodes, ∑ j : Fin p.numNodes, ∑ k : Fin p.numCommodities,
        p.transCost i j k * F i j k

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

/-- Membership characterization for `wfpInEdges`. -/
@[simp, grind =]
lemma mem_wfpInEdges_iff (p : WFPInstance) (i j : Fin p.numNodes) :
    i ∈ wfpInEdges p j ↔ p.network.Adj i j := by
  simp [wfpInEdges]

/-- Membership characterization for `wfpOutEdges`. -/
@[simp, grind =]
lemma mem_wfpOutEdges_iff (p : WFPInstance) (j i : Fin p.numNodes) :
    i ∈ wfpOutEdges p j ↔ p.network.Adj j i := by
  simp [wfpOutEdges]

private lemma not_exists_milpReformulation_of_card_ne
    {F G : MILPFormulation.{0, 0}} (p : F.ParamSpace) (p' : G.ParamSpace)
    (hne : Cardinal.mk (F.attainedValues p) ≠ Cardinal.mk (G.attainedValues p')) :
    ¬ ∃ R : MILPReformulation F G, R.paramMap p = p' := by
  rintro ⟨R, hp⟩
  have hcard := R.cardinal_attainedValues_eq p
  rw [hp] at hcard
  exact hne hcard

private lemma not_exists_reformulationConstruction_of_card_ne
    {F G : MILPFormulation.{0, 0}} (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace)
    (hne : Cardinal.mk (F.attainedValues p) ≠ Cardinal.mk (G.attainedValues p')) :
    ¬ ∃ Φ : ReformulationConstruction eF eG, Φ.paramMap p = p' ∧ Φ.HoldsAt p := by
  rintro ⟨Φ, hp, hAt⟩
  have hcard := hAt.cardinal_attainedValues_eq
  rw [hp] at hcard
  exact hne hcard

private lemma not_countable_of_Icc_subset {S : Set ℝ} {l u : ℝ} (hlu : l < u)
    (hsub : Set.Icc l u ⊆ S) : ¬ S.Countable := by
  intro hcnt
  have hIcc : (Set.Icc l u).Countable := hcnt.mono hsub
  rw [Cardinal.Real.Icc_countable_iff] at hIcc
  linarith

private lemma cardinal_singleton_ne_of_not_countable {a : ℝ} {S : Set ℝ}
    (hunc : ¬ S.Countable) :
    Cardinal.mk ({a} : Set ℝ) ≠ Cardinal.mk S := by
  intro hEq
  obtain ⟨e⟩ := Cardinal.eq.mp hEq
  have hcnt : Countable S := Countable.of_equiv ({a} : Set ℝ) e
  exact hunc (Set.countable_coe_iff.mp hcnt)

private lemma listEdgeCost_nonneg {n K : ℕ} {tc : Fin n → Fin n → Fin K → ℝ}
    (htc : ∀ i j k, 0 ≤ tc i j k) (k : Fin K) : ∀ l : List (Fin n), 0 ≤ listEdgeCost tc k l
  | [] => le_rfl
  | [_] => le_rfl
  | u :: v :: rest => add_nonneg (htc u v k) (listEdgeCost_nonneg htc k (v :: rest))

/-- Four-node WFP instance (`0 ∈ N_S`, `1, 2 ∈ N_T`, `3 ∈ N_B`) with one commodity, one nutrient,
directed edges `0 → 1`, `1 → 2`, `2 → 1`, `1 → 3`, unit nutritional value and requirement, unit
camp demand at node `3`, zero procurement cost, and unit transportation cost strictly on the
transshipment cycle `1 ⇄ 2`. -/
abbrev wfpCycleInstance : WFPInstance where
  numCommodities := 1
  numNutrients := 1
  numNodes := 4
  suppliers := {0}
  transshipment := {1, 2}
  camps := {3}
  disj_ST := by decide
  disj_SB := by decide
  disj_TB := by decide
  union_nodes := by decide
  network :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) }
  edges_valid := by decide
  procCost := fun _ ↦ 0
  nutVal := fun _ _ ↦ 1
  nutReq := fun _ ↦ 1
  demand := fun j ↦ if j = 3 then 1 else 0
  transCost := fun i j _ ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  transCost_nonneg := fun i j _ ↦ by split_ifs <;> norm_num

private def wfpCycleSimplePath : WFPSimplePath wfpCycleInstance where
  nodes := [0, 1, 3]
  ne_nil := by decide
  nodup := by decide
  isChain := by simp [wfpCycleInstance]
  head_mem := by decide
  getLast_mem := by decide

private lemma wfpCycleInstance_simplePath_nodes (q : WFPSimplePath wfpCycleInstance) :
    q.nodes = [0, 1, 3] := by
  have hne := q.ne_nil
  have hnd := q.nodup
  have hch := q.isChain
  have hhead := q.head_mem
  have hlast := q.getLast_mem
  rcases h0 : q.nodes with _ | ⟨u₀, l₁⟩
  · exact absurd h0 hne
  · simp only [h0, List.head_cons, Finset.mem_singleton] at hhead
    subst hhead
    rcases l₁ with _ | ⟨u₁, l₂⟩
    · simp [h0] at hlast
    · simp only [h0, List.isChain_cons_cons] at hch
      have hu₁ : u₁ = 1 := by
        rcases hch.1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rfl
        all_goals simp at h
      subst hu₁
      rcases l₂ with _ | ⟨u₂, l₃⟩
      · simp [h0] at hlast
      · simp only [List.isChain_cons_cons] at hch
        have hu₂ : u₂ = 2 ∨ u₂ = 3 := by
          rcases hch.2.1 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · simp at h
          · exact Or.inl rfl
          · simp at h
          · exact Or.inr rfl
        rcases hu₂ with rfl | rfl
        · rcases l₃ with _ | ⟨u₃, l₄⟩
          · simp [h0] at hlast
          · simp only [List.isChain_cons_cons] at hch
            have hu₃ : u₃ = 1 := by
              rcases hch.2.2.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
              · simp at h
              · simp at h
              · rfl
              · simp at h
            subst hu₃
            simp [h0] at hnd
        · rcases l₃ with _ | ⟨u₃, l₄⟩
          · rfl
          · simp only [List.isChain_cons_cons] at hch
            rcases hch.2.2.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h

private lemma wfpCycleInstance_simplePath_eq (q : WFPSimplePath wfpCycleInstance) :
    q = wfpCycleSimplePath :=
  WFPSimplePath.ext (wfpCycleInstance_simplePath_nodes q)

private noncomputable def wfpCycleEffFlow (val : ℝ) (i j : Fin 4) (_ : Fin 1) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then val / 2
  else 0

private lemma wfpCycleEffSol_feasible_and_obj {val : ℝ} (hval : 0 ≤ val) :
    wfpEfficientFormulation.feasible wfpCycleInstance (wfpCycleEffFlow val, fun _ ↦ 1) ∧
      wfpEfficientFormulation.obj wfpCycleInstance (wfpCycleEffFlow val, fun _ ↦ 1) = val := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj k
    fin_cases k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp [wfpInEdges, wfpOutEdges, wfpCycleEffFlow, Finset.sum_filter, Fin.sum_univ_four]
      ring
    · simp [wfpInEdges, wfpOutEdges, wfpCycleEffFlow]
  · intro j hj k
    fin_cases k
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp [wfpInEdges, wfpCycleEffFlow]
  · intro l; fin_cases l; simp
  · intro i j _; simp only [wfpCycleEffFlow]; split_ifs <;> linarith
  · intro _; norm_num
  · simp only [wfpEfficientFormulation, wfpCycleEffFlow, zero_mul, Finset.sum_const_zero,
      zero_add, Fin.sum_univ_one, Fin.sum_univ_four, Fin.isValue]
    norm_num

/-- On `wfpCycleInstance`, both WFP formulations achieve optimal objective value `0` on
unit-ration solutions shipping `1` unit along `0 → 1 → 3`, yet `wfpInefficientFormulation` has
singleton attained set `{0}` whereas `wfpEfficientFormulation` has attained set `[0, ∞)` via
circulating flows on `1 ⇄ 2`. -/
theorem wfpCycleInstance_optimal_zero_and_attainedValues :
    (wfpInefficientFormulation.IsOptimal wfpCycleInstance (fun _ _ ↦ 1, fun _ ↦ 1) ∧
      wfpInefficientFormulation.obj wfpCycleInstance (fun _ _ ↦ 1, fun _ ↦ 1) = 0) ∧
    (wfpEfficientFormulation.IsOptimal wfpCycleInstance
        (fun i j _ ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then 1 else 0, fun _ ↦ 1) ∧
      wfpEfficientFormulation.obj wfpCycleInstance
        (fun i j _ ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then 1 else 0, fun _ ↦ 1) = 0) ∧
    wfpInefficientFormulation.attainedValues wfpCycleInstance = {0} ∧
    wfpEfficientFormulation.attainedValues wfpCycleInstance = Set.Ici 0 := by
  have hCostZero : ∀ (q : WFPSimplePath wfpCycleInstance) (k : Fin 1),
      pathCost wfpCycleInstance q k = 0 := by
    intro q k
    fin_cases k
    rw [pathCost, wfpCycleInstance_simplePath_nodes q]
    simp [listEdgeCost]
  have hIneffObj : ∀ v : wfpInefficientFormulation.VarSpace wfpCycleInstance,
      wfpInefficientFormulation.obj wfpCycleInstance v = 0 := by
    rintro ⟨x, R⟩
    simp [wfpInefficientFormulation, hCostZero]
  have hIneffOptFeas :
      wfpInefficientFormulation.feasible wfpCycleInstance (fun _ _ ↦ 1, fun _ ↦ 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj k
      fin_cases k
      simp only [Finset.mem_singleton] at hj
      subst hj
      rw [Finset.sum_eq_single wfpCycleSimplePath
        (fun q _ hq ↦ absurd (wfpCycleInstance_simplePath_eq q) hq) (by simp)]
      simp [endsAtCamp, wfpCycleSimplePath]
    · intro l; fin_cases l; simp
    · intro _ _; norm_num
    · intro _; norm_num
  have hFlow0 : wfpCycleEffFlow 0 =
      fun i j _ ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then (1 : ℝ) else 0 := by
    ext i j k
    simp [wfpCycleEffFlow]
  have hEffZero := wfpCycleEffSol_feasible_and_obj (le_rfl : (0 : ℝ) ≤ 0)
  rw [hFlow0] at hEffZero
  have hEffObjNonneg : ∀ v : wfpEfficientFormulation.VarSpace wfpCycleInstance,
      wfpEfficientFormulation.feasible wfpCycleInstance v →
        0 ≤ wfpEfficientFormulation.obj wfpCycleInstance v := by
    rintro ⟨F, R⟩ ⟨_, _, _, hFnn, _⟩
    simp only [wfpEfficientFormulation, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (wfpCycleInstance.transCost_nonneg i j k) (hFnn i j k)
  refine ⟨⟨(MILPFormulation.isOptimal_iff).mpr
      ⟨hIneffOptFeas, fun y _ ↦ by linarith [hIneffObj (fun _ _ ↦ 1, fun _ ↦ 1), hIneffObj y]⟩,
      hIneffObj (fun _ _ ↦ 1, fun _ ↦ 1)⟩,
    ⟨(MILPFormulation.isOptimal_iff).mpr
      ⟨hEffZero.1, fun y hy ↦ hEffZero.2.le.trans (hEffObjNonneg y hy)⟩, hEffZero.2⟩,
    ?_, ?_⟩
  · ext val
    refine (MILPFormulation.mem_attainedValues_iff
      (F := wfpInefficientFormulation) (p := wfpCycleInstance)).trans ⟨?_, ?_⟩
    · rintro ⟨v, _, rfl⟩
      simp [hIneffObj v]
    · intro hval
      rw [Set.mem_singleton_iff] at hval
      subst hval
      exact ⟨(fun _ _ ↦ 1, fun _ ↦ 1), hIneffOptFeas, hIneffObj (fun _ _ ↦ 1, fun _ ↦ 1)⟩
  · ext val
    refine (MILPFormulation.mem_attainedValues_iff
      (F := wfpEfficientFormulation) (p := wfpCycleInstance)).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact hEffObjNonneg v hv
    · intro hval
      simp only [Set.mem_Ici] at hval
      exact ⟨(wfpCycleEffFlow val, fun _ ↦ 1), wfpCycleEffSol_feasible_and_obj hval⟩

/-- Three-node acyclic WFP instance (`0 ∈ N_S`, `1 ∈ N_T`, `2 ∈ N_B`) with one commodity, one
nutrient, directed path `0 → 1 → 2`, unit procurement cost `pc_0 = 1`, unit nutritional value and
requirement, zero transportation costs, and zero camp demand, separating the two formulations via
unpenalized excess-demand shipping. -/
abbrev wfpExcessDemandInstance : WFPInstance where
  numCommodities := 1
  numNutrients := 1
  numNodes := 3
  suppliers := {0}
  transshipment := {1}
  camps := {2}
  disj_ST := by decide
  disj_SB := by decide
  disj_TB := by decide
  union_nodes := by decide
  network := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  edges_valid := by decide
  procCost := fun _ ↦ 1
  nutVal := fun _ _ ↦ 1
  nutReq := fun _ ↦ 1
  demand := fun _ ↦ 0
  transCost := fun _ _ _ ↦ 0
  transCost_nonneg := fun _ _ _ ↦ le_rfl

private def wfpExcessSimplePath : WFPSimplePath wfpExcessDemandInstance where
  nodes := [0, 1, 2]
  ne_nil := by decide
  nodup := by decide
  isChain := by simp [wfpExcessDemandInstance]
  head_mem := by decide
  getLast_mem := by decide

/-- On `wfpExcessDemandInstance`, both WFP formulations achieve optimal objective value `0` at
zero flow with unit ration `(0, 1)`, yet `wfpEfficientFormulation` has singleton attained set `{0}`
whereas `wfpInefficientFormulation` has attained set `[0, ∞)` because excess path shipments incur
procurement cost. -/
theorem wfpExcessDemandInstance_optimal_zero_and_attainedValues :
    (wfpInefficientFormulation.IsOptimal wfpExcessDemandInstance (0, fun _ ↦ 1) ∧
      wfpInefficientFormulation.obj wfpExcessDemandInstance (0, fun _ ↦ 1) = 0) ∧
    (wfpEfficientFormulation.IsOptimal wfpExcessDemandInstance (0, fun _ ↦ 1) ∧
      wfpEfficientFormulation.obj wfpExcessDemandInstance (0, fun _ ↦ 1) = 0) ∧
    wfpEfficientFormulation.attainedValues wfpExcessDemandInstance = {0} ∧
    wfpInefficientFormulation.attainedValues wfpExcessDemandInstance = Set.Ici 0 := by
  have hEffObj : ∀ v : wfpEfficientFormulation.VarSpace wfpExcessDemandInstance,
      wfpEfficientFormulation.obj wfpExcessDemandInstance v = 0 := by
    rintro ⟨F, R⟩
    simp [wfpEfficientFormulation]
  have hEffOptFeas :
      wfpEfficientFormulation.feasible wfpExcessDemandInstance (0, fun _ ↦ 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _; simp
    · intro _ _ _; simp
    · intro l; fin_cases l; simp
    · intro _ _ _; exact le_rfl
    · intro _; norm_num
  have hIneffOptFeas :
      wfpInefficientFormulation.feasible wfpExcessDemandInstance (0, fun _ ↦ 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _; simp
    · intro l; fin_cases l; simp
    · intro _ _; exact le_rfl
    · intro _; norm_num
  have hIneffZeroObj :
      wfpInefficientFormulation.obj wfpExcessDemandInstance (0, fun _ ↦ 1) = 0 := by
    simp [wfpInefficientFormulation]
  have hPathCostZero : ∀ (q : WFPSimplePath wfpExcessDemandInstance) (k : Fin 1),
      pathCost wfpExcessDemandInstance q k = 0 := by
    intro q k
    have hle := listEdgeCost_nonneg wfpExcessDemandInstance.transCost_nonneg k q.nodes
    have hge : listEdgeCost wfpExcessDemandInstance.transCost k q.nodes ≤ 0 := by
      clear hle
      induction q.nodes with
      | nil => simp [listEdgeCost]
      | cons u rest ih =>
        cases rest with
        | nil => simp [listEdgeCost]
        | cons v tl =>
          simp only [listEdgeCost, zero_add]
          exact ih
    exact le_antisymm hge hle
  have hIneffObjNonneg : ∀ v : wfpInefficientFormulation.VarSpace wfpExcessDemandInstance,
      wfpInefficientFormulation.feasible wfpExcessDemandInstance v →
        0 ≤ wfpInefficientFormulation.obj wfpExcessDemandInstance v := by
    rintro ⟨x, R⟩ ⟨_, _, hxnn, _⟩
    simp only [wfpInefficientFormulation, one_mul, hPathCostZero, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun q _ ↦ hxnn q k
  refine ⟨⟨(MILPFormulation.isOptimal_iff).mpr
      ⟨hIneffOptFeas, fun y hy ↦ hIneffZeroObj.le.trans (hIneffObjNonneg y hy)⟩,
      hIneffZeroObj⟩,
    ⟨(MILPFormulation.isOptimal_iff).mpr
      ⟨hEffOptFeas, fun y _ ↦ by linarith [hEffObj (0, fun _ ↦ 1), hEffObj y]⟩,
      hEffObj (0, fun _ ↦ 1)⟩,
    ?_, ?_⟩
  · ext val
    refine (MILPFormulation.mem_attainedValues_iff
      (F := wfpEfficientFormulation) (p := wfpExcessDemandInstance)).trans ⟨?_, ?_⟩
    · rintro ⟨v, _, rfl⟩
      simp [hEffObj v]
    · intro hval
      rw [Set.mem_singleton_iff] at hval
      subst hval
      exact ⟨(0, fun _ ↦ 1), hEffOptFeas, hEffObj (0, fun _ ↦ 1)⟩
  · ext val
    refine (MILPFormulation.mem_attainedValues_iff
      (F := wfpInefficientFormulation) (p := wfpExcessDemandInstance)).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact hIneffObjNonneg v hv
    · intro hval
      simp only [Set.mem_Ici] at hval
      refine ⟨(fun q _ ↦ if q = wfpExcessSimplePath then val else 0, fun _ ↦ 1),
        ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j _ k
        simp only [zero_mul]
        refine Finset.sum_nonneg fun q _ ↦ mul_nonneg ?_ ?_
        · simp only [endsAtCamp]; split_ifs <;> norm_num
        · split_ifs <;> linarith
      · intro l; fin_cases l; simp
      · intro q _; dsimp only; split_ifs <;> linarith
      · intro _; norm_num
      · simp [wfpInefficientFormulation, hPathCostZero]

private lemma cardinal_attainedValues_wfp_ne :
    Cardinal.mk (wfpInefficientFormulation.attainedValues wfpCycleInstance) ≠
      Cardinal.mk (wfpEfficientFormulation.attainedValues wfpCycleInstance) := by
  rw [wfpCycleInstance_optimal_zero_and_attainedValues.2.2.1,
    wfpCycleInstance_optimal_zero_and_attainedValues.2.2.2]
  exact cardinal_singleton_ne_of_not_countable
    (not_countable_of_Icc_subset (by norm_num : (0 : ℝ) < 1)
      (fun x hx ↦ hx.1))

/-- No algebraic `MILPReformulation` exists from `wfpInefficientFormulation` to
`wfpEfficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_wfp_ineff_eff :
    ¬ ∃ R : MILPReformulation wfpInefficientFormulation wfpEfficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne wfpCycleInstance wfpCycleInstance
    cardinal_attainedValues_wfp_ne ⟨R, congrFun hId wfpCycleInstance⟩

/-- No algebraic `MILPReformulation` exists from `wfpEfficientFormulation` to
`wfpInefficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_wfp_eff_ineff :
    ¬ ∃ R : MILPReformulation wfpEfficientFormulation wfpInefficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne wfpCycleInstance wfpCycleInstance
    cardinal_attainedValues_wfp_ne.symm ⟨R, congrFun hId wfpCycleInstance⟩

/-- Neither WFP formulation is an algebraic `MILPReformulation` of the other under the identity
parameter mapping. -/
theorem wfp_not_constructive_either_direction :
    (¬ ∃ R : MILPReformulation wfpInefficientFormulation wfpEfficientFormulation,
      R.paramMap = id) ∧
    (¬ ∃ R : MILPReformulation wfpEfficientFormulation wfpInefficientFormulation,
      R.paramMap = id) :=
  ⟨not_exists_milpReformulation_wfp_ineff_eff, not_exists_milpReformulation_wfp_eff_ineff⟩

/-- For any encodings of the two WFP formulations, no polynomial-time `ReformulationConstruction`
with `paramMap = id` holds across all instances in either direction. -/
theorem wfp_not_reformulationConstruction_either_direction
    (eIneff : FormulationEncoding wfpInefficientFormulation)
    (eEff : FormulationEncoding wfpEfficientFormulation) :
    (¬ ∃ Φ : ReformulationConstruction eIneff eEff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) ∧
    (¬ ∃ Φ : ReformulationConstruction eEff eIneff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) :=
  ⟨fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eIneff eEff wfpCycleInstance
        wfpCycleInstance cardinal_attainedValues_wfp_ne
        ⟨Φ, congrFun hId wfpCycleInstance, hall wfpCycleInstance⟩,
    fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eEff eIneff wfpCycleInstance
        wfpCycleInstance cardinal_attainedValues_wfp_ne.symm
        ⟨Φ, congrFun hId wfpCycleInstance, hall wfpCycleInstance⟩⟩

end Papers.arxiv_2608_25220

end
