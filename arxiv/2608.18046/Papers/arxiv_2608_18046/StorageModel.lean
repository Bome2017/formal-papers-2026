module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc E. Pfetsch, Lea Rehlich,
   Florian Steinke, and Stefan Ulbrich, "Global Optimization of Flexible District Heating
   Networks", arXiv:2608.18046, https://arxiv.org/abs/2608.18046.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Storage Network Models and Parallel Merging

This module formalizes the time-dependent district heating optimization model with parallel
thermal storages, the first-stage storage-free decomposition model `(D')` and its time-step
decoupling, Assumption 7 (`StorageAssumption`), the literal and bound-complete second-stage
models `(D'')`, and Lemma 8 (`isFullFeasible_mergeSolution`) from Sections 5.1, 6.1–6.3, and
Appendix B of Pfetsch, Rehlich, Steinke, and Ulbrich (`arXiv:2608.18046`).

## Main declarations

* `DistrictHeating.Storage.StorageArcKind`: the five arc types (supply pipe, return pipe, heating,
  demand, storage).
* `DistrictHeating.Storage.StorageNetwork`: directed network with supply/return partition and
  endpoint typing, together with a canonical bridge to `TauCeti.Assignment` and
  `TauCeti.excessAt`.
* `DistrictHeating.Storage.StorageParams` and `DistrictHeating.Storage.StorageParams.IsPhysical`:
  time-dependent physical, capacity, and cost parameters.
* `DistrictHeating.Storage.StorageState`: time-indexed hydraulic, thermal, flow-direction, and
  power state variables.
* `DistrictHeating.Storage.IsStepFeasible`, `DistrictHeating.Storage.IsFullFeasible`,
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.IsDecomp1Feasible`, and
  `DistrictHeating.Storage.IsSingleStepNoStorageFeasible`: feasibility predicates for the full
  coupled model, the storage-free first-stage model `(D')`, and its single-step subproblems.
* `Papers.arxiv_2608_18046.DistrictHeating.Storage.isDecomp1Feasible_iff_forall_step` and
  `DistrictHeating.Storage.decomp1Objective_eq_sum_step`: exact decoupling of `(D')` into
  independent single-time-step problems.
* `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption` and
  `DistrictHeating.Storage.HasPositiveConnectorFlow`: structural and cost assumptions of
  Assumption 7.
* `Papers.arxiv_2608_18046.DistrictHeating.Storage.IsDecomp2LiteralFeasible` and
  `DistrictHeating.Storage.IsDecomp2BoundedFeasible`: literal and bound-complete second-stage
  storage scheduling models.
* `DistrictHeating.Storage.mergeSolution`, `DistrictHeating.Storage.fullObjective_mergeSolution`,
  and `DistrictHeating.Storage.isFullFeasible_mergeSolution`: merging first- and second-stage
  solutions into a full feasible solution (Lemma 8).

## Source correspondence

* Sections 5.1, 6.1–6.2, and Appendix B (`sec:storages`, `sec:StorageOpt`, `opt:optModel`,
  `opt:decomp1`, `opt:decomp2`, `sec:ImplementedModelSto`):
  `IsFullFeasible`, `IsDecomp1Feasible`, `IsDecomp2LiteralFeasible`, `IsDecomp2BoundedFeasible`.
* Assumption 7 (`ass:Storage`): `StorageAssumption` and `HasPositiveConnectorFlow`.
* Lemma 8 (`lem:feasibilityParallel`): `isFullFeasible_mergeSolution`.
-/

public section

namespace Papers.arxiv_2608_18046.DistrictHeating.Storage

open Finset

/-! ### Network Graph and TauCeti Bridge -/

/-- Classification of arcs in a district heating network with thermal storages. -/
inductive StorageArcKind where
  /-- Supply-side pipe arc connecting two supply nodes. -/
  | supplyPipe
  /-- Return-side pipe arc connecting two return nodes. -/
  | returnPipe
  /-- Heating (supplier) arc directed from return to supply. -/
  | heating
  /-- Demand (consumer) arc directed from supply to return. -/
  | demand
  /-- Thermal storage (capacitor) arc directed from return to supply. -/
  | storage
  deriving DecidableEq

/-- Whether an arc kind is a pipe (either supply or return). -/
@[expose] def StorageArcKind.isPipe : StorageArcKind → Bool
  | .supplyPipe => true
  | .returnPipe => true
  | _ => false

/-- Whether an arc kind admits bidirectional flow (pipes and storages). -/
@[expose] def StorageArcKind.isBidirectional : StorageArcKind → Bool
  | .supplyPipe => true
  | .returnPipe => true
  | .storage => true
  | _ => false

@[simp, grind =] theorem StorageArcKind.isPipe_supplyPipe :
    StorageArcKind.supplyPipe.isPipe = true := rfl
@[simp, grind =] theorem StorageArcKind.isPipe_returnPipe :
    StorageArcKind.returnPipe.isPipe = true := rfl
@[simp, grind =] theorem StorageArcKind.isPipe_heating :
    StorageArcKind.heating.isPipe = false := rfl
@[simp, grind =] theorem StorageArcKind.isPipe_demand :
    StorageArcKind.demand.isPipe = false := rfl
@[simp, grind =] theorem StorageArcKind.isPipe_storage :
    StorageArcKind.storage.isPipe = false := rfl
@[simp, grind =] theorem StorageArcKind.isBidirectional_supplyPipe :
    StorageArcKind.supplyPipe.isBidirectional = true := rfl
@[simp, grind =] theorem StorageArcKind.isBidirectional_returnPipe :
    StorageArcKind.returnPipe.isBidirectional = true := rfl
@[simp, grind =] theorem StorageArcKind.isBidirectional_heating :
    StorageArcKind.heating.isBidirectional = false := rfl
@[simp, grind =] theorem StorageArcKind.isBidirectional_demand :
    StorageArcKind.demand.isBidirectional = false := rfl
@[simp, grind =] theorem StorageArcKind.isBidirectional_storage :
    StorageArcKind.storage.isBidirectional = true := rfl

/-- Every pipe arc is bidirectional. -/
theorem StorageArcKind.isBidirectional_of_isPipe {k : StorageArcKind}
    (hk : k.isPipe = true) : k.isBidirectional = true := by
  cases k <;> simp_all

/-- A directed district heating network with supply/return node partition and storage arcs. -/
@[ext]
structure StorageNetwork (V A : Type*) where
  /-- Indicator of whether a node belongs to the supply (`true`) or return (`false`) part. -/
  isSupply : V → Bool
  /-- Source (tail) node of an arc. -/
  src : A → V
  /-- Target (head) node of an arc. -/
  tgt : A → V
  /-- Kind of each arc. -/
  kind : A → StorageArcKind
  /-- Endpoint compatibility with the supply/return partition. -/
  endpoints_valid : ∀ a, match kind a with
    | .supplyPipe => isSupply (src a) = true ∧ isSupply (tgt a) = true
    | .returnPipe => isSupply (src a) = false ∧ isSupply (tgt a) = false
    | .heating => isSupply (src a) = false ∧ isSupply (tgt a) = true
    | .demand => isSupply (src a) = true ∧ isSupply (tgt a) = false
    | .storage => isSupply (src a) = false ∧ isSupply (tgt a) = true

namespace StorageNetwork

variable {V A : Type*} (G : StorageNetwork V A)

/-- The canonical arrow family `G.Hom u v` of arcs from `u` to `v` for `TauCeti.Assignment`. -/
@[expose] def Hom (u v : V) : Type _ := {a : A // G.src a = u ∧ G.tgt a = v}

/-- View a scalar function on arcs as a `TauCeti.Assignment` on `G.Hom`. -/
@[expose] def toAssignment (f : A → ℝ) : TauCeti.Assignment G.Hom ℝ := fun _ _ e ↦ f e.1

theorem toAssignment_def (f : A → ℝ) {u v : V} (e : G.Hom u v) : G.toAssignment f e = f e.1 := rfl
@[simp, grind =] theorem toAssignment_apply (f : A → ℝ) {u v : V} (e : G.Hom u v) :
    G.toAssignment f e = f e.1 := rfl

/-- The finite set of arcs leaving node `v`. -/
def outArcs [Fintype A] [DecidableEq V] (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.src a = v
/-- The finite set of arcs entering node `v`. -/
def inArcs [Fintype A] [DecidableEq V] (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.tgt a = v
/-- The finite set of heating arcs. -/
def heatingArcs [Fintype A] : Finset A := Finset.univ.filter fun a ↦ G.kind a = .heating
/-- The finite set of storage arcs. -/
def storageArcs [Fintype A] : Finset A := Finset.univ.filter fun a ↦ G.kind a = .storage

theorem outArcs_def [Fintype A] [DecidableEq V] (v : V) :
    G.outArcs v = Finset.univ.filter (fun a ↦ G.src a = v) := by rfl
theorem inArcs_def [Fintype A] [DecidableEq V] (v : V) :
    G.inArcs v = Finset.univ.filter (fun a ↦ G.tgt a = v) := by rfl
theorem heatingArcs_def [Fintype A] :
    G.heatingArcs = Finset.univ.filter (fun a ↦ G.kind a = .heating) := by rfl
theorem storageArcs_def [Fintype A] :
    G.storageArcs = Finset.univ.filter (fun a ↦ G.kind a = .storage) := by rfl

@[simp, grind =] theorem mem_outArcs [Fintype A] [DecidableEq V] {v : V} {a : A} :
    a ∈ G.outArcs v ↔ G.src a = v := by simp [outArcs]
@[simp, grind =] theorem mem_inArcs [Fintype A] [DecidableEq V] {v : V} {a : A} :
    a ∈ G.inArcs v ↔ G.tgt a = v := by simp [inArcs]
@[simp, grind =] theorem mem_heatingArcs [Fintype A] {a : A} :
    a ∈ G.heatingArcs ↔ G.kind a = .heating := by simp [heatingArcs]
@[simp, grind =] theorem mem_storageArcs [Fintype A] {a : A} :
    a ∈ G.storageArcs ↔ G.kind a = .storage := by simp [storageArcs]

/-- The `TauCeti.excessAt` of `G.toAssignment f` at `v` equals incoming minus outgoing sum. -/
theorem excessAt_toAssignment [Fintype V] [Fintype A] [DecidableEq V]
    [∀ u v, Fintype (G.Hom u v)] (f : A → ℝ) (v : V) :
    TauCeti.excessAt (G.toAssignment f) v =
      ∑ a ∈ G.inArcs v, f a - ∑ a ∈ G.outArcs v, f a := by
  rw [TauCeti.excessAt_def]
  have hIn : ∑ w : V, ∑ e : G.Hom w v, G.toAssignment f e = ∑ a ∈ G.inArcs v, f a := by
    rw [← Fintype.sum_sigma (f := fun p : Σ w : V, G.Hom w v ↦ G.toAssignment f p.2)]
    refine Finset.sum_nbij (fun p : Σ w : V, G.Hom w v ↦ p.2.1)
      (fun p _ ↦ G.mem_inArcs.mpr p.2.2.2) (fun ⟨_, ⟨_, hs₁, _⟩⟩ _ ⟨_, ⟨_, hs₂, _⟩⟩ _ h ↦ ?_)
      (fun a ha ↦ ⟨⟨G.src a, ⟨a, rfl, G.mem_inArcs.mp ha⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
    dsimp at h; subst h; cases hs₁.symm.trans hs₂; rfl
  have hOut : ∑ w : V, ∑ e : G.Hom v w, G.toAssignment f e = ∑ a ∈ G.outArcs v, f a := by
    rw [← Fintype.sum_sigma (f := fun p : Σ w : V, G.Hom v w ↦ G.toAssignment f p.2)]
    refine Finset.sum_nbij (fun p : Σ w : V, G.Hom v w ↦ p.2.1)
      (fun p _ ↦ G.mem_outArcs.mpr p.2.2.1) (fun ⟨_, ⟨_, _, ht₁⟩⟩ _ ⟨_, ⟨_, _, ht₂⟩⟩ _ h ↦ ?_)
      (fun a ha ↦ ⟨⟨G.tgt a, ⟨a, G.mem_outArcs.mp ha, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
    dsimp at h; subst h; cases ht₁.symm.trans ht₂; rfl
  rw [hIn, hOut]

/-- Flow conservation at `v` is equivalent to zero `TauCeti.excessAt`. -/
theorem flowCons_iff_excessAt_eq_zero [Fintype V] [Fintype A] [DecidableEq V]
    [∀ u v, Fintype (G.Hom u v)] (f : A → ℝ) (v : V) :
    (∑ a ∈ G.outArcs v, f a - ∑ a ∈ G.inArcs v, f a = 0) ↔
      TauCeti.excessAt (G.toAssignment f) v = 0 := by
  rw [G.excessAt_toAssignment]
  constructor <;> intro h <;> linarith

end StorageNetwork

/-! ### Parameters and States -/

/-- Time-dependent physical, capacity, and cost parameters for a storage heating network. -/
structure StorageParams {V A : Type*} (G : StorageNetwork V A) (n : ℕ) where
  /-- Pipe friction parameter `ζ_a`. -/
  zeta : A → ℝ
  /-- Pipe length `L_a`. -/
  length : A → ℝ
  /-- Time-dependent pipe heat-loss coefficient `U_{a,t}`. -/
  heatLoss : A → Fin n → ℝ
  /-- Time-dependent maximal mass flow bound `\overline{m}_{a,t}`. -/
  maxFlow : A → Fin n → ℝ
  /-- Upper temperature bound `\overline{T}_a` at the outlet of heating arcs. -/
  maxTemp : A → ℝ
  /-- Pump efficiency `η_a` on heating and storage arcs. -/
  pumpEff : A → ℝ
  /-- Prescribed heat demand `Q^D_{a,t}` on demand arcs. -/
  heatDemand : A → Fin n → ℝ
  /-- Minimal pressure drop `\underline{Δp}` across demand arcs. -/
  minPressureDrop : ℝ
  /-- Node elevation `h_v`. -/
  height : V → ℝ
  /-- Specific heat capacity of water `c_p`. -/
  heatCap : ℝ
  /-- Ambient temperature `τ`. -/
  ambientTemp : ℝ
  /-- Water density `ρ`. -/
  waterDensity : ℝ
  /-- Gravitational acceleration `g`. -/
  gravity : ℝ
  /-- Reference node `\bar{v}` with fixed pressure. -/
  refNode : V
  /-- Fixed reference pressure `p^{\mathrm{fix}}`. -/
  refPressure : ℝ
  /-- Fixed return temperature `\underline{T}` at the outlet of demand arcs. -/
  fixedReturnTemp : ℝ
  /-- Maximal storage energy capacity `\overline{S}_a`. -/
  storageCap : A → ℝ
  /-- Electricity cost `c_{a,t}` for pump power on heating and storage arcs. -/
  elecCost : A → Fin n → ℝ
  /-- Heat generation cost `\dot{c}_{a,t}` on heating arcs. -/
  heatCost : A → Fin n → ℝ

/-- Positivity and physicality bounds on the network parameters. -/
structure StorageParams.IsPhysical {V A : Type*} {G : StorageNetwork V A} {n : ℕ}
    (P : StorageParams G n) : Prop where
  /-- Specific heat capacity is strictly positive. -/
  heatCap_pos : 0 < P.heatCap
  /-- Water density is strictly positive. -/
  waterDensity_pos : 0 < P.waterDensity
  /-- Gravitational acceleration is strictly positive. -/
  gravity_pos : 0 < P.gravity
  /-- Minimal pressure drop across demands is strictly positive. -/
  minPressureDrop_pos : 0 < P.minPressureDrop
  /-- Pump efficiencies on heating and storage arcs are strictly positive. -/
  pumpEff_pos : ∀ a, G.kind a = .heating ∨ G.kind a = .storage → 0 < P.pumpEff a
  /-- Pump efficiencies on heating and storage arcs do not exceed `1`. -/
  pumpEff_le_one : ∀ a, G.kind a = .heating ∨ G.kind a = .storage → P.pumpEff a ≤ 1
  /-- Storage capacities are strictly positive. -/
  storageCap_pos : ∀ a, G.kind a = .storage → 0 < P.storageCap a
  /-- Maximal flow bounds on bidirectional arcs are nonnegative. -/
  maxFlow_nonneg : ∀ a t, (G.kind a).isBidirectional = true → 0 ≤ P.maxFlow a t

/-- Time-indexed state variables for a district heating network with thermal storages. -/
@[ext]
structure StorageState (V A : Type*) (n : ℕ) where
  /-- Mass flow rate `\dot{m}_{a,t}` on arc `a` at time `t`. -/
  flow : A → Fin n → ℝ
  /-- Nodal pressure `p_{v,t}` at node `v` and time `t`. -/
  pressure : V → Fin n → ℝ
  /-- Nodal temperature `T_{v,t}` at node `v` and time `t`. -/
  nodeTemp : V → Fin n → ℝ
  /-- Start temperature `T^+_{a,t}` in flow direction on arc `a` at time `t`. -/
  startTemp : A → Fin n → ℝ
  /-- End temperature `T^-_{a,t}` in flow direction on arc `a` at time `t`. -/
  endTemp : A → Fin n → ℝ
  /-- Binary positive flow direction indicator `b^+_{a,t}`. -/
  bPos : A → Fin n → ℝ
  /-- Binary negative flow direction indicator `b^-_{a,t}`. -/
  bNeg : A → Fin n → ℝ
  /-- Heating power `\dot{Q}_{a,t}` on heating arc `a` at time `t`. -/
  heatPower : A → Fin n → ℝ
  /-- Storage thermal power `\dot{S}_{a,t}` on storage arc `a` at time `t`. -/
  storagePower : A → Fin n → ℝ
  /-- Electric pump power `P_{a,t}` on heating or storage arc `a` at time `t`. -/
  pumpPower : A → Fin n → ℝ

/-! ### Objectives, Mixing, and Feasibility of `(opt:optModel)` and `(D')` -/

section Models

variable {V A : Type*} {n : ℕ}

/-- Cleared-denominator temperature mixing equation `\mathrm{TM}_{v,t}` at node `v` and time `t`. -/
def storageTempMixingEq [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (x : StorageState V A n) (v : V) (t : Fin n) : Prop :=
  (∑ a ∈ G.inArcs v, x.bPos a t * x.flow a t -
      ∑ a ∈ G.outArcs v, x.bNeg a t * x.flow a t) * x.nodeTemp v t =
    ∑ a ∈ G.inArcs v, x.bPos a t * x.flow a t * x.endTemp a t -
      ∑ a ∈ G.outArcs v, x.bNeg a t * x.flow a t * x.endTemp a t

theorem storageTempMixingEq_def [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (x : StorageState V A n) (v : V) (t : Fin n) :
    storageTempMixingEq G x v t ↔
      (∑ a ∈ G.inArcs v, x.bPos a t * x.flow a t -
          ∑ a ∈ G.outArcs v, x.bNeg a t * x.flow a t) * x.nodeTemp v t =
        ∑ a ∈ G.inArcs v, x.bPos a t * x.flow a t * x.endTemp a t -
          ∑ a ∈ G.outArcs v, x.bNeg a t * x.flow a t * x.endTemp a t :=
  Iff.rfl

/-- Objective function of the full time-dependent optimization model with storages. -/
def fullObjective [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) : ℝ :=
  ∑ t : Fin n,
    ((∑ a ∈ G.heatingArcs,
        (P.elecCost a t * x.pumpPower a t - P.heatCost a t * x.heatPower a t)) +
      ∑ a ∈ G.storageArcs, P.elecCost a t * x.pumpPower a t)

theorem fullObjective_def [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) : fullObjective G P x = ∑ t : Fin n,
      ((∑ a ∈ G.heatingArcs,
          (P.elecCost a t * x.pumpPower a t - P.heatCost a t * x.heatPower a t)) +
        ∑ a ∈ G.storageArcs, P.elecCost a t * x.pumpPower a t) := by rfl

/-- Single-time-step objective function of the storage-free first-stage model. -/
def decomp1StepObjective [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) (t : Fin n) : ℝ :=
  ∑ a ∈ G.heatingArcs, (P.elecCost a t * x.pumpPower a t - P.heatCost a t * x.heatPower a t)

theorem decomp1StepObjective_def [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) (t : Fin n) : decomp1StepObjective G P x t =
      ∑ a ∈ G.heatingArcs,
        (P.elecCost a t * x.pumpPower a t - P.heatCost a t * x.heatPower a t) := by rfl

/-- Total objective function of the storage-free first-stage model. -/
def decomp1Objective [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) : ℝ := ∑ t : Fin n, decomp1StepObjective G P x t

theorem decomp1Objective_def [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) :
    decomp1Objective G P x = ∑ t : Fin n, decomp1StepObjective G P x t := by rfl

/-- Objective function of the second-stage storage scheduling model. -/
def decomp2Objective [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) : ℝ := fullObjective G P x

theorem decomp2Objective_def [Fintype A] (G : StorageNetwork V A) (P : StorageParams G n)
    (x : StorageState V A n) : decomp2Objective G P x = fullObjective G P x := by rfl

@[simp, grind =] theorem decomp2Objective_eq_fullObjective [Fintype A] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) :
    decomp2Objective G P x = fullObjective G P x := by rfl

/-- Cumulative storage energy change `∑_{l ≤ t} \dot{S}_{a,l}` up to time step `t`. -/
def cumStoragePower (x : StorageState V A n) (a : A) (t : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ t), x.storagePower a l

theorem cumStoragePower_def (x : StorageState V A n) (a : A) (t : Fin n) : cumStoragePower x a t =
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ t), x.storagePower a l := by rfl

/-- Single-time-step hydraulic, thermal, and direction constraints at time step `t` (every
constraint of the full model except the intertemporal storage capacity bounds). -/
structure IsStepFeasible [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) (t : Fin n) : Prop where
  /-- Nodal mass flow conservation at time `t`. -/
  flowCons : ∀ v, ∑ a ∈ G.outArcs v, x.flow a t - ∑ a ∈ G.inArcs v, x.flow a t = 0
  /-- Cleared-denominator temperature mixing at time `t`. -/
  tempMix : ∀ v, storageTempMixingEq G x v t
  /-- Hydraulic pressure-loss equation on pipe arcs at time `t`. -/
  pipePressure : ∀ a, (G.kind a).isPipe = true →
    x.pressure (G.src a) t - x.pressure (G.tgt a) t -
      P.zeta a * x.flow a t * |x.flow a t| +
      P.waterDensity * P.gravity * (P.height (G.src a) - P.height (G.tgt a)) = 0
  /-- Minimal pressure drop across demand arcs at time `t`. -/
  demandPressure : ∀ a, G.kind a = .demand →
    x.pressure (G.src a) t - x.pressure (G.tgt a) t ≥ P.minPressureDrop
  /-- Electric pump power equation on heating and storage arcs at time `t`. -/
  pumpPowerEq : ∀ a, G.kind a = .heating ∨ G.kind a = .storage →
    x.pumpPower a t = (1 / (P.pumpEff a * P.waterDensity)) *
      (x.pressure (G.tgt a) t - x.pressure (G.src a) t) * x.flow a t
  /-- Linearized thermal heat-loss equation on pipe arcs at time `t`. -/
  pipeTemp : ∀ a, (G.kind a).isPipe = true →
    |x.flow a t| * x.endTemp a t = |x.flow a t| * x.startTemp a t -
      (P.heatLoss a t * P.length a / P.heatCap) * (x.startTemp a t - P.ambientTemp)
  /-- Heat demand satisfaction on demand arcs at time `t`. -/
  demandHeat : ∀ a, G.kind a = .demand →
    P.heatCap * x.flow a t * (x.nodeTemp (G.src a) t - P.fixedReturnTemp) = P.heatDemand a t
  /-- Heating power equation on heating arcs at time `t`. -/
  heatingHeat : ∀ a, G.kind a = .heating →
    x.heatPower a t = P.heatCap * x.flow a t * (x.nodeTemp (G.src a) t - x.endTemp a t)
  /-- Storage thermal power equation on storage arcs at time `t`. -/
  storageHeat : ∀ a, G.kind a = .storage →
    x.storagePower a t = P.heatCap * |x.flow a t| * (x.startTemp a t - x.endTemp a t)
  /-- Sign coupling between storage thermal power and mass flow at time `t`. -/
  storageSign : ∀ a, G.kind a = .storage → x.storagePower a t * x.flow a t ≤ 0
  /-- Direction-dependent start temperature on bidirectional arcs at time `t`. -/
  startTempEq : ∀ a, (G.kind a).isBidirectional = true →
    x.startTemp a t = x.nodeTemp (G.src a) t * x.bPos a t + x.nodeTemp (G.tgt a) t * x.bNeg a t
  /-- Start temperature on heating arcs equals source-node temperature at time `t`. -/
  heatingStartTemp : ∀ a, G.kind a = .heating → x.startTemp a t = x.nodeTemp (G.src a) t
  /-- Fixed forward flow direction indicators on heating and demand arcs at time `t`. -/
  fixedDir : ∀ a, G.kind a = .heating ∨ G.kind a = .demand → x.bPos a t = 1 ∧ x.bNeg a t = 0
  /-- Flow direction indicators sum to `1` on bidirectional arcs at time `t`. -/
  dirSum : ∀ a, (G.kind a).isBidirectional = true → x.bPos a t + x.bNeg a t = 1
  /-- Fixed reference node pressure at time `t`. -/
  refPressureEq : x.pressure P.refNode t = P.refPressure
  /-- Flow-direction big-M bounds on bidirectional arcs at time `t`. -/
  flowBounds : ∀ a, (G.kind a).isBidirectional = true →
    -P.maxFlow a t * x.bNeg a t ≤ x.flow a t ∧ x.flow a t ≤ P.maxFlow a t * x.bPos a t
  /-- Ambient temperature lower bound on all nodes at time `t`. -/
  nodeTempLower : ∀ v, P.ambientTemp ≤ x.nodeTemp v t
  /-- Ambient temperature lower bound on all arc outlet temperatures at time `t`. -/
  endTempLower : ∀ a, P.ambientTemp ≤ x.endTemp a t
  /-- Fixed outlet temperature on demand arcs at time `t`. -/
  demandEndTemp : ∀ a, G.kind a = .demand → x.endTemp a t = P.fixedReturnTemp
  /-- Upper outlet temperature bound on heating arcs at time `t`. -/
  heatingEndTempUpper : ∀ a, G.kind a = .heating → x.endTemp a t ≤ P.maxTemp a
  /-- Nonnegative electric pump power on heating arcs at time `t`. -/
  heatingPumpNonneg : ∀ a, G.kind a = .heating → 0 ≤ x.pumpPower a t
  /-- Nonpositive heating power on heating arcs at time `t`. -/
  heatingHeatNonpos : ∀ a, G.kind a = .heating → x.heatPower a t ≤ 0
  /-- Nonnegative flow on heating and demand arcs at time `t`. -/
  fixedArcFlowNonneg : ∀ a, G.kind a = .demand ∨ G.kind a = .heating → 0 ≤ x.flow a t
  /-- Binary restriction on flow direction indicators for bidirectional arcs at time `t`. -/
  dirBinary : ∀ a, (G.kind a).isBidirectional = true →
    (x.bPos a t = 0 ∨ x.bPos a t = 1) ∧ (x.bNeg a t = 0 ∨ x.bNeg a t = 1)

/-- Feasibility of a state `x` for the full coupled time-dependent optimization model with
storages. -/
structure IsFullFeasible [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) : Prop where
  /-- Single-step hydraulic, thermal, and direction constraints at every time step `t`. -/
  step : ∀ t, IsStepFeasible G P x t
  /-- Lower bound on stored energy (nonnegative fill level). -/
  storageCapLower : ∀ a t, G.kind a = .storage → 0 ≤ P.storageCap a + cumStoragePower x a t
  /-- Upper bound on stored energy (at most initial full capacity). -/
  storageCapUpper : ∀ a t, G.kind a = .storage →
    P.storageCap a + cumStoragePower x a t ≤ P.storageCap a

/-- Feasibility for the first-stage storage-free model obtained by fixing storage flows and
powers to zero. -/
structure IsDecomp1Feasible [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) : Prop where
  /-- Feasibility for the full model constraints. -/
  full : IsFullFeasible G P x
  /-- Zero storage mass flow at every storage arc and time step. -/
  storageFlowZero : ∀ a t, G.kind a = .storage → x.flow a t = 0
  /-- Zero storage thermal power at every storage arc and time step. -/
  storagePowerZero : ∀ a t, G.kind a = .storage → x.storagePower a t = 0
  /-- Zero storage pump power at every storage arc and time step. -/
  storagePumpZero : ∀ a t, G.kind a = .storage → x.pumpPower a t = 0

/-- Single-time-step storage-free feasibility at time step `t` (without intertemporal coupling). -/
structure IsSingleStepNoStorageFeasible [Fintype A] [DecidableEq V] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) (t : Fin n) : Prop where
  /-- Single-step feasibility at time `t`. -/
  step : IsStepFeasible G P x t
  /-- Zero storage flow at time `t`. -/
  storageFlowZero : ∀ a, G.kind a = .storage → x.flow a t = 0
  /-- Zero storage thermal power at time `t`. -/
  storagePowerZero : ∀ a, G.kind a = .storage → x.storagePower a t = 0
  /-- Zero storage pump power at time `t`. -/
  storagePumpZero : ∀ a, G.kind a = .storage → x.pumpPower a t = 0

/-- On any first-stage feasible state, the full objective agrees with the first-stage objective. -/
theorem fullObjective_eq_decomp1Objective_of_decomp1 [Fintype A] [DecidableEq V]
    {G : StorageNetwork V A} {P : StorageParams G n} {x : StorageState V A n}
    (hx : IsDecomp1Feasible G P x) :
    fullObjective G P x = decomp1Objective G P x := by
  rw [fullObjective_def, decomp1Objective_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [decomp1StepObjective_def]
  have hzero : ∑ a ∈ G.storageArcs, P.elecCost a t * x.pumpPower a t = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [hx.storagePumpZero a t (G.mem_storageArcs.mp ha), mul_zero]
  rw [hzero, add_zero]

/-- Under physical parameters, feasibility for the first-stage storage-free model decouples
exactly into independent single-time-step feasibility across all `t : Fin n`. -/
theorem isDecomp1Feasible_iff_forall_step [Fintype A] [DecidableEq V] {G : StorageNetwork V A}
    {P : StorageParams G n} (hP : P.IsPhysical) (x : StorageState V A n) :
    IsDecomp1Feasible G P x ↔ ∀ t, IsSingleStepNoStorageFeasible G P x t := by
  constructor
  · exact fun hx t ↦ ⟨hx.full.step t, fun a ↦ hx.storageFlowZero a t,
      fun a ↦ hx.storagePowerZero a t, fun a ↦ hx.storagePumpZero a t⟩
  · intro hstep
    have hcum : ∀ a t, G.kind a = .storage → cumStoragePower x a t = 0 := fun a t ha ↦ by
      rw [cumStoragePower_def]
      exact Finset.sum_eq_zero fun l _ ↦ (hstep l).storagePowerZero a ha
    refine ⟨⟨fun t ↦ (hstep t).step,
      fun a t ha ↦ by rw [hcum a t ha, add_zero]; exact le_of_lt (hP.storageCap_pos a ha),
      fun a t ha ↦ by rw [hcum a t ha, add_zero]⟩,
      fun a t ↦ (hstep t).storageFlowZero a, fun a t ↦ (hstep t).storagePowerZero a,
      fun a t ↦ (hstep t).storagePumpZero a⟩

/-- The first-stage objective is the sum of the single-time-step objectives. -/
theorem decomp1Objective_eq_sum_step [Fintype A] (G : StorageNetwork V A)
    (P : StorageParams G n) (x : StorageState V A n) :
    decomp1Objective G P x = ∑ t : Fin n, decomp1StepObjective G P x t := by
  rfl

end Models

/-! ### Parallel Storage and Connector Assumptions -/

section Assumption

variable {V A : Type*} {n : ℕ}

/-- Structural and cost assumptions for parallel thermal storages: common pump efficiency,
bijective pairing `hArc`/`sArc` of parallel storage and heating arcs, unique return/supply
connector pipes `retArc`/`supArc`, and equal electric pump costs on paired storage/heating arcs. -/
structure StorageAssumption (G : StorageNetwork V A) (P : StorageParams G n) where
  /-- Common pump efficiency `η` shared by all heating and storage arcs. -/
  constEff : ℝ
  /-- The common pump efficiency is strictly positive. -/
  constEff_pos : 0 < constEff
  /-- All heating and storage arcs share the pump efficiency `constEff`. -/
  pumpEff_eq : ∀ a, G.kind a = .heating ∨ G.kind a = .storage → P.pumpEff a = constEff
  /-- Map sending each storage arc `a` to its unique parallel heating arc `h(a)`. -/
  hArc : A → A
  /-- Inverse map sending each heating arc to its unique parallel storage arc. -/
  sArc : A → A
  /-- `hArc a` is a heating arc for every storage arc `a`. -/
  hArc_heating : ∀ {a}, G.kind a = .storage → G.kind (hArc a) = .heating
  /-- `hArc a` shares the return endpoint `r(a)` of storage arc `a`. -/
  hArc_src : ∀ {a}, G.kind a = .storage → G.src (hArc a) = G.src a
  /-- `hArc a` shares the supply endpoint `s(a)` of storage arc `a`. -/
  hArc_tgt : ∀ {a}, G.kind a = .storage → G.tgt (hArc a) = G.tgt a
  /-- `sArc h` is a storage arc for every heating arc `h`. -/
  sArc_storage : ∀ {h}, G.kind h = .heating → G.kind (sArc h) = .storage
  /-- `hArc` is left-inverse to `sArc` on heating arcs. -/
  hArc_sArc : ∀ {h}, G.kind h = .heating → hArc (sArc h) = h
  /-- `sArc` is left-inverse to `hArc` on storage arcs. -/
  sArc_hArc : ∀ {a}, G.kind a = .storage → sArc (hArc a) = a
  /-- Unique return pipe `R(a)` entering the return endpoint `r(a)` of storage arc `a`. -/
  retArc : A → A
  /-- Unique supply pipe `S(a)` leaving the supply endpoint `s(a)` of storage arc `a`. -/
  supArc : A → A
  /-- `retArc a` is a return pipe for every storage arc `a`. -/
  retArc_kind : ∀ {a}, G.kind a = .storage → G.kind (retArc a) = .returnPipe
  /-- `retArc a` enters `r(a) = G.src a`. -/
  retArc_tgt : ∀ {a}, G.kind a = .storage → G.tgt (retArc a) = G.src a
  /-- `supArc a` is a supply pipe for every storage arc `a`. -/
  supArc_kind : ∀ {a}, G.kind a = .storage → G.kind (supArc a) = .supplyPipe
  /-- `supArc a` leaves `s(a) = G.tgt a`. -/
  supArc_src : ∀ {a}, G.kind a = .storage → G.src (supArc a) = G.tgt a
  /-- Every arc entering `r(a)` is `retArc a`. -/
  inArc_src_eq : ∀ {a e}, G.kind a = .storage → G.tgt e = G.src a → e = retArc a
  /-- Every arc leaving `r(a)` is either `a` or `hArc a`. -/
  outArc_src_eq : ∀ {a e}, G.kind a = .storage → G.src e = G.src a → e = a ∨ e = hArc a
  /-- Every arc entering `s(a)` is either `a` or `hArc a`. -/
  inArc_tgt_eq : ∀ {a e}, G.kind a = .storage → G.tgt e = G.tgt a → e = a ∨ e = hArc a
  /-- Every arc leaving `s(a)` is `supArc a`. -/
  outArc_tgt_eq : ∀ {a e}, G.kind a = .storage → G.src e = G.tgt a → e = supArc a
  /-- Storage and parallel heating arcs have equal electricity pump costs. -/
  elecCost_eq : ∀ {a}, G.kind a = .storage → ∀ t, P.elecCost a t = P.elecCost (hArc a) t

/-- Nonnegative forward flow direction on the unique connecting pipes `retArc a` and `supArc a` of
every storage arc `a`. -/
structure HasPositiveConnectorFlow {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x : StorageState V A n) : Prop where
  /-- Nonnegative mass flow on the return connector pipe `R(a)`. -/
  retFlow_nonneg : ∀ a t, G.kind a = .storage → 0 ≤ x.flow (H.retArc a) t
  /-- Forward direction indicator on `R(a)`. -/
  retDir : ∀ a t, G.kind a = .storage →
    x.bPos (H.retArc a) t = 1 ∧ x.bNeg (H.retArc a) t = 0
  /-- Nonnegative mass flow on the supply connector pipe `S(a)`. -/
  supFlow_nonneg : ∀ a t, G.kind a = .storage → 0 ≤ x.flow (H.supArc a) t
  /-- Forward direction indicator on `S(a)`. -/
  supDir : ∀ a t, G.kind a = .storage →
    x.bPos (H.supArc a) t = 1 ∧ x.bNeg (H.supArc a) t = 0

namespace StorageAssumption

variable {G : StorageNetwork V A} {P : StorageParams G n} (H : StorageAssumption G P)

/-- A storage arc is distinct from its parallel heating arc. -/
theorem ne_hArc {a : A} (ha : G.kind a = .storage) : a ≠ H.hArc a := by
  intro h
  have hk := H.hArc_heating ha
  rw [← h, ha] at hk
  exact StorageArcKind.noConfusion hk

include H in
/-- Distinct storage arcs have distinct return endpoints `r(a)`. -/
theorem src_storage_inj {a₁ a₂ : A}
    (h₁ : G.kind a₁ = .storage) (h₂ : G.kind a₂ = .storage) (heq : G.src a₁ = G.src a₂) :
    a₁ = a₂ := by
  rcases H.outArc_src_eq h₁ heq.symm with rfl | h
  · rfl
  · exfalso; have hk := H.hArc_heating h₁; rw [← h, h₂] at hk; exact StorageArcKind.noConfusion hk

include H in
/-- No pipe arc leaves the return endpoint `r(a)` of any storage arc. -/
theorem pipe_src_ne_storage_src {a e : A}
    (ha : G.kind a = .storage) (he : (G.kind e).isPipe = true) : G.src e ≠ G.src a := by
  intro h; rcases H.outArc_src_eq ha h with rfl | rfl <;> simp_all [H.hArc_heating]

/-- No demand arc leaves the return endpoint `r(a)` of any storage arc. -/
theorem demand_src_ne_storage_src {a e : A}
    (ha : G.kind a = .storage) (he : G.kind e = .demand) : G.src e ≠ G.src a := by
  intro h
  have hs₁ := G.endpoints_valid e; have hs₂ := G.endpoints_valid a
  rw [he] at hs₁; rw [ha] at hs₂; rw [h] at hs₁
  exact Bool.noConfusion (hs₁.1.symm.trans hs₂.1)

/-- The incoming arc set of `r(a)` is the singleton `{retArc a}`. -/
theorem inArcs_src [Fintype A] [DecidableEq V] {a : A}
    (ha : G.kind a = .storage) : G.inArcs (G.src a) = {H.retArc a} := by
  ext e
  simp only [G.mem_inArcs, Finset.mem_singleton]
  exact ⟨fun h ↦ H.inArc_src_eq ha h, fun h ↦ h ▸ H.retArc_tgt ha⟩

/-- The outgoing arc set of `r(a)` is `{a, hArc a}`. -/
theorem outArcs_src [Fintype A] [DecidableEq V] [DecidableEq A] {a : A}
    (ha : G.kind a = .storage) : G.outArcs (G.src a) = {a, H.hArc a} := by
  ext e
  simp only [G.mem_outArcs, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ H.outArc_src_eq ha h,
    fun h ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ H.hArc_src ha)⟩

/-- The incoming arc set of `s(a)` is `{a, hArc a}`. -/
theorem inArcs_tgt [Fintype A] [DecidableEq V] [DecidableEq A] {a : A}
    (ha : G.kind a = .storage) : G.inArcs (G.tgt a) = {a, H.hArc a} := by
  ext e
  simp only [G.mem_inArcs, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ H.inArc_tgt_eq ha h,
    fun h ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ H.hArc_tgt ha)⟩

/-- The outgoing arc set of `s(a)` is the singleton `{supArc a}`. -/
theorem outArcs_tgt [Fintype A] [DecidableEq V] {a : A}
    (ha : G.kind a = .storage) : G.outArcs (G.tgt a) = {H.supArc a} := by
  ext e
  simp only [G.mem_outArcs, Finset.mem_singleton]
  exact ⟨fun h ↦ H.outArc_tgt_eq ha h, fun h ↦ h ▸ H.supArc_src ha⟩

/-- Summing over heating arcs equals summing over storage arcs via `hArc`. -/
theorem sum_heatingArcs_eq_sum_storageArcs [Fintype A] (f : A → ℝ) :
    ∑ h ∈ G.heatingArcs, f h = ∑ a ∈ G.storageArcs, f (H.hArc a) := by
  symm
  refine Finset.sum_nbij H.hArc
    (fun a ha ↦ G.mem_heatingArcs.mpr (H.hArc_heating (G.mem_storageArcs.mp ha)))
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [← H.sArc_hArc (G.mem_storageArcs.mp ha₁),
        ← H.sArc_hArc (G.mem_storageArcs.mp ha₂), heq])
    (fun h hh ↦ ⟨H.sArc h, G.mem_storageArcs.mpr (H.sArc_storage (G.mem_heatingArcs.mp hh)),
      H.hArc_sArc (G.mem_heatingArcs.mp hh)⟩) (fun _ _ ↦ rfl)

/-- Flow conservation at `r(a)` expresses `flow (retArc a)` as `flow a + flow (hArc a)`. -/
theorem flow_retArc_eq [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hfc : ∀ v t, ∑ e ∈ G.outArcs v, x.flow e t - ∑ e ∈ G.inArcs v, x.flow e t = 0)
    {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    x.flow (H.retArc a) t = x.flow a t + x.flow (H.hArc a) t := by
  classical
  have h := hfc (G.src a) t
  rw [H.outArcs_src ha, H.inArcs_src ha, Finset.sum_pair (H.ne_hArc ha),
    Finset.sum_singleton] at h
  linarith

/-- Flow conservation at `s(a)` expresses `flow (supArc a)` as `flow a + flow (hArc a)`. -/
theorem flow_supArc_eq [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hfc : ∀ v t, ∑ e ∈ G.outArcs v, x.flow e t - ∑ e ∈ G.inArcs v, x.flow e t = 0)
    {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    x.flow (H.supArc a) t = x.flow a t + x.flow (H.hArc a) t := by
  classical
  have h := hfc (G.tgt a) t
  rw [H.outArcs_tgt ha, H.inArcs_tgt ha, Finset.sum_pair (H.ne_hArc ha),
    Finset.sum_singleton] at h
  linarith

/-- Simplified temperature mixing equation at `r(a)` under `HasPositiveConnectorFlow`. -/
theorem tempMix_src_iff [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hpos : HasPositiveConnectorFlow H x)
    (hfix : ∀ e t, G.kind e = .heating ∨ G.kind e = .demand →
      x.bPos e t = 1 ∧ x.bNeg e t = 0)
    {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    storageTempMixingEq G x (G.src a) t ↔
      (x.flow (H.retArc a) t - x.bNeg a t * x.flow a t) * x.nodeTemp (G.src a) t =
        x.flow (H.retArc a) t * x.endTemp (H.retArc a) t -
          x.bNeg a t * x.flow a t * x.endTemp a t := by
  classical
  rw [storageTempMixingEq_def, H.inArcs_src ha, H.outArcs_src ha, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_pair (H.ne_hArc ha), Finset.sum_pair (H.ne_hArc ha)]
  have hR := (hpos.retDir a t ha).1
  have hH := (hfix (H.hArc a) t (Or.inl (H.hArc_heating ha))).2
  simp only [hR, hH, one_mul, zero_mul, add_zero]

/-- Simplified temperature mixing equation at `s(a)` under `HasPositiveConnectorFlow`. -/
theorem tempMix_tgt_iff [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hpos : HasPositiveConnectorFlow H x)
    (hfix : ∀ e t, G.kind e = .heating ∨ G.kind e = .demand →
      x.bPos e t = 1 ∧ x.bNeg e t = 0)
    {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    storageTempMixingEq G x (G.tgt a) t ↔
      (x.bPos a t * x.flow a t + x.flow (H.hArc a) t) * x.nodeTemp (G.tgt a) t =
        x.bPos a t * x.flow a t * x.endTemp a t +
          x.flow (H.hArc a) t * x.endTemp (H.hArc a) t := by
  classical
  rw [storageTempMixingEq_def, H.inArcs_tgt ha, H.outArcs_tgt ha, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_pair (H.ne_hArc ha), Finset.sum_pair (H.ne_hArc ha)]
  have hS := (hpos.supDir a t ha).2
  have hH := (hfix (H.hArc a) t (Or.inl (H.hArc_heating ha))).1
  simp only [hS, hH, one_mul, zero_mul, sub_zero]

/-- Rewrite the full objective as a single sum over time steps and storage arcs using
`StorageAssumption`. -/
theorem fullObjective_eq_sum_storage [Fintype A] (x : StorageState V A n) :
    fullObjective G P x =
      ∑ t : Fin n, ∑ a ∈ G.storageArcs,
        (P.elecCost (H.hArc a) t * (x.pumpPower a t + x.pumpPower (H.hArc a) t) -
          P.heatCost (H.hArc a) t * x.heatPower (H.hArc a) t) := by
  rw [fullObjective_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [H.sum_heatingArcs_eq_sum_storageArcs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [H.elecCost_eq (G.mem_storageArcs.mp ha) t]
  ring

/-- Rewrite the first-stage objective as a sum over time steps and storage arcs. -/
theorem decomp1Objective_eq_sum_storage [Fintype A] (x : StorageState V A n) :
    decomp1Objective G P x =
      ∑ t : Fin n, ∑ a ∈ G.storageArcs,
        (P.elecCost (H.hArc a) t * x.pumpPower (H.hArc a) t -
          P.heatCost (H.hArc a) t * x.heatPower (H.hArc a) t) := by
  rw [decomp1Objective_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [decomp1StepObjective_def, H.sum_heatingArcs_eq_sum_storageArcs]

/-- Shared step-feasibility transfer when a state `y` agrees with a step-feasible state `x` on
pressures, on arcs outside `{storage, heating}`, and on node temperatures outside `{src a}`. -/
theorem stepFeasible_of_agree_away [Fintype A] [DecidableEq V]
    {x y : StorageState V A n} {t : Fin n}
    (hx : IsStepFeasible G P x t) (hpos : HasPositiveConnectorFlow H x)
    (hpress : ∀ v, y.pressure v t = x.pressure v t)
    (hflow_other : ∀ e, G.kind e ≠ .storage → G.kind e ≠ .heating → y.flow e t = x.flow e t)
    (hst_other : ∀ e, G.kind e ≠ .storage → G.kind e ≠ .heating →
      y.startTemp e t = x.startTemp e t)
    (het_other : ∀ e, G.kind e ≠ .storage → G.kind e ≠ .heating → y.endTemp e t = x.endTemp e t)
    (hbp_other : ∀ e, G.kind e ≠ .storage → y.bPos e t = x.bPos e t)
    (hbn_other : ∀ e, G.kind e ≠ .storage → y.bNeg e t = x.bNeg e t)
    (hnt_other : ∀ v, (∀ a, G.kind a = .storage → v ≠ G.src a) → y.nodeTemp v t = x.nodeTemp v t)
    (hfc_pair : ∀ a, G.kind a = .storage →
      y.flow a t + y.flow (H.hArc a) t = x.flow (H.retArc a) t ∧
      y.flow a t + y.flow (H.hArc a) t = x.flow (H.supArc a) t)
    (htm_src : ∀ a, G.kind a = .storage → storageTempMixingEq G y (G.src a) t)
    (htm_tgt : ∀ a, G.kind a = .storage → storageTempMixingEq G y (G.tgt a) t)
    (hpump : ∀ e, G.kind e = .heating ∨ G.kind e = .storage →
      y.pumpPower e t = (1 / (P.pumpEff e * P.waterDensity)) *
        (y.pressure (G.tgt e) t - y.pressure (G.src e) t) * y.flow e t)
    (hheat : ∀ a, G.kind a = .storage →
      y.heatPower (H.hArc a) t =
        P.heatCap * y.flow (H.hArc a) t *
          (y.nodeTemp (G.src a) t - y.endTemp (H.hArc a) t))
    (hstor : ∀ a, G.kind a = .storage →
      y.storagePower a t = P.heatCap * |y.flow a t| * (y.startTemp a t - y.endTemp a t) ∧
      y.storagePower a t * y.flow a t ≤ 0 ∧
      y.startTemp a t = y.nodeTemp (G.src a) t * y.bPos a t +
        y.nodeTemp (G.tgt a) t * y.bNeg a t ∧
      y.bPos a t + y.bNeg a t = 1 ∧
      (-P.maxFlow a t * y.bNeg a t ≤ y.flow a t ∧ y.flow a t ≤ P.maxFlow a t * y.bPos a t) ∧
      ((y.bPos a t = 0 ∨ y.bPos a t = 1) ∧ (y.bNeg a t = 0 ∨ y.bNeg a t = 1)) ∧
      P.ambientTemp ≤ y.nodeTemp (G.src a) t ∧
      P.ambientTemp ≤ y.endTemp a t)
    (hheat_bds : ∀ a, G.kind a = .storage →
      y.startTemp (H.hArc a) t = y.nodeTemp (G.src a) t ∧
      P.ambientTemp ≤ y.endTemp (H.hArc a) t ∧
      y.endTemp (H.hArc a) t ≤ P.maxTemp (H.hArc a) ∧
      0 ≤ y.pumpPower (H.hArc a) t ∧
      y.heatPower (H.hArc a) t ≤ 0 ∧
      0 ≤ y.flow (H.hArc a) t) :
    IsStepFeasible G P y t := by
  classical
  refine
    { flowCons := fun v ↦ ?_
      tempMix := fun v ↦ ?_
      pipePressure := fun e he ↦ ?_
      demandPressure := fun e he ↦ by rw [hpress, hpress]; exact hx.demandPressure e he
      pumpPowerEq := hpump
      pipeTemp := fun e he ↦ ?_
      demandHeat := fun e he ↦ ?_
      heatingHeat := fun e he ↦ ?_
      storageHeat := fun a ha ↦ (hstor a ha).1
      storageSign := fun a ha ↦ (hstor a ha).2.1
      startTempEq := fun e he ↦ ?_
      heatingStartTemp := fun e he ↦ ?_
      fixedDir := fun e he ↦ by
        have hns : G.kind e ≠ .storage := by rcases he with h | h <;> rw [h] <;> decide
        rw [hbp_other e hns, hbn_other e hns]; exact hx.fixedDir e he
      dirSum := fun e he ↦ ?_
      refPressureEq := by rw [hpress]; exact hx.refPressureEq
      flowBounds := fun e he ↦ ?_
      nodeTempLower := fun v ↦ ?_
      endTempLower := fun e ↦ ?_
      demandEndTemp := fun e he ↦ by
        rw [het_other e (by rw [he]; decide) (by rw [he]; decide)]; exact hx.demandEndTemp e he
      heatingEndTempUpper := fun e he ↦ by
        have h := (hheat_bds (H.sArc e) (H.sArc_storage he)).2.2.1; rwa [H.hArc_sArc he] at h
      heatingPumpNonneg := fun e he ↦ by
        have h := (hheat_bds (H.sArc e) (H.sArc_storage he)).2.2.2.1; rwa [H.hArc_sArc he] at h
      heatingHeatNonpos := fun e he ↦ by
        have h := (hheat_bds (H.sArc e) (H.sArc_storage he)).2.2.2.2.1; rwa [H.hArc_sArc he] at h
      fixedArcFlowNonneg := fun e he ↦ ?_
      dirBinary := fun e he ↦ ?_ }
  · by_cases hv : ∃ a, G.kind a = .storage ∧ v = G.src a
    · rcases hv with ⟨a, ha, rfl⟩
      have hkR := H.retArc_kind ha
      rw [H.outArcs_src ha, H.inArcs_src ha, Finset.sum_pair (H.ne_hArc ha), Finset.sum_singleton,
        hflow_other (H.retArc a) (by rw [hkR]; decide) (by rw [hkR]; decide),
        (hfc_pair a ha).1, sub_self]
    · by_cases hv' : ∃ a, G.kind a = .storage ∧ v = G.tgt a
      · rcases hv' with ⟨a, ha, rfl⟩
        have hkS := H.supArc_kind ha
        rw [H.outArcs_tgt ha, H.inArcs_tgt ha, Finset.sum_pair (H.ne_hArc ha), Finset.sum_singleton,
          hflow_other (H.supArc a) (by rw [hkS]; decide) (by rw [hkS]; decide),
          (hfc_pair a ha).2, sub_self]
      · have hOut : ∀ e ∈ G.outArcs v, y.flow e t = x.flow e t := fun e he ↦
          hflow_other e (fun hk ↦ hv ⟨e, hk, (G.mem_outArcs.mp he).symm⟩)
            (fun hk ↦ hv ⟨H.sArc e, H.sArc_storage hk, by
              rw [← H.hArc_src (H.sArc_storage hk), H.hArc_sArc hk]
              exact (G.mem_outArcs.mp he).symm⟩)
        have hIn : ∀ e ∈ G.inArcs v, y.flow e t = x.flow e t := fun e he ↦
          hflow_other e (fun hk ↦ hv' ⟨e, hk, (G.mem_inArcs.mp he).symm⟩)
            (fun hk ↦ hv' ⟨H.sArc e, H.sArc_storage hk, by
              rw [← H.hArc_tgt (H.sArc_storage hk), H.hArc_sArc hk]
              exact (G.mem_inArcs.mp he).symm⟩)
        rw [Finset.sum_congr rfl hOut, Finset.sum_congr rfl hIn]; exact hx.flowCons v
  · by_cases hv : ∃ a, G.kind a = .storage ∧ v = G.src a
    · rcases hv with ⟨a, ha, rfl⟩; exact htm_src a ha
    · by_cases hv' : ∃ a, G.kind a = .storage ∧ v = G.tgt a
      · rcases hv' with ⟨a, ha, rfl⟩; exact htm_tgt a ha
      · rw [storageTempMixingEq_def, hnt_other v fun a ha h ↦ hv ⟨a, ha, h⟩]
        have hIn : ∀ e ∈ G.inArcs v, y.bPos e t * y.flow e t = x.bPos e t * x.flow e t ∧
            y.bPos e t * y.flow e t * y.endTemp e t = x.bPos e t * x.flow e t * x.endTemp e t := by
          intro e he
          have hns : G.kind e ≠ .storage := fun hk ↦ hv' ⟨e, hk, (G.mem_inArcs.mp he).symm⟩
          have hnh : G.kind e ≠ .heating := fun hk ↦ hv' ⟨H.sArc e, H.sArc_storage hk, by
            rw [← H.hArc_tgt (H.sArc_storage hk), H.hArc_sArc hk]
            exact (G.mem_inArcs.mp he).symm⟩
          rw [hbp_other e hns, hflow_other e hns hnh, het_other e hns hnh]; exact ⟨rfl, rfl⟩
        have hOut : ∀ e ∈ G.outArcs v, y.bNeg e t * y.flow e t = x.bNeg e t * x.flow e t ∧
            y.bNeg e t * y.flow e t * y.endTemp e t = x.bNeg e t * x.flow e t * x.endTemp e t := by
          intro e he
          have hns : G.kind e ≠ .storage := fun hk ↦ hv ⟨e, hk, (G.mem_outArcs.mp he).symm⟩
          have hnh : G.kind e ≠ .heating := fun hk ↦ hv ⟨H.sArc e, H.sArc_storage hk, by
            rw [← H.hArc_src (H.sArc_storage hk), H.hArc_sArc hk]
            exact (G.mem_outArcs.mp he).symm⟩
          rw [hbn_other e hns, hflow_other e hns hnh, het_other e hns hnh]; exact ⟨rfl, rfl⟩
        rw [Finset.sum_congr rfl (fun e he ↦ (hIn e he).1),
          Finset.sum_congr rfl (fun e he ↦ (hOut e he).1),
          Finset.sum_congr rfl (fun e he ↦ (hIn e he).2),
          Finset.sum_congr rfl (fun e he ↦ (hOut e he).2)]
        exact hx.tempMix v
  · rw [hpress, hpress, hflow_other e (by intro h; simp [h] at he) (by intro h; simp [h] at he)]
    exact hx.pipePressure e he
  · have hns : G.kind e ≠ .storage := by intro h; simp [h] at he
    have hnh : G.kind e ≠ .heating := by intro h; simp [h] at he
    rw [hflow_other e hns hnh, hst_other e hns hnh, het_other e hns hnh]; exact hx.pipeTemp e he
  · rw [hflow_other e (by rw [he]; decide) (by rw [he]; decide),
      hnt_other (G.src e) fun a ha ↦ demand_src_ne_storage_src ha he]
    exact hx.demandHeat e he
  · have ha := H.sArc_storage he; have heq := H.hArc_sArc he
    have hsrc : G.src e = G.src (H.sArc e) := by simpa [heq] using H.hArc_src ha
    have h := hheat (H.sArc e) ha; rw [heq, ← hsrc] at h; exact h
  · by_cases hs : G.kind e = .storage
    · exact (hstor e hs).2.2.1
    · have hp : (G.kind e).isPipe = true := by cases hk : G.kind e <;> simp_all
      have hnh : G.kind e ≠ .heating := by intro h; simp [h] at hp
      rw [hst_other e hs hnh, hbp_other e hs, hbn_other e hs,
        hnt_other (G.src e) fun a ha ↦ H.pipe_src_ne_storage_src ha hp]
      by_cases htgt : ∃ a, G.kind a = .storage ∧ G.tgt e = G.src a
      · rcases htgt with ⟨a, ha, hteq⟩
        have hR : e = H.retArc a := H.inArc_src_eq ha hteq; subst hR
        have hbn0 : x.bNeg (H.retArc a) t = 0 := (hpos.retDir a t ha).2
        have hxst := hx.startTempEq (H.retArc a) he
        rw [hbn0, mul_zero, add_zero] at hxst ⊢; exact hxst
      · rw [hnt_other (G.tgt e) fun a ha h ↦ htgt ⟨a, ha, h⟩]; exact hx.startTempEq e he
  · have ha := H.sArc_storage he; have heq := H.hArc_sArc he
    have hsrc : G.src e = G.src (H.sArc e) := by simpa [heq] using H.hArc_src ha
    have h := (hheat_bds (H.sArc e) ha).1; rw [heq, ← hsrc] at h; exact h
  · by_cases hs : G.kind e = .storage
    · exact (hstor e hs).2.2.2.1
    · rw [hbp_other e hs, hbn_other e hs]; exact hx.dirSum e he
  · by_cases hs : G.kind e = .storage
    · exact (hstor e hs).2.2.2.2.1
    · rw [hflow_other e hs (by intro h; simp [h] at he), hbp_other e hs, hbn_other e hs]
      exact hx.flowBounds e he
  · by_cases hv : ∃ a, G.kind a = .storage ∧ v = G.src a
    · rcases hv with ⟨a, ha, rfl⟩; exact (hstor a ha).2.2.2.2.2.2.1
    · rw [hnt_other v fun a ha h ↦ hv ⟨a, ha, h⟩]; exact hx.nodeTempLower v
  · by_cases hs : G.kind e = .storage
    · exact (hstor e hs).2.2.2.2.2.2.2
    · by_cases hh : G.kind e = .heating
      · have h := (hheat_bds (H.sArc e) (H.sArc_storage hh)).2.1; rwa [H.hArc_sArc hh] at h
      · rw [het_other e hs hh]; exact hx.endTempLower e
  · rcases he with hd | hh
    · rw [hflow_other e (by rw [hd]; decide) (by rw [hd]; decide)]
      exact hx.fixedArcFlowNonneg e (Or.inl hd)
    · have h := (hheat_bds (H.sArc e) (H.sArc_storage hh)).2.2.2.2.2; rwa [H.hArc_sArc hh] at h
  · by_cases hs : G.kind e = .storage
    · exact (hstor e hs).2.2.2.2.2.1
    · rw [hbp_other e hs, hbn_other e hs]; exact hx.dirBinary e he

end StorageAssumption

/-! ### Second-Stage Models `(D'')` and Solution Merging -/

/-- Literal feasibility predicate for the second-stage storage scheduling model `(D'')` using a
first-stage solution `x'` as input. -/
structure IsDecomp2LiteralFeasible {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x' x'' : StorageState V A n) : Prop where
  /-- Storage thermal power equation on every storage arc. -/
  storageHeat : ∀ a t, G.kind a = .storage →
    x''.storagePower a t = P.heatCap * |x''.flow a t| * (x''.startTemp a t - x''.endTemp a t)
  /-- Heating power equation on every parallel heating arc. -/
  heatingHeat : ∀ a t, G.kind a = .storage →
    x''.heatPower (H.hArc a) t =
      P.heatCap * x''.flow (H.hArc a) t *
        (x''.startTemp (H.hArc a) t - x''.endTemp (H.hArc a) t)
  /-- Combined pump power equation on each parallel storage-heating pair. -/
  pumpPowerSum : ∀ a t, G.kind a = .storage →
    x''.pumpPower a t + x''.pumpPower (H.hArc a) t =
      (1 / (H.constEff * P.waterDensity)) *
        (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) *
        (x''.flow a t + x''.flow (H.hArc a) t)
  /-- Nonnegative cumulative storage energy level. -/
  storageCapLower : ∀ a t, G.kind a = .storage →
    0 ≤ P.storageCap a + cumStoragePower x'' a t
  /-- Cumulative storage energy level does not exceed capacity. -/
  storageCapUpper : ∀ a t, G.kind a = .storage →
    P.storageCap a + cumStoragePower x'' a t ≤ P.storageCap a
  /-- Sign coupling between storage power and storage flow. -/
  storageSign : ∀ a t, G.kind a = .storage → x''.storagePower a t * x''.flow a t ≤ 0
  /-- Cost-balance coupling with the first-stage solution `x'`. -/
  costBalance : ∀ a t, G.kind a = .storage →
    P.elecCost a t * (x''.pumpPower a t + x''.pumpPower (H.hArc a) t) -
        P.heatCost (H.hArc a) t * (x''.storagePower a t + x''.heatPower (H.hArc a) t) =
      P.elecCost (H.hArc a) t * x'.pumpPower (H.hArc a) t -
        P.heatCost (H.hArc a) t * x'.heatPower (H.hArc a) t
  /-- Total flow on storage and parallel heating matches the first-stage heating flow. -/
  flowSum : ∀ a t, G.kind a = .storage →
    x''.flow a t + x''.flow (H.hArc a) t = x'.flow (H.hArc a) t
  /-- Cleared-denominator temperature mixing at the return endpoint `r(a)`. -/
  tempMixSrc : ∀ a t, G.kind a = .storage →
    (x'.flow (H.retArc a) t - x''.bNeg a t * x''.flow a t) * x''.nodeTemp (G.src a) t =
      x'.flow (H.retArc a) t * x'.endTemp (H.retArc a) t -
        x''.bNeg a t * x''.flow a t * x''.endTemp a t
  /-- Cleared-denominator temperature mixing at the supply endpoint `s(a)`. -/
  tempMixTgt : ∀ a t, G.kind a = .storage →
    (x''.bPos a t * x''.flow a t + x''.flow (H.hArc a) t) * x''.nodeTemp (G.tgt a) t =
      x''.bPos a t * x''.flow a t * x''.endTemp a t +
        x''.flow (H.hArc a) t * x''.endTemp (H.hArc a) t
  /-- Direction-dependent start temperature on storage arcs. -/
  startTempEq : ∀ a t, G.kind a = .storage →
    x''.startTemp a t =
      x''.nodeTemp (G.src a) t * x''.bPos a t + x''.nodeTemp (G.tgt a) t * x''.bNeg a t
  /-- Flow direction indicators sum to `1` on storage arcs. -/
  dirSum : ∀ a t, G.kind a = .storage → x''.bPos a t + x''.bNeg a t = 1
  /-- Flow-direction big-M bounds on storage arcs. -/
  flowBounds : ∀ a t, G.kind a = .storage →
    -P.maxFlow a t * x''.bNeg a t ≤ x''.flow a t ∧
      x''.flow a t ≤ P.maxFlow a t * x''.bPos a t
  /-- Binary restriction on flow direction indicators for storage arcs. -/
  dirBinary : ∀ a t, G.kind a = .storage →
    (x''.bPos a t = 0 ∨ x''.bPos a t = 1) ∧ (x''.bNeg a t = 0 ∨ x''.bNeg a t = 1)

/-- Bound-complete second-stage feasibility extending `IsDecomp2LiteralFeasible` with the
individual pump equations, heating start-temperature identification, supply node temperature
matching, and variable bounds needed for merging into `IsFullFeasible`. -/
structure IsDecomp2BoundedFeasible {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x' x'' : StorageState V A n) : Prop where
  /-- All literal constraints of `(D'')`. -/
  literal : IsDecomp2LiteralFeasible H x' x''
  /-- Individual pump power equation on each storage arc. -/
  storagePumpEq : ∀ a t, G.kind a = .storage →
    x''.pumpPower a t = (1 / (H.constEff * P.waterDensity)) *
      (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) * x''.flow a t
  /-- Individual pump power equation on each parallel heating arc. -/
  heatingPumpEq : ∀ a t, G.kind a = .storage →
    x''.pumpPower (H.hArc a) t = (1 / (H.constEff * P.waterDensity)) *
      (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) * x''.flow (H.hArc a) t
  /-- Heating start temperature equals the return node temperature `T_{r(a),t}''`. -/
  heatingStartTemp : ∀ a t, G.kind a = .storage →
    x''.startTemp (H.hArc a) t = x''.nodeTemp (G.src a) t
  /-- Supply node temperature matches the first-stage value so downstream pipe `S(a)` is
  preserved. -/
  tgtTempEq : ∀ a t, G.kind a = .storage →
    x''.nodeTemp (G.tgt a) t = x'.nodeTemp (G.tgt a) t
  /-- Ambient temperature lower bound at `r(a)`. -/
  srcTempLower : ∀ a t, G.kind a = .storage → P.ambientTemp ≤ x''.nodeTemp (G.src a) t
  /-- Ambient temperature lower bound on storage outlet temperature. -/
  storageEndTempLower : ∀ a t, G.kind a = .storage → P.ambientTemp ≤ x''.endTemp a t
  /-- Ambient temperature lower bound on heating outlet temperature. -/
  heatingEndTempLower : ∀ a t, G.kind a = .storage → P.ambientTemp ≤ x''.endTemp (H.hArc a) t
  /-- Upper outlet temperature bound on parallel heating arcs. -/
  heatingEndTempUpper : ∀ a t, G.kind a = .storage →
    x''.endTemp (H.hArc a) t ≤ P.maxTemp (H.hArc a)
  /-- Nonnegative electric pump power on parallel heating arcs. -/
  heatingPumpNonneg : ∀ a t, G.kind a = .storage → 0 ≤ x''.pumpPower (H.hArc a) t
  /-- Nonpositive heating power on parallel heating arcs. -/
  heatingHeatNonpos : ∀ a t, G.kind a = .storage → x''.heatPower (H.hArc a) t ≤ 0
  /-- Nonnegative mass flow on parallel heating arcs. -/
  heatingFlowNonneg : ∀ a t, G.kind a = .storage → 0 ≤ x''.flow (H.hArc a) t

/-- Merge a first-stage solution `x'` and a second-stage solution `x''` by overwriting
variables on storage arcs, heating arcs, and their endpoints `r(a), s(a)` with values from `x''`
while keeping pressures and all other network variables from `x'`. -/
noncomputable def mergeSolution {G : StorageNetwork V A} {P : StorageParams G n}
    (_H : StorageAssumption G P) (x' x'' : StorageState V A n) : StorageState V A n := by
  classical
  exact
    { flow := fun e t ↦
        if G.kind e = .storage ∨ G.kind e = .heating then x''.flow e t else x'.flow e t
      pressure := x'.pressure
      nodeTemp := fun v t ↦
        if (∃ a, G.kind a = .storage ∧ (v = G.src a ∨ v = G.tgt a)) then
          x''.nodeTemp v t
        else x'.nodeTemp v t
      startTemp := fun e t ↦
        if G.kind e = .storage ∨ G.kind e = .heating then x''.startTemp e t else x'.startTemp e t
      endTemp := fun e t ↦
        if G.kind e = .storage ∨ G.kind e = .heating then x''.endTemp e t else x'.endTemp e t
      bPos := fun e t ↦
        if G.kind e = .storage then x''.bPos e t else x'.bPos e t
      bNeg := fun e t ↦
        if G.kind e = .storage then x''.bNeg e t else x'.bNeg e t
      heatPower := fun e t ↦
        if G.kind e = .heating then x''.heatPower e t else x'.heatPower e t
      storagePower := fun e t ↦
        if G.kind e = .storage then x''.storagePower e t else x'.storagePower e t
      pumpPower := fun e t ↦
        if G.kind e = .storage ∨ G.kind e = .heating then x''.pumpPower e t else x'.pumpPower e t }

section MergeLemmas

variable {G : StorageNetwork V A} {P : StorageParams G n} (H : StorageAssumption G P)
variable (x' x'' : StorageState V A n)

@[simp, grind =] theorem mergeSolution_pressure (v : V) (t : Fin n) :
    (mergeSolution H x' x'').pressure v t = x'.pressure v t := by
  classical
  rfl

@[simp, grind =] theorem mergeSolution_flow (e : A) (t : Fin n) :
    (mergeSolution H x' x'').flow e t =
      if G.kind e = .storage ∨ G.kind e = .heating then
        x''.flow e t
      else x'.flow e t := by
  classical
  rfl

@[simp, grind =] theorem mergeSolution_pumpPower (e : A) (t : Fin n) :
    (mergeSolution H x' x'').pumpPower e t =
      if G.kind e = .storage ∨ G.kind e = .heating then
        x''.pumpPower e t
      else x'.pumpPower e t := by
  classical
  rfl

private theorem ms_nt_src {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    (mergeSolution H x' x'').nodeTemp (G.src a) t = x''.nodeTemp (G.src a) t := by
  classical
  dsimp [mergeSolution]; split_ifs with h
  · rfl
  · exact absurd ⟨a, ha, Or.inl rfl⟩ h

private theorem ms_nt_tgt {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    (mergeSolution H x' x'').nodeTemp (G.tgt a) t = x''.nodeTemp (G.tgt a) t := by
  classical
  dsimp [mergeSolution]; split_ifs with h
  · rfl
  · exact absurd ⟨a, ha, Or.inr rfl⟩ h

/-- The full objective of the merged solution equals the second-stage objective of `x''`. -/
theorem fullObjective_mergeSolution [Fintype A] :
    fullObjective G P (mergeSolution H x' x'') = decomp2Objective G P x'' := by
  classical
  rw [decomp2Objective_eq_fullObjective, fullObjective_def, fullObjective_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    simp [mergeSolution, G.mem_heatingArcs.mp hh]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [mergeSolution, G.mem_storageArcs.mp ha]

/-- Merging preserves positive connector flow on `R(a)` and `S(a)`. -/
theorem hasPositiveConnectorFlow_mergeSolution
    (hpos : HasPositiveConnectorFlow H x') :
    HasPositiveConnectorFlow H (mergeSolution H x' x'') := by
  classical
  exact
    { retFlow_nonneg := fun a t ha ↦ by
        simpa [mergeSolution, H.retArc_kind ha] using hpos.retFlow_nonneg a t ha
      retDir := fun a t ha ↦ by simpa [mergeSolution, H.retArc_kind ha] using hpos.retDir a t ha
      supFlow_nonneg := fun a t ha ↦ by
        simpa [mergeSolution, H.supArc_kind ha] using hpos.supFlow_nonneg a t ha
      supDir := fun a t ha ↦ by simpa [mergeSolution, H.supArc_kind ha] using hpos.supDir a t ha }

/-- Merging a first-stage solution `x'` (with positive connector flows) and a bound-complete
second-stage solution `x''` yields a feasible solution of the full time-dependent optimization
model with storages. -/
theorem isFullFeasible_mergeSolution [Fintype A] [DecidableEq V]
    (hx' : IsDecomp1Feasible G P x') (hpos : HasPositiveConnectorFlow H x')
    (hx'' : IsDecomp2BoundedFeasible H x' x'') :
    IsFullFeasible G P (mergeSolution H x' x'') := by
  classical
  have hpos_m := hasPositiveConnectorFlow_mergeSolution H x' x'' hpos
  have hfix_m : ∀ e t, G.kind e = .heating ∨ G.kind e = .demand →
      (mergeSolution H x' x'').bPos e t = 1 ∧ (mergeSolution H x' x'').bNeg e t = 0 := by
    intro e t he
    have hns : G.kind e ≠ .storage := by rcases he with h | h <;> rw [h] <;> decide
    simpa [mergeSolution, hns] using (hx'.full.step t).fixedDir e he
  have hcum : ∀ e t, G.kind e = .storage →
      cumStoragePower (mergeSolution H x' x'') e t = cumStoragePower x'' e t := fun e t he ↦ by
    rw [cumStoragePower_def, cumStoragePower_def]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mergeSolution, he]
  refine ⟨fun t ↦ H.stepFeasible_of_agree_away (hx'.full.step t) hpos (fun _ ↦ rfl)
    (fun e hs hh ↦ by simp [mergeSolution, hs, hh])
    (fun e hs hh ↦ by simp [mergeSolution, hs, hh])
    (fun e hs hh ↦ by simp [mergeSolution, hs, hh])
    (fun e hs ↦ by simp [mergeSolution, hs]) (fun e hs ↦ by simp [mergeSolution, hs])
    (fun v hne ↦ by
      dsimp [mergeSolution]; split_ifs with h
      · rcases h with ⟨a, ha, rfl | rfl⟩
        · exact absurd rfl (hne a ha)
        · exact hx''.tgtTempEq a t ha
      · rfl)
    (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun e he ↦ ?_) (fun a ha ↦ ?_)
    (fun a ha ↦ ?_) (fun a ha ↦ ?_),
    fun e t he ↦ by rw [hcum e t he]; exact hx''.literal.storageCapLower e t he,
    fun e t he ↦ by rw [hcum e t he]; exact hx''.literal.storageCapUpper e t he⟩
  · have hR := H.flow_retArc_eq (fun u s ↦ (hx'.full.step s).flowCons u) ha t
    have hS := H.flow_supArc_eq (fun u s ↦ (hx'.full.step s).flowCons u) ha t
    rw [hx'.storageFlowZero a t ha, zero_add] at hR hS
    simp [mergeSolution, ha, H.hArc_heating ha, hx''.literal.flowSum a t ha, hR, hS]
  · rw [H.tempMix_src_iff hpos_m hfix_m ha t, ms_nt_src H x' x'' ha t]
    simpa [mergeSolution, ha, H.retArc_kind ha] using hx''.literal.tempMixSrc a t ha
  · rw [H.tempMix_tgt_iff hpos_m hfix_m ha t, ms_nt_tgt H x' x'' ha t]
    simpa [mergeSolution, ha, H.hArc_heating ha] using hx''.literal.tempMixTgt a t ha
  · rcases he with hh | hs
    · have ha := H.sArc_storage hh; have heq := H.hArc_sArc hh
      have hsrc : G.src e = G.src (H.sArc e) := by simpa [heq] using H.hArc_src ha
      have htgt : G.tgt e = G.tgt (H.sArc e) := by simpa [heq] using H.hArc_tgt ha
      have hp := hx''.heatingPumpEq (H.sArc e) t ha; rw [heq] at hp
      simpa [mergeSolution, hh, H.pumpEff_eq e (Or.inl hh), hsrc, htgt] using hp
    · simpa [mergeSolution, hs, H.pumpEff_eq e (Or.inr hs)] using hx''.storagePumpEq e t hs
  · rw [ms_nt_src H x' x'' ha t]
    have hq := hx''.literal.heatingHeat a t ha
    rw [hx''.heatingStartTemp a t ha] at hq
    simpa [mergeSolution, H.hArc_heating ha] using hq
  · rw [ms_nt_src H x' x'' ha t, ms_nt_tgt H x' x'' ha t]
    simp only [mergeSolution, ha, true_or, ↓reduceIte]
    exact ⟨hx''.literal.storageHeat a t ha, hx''.literal.storageSign a t ha,
      hx''.literal.startTempEq a t ha, hx''.literal.dirSum a t ha,
      hx''.literal.flowBounds a t ha, hx''.literal.dirBinary a t ha,
      hx''.srcTempLower a t ha, hx''.storageEndTempLower a t ha⟩
  · rw [ms_nt_src H x' x'' ha t]
    simp only [mergeSolution, H.hArc_heating ha, or_true, ↓reduceIte]
    exact ⟨hx''.heatingStartTemp a t ha, hx''.heatingEndTempLower a t ha,
      hx''.heatingEndTempUpper a t ha, hx''.heatingPumpNonneg a t ha,
      hx''.heatingHeatNonpos a t ha, hx''.heatingFlowNonneg a t ha⟩

end MergeLemmas

end Assumption

end Papers.arxiv_2608_18046.DistrictHeating.Storage
