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

public import PaperLib.Analysis.ODE.PipeFlow.Momentum
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Stationary District Heating Network Definitions and Physical Laws

This module formalizes the foundational graph structure, physical laws, stationary MINLP
formulation, and algebraic helper lemmas for flexible district heating networks (DHNs).

1. **Graph partition and incidence structure (`NetworkPart`, `ArcKind`, `HeatingNetwork`)**:
   supply/return node bipartition, four-way arc classification (supply pipes, return pipes,
   heating arcs, demand arcs), finite incidence sets, simplicity, canonical bridge to
   `TauCeti.Assignment` / `TauCeti.excessAt` / `TauCeti.IsCirculation`, the mass-balance
   linear map `massBalanceMap` of rank $|V| - 1$ for weakly connected networks, and the
   stationary variable/equation degree-of-freedom count.
2. **Physical laws and pipe-flow bridge (`dhnNikuradseFriction`, `pipeResistance`,
   `exactPipeEndTemp`, `approxPipeEndTemp`)**: Nikuradse's friction factor with diameter and
   roughness monotonicity, pipe hydraulic resistance bridged directly to
   `PipeFlow.pipeDropRate`, exact exponential and first-order Taylor thermal pipe laws,
   comparison bound, and lower flow-rate bound / ambient-temperature limit.
3. **Stationary parameters, state, feasibility, and Appendix A check (`StationaryParams`,
   `StationaryState`, `tempMixingEq`, `stationaryObjective`, `IsStationaryFeasible`)**:
   the complete stationary optimization formulation (mass conservation, temperature mixing,
   hydraulic momentum, thermal loss, supplier/demand energy, pressure bounds, binary flow
   directions), binary direction algebra, and the corrected Appendix A thermal pipe expansion.

## Main declarations

- `DistrictHeating.NetworkPart`, `DistrictHeating.ArcKind`, `DistrictHeating.ArcKind.isPipe`.
- `DistrictHeating.HeatingNetwork`, `DistrictHeating.HeatingNetwork.IsSimple`,
  `DistrictHeating.HeatingNetwork.Hom`, `DistrictHeating.HeatingNetwork.toAssignment`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.IsWeaklyConnected`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.excessAt_toAssignment`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.isCirculation_toAssignment_iff`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.massBalanceMap`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.range_massBalanceMap_eq_sum_zero`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.finrank_range_massBalanceMap`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.stationaryVarCount`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.stationaryEqCount`,
  `Papers.arxiv_2608_18046.DistrictHeating.HeatingNetwork.stationaryDegreesOfFreedom`.
- `DistrictHeating.dhnNikuradseFriction`, `DistrictHeating.pipeResistance`,
  `Papers.arxiv_2608_18046.DistrictHeating.pipeResistance_mul_flow_eq_pipeDropRate_mul_length`,
  `DistrictHeating.exactPipeEndTemp`, `DistrictHeating.approxPipeEndTemp`,
  `Papers.arxiv_2608_18046.DistrictHeating.approxPipeEndTemp_le_exactPipeEndTemp`,
  `Papers.arxiv_2608_18046.DistrictHeating.approxPipeEndTemp_iff_mul_abs`,
  `Papers.arxiv_2608_18046.DistrictHeating.abs_flow_ge_of_tempApprox`,
  `Papers.arxiv_2608_18046.DistrictHeating.tendsto_approxPipeEndTemp_ambient`.
- `DistrictHeating.StationaryParams`, `DistrictHeating.StationaryParams.IsPhysical`,
  `DistrictHeating.StationaryState`, `DistrictHeating.tempMixingEq`,
  `DistrictHeating.stationaryObjective`, `DistrictHeating.IsStationaryFeasible`,
  `Papers.arxiv_2608_18046.DistrictHeating.implemented_tpipe_corrected`.

## Source correspondence

- `heatnetpaper.tex` (`arXiv:2608.18046`):
  - Section 2.1 (`tab:sets`, `tab:vars`, `tab:parameters`): `NetworkPart`, `ArcKind`,
    `HeatingNetwork`, `HeatingNetwork.IsSimple`, `StationaryParams`, `StationaryState`.
  - Section 2.2 (`eq:Nikuradse`): `dhnNikuradseFriction`, `pipeResistance`,
    `pipeResistance_mul_flow_eq_pipeDropRate_mul_length`, `HeatingNetwork.massBalanceMap`.
  - Section 2.3 (`eq:texp`, `eq:TempApprox1`, `eq:TempApprox`, Remark 2, `eq:TemperatureMixing`):
    `exactPipeEndTemp`, `approxPipeEndTemp`, `approxPipeEndTemp_le_exactPipeEndTemp`,
    `approxPipeEndTemp_iff_mul_abs`, `abs_flow_ge_of_tempApprox`,
    `tendsto_approxPipeEndTemp_ambient`, `tempMixingEq`.
  - Section 2.6 (`sec:OptModel`, `eq:objective`–`eq:binary`, Degrees of Freedom):
    `stationaryObjective`, `IsStationaryFeasible`,
    `HeatingNetwork.finrank_range_massBalanceMap`, `HeatingNetwork.stationaryDegreesOfFreedom`.
  - Appendix A (`sec:ImplementedModel`): `implemented_tpipe_corrected`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18046.DistrictHeating

open Finset Filter
open scoped BigOperators Topology

/-! ### 1. Graph Partition, Incidence Sets, and Connectivity -/

section NetworkGraph

/-- Partition of heating-network vertices into the supply part and the return part. -/
inductive NetworkPart : Type
  /-- Vertex belonging to the supply network. -/
  | supply
  /-- Vertex belonging to the return network. -/
  | returnPart
  deriving DecidableEq

/-- The two network parts form a finite type. -/
instance : Fintype NetworkPart := derive_fintype% _

/-- Four-way classification of directed arcs in a district heating network. -/
inductive ArcKind : Type
  /-- Pipe arc inside the supply network. -/
  | supplyPipe
  /-- Pipe arc inside the return network. -/
  | returnPipe
  /-- Heating arc representing a supplier, directed from return to supply. -/
  | heating
  /-- Demand arc representing a consumer, directed from supply to return. -/
  | demand
  deriving DecidableEq

/-- The four arc kinds form a finite type. -/
instance : Fintype ArcKind := derive_fintype% _

/-- Boolean indicator testing whether an arc kind represents a pipe (`supplyPipe` or
`returnPipe`). -/
def ArcKind.isPipe : ArcKind → Bool
  | .supplyPipe => true
  | .returnPipe => true
  | .heating => false
  | .demand => false

@[simp, grind =] theorem ArcKind.isPipe_supplyPipe : ArcKind.supplyPipe.isPipe = true := rfl
@[simp, grind =] theorem ArcKind.isPipe_returnPipe : ArcKind.returnPipe.isPipe = true := rfl
@[simp, grind =] theorem ArcKind.isPipe_heating : ArcKind.heating.isPipe = false := rfl
@[simp, grind =] theorem ArcKind.isPipe_demand : ArcKind.demand.isPipe = false := rfl

/-- Characterization of pipe arc kinds as either `supplyPipe` or `returnPipe`. -/
theorem ArcKind.isPipe_eq_true_iff (k : ArcKind) :
    k.isPipe = true ↔ k = .supplyPipe ∨ k = .returnPipe := by cases k <;> simp

/-- Characterization of non-pipe arc kinds as either `heating` or `demand`. -/
theorem ArcKind.isPipe_eq_false_iff (k : ArcKind) :
    k.isPipe = false ↔ k = .heating ∨ k = .demand := by cases k <;> simp

/-- A directed district heating network graph with vertex type `V` and arc type `A`, partitioned
into supply and return vertices and into supply pipes, return pipes, heating arcs, and demand
arcs with consistent endpoint orientations. -/
structure HeatingNetwork (V A : Type*) where
  /-- Assignment of each node to the supply or return part. -/
  part : V → NetworkPart
  /-- Source (tail) node of each directed arc. -/
  src : A → V
  /-- Target (head) node of each directed arc. -/
  tgt : A → V
  /-- Structural kind of each arc. -/
  kind : A → ArcKind
  /-- Supply pipes connect supply nodes to supply nodes. -/
  src_tgt_of_supplyPipe :
    ∀ {a}, kind a = .supplyPipe → part (src a) = .supply ∧ part (tgt a) = .supply
  /-- Return pipes connect return nodes to return nodes. -/
  src_tgt_of_returnPipe :
    ∀ {a}, kind a = .returnPipe → part (src a) = .returnPart ∧ part (tgt a) = .returnPart
  /-- Heating arcs are directed from the return part to the supply part. -/
  src_tgt_of_heating :
    ∀ {a}, kind a = .heating → part (src a) = .returnPart ∧ part (tgt a) = .supply
  /-- Demand arcs are directed from the supply part to the return part. -/
  src_tgt_of_demand :
    ∀ {a}, kind a = .demand → part (src a) = .supply ∧ part (tgt a) = .returnPart

namespace HeatingNetwork

variable {V A : Type*}

/-- Simplicity of a heating network: no self-loops and no parallel or antiparallel arcs. -/
def IsSimple (G : HeatingNetwork V A) : Prop :=
  (∀ a, G.src a ≠ G.tgt a) ∧
    ∀ a₁ a₂, (G.src a₁ = G.src a₂ ∧ G.tgt a₁ = G.tgt a₂) ∨
      (G.src a₁ = G.tgt a₂ ∧ G.tgt a₁ = G.src a₂) → a₁ = a₂

/-- Definitional expansion of `HeatingNetwork.IsSimple`. -/
theorem isSimple_iff (G : HeatingNetwork V A) :
    G.IsSimple ↔
      (∀ a, G.src a ≠ G.tgt a) ∧
        ∀ a₁ a₂, (G.src a₁ = G.src a₂ ∧ G.tgt a₁ = G.tgt a₂) ∨
          (G.src a₁ = G.tgt a₂ ∧ G.tgt a₁ = G.src a₂) → a₁ = a₂ := Iff.rfl

section Finsets

/-- The finite set of supply nodes $V_S \subseteq V$. -/
def supplyNodes [Fintype V] (G : HeatingNetwork V A) : Finset V :=
  Finset.univ.filter fun v ↦ G.part v = .supply
/-- The finite set of return nodes $V_R \subseteq V$. -/
def returnNodes [Fintype V] (G : HeatingNetwork V A) : Finset V :=
  Finset.univ.filter fun v ↦ G.part v = .returnPart
/-- The finite set of supply pipe arcs $A_S \subseteq A$. -/
def supplyPipes [Fintype A] (G : HeatingNetwork V A) : Finset A :=
  Finset.univ.filter fun a ↦ G.kind a = .supplyPipe
/-- The finite set of return pipe arcs $A_R \subseteq A$. -/
def returnPipes [Fintype A] (G : HeatingNetwork V A) : Finset A :=
  Finset.univ.filter fun a ↦ G.kind a = .returnPipe
/-- The finite set of pipe arcs $A_{\mathrm{pipe}} = A_S \cup A_R \subseteq A$. -/
def pipeArcs [Fintype A] (G : HeatingNetwork V A) : Finset A :=
  Finset.univ.filter fun a ↦ (G.kind a).isPipe = true
/-- The finite set of heating (supplier) arcs $A_H \subseteq A$. -/
def heatingArcs [Fintype A] (G : HeatingNetwork V A) : Finset A :=
  Finset.univ.filter fun a ↦ G.kind a = .heating
/-- The finite set of demand (consumer) arcs $A_D \subseteq A$. -/
def demandArcs [Fintype A] (G : HeatingNetwork V A) : Finset A :=
  Finset.univ.filter fun a ↦ G.kind a = .demand
/-- The finite set $\delta^+(v)$ of arcs leaving node `v`. -/
def outArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.src a = v
/-- The finite set $\delta^-(v)$ of arcs entering node `v`. -/
def inArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.tgt a = v
/-- The finite set $\delta_S^+(v)$ of supply pipe arcs leaving node `v`. -/
def outSupplyArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.src a = v ∧ G.kind a = .supplyPipe
/-- The finite set $\delta_S^-(v)$ of supply pipe arcs entering node `v`. -/
def inSupplyArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.tgt a = v ∧ G.kind a = .supplyPipe
/-- The finite set $\delta_R^+(v)$ of return pipe arcs leaving node `v`. -/
def outReturnArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.src a = v ∧ G.kind a = .returnPipe
/-- The finite set $\delta_R^-(v)$ of return pipe arcs entering node `v`. -/
def inReturnArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (v : V) : Finset A :=
  Finset.univ.filter fun a ↦ G.tgt a = v ∧ G.kind a = .returnPipe

@[simp, grind =] theorem mem_supplyNodes [Fintype V] (G : HeatingNetwork V A) {v : V} :
    v ∈ G.supplyNodes ↔ G.part v = .supply := by simp [supplyNodes]
@[simp, grind =] theorem mem_returnNodes [Fintype V] (G : HeatingNetwork V A) {v : V} :
    v ∈ G.returnNodes ↔ G.part v = .returnPart := by simp [returnNodes]
@[simp, grind =] theorem mem_supplyPipes [Fintype A] (G : HeatingNetwork V A) {a : A} :
    a ∈ G.supplyPipes ↔ G.kind a = .supplyPipe := by simp [supplyPipes]
@[simp, grind =] theorem mem_returnPipes [Fintype A] (G : HeatingNetwork V A) {a : A} :
    a ∈ G.returnPipes ↔ G.kind a = .returnPipe := by simp [returnPipes]
@[simp, grind =] theorem mem_pipeArcs [Fintype A] (G : HeatingNetwork V A) {a : A} :
    a ∈ G.pipeArcs ↔ (G.kind a).isPipe = true := by simp [pipeArcs]
@[simp, grind =] theorem mem_heatingArcs [Fintype A] (G : HeatingNetwork V A) {a : A} :
    a ∈ G.heatingArcs ↔ G.kind a = .heating := by simp [heatingArcs]
@[simp, grind =] theorem mem_demandArcs [Fintype A] (G : HeatingNetwork V A) {a : A} :
    a ∈ G.demandArcs ↔ G.kind a = .demand := by simp [demandArcs]
@[simp, grind =] theorem mem_outArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) {v : V}
    {a : A} : a ∈ G.outArcs v ↔ G.src a = v := by simp [outArcs]
@[simp, grind =] theorem mem_inArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) {v : V}
    {a : A} : a ∈ G.inArcs v ↔ G.tgt a = v := by simp [inArcs]
@[simp, grind =] theorem mem_outSupplyArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    {v : V} {a : A} : a ∈ G.outSupplyArcs v ↔ G.src a = v ∧ G.kind a = .supplyPipe := by
  simp [outSupplyArcs]
@[simp, grind =] theorem mem_inSupplyArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    {v : V} {a : A} : a ∈ G.inSupplyArcs v ↔ G.tgt a = v ∧ G.kind a = .supplyPipe := by
  simp [inSupplyArcs]
@[simp, grind =] theorem mem_outReturnArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    {v : V} {a : A} : a ∈ G.outReturnArcs v ↔ G.src a = v ∧ G.kind a = .returnPipe := by
  simp [outReturnArcs]
@[simp, grind =] theorem mem_inReturnArcs [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    {v : V} {a : A} : a ∈ G.inReturnArcs v ↔ G.tgt a = v ∧ G.kind a = .returnPipe := by
  simp [inReturnArcs]

/-- Supply and return nodes partition the vertex set, so their cardinalities sum to `|V|`. -/
theorem card_supplyNodes_add_returnNodes [Fintype V] (G : HeatingNetwork V A) :
    G.supplyNodes.card + G.returnNodes.card = Fintype.card V := by
  classical
  have hdisj : Disjoint G.supplyNodes G.returnNodes := Finset.disjoint_left.mpr fun v hS hR ↦ by
    rw [mem_supplyNodes] at hS; rw [mem_returnNodes] at hR; simp [hS] at hR
  have hunion : G.supplyNodes ∪ G.returnNodes = Finset.univ := by
    ext v; simp [Finset.mem_union]; cases G.part v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Pipe arcs are the disjoint union of supply pipes and return pipes. -/
theorem card_pipeArcs_eq [Fintype A] (G : HeatingNetwork V A) :
    G.pipeArcs.card = G.supplyPipes.card + G.returnPipes.card := by
  classical
  have hdisj : Disjoint G.supplyPipes G.returnPipes := Finset.disjoint_left.mpr fun a hS hR ↦ by
    rw [mem_supplyPipes] at hS; rw [mem_returnPipes] at hR; simp [hS] at hR
  have hunion : G.supplyPipes ∪ G.returnPipes = G.pipeArcs := by
    ext a; simp [ArcKind.isPipe_eq_true_iff]
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Pipe, heating, and demand arcs partition the arc set `A`. -/
theorem card_arcs_partition [Fintype A] (G : HeatingNetwork V A) :
    G.pipeArcs.card + G.heatingArcs.card + G.demandArcs.card = Fintype.card A := by
  classical
  have hdisj1 : Disjoint G.pipeArcs G.heatingArcs := Finset.disjoint_left.mpr fun a hP hH ↦ by
    rw [mem_pipeArcs] at hP; rw [mem_heatingArcs] at hH; simp [hH] at hP
  have hdisj2 : Disjoint (G.pipeArcs ∪ G.heatingArcs) G.demandArcs :=
    Finset.disjoint_left.mpr fun a hPH hD ↦ by
      rw [mem_demandArcs] at hD
      rcases Finset.mem_union.mp hPH with hP | hH
      · rw [mem_pipeArcs] at hP; simp [hD] at hP
      · rw [mem_heatingArcs] at hH; simp [hH] at hD
  have hunion : G.pipeArcs ∪ G.heatingArcs ∪ G.demandArcs = Finset.univ := by
    ext a; simp only [Finset.mem_union, mem_pipeArcs, mem_heatingArcs, mem_demandArcs,
      Finset.mem_univ, iff_true]; cases G.kind a <;> simp
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
    hunion, Finset.card_univ]

end Finsets

/-! ### 2. Canonical `TauCeti` Network Bridge and Mass-Balance Rank -/

section TauCetiBridge

/-- The explicit arrow family of a heating network: arcs directed from `u` to `v`. -/
def Hom (G : HeatingNetwork V A) (u v : V) : Type _ := {a : A // G.src a = u ∧ G.tgt a = v}

/-- View a real-valued arc function `f : A → ℝ` as a `TauCeti.Assignment` on `G.Hom`. -/
def toAssignment (G : HeatingNetwork V A) (f : A → ℝ) : TauCeti.Assignment G.Hom ℝ :=
  fun _ _ a ↦ f a.1
@[simp, grind =] theorem toAssignment_apply (G : HeatingNetwork V A) (f : A → ℝ) {u v : V}
    (a : G.Hom u v) : G.toAssignment f a = f a.1 := rfl
/-- Weak connectivity of a heating network: every pair of vertices is joined by a zigzag path in
the symmetrized quiver of `G.Hom`. -/
def IsWeaklyConnected (G : HeatingNetwork V A) : Prop :=
  @Quiver.IsStronglyConnected (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨G.Hom⟩)
/-- Definitional expansion of `HeatingNetwork.IsWeaklyConnected`. -/
theorem isWeaklyConnected_iff (G : HeatingNetwork V A) :
    G.IsWeaklyConnected ↔
      @Quiver.IsStronglyConnected (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨G.Hom⟩) :=
  Iff.rfl
/-- Finite arrow types for `G.Hom` whenever `A` is finite and `V` has decidable equality. -/
instance instFintypeHom [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (u v : V) :
    Fintype (G.Hom u v) := inferInstanceAs (Fintype {a : A // G.src a = u ∧ G.tgt a = v})
/-- Helper: sum over incoming arrows in `G.Hom` equals sum over `G.inArcs v`. -/
private lemma sum_hom_in_eq [Fintype V] [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (f : A → ℝ) (v : V) : (∑ w : V, ∑ a : G.Hom w v, f a.1) = ∑ a ∈ G.inArcs v, f a := by
  rw [← Fintype.sum_sigma (fun p : (w : V) × G.Hom w v ↦ f p.2.1)]
  refine Finset.sum_nbij (fun p ↦ p.2.1) (fun p _ ↦ (mem_inArcs G).mpr p.2.2.2) ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨w₁, ⟨a₁, hs₁, _⟩⟩ _ ⟨w₂, ⟨a₂, hs₂, _⟩⟩ _ h
    dsimp only at h; subst h; cases hs₁.symm.trans hs₂; rfl
  · intro a ha; rw [Finset.mem_coe, mem_inArcs] at ha
    exact ⟨⟨G.src a, ⟨a, rfl, ha⟩⟩, Finset.mem_univ _, rfl⟩
/-- Helper: sum over outgoing arrows in `G.Hom` equals sum over `G.outArcs v`. -/
private lemma sum_hom_out_eq [Fintype V] [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (f : A → ℝ) (v : V) : (∑ w : V, ∑ a : G.Hom v w, f a.1) = ∑ a ∈ G.outArcs v, f a := by
  rw [← Fintype.sum_sigma (fun p : (w : V) × G.Hom v w ↦ f p.2.1)]
  refine Finset.sum_nbij (fun p ↦ p.2.1) (fun p _ ↦ (mem_outArcs G).mpr p.2.2.1) ?_ ?_
    fun _ _ ↦ rfl
  · rintro ⟨w₁, ⟨a₁, _, ht₁⟩⟩ _ ⟨w₂, ⟨a₂, _, ht₂⟩⟩ _ h
    dsimp only at h; subst h; cases ht₁.symm.trans ht₂; rfl
  · intro a ha; rw [Finset.mem_coe, mem_outArcs] at ha
    exact ⟨⟨G.tgt a, ⟨a, ha, rfl⟩⟩, Finset.mem_univ _, rfl⟩
/-- `TauCeti.excessAt` of `G.toAssignment f` at `v` equals incoming minus outgoing flow at `v`. -/
theorem excessAt_toAssignment [Fintype V] [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (f : A → ℝ) (v : V) :
    TauCeti.excessAt (G.toAssignment f) v =
      (∑ a ∈ G.inArcs v, f a) - (∑ a ∈ G.outArcs v, f a) := by
  rw [TauCeti.excessAt_def]; simp only [toAssignment_apply]; rw [sum_hom_in_eq, sum_hom_out_eq]
/-- `G.toAssignment f` is a `TauCeti.IsCirculation` iff outgoing minus incoming flow vanishes at
every node `v`. -/
theorem isCirculation_toAssignment_iff [Fintype V] [Fintype A] [DecidableEq V]
    (G : HeatingNetwork V A) (f : A → ℝ) :
    TauCeti.IsCirculation (G.toAssignment f) ↔
      ∀ v, (∑ a ∈ G.outArcs v, f a) - (∑ a ∈ G.inArcs v, f a) = 0 := by
  rw [TauCeti.isCirculation_iff]; refine forall_congr' fun v ↦ ?_
  rw [excessAt_toAssignment, sub_eq_zero, sub_eq_zero, eq_comm]
/-- The node-arc incidence (mass-balance) linear map sending a flow `f : A → ℝ` to the net
outgoing flow `(∑ a ∈ G.outArcs v, f a) - (∑ a ∈ G.inArcs v, f a)` at each node `v`. -/
def massBalanceMap [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) :
    (A → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := (∑ a ∈ G.outArcs v, f a) - (∑ a ∈ G.inArcs v, f a)
  map_add' f g := by ext v; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring
@[simp, grind =] theorem massBalanceMap_apply [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (f : A → ℝ) (v : V) :
    G.massBalanceMap f v = (∑ a ∈ G.outArcs v, f a) - (∑ a ∈ G.inArcs v, f a) := rfl
/-- `massBalanceMap` is the negative of `TauCeti.excessAt` on `G.toAssignment`. -/
theorem massBalanceMap_eq_neg_excessAt [Fintype V] [Fintype A] [DecidableEq V]
    (G : HeatingNetwork V A) (f : A → ℝ) (v : V) :
    G.massBalanceMap f v = -TauCeti.excessAt (G.toAssignment f) v := by
  rw [massBalanceMap_apply, excessAt_toAssignment, neg_sub]
/-- The sum of `massBalanceMap f` over all vertices always vanishes. -/
theorem sum_massBalanceMap [Fintype V] [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (f : A → ℝ) : ∑ v : V, G.massBalanceMap f v = 0 := by
  simp only [massBalanceMap_eq_neg_excessAt, Finset.sum_neg_distrib, TauCeti.sum_excessAt,
    neg_zero]

/-- Helper: summing `Pi.single a 1` over a filtered finset gives `Pi.single w 1 v`. -/
private lemma sum_single_mem_filter [Fintype A] [DecidableEq V] (a : A) {P : A → Prop}
    [DecidablePred P] {w v : V} (hw : P a ↔ w = v) :
    let _ : DecidableEq A := Classical.decEq A
    ∑ e ∈ Finset.univ.filter P, (Pi.single a (1 : ℝ) : A → ℝ) e =
      (Pi.single w (1 : ℝ) : V → ℝ) v := by
  intro _
  by_cases h : w = v
  · rw [Finset.sum_eq_single a (fun b _ hba ↦ Pi.single_eq_of_ne (M := fun _ : A ↦ ℝ) hba 1)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.mpr h⟩) hnot)]
    simp [h]
  · rw [Finset.sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (M := fun _ : A ↦ ℝ)
      (fun heq ↦ h (hw.mp (by subst heq; exact (Finset.mem_filter.mp hb).2))) 1]
    exact (Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) (Ne.symm h) 1).symm

/-- Mass balance of a unit flow on arc `a` equals `Pi.single (src a) 1 - Pi.single (tgt a) 1`. -/
private lemma massBalanceMap_single [Fintype A] [DecidableEq V] (G : HeatingNetwork V A) (a : A) :
    let _ : DecidableEq A := Classical.decEq A
    G.massBalanceMap (Pi.single a (1 : ℝ)) =
      Pi.single (G.src a) (1 : ℝ) - Pi.single (G.tgt a) (1 : ℝ) := by
  classical
  ext v; simp only [massBalanceMap_apply, Pi.sub_apply]
  have hout := sum_single_mem_filter a (P := fun e ↦ G.src e = v) Iff.rfl
  have hin := sum_single_mem_filter a (P := fun e ↦ G.tgt e = v) Iff.rfl
  exact congrArg₂ (· - ·) hout hin

/-- Along any zigzag path in the symmetrized quiver from `u` to `w`, the difference
`Pi.single u 1 - Pi.single w 1` lies in `LinearMap.range G.massBalanceMap`. -/
private lemma single_sub_single_mem_range_of_path [Fintype A] [DecidableEq V]
    (G : HeatingNetwork V A) {u : Quiver.Symmetrify V} :
    ∀ {w : Quiver.Symmetrify V}
      (_p : @Quiver.Path (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨G.Hom⟩) u w),
      (Pi.single (M := fun _ : V ↦ ℝ) u 1 : V → ℝ) -
          (Pi.single (M := fun _ : V ↦ ℝ) w 1 : V → ℝ) ∈
        LinearMap.range G.massBalanceMap
  | _, @Quiver.Path.nil _ (@Quiver.symmetrifyQuiver V ⟨G.Hom⟩) _ => by
    rw [sub_self]; exact Submodule.zero_mem _
  | _, @Quiver.Path.cons _ (@Quiver.symmetrifyQuiver V ⟨G.Hom⟩) _ x y p e => by
    classical
    have ih := single_sub_single_mem_range_of_path G p
    have hstep :
        (Pi.single (M := fun _ : V ↦ ℝ) x 1 : V → ℝ) -
            (Pi.single (M := fun _ : V ↦ ℝ) y 1 : V → ℝ) ∈
          LinearMap.range G.massBalanceMap := by
      rcases e with a | a
      · exact ⟨Pi.single a.1 1, by rw [massBalanceMap_single, a.2.1, a.2.2]⟩
      · exact ⟨-Pi.single a.1 1, by rw [map_neg, massBalanceMap_single, a.2.1, a.2.2, neg_sub]⟩
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ ih hstep

/-- For a weakly connected heating network on a nonempty finite vertex set, the range of
`massBalanceMap` is precisely the zero-sum hyperplane `{b : V → ℝ | ∑ v, b v = 0}`. -/
theorem range_massBalanceMap_eq_sum_zero [Fintype V] [Fintype A] [DecidableEq V]
    [Nonempty V] (G : HeatingNetwork V A) (hconn : G.IsWeaklyConnected) :
    (LinearMap.range G.massBalanceMap : Set (V → ℝ)) = {b : V → ℝ | ∑ v, b v = 0} := by
  classical
  ext b
  constructor
  · rintro ⟨f, rfl⟩; exact G.sum_massBalanceMap f
  · intro hb
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hdecomp :
        b = ∑ u : V, b u • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v₀ 1) := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ u : V, b u * (Pi.single u (1 : ℝ) : V → ℝ) v = b v := by
        rw [Finset.sum_eq_single v (fun u _ huv ↦ by
            rw [Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) (Ne.symm huv) 1, mul_zero])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        simp
      have h2 : ∑ u : V, b u * (Pi.single v₀ (1 : ℝ) : V → ℝ) v = 0 := by
        rw [← Finset.sum_mul, show ∑ u : V, b u = 0 from hb, zero_mul]
      rw [h1, h2, sub_zero]
    rw [SetLike.mem_coe, hdecomp]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨p⟩ := hconn (u : Quiver.Symmetrify V) (v₀ : Quiver.Symmetrify V)
    exact G.single_sub_single_mem_range_of_path p

/-- For a weakly connected heating network on a nonempty finite vertex set, the rank of the mass
conservation operator `massBalanceMap` is `Fintype.card V - 1`. -/
theorem finrank_range_massBalanceMap [Fintype V] [Fintype A] [DecidableEq V]
    [Nonempty V] (G : HeatingNetwork V A) (hconn : G.IsWeaklyConnected) :
    Module.finrank ℝ (LinearMap.range G.massBalanceMap) = Fintype.card V - 1 := by
  let sumLin : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun b ↦ ∑ v : V, b v
      map_add' := fun b₁ b₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by simp [Finset.mul_sum] }
  have hrange_eq : LinearMap.range G.massBalanceMap = LinearMap.ker sumLin := by
    apply SetLike.coe_injective; rw [G.range_massBalanceMap_eq_sum_zero hconn]; rfl
  have hsurj : LinearMap.range sumLin = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨Pi.single v₀ r, by simp [sumLin]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at hrank
  rw [hrange_eq]; omega

/-- Number of variables in the stationary MINLP formulation:
`2 |V| + 5 |A_pipe| + 4 |A_H| + 2 |A_D|`. -/
def stationaryVarCount [Fintype V] [Fintype A] (G : HeatingNetwork V A) : ℕ :=
  2 * Fintype.card V + 5 * G.pipeArcs.card + 4 * G.heatingArcs.card + 2 * G.demandArcs.card

/-- Definitional expansion of `stationaryVarCount`. -/
theorem stationaryVarCount_def [Fintype V] [Fintype A] (G : HeatingNetwork V A) :
    G.stationaryVarCount =
      2 * Fintype.card V + 5 * G.pipeArcs.card + 4 * G.heatingArcs.card + 2 * G.demandArcs.card :=
  rfl

/-- Number of independent scalar equations in the stationary MINLP formulation:
`2 |V| + 5 |A_pipe| + 2 |A_H| + 2 |A_D|` (combining `2 |V| - 1` mass-balance and mixing
equations, `5 |A_pipe| + 2 |A_H| + 2 |A_D|` arc equations, and `1` reference-pressure equation). -/
def stationaryEqCount [Fintype V] [Fintype A] (G : HeatingNetwork V A) : ℕ :=
  2 * Fintype.card V + 5 * G.pipeArcs.card + 2 * G.heatingArcs.card + 2 * G.demandArcs.card

/-- Definitional expansion of `stationaryEqCount`. -/
theorem stationaryEqCount_def [Fintype V] [Fintype A] (G : HeatingNetwork V A) :
    G.stationaryEqCount =
      2 * Fintype.card V + 5 * G.pipeArcs.card + 2 * G.heatingArcs.card + 2 * G.demandArcs.card :=
  rfl

/-- The stationary model has `2 |A_H|` more variables than equations. -/
theorem stationaryDegreesOfFreedom [Fintype V] [Fintype A] (G : HeatingNetwork V A) :
    G.stationaryVarCount - G.stationaryEqCount = 2 * G.heatingArcs.card := by
  rw [stationaryVarCount_def, stationaryEqCount_def]; omega

/-- Additive form of the stationary degree-of-freedom identity:
`stationaryEqCount + 2 |A_H| = stationaryVarCount`. -/
theorem stationaryEqCount_add_degreesOfFreedom [Fintype V] [Fintype A] (G : HeatingNetwork V A) :
    G.stationaryEqCount + 2 * G.heatingArcs.card = G.stationaryVarCount := by
  rw [stationaryVarCount_def, stationaryEqCount_def]; omega

end TauCetiBridge

end HeatingNetwork

end NetworkGraph

/-! ### 3. Physical Laws and Pipe-Flow Bridge -/

section PhysicalLaws

/-- Nikuradse's friction factor formula $\lambda(d, \varepsilon) = (2 \log_{10}(d / \varepsilon)
+ 1.138)^{-2}$ for pipe diameter `d` and pipe roughness `ε`. -/
noncomputable def dhnNikuradseFriction (d ε : ℝ) : ℝ :=
  1 / (2 * Real.logb 10 (d / ε) + 1.138) ^ 2

/-- Definitional expansion of `dhnNikuradseFriction`. -/
theorem dhnNikuradseFriction_def (d ε : ℝ) :
    dhnNikuradseFriction d ε = 1 / (2 * Real.logb 10 (d / ε) + 1.138) ^ 2 := rfl

/-- Nikuradse's friction factor is strictly positive whenever the denominator base
`2 * log_{10}(d / ε) + 1.138` is positive. -/
theorem dhnNikuradseFriction_pos {d ε : ℝ} (h : 0 < 2 * Real.logb 10 (d / ε) + 1.138) :
    0 < dhnNikuradseFriction d ε := by rw [dhnNikuradseFriction_def]; positivity

/-- For fixed positive roughness `ε`, `dhnNikuradseFriction` is strictly decreasing in diameter `d`
in the physical regime `0 < 2 * log_{10}(d₁ / ε) + 1.138`. -/
theorem dhnNikuradseFriction_strictAnti_diam {d₁ d₂ ε : ℝ} (hε : 0 < ε) (hd₁ : 0 < d₁)
    (h12 : d₁ < d₂) (hpos : 0 < 2 * Real.logb 10 (d₁ / ε) + 1.138) :
    dhnNikuradseFriction d₂ ε < dhnNikuradseFriction d₁ ε := by
  rw [dhnNikuradseFriction_def, dhnNikuradseFriction_def]
  have hlog : Real.logb 10 (d₁ / ε) < Real.logb 10 (d₂ / ε) :=
    Real.logb_lt_logb (by norm_num) (div_pos hd₁ hε) (div_lt_div_of_pos_right h12 hε)
  have hsq : (2 * Real.logb 10 (d₁ / ε) + 1.138) ^ 2 < (2 * Real.logb 10 (d₂ / ε) + 1.138) ^ 2 :=
    by nlinarith
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos) hsq

/-- For fixed positive diameter `d`, `dhnNikuradseFriction` is strictly increasing in roughness `ε`
in the physical regime `0 < 2 * log_{10}(d / ε₂) + 1.138`. -/
theorem dhnNikuradseFriction_strictMono_roughness {d ε₁ ε₂ : ℝ} (hd : 0 < d) (hε₁ : 0 < ε₁)
    (h12 : ε₁ < ε₂) (hpos : 0 < 2 * Real.logb 10 (d / ε₂) + 1.138) :
    dhnNikuradseFriction d ε₁ < dhnNikuradseFriction d ε₂ := by
  rw [dhnNikuradseFriction_def, dhnNikuradseFriction_def]
  have hlog : Real.logb 10 (d / ε₂) < Real.logb 10 (d / ε₁) :=
    Real.logb_lt_logb (by norm_num) (div_pos hd (hε₁.trans h12)) (div_lt_div_of_pos_left hd hε₁ h12)
  have hsq : (2 * Real.logb 10 (d / ε₂) + 1.138) ^ 2 < (2 * Real.logb 10 (d / ε₁) + 1.138) ^ 2 :=
    by nlinarith
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos) hsq

/-- Hydraulic pipe resistance coefficient $\zeta = \lambda (\ell / d^5) (8 / (\pi^2 \rho))$
for friction factor `lam`, length `ℓ`, diameter `d`, and fluid density `ρ`. -/
noncomputable def pipeResistance (lam ℓ d ρ : ℝ) : ℝ := lam * (ℓ / d ^ 5) * (8 / (Real.pi ^ 2 * ρ))

/-- Definitional expansion of `pipeResistance`. -/
theorem pipeResistance_def (lam ℓ d ρ : ℝ) :
    pipeResistance lam ℓ d ρ = lam * (ℓ / d ^ 5) * (8 / (Real.pi ^ 2 * ρ)) := rfl

/-- The hydraulic pipe resistance is strictly positive when `lam > 0`, `ℓ > 0`, `d > 0`, and
`ρ > 0`. -/
theorem pipeResistance_pos {lam ℓ d ρ : ℝ} (hlam : 0 < lam) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hρ : 0 < ρ) : 0 < pipeResistance lam ℓ d ρ := by
  rw [pipeResistance_def]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- Exact bridge to `PaperLib.PipeFlow.pipeDropRate`: the friction pressure loss $\zeta m |m|$
on a pipe
of length `ℓ` equals `PaperLib.PipeFlow.pipeDropRate lam d ρ m * ℓ`. -/
theorem pipeResistance_mul_flow_eq_pipeDropRate_mul_length (lam ℓ d ρ m : ℝ) :
    pipeResistance lam ℓ d ρ * m * |m| = PaperLib.PipeFlow.pipeDropRate lam d ρ m * ℓ := by
  rw [pipeResistance_def, PaperLib.PipeFlow.pipeDropRate_def]; ring

/-- Exact stationary exponential thermal energy law along a pipe:
$T^{\mathrm{end}} = (T^{\mathrm{start}} - \tau) \exp(-(\mu / c_p) (\ell / |m|)) + \tau$. -/
noncomputable def exactPipeEndTemp (tStart τ μ c_p ℓ m : ℝ) : ℝ :=
  (tStart - τ) * Real.exp (-(μ / c_p) * (ℓ / |m|)) + τ

/-- Definitional expansion of `exactPipeEndTemp`. -/
theorem exactPipeEndTemp_def (tStart τ μ c_p ℓ m : ℝ) :
    exactPipeEndTemp tStart τ μ c_p ℓ m = (tStart - τ) * Real.exp (-(μ / c_p) * (ℓ / |m|)) + τ :=
  rfl

/-- First-order Taylor approximation of the pipe end temperature:
$T^{\mathrm{end}} = (T^{\mathrm{start}} - \tau) (1 - (\mu / c_p) (\ell / |m|)) + \tau$. -/
noncomputable def approxPipeEndTemp (tStart τ μ c_p ℓ m : ℝ) : ℝ :=
  (tStart - τ) * (1 - (μ / c_p) * (ℓ / |m|)) + τ

/-- Definitional expansion of `approxPipeEndTemp`. -/
theorem approxPipeEndTemp_def (tStart τ μ c_p ℓ m : ℝ) :
    approxPipeEndTemp tStart τ μ c_p ℓ m = (tStart - τ) * (1 - (μ / c_p) * (ℓ / |m|)) + τ := rfl

/-- When the start temperature is at least ambient (`τ ≤ tStart`), the linear Taylor approximation
`approxPipeEndTemp` underestimates the exact exponential law `exactPipeEndTemp`. -/
theorem approxPipeEndTemp_le_exactPipeEndTemp {tStart τ : ℝ} (hτ : τ ≤ tStart)
    (μ c_p ℓ m : ℝ) :
    approxPipeEndTemp tStart τ μ c_p ℓ m ≤ exactPipeEndTemp tStart τ μ c_p ℓ m := by
  rw [approxPipeEndTemp_def, exactPipeEndTemp_def]
  have hexp : 1 - (μ / c_p) * (ℓ / |m|) ≤ Real.exp (-(μ / c_p) * (ℓ / |m|)) := by
    linarith [Real.add_one_le_exp (-(μ / c_p) * (ℓ / |m|))]
  linarith [mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hτ)]

/-- For nonzero flow `m ≠ 0` and nonzero heat capacity `c_p ≠ 0`, the fractional Taylor thermal
equation `tEnd = approxPipeEndTemp ...` is equivalent to the cleared-denominator polynomial form
`|m| * tEnd = |m| * tStart - (μ * ℓ / c_p) * (tStart - τ)`. -/
theorem approxPipeEndTemp_iff_mul_abs {tStart tEnd τ μ c_p ℓ m : ℝ} (hm : m ≠ 0) (hcp : c_p ≠ 0) :
    tEnd = approxPipeEndTemp tStart τ μ c_p ℓ m ↔
      |m| * tEnd = |m| * tStart - (μ * ℓ / c_p) * (tStart - τ) := by
  rw [approxPipeEndTemp_def]
  have habs : |m| ≠ 0 := abs_ne_zero.mpr hm
  constructor
  · intro h; rw [h]; field_simp [habs, hcp]; ring
  · intro h
    refine mul_left_cancel₀ habs ?_
    rw [h]; field_simp [habs, hcp]; ring

/-- Lower mass-flow bound: under the polynomial thermal approximation with strictly above-ambient
start temperature `τ < tStart` and at-least-ambient end temperature `τ ≤ tEnd`, the flow
magnitude satisfies `μ * ℓ / c_p ≤ |m|`. -/
theorem abs_flow_ge_of_tempApprox {tStart tEnd τ μ c_p ℓ m : ℝ}
    (heq : |m| * tEnd = |m| * tStart - (μ * ℓ / c_p) * (tStart - τ))
    (hStart : τ < tStart) (hEnd : τ ≤ tEnd) : μ * ℓ / c_p ≤ |m| := by
  have hdiff_pos : 0 < tStart - τ := sub_pos.mpr hStart
  have hprod : (|m| - μ * ℓ / c_p) * (tStart - τ) = |m| * (tEnd - τ) := by linarith
  have hrhs_nonneg : 0 ≤ |m| * (tEnd - τ) := mul_nonneg (abs_nonneg m) (sub_nonneg.mpr hEnd)
  have hsub_nonneg : 0 ≤ |m| - μ * ℓ / c_p := by
    by_contra hlt; push Not at hlt; linarith [mul_neg_of_neg_of_pos hlt hdiff_pos]
  linarith

/-- Ambient-temperature limit: when `0 < μ * ℓ / c_p`, as the mass flow rate `m` approaches the
lower bound `μ * ℓ / c_p`, the approximate pipe end temperature tends to `τ`. -/
theorem tendsto_approxPipeEndTemp_ambient {tStart τ μ c_p ℓ : ℝ} (hc : 0 < μ * ℓ / c_p) :
    Tendsto (fun m ↦ approxPipeEndTemp tStart τ μ c_p ℓ m) (𝓝 (μ * ℓ / c_p)) (𝓝 τ) := by
  have hne : |μ * ℓ / c_p| ≠ 0 := (abs_pos.mpr hc.ne').ne'
  have hcont : ContinuousAt (fun m : ℝ ↦ approxPipeEndTemp tStart τ μ c_p ℓ m) (μ * ℓ / c_p) :=
    (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_const.div continuous_abs.continuousAt hne)))).add continuousAt_const
  have hval : approxPipeEndTemp tStart τ μ c_p ℓ (μ * ℓ / c_p) = τ := by
    rw [approxPipeEndTemp_def, abs_of_pos hc]
    have hcp : c_p ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hc; exact lt_irrefl 0 hc
    have hμℓ : μ * ℓ ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hc; exact lt_irrefl 0 hc
    have hprod : (μ / c_p) * (ℓ / (μ * ℓ / c_p)) = 1 := by field_simp [hcp, hμℓ]; exact div_self hμℓ
    rw [hprod, sub_self, mul_zero, zero_add]
  simpa [hval] using hcont.tendsto

end PhysicalLaws

/-! ### 4. Stationary Parameters, State, Constraints, and Appendix A Check -/

section StationaryModel

variable {V A : Type*}

/-- Physical and operational parameters of a stationary district heating network optimization
instance. -/
structure StationaryParams (G : HeatingNetwork V A) where
  /-- Hydraulic pipe resistance $\zeta_a$ ($a \in A_{\mathrm{pipe}}$). -/ zeta : A → ℝ
  /-- Pipe length $\ell_a$ ($a \in A_{\mathrm{pipe}}$). -/ length : A → ℝ
  /-- Pipe heat loss coefficient $\mu_a$ ($a \in A_{\mathrm{pipe}}$). -/ heatLoss : A → ℝ
  /-- Maximum mass flow magnitude $\bar{m}_a$ ($a \in A_{\mathrm{pipe}}$). -/ maxFlow : A → ℝ
  /-- Upper bound $\bar{T}_a$ on end temperature ($a \in A_H$). -/ maxTemp : A → ℝ
  /-- Lower bound $\underline{P}_a$ on thermal power ($a \in A_H$). -/ minHeatPower : A → ℝ
  /-- Pump efficiency $\eta_a \in (0, 1]$ ($a \in A_H$). -/ pumpEff : A → ℝ
  /-- Prescribed heat demand $d_a$ ($a \in A_D$). -/ heatDemand : A → ℝ
  /-- Minimal pressure drop $\Delta p_{\min} > 0$ across demand arcs. -/ minPressureDrop : ℝ
  /-- Node elevation (height) $h_v$ ($v \in V$). -/ height : V → ℝ
  /-- Specific heat capacity of water $c_p$. -/ heatCap : ℝ
  /-- Ambient temperature $\tau$. -/ ambientTemp : ℝ
  /-- Water density $\rho$. -/ waterDensity : ℝ
  /-- Gravitational acceleration $g$. -/ gravity : ℝ
  /-- Reference node $\bar{v}$ at which pressure is pinned. -/ refNode : V
  /-- Fixed reference pressure $p_{\mathrm{fix}}$ at `refNode`. -/ refPressure : ℝ
  /-- Fixed outgoing return temperature $T_{\mathrm{fix}}$ on demand arcs. -/ fixedReturnTemp : ℝ

/-- Physical positivity and nonnegativity conditions on `StationaryParams`. -/
structure StationaryParams.IsPhysical {G : HeatingNetwork V A} (P : StationaryParams G) : Prop where
  /-- Pipe hydraulic resistance $\zeta_a > 0$ on every pipe arc. -/
  zeta_pos : ∀ a, (G.kind a).isPipe = true → 0 < P.zeta a
  /-- Specific heat capacity $c_p > 0$. -/ heatCap_pos : 0 < P.heatCap
  /-- Water density $\rho > 0$. -/ waterDensity_pos : 0 < P.waterDensity
  /-- Gravitational acceleration $g > 0$. -/ gravity_pos : 0 < P.gravity
  /-- Pump efficiency $\eta_a \in (0, 1]$ on every heating arc. -/
  pumpEff_mem : ∀ a, G.kind a = .heating → 0 < P.pumpEff a ∧ P.pumpEff a ≤ 1
  /-- Minimal pressure drop across demand arcs is strictly positive. -/
  minPressureDrop_pos : 0 < P.minPressureDrop
  /-- Maximum mass flow rate $\bar{m}_a \ge 0$ on every pipe arc. -/
  maxFlow_nonneg : ∀ a, (G.kind a).isPipe = true → 0 ≤ P.maxFlow a
  /-- Pipe heat loss coefficient $\mu_a \ge 0$ on every pipe arc. -/
  heatLoss_nonneg : ∀ a, (G.kind a).isPipe = true → 0 ≤ P.heatLoss a
  /-- Pipe length $\ell_a \ge 0$ on every pipe arc. -/
  length_nonneg : ∀ a, (G.kind a).isPipe = true → 0 ≤ P.length a

/-- Decision variable state of the stationary district heating network optimization model. -/
@[ext]
structure StationaryState (V A : Type*) where
  /-- Mass flow rate $m_a$ on each arc $a \in A$. -/ flow : A → ℝ
  /-- Pressure $p_v$ at each node $v \in V$. -/ pressure : V → ℝ
  /-- Node temperature $T_v$ at each node $v \in V$. -/ nodeTemp : V → ℝ
  /-- Start temperature $T_a^{\mathrm{start}}$ (in flow direction). -/ startTemp : A → ℝ
  /-- End temperature $T_a^{\mathrm{end}}$ (in flow direction). -/ endTemp : A → ℝ
  /-- Binary positive flow direction indicator $b_a^+ \in \{0, 1\}$. -/ bPos : A → ℝ
  /-- Binary negative flow direction indicator $b_a^- \in \{0, 1\}$. -/ bNeg : A → ℝ
  /-- Thermal power $P_a^H$ of heating arc $a \in A_H$. -/ heatPower : A → ℝ
  /-- Electrical pump power $P_a^P$ of heating arc $a \in A_H$. -/ pumpPower : A → ℝ

/-- Cleared-denominator temperature mixing equation $\mathrm{TM}_v$ at node `v`. -/
def tempMixingEq [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (x : StationaryState V A) (v : V) : Prop :=
  ((∑ a ∈ G.inArcs v, x.bPos a * x.flow a) - (∑ a ∈ G.outArcs v, x.bNeg a * x.flow a)) *
      x.nodeTemp v =
    (∑ a ∈ G.inArcs v, x.bPos a * x.flow a * x.endTemp a) -
      (∑ a ∈ G.outArcs v, x.bNeg a * x.flow a * x.endTemp a)

/-- Definitional expansion of `tempMixingEq`. -/
theorem tempMixingEq_iff [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (x : StationaryState V A) (v : V) :
    tempMixingEq G x v ↔
      ((∑ a ∈ G.inArcs v, x.bPos a * x.flow a) - (∑ a ∈ G.outArcs v, x.bNeg a * x.flow a)) *
          x.nodeTemp v =
        (∑ a ∈ G.inArcs v, x.bPos a * x.flow a * x.endTemp a) -
          (∑ a ∈ G.outArcs v, x.bNeg a * x.flow a * x.endTemp a) := Iff.rfl

/-- Objective function of the stationary district heating network optimization model:
total pump electricity cost minus thermal energy variable across heating arcs,
$\sum_{a \in A_H} (P_a^P - P_a^H)$ (recall $P_a^H \le 0$). -/
def stationaryObjective [Fintype A] (G : HeatingNetwork V A) (x : StationaryState V A) : ℝ :=
  ∑ a ∈ G.heatingArcs, (x.pumpPower a - x.heatPower a)

/-- Definitional expansion of `stationaryObjective`. -/
theorem stationaryObjective_def [Fintype A] (G : HeatingNetwork V A) (x : StationaryState V A) :
    stationaryObjective G x = ∑ a ∈ G.heatingArcs, (x.pumpPower a - x.heatPower a) := rfl

/-- Feasibility of a stationary state `x` for the district heating network MINLP, together with
the fixed forward direction convention `bPos = 1`, `bNeg = 0` on non-pipe arcs. -/
structure IsStationaryFeasible [Fintype A] [DecidableEq V] (G : HeatingNetwork V A)
    (P : StationaryParams G) (x : StationaryState V A) : Prop where
  /-- Mass conservation at every node. -/
  mass_conservation :
    ∀ v, (∑ a ∈ G.outArcs v, x.flow a) - (∑ a ∈ G.inArcs v, x.flow a) = 0
  /-- Temperature mixing at every node. -/
  temp_mixing : ∀ v, tempMixingEq G x v
  /-- Pipe pressure drop equation. -/
  pipe_pressure :
    ∀ a, (G.kind a).isPipe = true →
      x.pressure (G.src a) - x.pressure (G.tgt a) =
        P.zeta a * x.flow a * |x.flow a| -
          P.waterDensity * P.gravity * (P.height (G.src a) - P.height (G.tgt a))
  /-- Minimal pressure drop across demand arcs. -/
  demand_pressure :
    ∀ a, G.kind a = .demand → P.minPressureDrop ≤ x.pressure (G.src a) - x.pressure (G.tgt a)
  /-- Electric pump power on heating arcs. -/
  pump_power :
    ∀ a, G.kind a = .heating →
      x.pumpPower a =
        (1 / (P.pumpEff a * P.waterDensity)) *
          (x.pressure (G.tgt a) - x.pressure (G.src a)) * x.flow a
  /-- Approximate thermal loss equation along pipes. -/
  pipe_temp :
    ∀ a, (G.kind a).isPipe = true →
      |x.flow a| * x.endTemp a =
        |x.flow a| * x.startTemp a -
          (P.heatLoss a * P.length a / P.heatCap) * (x.startTemp a - P.ambientTemp)
  /-- Heat demand equation on demand arcs. -/
  demand_heat :
    ∀ a, G.kind a = .demand →
      P.heatCap * x.flow a * (x.nodeTemp (G.src a) - P.fixedReturnTemp) = P.heatDemand a
  /-- Thermal power equation on heating arcs. -/
  heating_power :
    ∀ a, G.kind a = .heating →
      x.heatPower a = P.heatCap * x.flow a * (x.nodeTemp (G.src a) - x.endTemp a)
  /-- Pipe start temperature in flow direction. -/
  pipe_startTemp :
    ∀ a, (G.kind a).isPipe = true →
      x.startTemp a = x.nodeTemp (G.src a) * x.bPos a + x.nodeTemp (G.tgt a) * x.bNeg a
  /-- Complementarity of binary flow direction indicators on pipes. -/
  bin_sum : ∀ a, (G.kind a).isPipe = true → x.bPos a + x.bNeg a = 1
  /-- Fixed reference pressure at `refNode`. -/
  ref_pressure : x.pressure P.refNode = P.refPressure
  /-- Lower mass-flow coupling bound on pipes. -/
  flow_lower_pipe : ∀ a, (G.kind a).isPipe = true → -P.maxFlow a * x.bNeg a ≤ x.flow a
  /-- Upper mass-flow coupling bound on pipes. -/
  flow_upper_pipe : ∀ a, (G.kind a).isPipe = true → x.flow a ≤ P.maxFlow a * x.bPos a
  /-- Node temperatures are at least ambient. -/
  nodeTemp_ge_ambient : ∀ v, P.ambientTemp ≤ x.nodeTemp v
  /-- Pipe end temperatures are at least ambient. -/
  pipe_endTemp_ge_ambient : ∀ a, (G.kind a).isPipe = true → P.ambientTemp ≤ x.endTemp a
  /-- Fixed return temperature at demand arc ends. -/
  demand_endTemp : ∀ a, G.kind a = .demand → x.endTemp a = P.fixedReturnTemp
  /-- Upper temperature bound at heating arc ends. -/
  heating_endTemp_le : ∀ a, G.kind a = .heating → x.endTemp a ≤ P.maxTemp a
  /-- Nonnegativity of electric pump power. -/
  pumpPower_nonneg : ∀ a, G.kind a = .heating → 0 ≤ x.pumpPower a
  /-- Lower bound on heating thermal power. -/
  heatPower_ge : ∀ a, G.kind a = .heating → P.minHeatPower a ≤ x.heatPower a
  /-- Nonpositivity of heating thermal power. -/
  heatPower_nonpos : ∀ a, G.kind a = .heating → x.heatPower a ≤ 0
  /-- Nonnegativity of flow on non-pipe arcs. -/
  flow_nonneg_nonPipe : ∀ a, (G.kind a).isPipe = false → 0 ≤ x.flow a
  /-- Integrality of positive flow direction indicator on pipes. -/
  bPos_binary : ∀ a, (G.kind a).isPipe = true → x.bPos a = 0 ∨ x.bPos a = 1
  /-- Integrality of negative flow direction indicator on pipes. -/
  bNeg_binary : ∀ a, (G.kind a).isPipe = true → x.bNeg a = 0 ∨ x.bNeg a = 1
  /-- Fixed forward flow direction convention on non-pipe (heating and demand) arcs. -/
  bPos_nonPipe : ∀ a, (G.kind a).isPipe = false → x.bPos a = 1 ∧ x.bNeg a = 0

/-! ### 5. Binary Flow-Direction Algebra and Expanded Pipe Thermal Identity -/

section BinaryFlowAlgebra

/-- On any feasible state, `bPos a ∈ {0, 1}`, `bNeg a ∈ {0, 1}`, and `bPos a + bNeg a = 1`. -/
theorem IsStationaryFeasible.bin_all [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} {x : StationaryState V A} (hx : IsStationaryFeasible G P x) (a : A) :
    (x.bPos a = 0 ∨ x.bPos a = 1) ∧ (x.bNeg a = 0 ∨ x.bNeg a = 1) ∧ x.bPos a + x.bNeg a = 1 := by
  cases h : (G.kind a).isPipe
  · obtain ⟨h1, h0⟩ := hx.bPos_nonPipe a h; exact ⟨Or.inr h1, Or.inl h0, by linarith⟩
  · exact ⟨hx.bPos_binary a h, hx.bNeg_binary a h, hx.bin_sum a h⟩
/-- On any feasible state, `x.bPos a * x.bNeg a = 0` for every arc `a`. -/
theorem IsStationaryFeasible.bPos_mul_bNeg_eq_zero [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) (a : A) : x.bPos a * x.bNeg a = 0 := by
  obtain ⟨hbP, _, hsum⟩ := hx.bin_all a
  rcases hbP with h0 | h1
  · simp [h0]
  · have hneg : x.bNeg a = 0 := by linarith
    simp [hneg]
/-- If `x.bPos a = 1` on a feasible state, then `0 ≤ x.flow a`. -/
theorem IsStationaryFeasible.flow_nonneg_of_bPos_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hb : x.bPos a = 1) : 0 ≤ x.flow a := by
  cases h : (G.kind a).isPipe
  · exact hx.flow_nonneg_nonPipe a h
  · have hsum := hx.bin_sum a h; have hbN : x.bNeg a = 0 := by linarith
    have hlo := hx.flow_lower_pipe a h; rwa [hbN, mul_zero] at hlo
/-- If `x.bNeg a = 1` on a feasible state, then `x.flow a ≤ 0`. -/
theorem IsStationaryFeasible.flow_nonpos_of_bNeg_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hb : x.bNeg a = 1) : x.flow a ≤ 0 := by
  cases h : (G.kind a).isPipe
  · obtain ⟨_, h0⟩ := hx.bPos_nonPipe a h; linarith
  · have hsum := hx.bin_sum a h; have hbP : x.bPos a = 0 := by linarith
    have hhi := hx.flow_upper_pipe a h; rwa [hbP, mul_zero] at hhi
/-- On any feasible state, strictly positive flow `0 < x.flow a` forces `x.bPos a = 1`. -/
theorem IsStationaryFeasible.bPos_eq_one_of_flow_pos [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hf : 0 < x.flow a) : x.bPos a = 1 := by
  obtain ⟨hbP, _, hsum⟩ := hx.bin_all a
  rcases hbP with h0 | h1
  · linarith [hx.flow_nonpos_of_bNeg_one (by linarith : x.bNeg a = 1)]
  · exact h1
/-- On any feasible state, strictly negative flow `x.flow a < 0` forces `x.bNeg a = 1`. -/
theorem IsStationaryFeasible.bNeg_eq_one_of_flow_neg [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hf : x.flow a < 0) : x.bNeg a = 1 := by
  obtain ⟨_, hbN, hsum⟩ := hx.bin_all a
  rcases hbN with h0 | h1
  · linarith [hx.flow_nonneg_of_bPos_one (by linarith : x.bPos a = 1)]
  · exact h1
/-- On any feasible state, `0 ≤ x.bPos a * x.flow a` for every arc `a`. -/
theorem IsStationaryFeasible.mul_bPos_nonneg [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) (a : A) : 0 ≤ x.bPos a * x.flow a := by
  obtain ⟨hbP, _, _⟩ := hx.bin_all a
  rcases hbP with h0 | h1
  · simp [h0]
  · rw [h1, one_mul]; exact hx.flow_nonneg_of_bPos_one h1
/-- On any feasible state, `x.bNeg a * x.flow a ≤ 0` for every arc `a`. -/
theorem IsStationaryFeasible.mul_bNeg_nonpos [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) (a : A) : x.bNeg a * x.flow a ≤ 0 := by
  obtain ⟨_, hbN, _⟩ := hx.bin_all a
  rcases hbN with h0 | h1
  · simp [h0]
  · rw [h1, one_mul]; exact hx.flow_nonpos_of_bNeg_one h1
/-- On any feasible state, `|x.flow a| = x.flow a * x.bPos a - x.flow a * x.bNeg a`. -/
theorem IsStationaryFeasible.abs_flow_eq_mul_bPos_sub_mul_bNeg [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) (a : A) :
    |x.flow a| = x.flow a * x.bPos a - x.flow a * x.bNeg a := by
  obtain ⟨hbP, _, hsum⟩ := hx.bin_all a
  rcases hbP with h0 | h1
  · have hbN : x.bNeg a = 1 := by linarith
    rw [abs_of_nonpos (hx.flow_nonpos_of_bNeg_one hbN), h0, hbN]; ring
  · have hbN : x.bNeg a = 0 := by linarith
    rw [abs_of_nonneg (hx.flow_nonneg_of_bPos_one h1), h1, hbN]; ring
/-- On a pipe arc with `x.bPos a = 1`, `x.startTemp a = x.nodeTemp (G.src a)`. -/
theorem IsStationaryFeasible.startTemp_of_bPos_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hpipe : (G.kind a).isPipe = true)
    (hb : x.bPos a = 1) : x.startTemp a = x.nodeTemp (G.src a) := by
  have hsum := hx.bin_sum a hpipe; have hbN : x.bNeg a = 0 := by linarith
  rw [hx.pipe_startTemp a hpipe, hb, hbN]; ring
/-- On a pipe arc with `x.bNeg a = 1`, `x.startTemp a = x.nodeTemp (G.tgt a)`. -/
theorem IsStationaryFeasible.startTemp_of_bNeg_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hpipe : (G.kind a).isPipe = true)
    (hb : x.bNeg a = 1) : x.startTemp a = x.nodeTemp (G.tgt a) := by
  have hsum := hx.bin_sum a hpipe; have hbP : x.bPos a = 0 := by linarith
  rw [hx.pipe_startTemp a hpipe, hbP, hb]; ring
/-- Algebraic expansion of the polynomial pipe thermal equation in terms of `mPos = m * bPos` and
`mNeg = m * bNeg`, exhibiting the `- mNeg * tV` term on the right-hand side. -/
theorem implemented_tpipe_corrected {m mBar bPos bNeg mPos mNeg tStart tEnd tU tV c τ : ℝ}
    (hbP : bPos = 0 ∨ bPos = 1) (hsum : bPos + bNeg = 1)
    (hlo : -mBar * bNeg ≤ m) (hhi : m ≤ mBar * bPos)
    (hmP : mPos = m * bPos) (hmN : mNeg = m * bNeg)
    (htS : tStart = tU * bPos + tV * bNeg) :
    |m| * tEnd = |m| * tStart - c * (tStart - τ) ↔
      mPos * tEnd - mNeg * tEnd = mPos * tU - mNeg * tV - c * (bPos * tU + bNeg * tV - τ) := by
  rcases hbP with h0 | h1
  · have hN1 : bNeg = 1 := by linarith
    have hm_le : m ≤ 0 := by rwa [h0, mul_zero] at hhi
    rw [abs_of_nonpos hm_le, htS, hmP, hmN, h0, hN1]; constructor <;> intro h <;> linarith
  · have hN0 : bNeg = 0 := by linarith
    have hm_ge : 0 ≤ m := by rwa [hN0, mul_zero] at hlo
    rw [abs_of_nonneg hm_ge, htS, hmP, hmN, h1, hN0]; constructor <;> intro h <;> linarith

end BinaryFlowAlgebra

end StationaryModel

end Papers.arxiv_2608_18046.DistrictHeating
