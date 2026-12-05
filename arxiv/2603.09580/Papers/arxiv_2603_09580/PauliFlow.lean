module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2603_09580.Defs

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Tauto

/-!
# Graph-Like ZX-Diagrams, Open Graphs, and Pauli Flow

This module formalizes Section 2.3 (`sec:Pauli-flow`) and Appendix A (`app:pauli-flow-def`) of
Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic
Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

* Graph-like ZX-diagrams (`ZXDiagram.IsGraphLike`, Definition 2.10).
* Open graphs on Mathlib's `SimpleGraph` (`OpenGraph`), odd neighbourhoods (`oddNeighborhood`),
  measurement planes and labels (`MeasPlane`, `MeasLabel`), and anti-commutation sets
  (`antiCommSet`).
* The symmetric definition of Pauli flow (`IsPauliFlow`, `HasPauliFlowFor`, Definition 2.11,
  `def:pauli-flow`).
* **Theorem A.1 (`thm:pauli-flow-full`)**: equivalence between Definition 2.11 and the standard
  9-condition definition `(P1)`–`(P9)` (`isPauliFlow_iff_standard`).
* The induced labelled open graph of a graph-like ZX-diagram (`ZXDiagram.inducedOpenGraph`,
  `ZXDiagram.inducedMeasLabel`).
-/

public section

open Finset

namespace Papers.arxiv_2603_09580

universe u

/-! ### 1. Measurement planes and labels -/

/-- The three Pauli axes `X`, `Y`, `Z`. -/
inductive MeasPlane : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- The six MBQC measurement labels `{X, Y, Z, XY, YZ, XZ}` (Section 2.3). -/
inductive MeasLabel : Type
  | X
  | Y
  | Z
  | XY
  | YZ
  | XZ
  deriving DecidableEq, Repr

/-- Viewing a measurement label as a 1- or 2-element set of Pauli axes: e.g., `X ∈ XY`. -/
@[expose] def MeasLabel.contains : MeasLabel → MeasPlane → Prop
  | .X, .X => True
  | .Y, .Y => True
  | .Z, .Z => True
  | .XY, .X => True
  | .XY, .Y => True
  | .YZ, .Y => True
  | .YZ, .Z => True
  | .XZ, .X => True
  | .XZ, .Z => True
  | _, _ => False

instance instMembershipMeasPlaneMeasLabel : Membership MeasPlane MeasLabel where
  mem l P := l.contains P

instance instDecidableMemMeasPlaneMeasLabel (P : MeasPlane) (l : MeasLabel) :
    Decidable (P ∈ l) := by
  cases l <;> cases P <;> simp only [Membership.mem, MeasLabel.contains] <;> infer_instance

/-- Characterization of `X ∈ l`. -/
theorem mem_X_iff (l : MeasLabel) : MeasPlane.X ∈ l ↔ l = .X ∨ l = .XY ∨ l = .XZ := by
  cases l <;> simp [Membership.mem, MeasLabel.contains]

/-- Characterization of `Y ∈ l`. -/
theorem mem_Y_iff (l : MeasLabel) : MeasPlane.Y ∈ l ↔ l = .Y ∨ l = .XY ∨ l = .YZ := by
  cases l <;> simp [Membership.mem, MeasLabel.contains]

/-- Characterization of `Z ∈ l`. -/
theorem mem_Z_iff (l : MeasLabel) : MeasPlane.Z ∈ l ↔ l = .Z ∨ l = .YZ ∨ l = .XZ := by
  cases l <;> simp [Membership.mem, MeasLabel.contains]

/-! ### 2. Open graphs, odd neighbourhoods, and Pauli flow (Definition 2.11 & Theorem A.1) -/

/-- An *open graph* `(G, I, O)` consists of a simple undirected graph `G` together with finite
subsets of input and output vertices (Section 2.3). -/
@[ext]
structure OpenGraph (V : Type*) where
  /-- Underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- Subset of input vertices `I`. -/
  inputs : Finset V
  /-- Subset of output vertices `O`. -/
  outputs : Finset V

namespace OpenGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-input vertices `V \ I`. -/
def nonInputs (G : OpenGraph V) : Finset V :=
  Finset.univ \ G.inputs

/-- Non-output vertices `V \ O`. -/
def nonOutputs (G : OpenGraph V) : Finset V :=
  Finset.univ \ G.outputs

/-- Membership in `G.nonInputs`. -/
@[simp]
theorem mem_nonInputs_iff (G : OpenGraph V) (v : V) : v ∈ G.nonInputs ↔ v ∉ G.inputs := by
  simp [nonInputs]

/-- Membership in `G.nonOutputs`. -/
@[simp]
theorem mem_nonOutputs_iff (G : OpenGraph V) (v : V) : v ∈ G.nonOutputs ↔ v ∉ G.outputs := by
  simp [nonOutputs]

/-- The odd neighbourhood `Odd(S)` of a vertex set `S` in a simple graph `G`: all vertices
adjacent to oddly many vertices in `S`. -/
def oddNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ Odd (S.filter (G.Adj v)).card

omit [DecidableEq V] in
/-- Membership in `oddNeighborhood G S`. -/
theorem mem_oddNeighborhood_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    v ∈ oddNeighborhood G S ↔ Odd (S.filter (G.Adj v)).card := by
  simp [oddNeighborhood]

/-- The three anti-commutation sets `A_X(u) = Odd(c(u))`, `A_Y(u) = c(u) Δ Odd(c(u))`, and
`A_Z(u) = c(u)` (Section 2.3). -/
def antiCommSet (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Finset V) :
    MeasPlane → V → Finset V
  | .X, u => oddNeighborhood G (c u)
  | .Y, u => symmDiff (c u) (oddNeighborhood G (c u))
  | .Z, u => c u

/-- Anti-commutation set for `X`. -/
@[simp]
theorem antiCommSet_X (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Finset V) (u : V) :
    antiCommSet G c .X u = oddNeighborhood G (c u) := by
  rfl

/-- Anti-commutation set for `Y`. -/
@[simp]
theorem antiCommSet_Y (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Finset V) (u : V) :
    antiCommSet G c .Y u = symmDiff (c u) (oddNeighborhood G (c u)) := by
  rfl

/-- Anti-commutation set for `Z`. -/
@[simp]
theorem antiCommSet_Z (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Finset V) (u : V) :
    antiCommSet G c .Z u = c u := by
  rfl

/-- Symmetric definition of *Pauli flow* on an open graph `(G, I, O)` (Definition 2.11,
`def:pauli-flow`): `(le, μ, c)` is a Pauli flow iff `le` is a partial order, `c(u) ⊆ V \ I` for
all non-outputs `u`, and:
(i) `P ∈ μ(u) → u ∈ A_P(u)`,
(ii) `P ∈ μ(v) → v ∈ A_P(u) → u ≤ v`. -/
structure IsPauliFlow (G : OpenGraph V) [DecidableRel G.graph.Adj]
    (le : V → V → Prop) (μ : V → MeasLabel) (c : V → Finset V) : Prop where
  /-- Reflexivity of the partial order. -/
  le_refl : ∀ u, le u u
  /-- Transitivity of the partial order. -/
  le_trans : ∀ u v w, le u v → le v w → le u w
  /-- Antisymmetry of the partial order. -/
  le_antisymm : ∀ u v, le u v → le v u → u = v
  /-- Correction sets of non-output vertices are subsets of non-inputs `V \ I`. -/
  corr_subset : ∀ u ∈ G.nonOutputs, c u ⊆ G.nonInputs
  /-- Condition (i): `P ∈ μ(u) → u ∈ A_P(u)`. -/
  cond_self : ∀ u ∈ G.nonOutputs, ∀ P : MeasPlane,
    P ∈ μ u → u ∈ antiCommSet G.graph c P u
  /-- Condition (ii): `P ∈ μ(v) ∧ v ∈ A_P(u) → u ≤ v`. -/
  cond_order : ∀ u ∈ G.nonOutputs, ∀ v ∈ G.nonOutputs, ∀ P : MeasPlane,
    P ∈ μ v → v ∈ antiCommSet G.graph c P u → le u v

/-- An open graph equipped with fixed measurement labels `μ` has Pauli flow. -/
def HasPauliFlowFor (G : OpenGraph V) [DecidableRel G.graph.Adj] (μ : V → MeasLabel) : Prop :=
  ∃ (le : V → V → Prop) (c : V → Finset V), IsPauliFlow G le μ c

/-- Characterization of `HasPauliFlowFor`. -/
theorem hasPauliFlowFor_iff (G : OpenGraph V) [DecidableRel G.graph.Adj] (μ : V → MeasLabel) :
    HasPauliFlowFor G μ ↔ ∃ (le : V → V → Prop) (c : V → Finset V), IsPauliFlow G le μ c :=
  Iff.rfl

/-- An open graph admits some Pauli flow `(≤, μ, c)`. -/
def HasPauliFlow (G : OpenGraph V) [DecidableRel G.graph.Adj] : Prop :=
  ∃ (le : V → V → Prop) (μ : V → MeasLabel) (c : V → Finset V), IsPauliFlow G le μ c

/-- Standard 9-condition characterization of Pauli flow `(P1)`–`(P9)` from Theorem A.1
(`thm:pauli-flow-full`, following Mitosek–Backens / Browne et al.). -/
structure IsStandardPauliFlow (G : OpenGraph V) [DecidableRel G.graph.Adj]
    (le : V → V → Prop) (μ : V → MeasLabel) (c : V → Finset V) : Prop where
  /-- Reflexivity of the partial order. -/
  le_refl : ∀ u, le u u
  /-- Transitivity of the partial order. -/
  le_trans : ∀ u v w, le u v → le v w → le u w
  /-- Antisymmetry of the partial order. -/
  le_antisymm : ∀ u v, le u v → le v u → u = v
  /-- Correction sets of non-output vertices are subsets of non-inputs `V \ I`. -/
  corr_subset : ∀ u ∈ G.nonOutputs, c u ⊆ G.nonInputs
  /-- `(P1)`: `μ(v) ∉ {X, Y}, ¬(u ≤ v) → v ∉ c(u)`. -/
  p1 : ∀ u ∈ G.nonOutputs, ∀ v ∈ G.nonOutputs,
    μ v ≠ .X → μ v ≠ .Y → ¬ le u v → v ∉ c u
  /-- `(P2)`: `μ(v) ∉ {Y, Z}, ¬(u ≤ v) → v ∉ Odd(c(u))`. -/
  p2 : ∀ u ∈ G.nonOutputs, ∀ v ∈ G.nonOutputs,
    μ v ≠ .Y → μ v ≠ .Z → ¬ le u v → v ∉ oddNeighborhood G.graph (c u)
  /-- `(P3)`: `μ(v) ∉ {X, Z}, ¬(u ≤ v) → v ∉ c(u) Δ Odd(c(u))`. -/
  p3 : ∀ u ∈ G.nonOutputs, ∀ v ∈ G.nonOutputs,
    μ v ≠ .X → μ v ≠ .Z → ¬ le u v → v ∉ symmDiff (c u) (oddNeighborhood G.graph (c u))
  /-- `(P4)`: `μ(u) = XY → u ∉ c(u) ∧ u ∈ Odd(c(u))`. -/
  p4 : ∀ u ∈ G.nonOutputs, μ u = .XY → u ∉ c u ∧ u ∈ oddNeighborhood G.graph (c u)
  /-- `(P5)`: `μ(u) = XZ → u ∈ c(u) ∧ u ∈ Odd(c(u))`. -/
  p5 : ∀ u ∈ G.nonOutputs, μ u = .XZ → u ∈ c u ∧ u ∈ oddNeighborhood G.graph (c u)
  /-- `(P6)`: `μ(u) = YZ → u ∈ c(u) ∧ u ∉ Odd(c(u))`. -/
  p6 : ∀ u ∈ G.nonOutputs, μ u = .YZ → u ∈ c u ∧ u ∉ oddNeighborhood G.graph (c u)
  /-- `(P7)`: `μ(u) = X → u ∈ Odd(c(u))`. -/
  p7 : ∀ u ∈ G.nonOutputs, μ u = .X → u ∈ oddNeighborhood G.graph (c u)
  /-- `(P8)`: `μ(u) = Z → u ∈ c(u)`. -/
  p8 : ∀ u ∈ G.nonOutputs, μ u = .Z → u ∈ c u
  /-- `(P9)`: `μ(u) = Y → u ∈ c(u) Δ Odd(c(u))`. -/
  p9 : ∀ u ∈ G.nonOutputs, μ u = .Y → u ∈ symmDiff (c u) (oddNeighborhood G.graph (c u))

/-- **Theorem A.1 (`thm:pauli-flow-full`)**: for any open graph `(G, I, O)`, a triple
`(≤, μ, c)` is a Pauli flow in the sense of Definition 2.11 if and only if it satisfies the
standard nine Pauli flow conditions `(P1)`–`(P9)`. -/
theorem isPauliFlow_iff_standard (G : OpenGraph V) [DecidableRel G.graph.Adj]
    (le : V → V → Prop) (μ : V → MeasLabel) (c : V → Finset V) :
    IsPauliFlow G le μ c ↔ IsStandardPauliFlow G le μ c := by
  constructor
  · intro h
    refine
      { le_refl := h.le_refl
        le_trans := h.le_trans
        le_antisymm := h.le_antisymm
        corr_subset := h.corr_subset
        p1 := fun u hu v hv hX hY hle hvc ↦ ?_
        p2 := fun u hu v hv hY hZ hle hvOdd ↦ ?_
        p3 := fun u hu v hv hX hZ hle hvSym ↦ ?_
        p4 := fun u hu hμ ↦ ?_
        p5 := fun u hu hμ ↦ ?_
        p6 := fun u hu hμ ↦ ?_
        p7 := fun u hu hμ ↦ ?_
        p8 := fun u hu hμ ↦ ?_
        p9 := fun u hu hμ ↦ ?_ }
    · cases hμv : μ v with
      | X => exact hX hμv
      | Y => exact hY hμv
      | Z => exact hle (h.cond_order u hu v hv .Z (by simp [hμv, mem_Z_iff]) hvc)
      | YZ => exact hle (h.cond_order u hu v hv .Z (by simp [hμv, mem_Z_iff]) hvc)
      | XZ => exact hle (h.cond_order u hu v hv .Z (by simp [hμv, mem_Z_iff]) hvc)
      | XY =>
        by_cases hOdd : v ∈ oddNeighborhood G.graph (c u)
        · exact hle (h.cond_order u hu v hv .X (by simp [hμv, mem_X_iff]) hOdd)
        · have hSym : v ∈ symmDiff (c u) (oddNeighborhood G.graph (c u)) :=
            Finset.mem_symmDiff.mpr (.inl ⟨hvc, hOdd⟩)
          exact hle (h.cond_order u hu v hv .Y (by simp [hμv, mem_Y_iff]) hSym)
    · cases hμv : μ v with
      | Y => exact hY hμv
      | Z => exact hZ hμv
      | X => exact hle (h.cond_order u hu v hv .X (by simp [hμv, mem_X_iff]) hvOdd)
      | XY => exact hle (h.cond_order u hu v hv .X (by simp [hμv, mem_X_iff]) hvOdd)
      | XZ => exact hle (h.cond_order u hu v hv .X (by simp [hμv, mem_X_iff]) hvOdd)
      | YZ =>
        by_cases hvc : v ∈ c u
        · exact hle (h.cond_order u hu v hv .Z (by simp [hμv, mem_Z_iff]) hvc)
        · have hSym : v ∈ symmDiff (c u) (oddNeighborhood G.graph (c u)) :=
            Finset.mem_symmDiff.mpr (.inr ⟨hvOdd, hvc⟩)
          exact hle (h.cond_order u hu v hv .Y (by simp [hμv, mem_Y_iff]) hSym)
    · cases hμv : μ v with
      | X => exact hX hμv
      | Z => exact hZ hμv
      | Y => exact hle (h.cond_order u hu v hv .Y (by simp [hμv, mem_Y_iff]) hvSym)
      | XY => exact hle (h.cond_order u hu v hv .Y (by simp [hμv, mem_Y_iff]) hvSym)
      | YZ => exact hle (h.cond_order u hu v hv .Y (by simp [hμv, mem_Y_iff]) hvSym)
      | XZ =>
        rcases Finset.mem_symmDiff.mp hvSym with ⟨hvc, _⟩ | ⟨hvOdd, _⟩
        · exact hle (h.cond_order u hu v hv .Z (by simp [hμv, mem_Z_iff]) hvc)
        · exact hle (h.cond_order u hu v hv .X (by simp [hμv, mem_X_iff]) hvOdd)
    · have hX := h.cond_self u hu .X (by simp [hμ, mem_X_iff])
      have hY := h.cond_self u hu .Y (by simp [hμ, mem_Y_iff])
      simp only [antiCommSet_X, antiCommSet_Y, Finset.mem_symmDiff] at hX hY
      tauto
    · have hX := h.cond_self u hu .X (by simp [hμ, mem_X_iff])
      have hZ := h.cond_self u hu .Z (by simp [hμ, mem_Z_iff])
      exact ⟨hZ, hX⟩
    · have hY := h.cond_self u hu .Y (by simp [hμ, mem_Y_iff])
      have hZ := h.cond_self u hu .Z (by simp [hμ, mem_Z_iff])
      simp only [antiCommSet_Y, antiCommSet_Z, Finset.mem_symmDiff] at hY hZ
      tauto
    · exact h.cond_self u hu .X (by simp [hμ, mem_X_iff])
    · exact h.cond_self u hu .Z (by simp [hμ, mem_Z_iff])
    · exact h.cond_self u hu .Y (by simp [hμ, mem_Y_iff])
  · intro h
    refine
      { le_refl := h.le_refl
        le_trans := h.le_trans
        le_antisymm := h.le_antisymm
        corr_subset := h.corr_subset
        cond_self := fun u hu P hP ↦ ?_
        cond_order := fun u hu v hv P hP hvA ↦ ?_ }
    · cases P with
      | X =>
        rcases (mem_X_iff _).mp hP with hμ | hμ | hμ
        · exact h.p7 u hu hμ
        · exact (h.p4 u hu hμ).2
        · exact (h.p5 u hu hμ).2
      | Y =>
        rcases (mem_Y_iff _).mp hP with hμ | hμ | hμ
        · exact h.p9 u hu hμ
        · obtain ⟨h1, h2⟩ := h.p4 u hu hμ
          exact Finset.mem_symmDiff.mpr (.inr ⟨h2, h1⟩)
        · obtain ⟨h1, h2⟩ := h.p6 u hu hμ
          exact Finset.mem_symmDiff.mpr (.inl ⟨h1, h2⟩)
      | Z =>
        rcases (mem_Z_iff _).mp hP with hμ | hμ | hμ
        · exact h.p8 u hu hμ
        · exact (h.p6 u hu hμ).1
        · exact (h.p5 u hu hμ).1
    · by_contra hle
      cases P with
      | X =>
        rcases (mem_X_iff _).mp hP with hμ | hμ | hμ <;>
          exact h.p2 u hu v hv (by simp [hμ]) (by simp [hμ]) hle hvA
      | Y =>
        rcases (mem_Y_iff _).mp hP with hμ | hμ | hμ <;>
          exact h.p3 u hu v hv (by simp [hμ]) (by simp [hμ]) hle hvA
      | Z =>
        rcases (mem_Z_iff _).mp hP with hμ | hμ | hμ <;>
          exact h.p1 u hu v hv (by simp [hμ]) (by simp [hμ]) hle hvA

end OpenGraph

/-! ### 3. Graph-like ZX-diagrams and their induced labelled open graphs (Definition 2.10) -/

namespace ZXDiagram

variable {n m : ℕ}

/-- A ZX-diagram is *graph-like* (Definition 2.10, Section 2.3) if:
1. every spider is of type `Z` and internal wires only connect `Z`-spiders to `H`-gates;
2. no `H`-gate connects a spider to itself (no self-loops) and no two distinct `H`-gates connect
   the same pair of spiders (no parallel edges);
3. every input and output wire is a plain edge connected to a spider, and every spider is adjacent
   to at most one input wire and at most one output wire. -/
structure IsGraphLike (D : ZXDiagram.{u} n m) : Prop where
  /-- Every spider has type `Z`. -/
  spiders_Z : ∀ ν, D.IsSpider ν → D.nodeType ν = .Z
  /-- Every internal wire (neither input nor output) connects one `Z`-spider and one `H`-gate. -/
  internal_Z_H : ∀ w, w ∉ D.inputSet → w ∉ D.outputSet →
    ∃ ν h, D.nodeType ν = .Z ∧ D.nodeType h = .H ∧ D.adjNodes w = {ν, h}
  /-- No `H`-gate is connected to the same spider via both of its adjacent wires. -/
  no_self_loop : ∀ h w₁ w₂ ν,
    D.IsHGate h → D.IsSpider ν → w₁ ≠ w₂ → D.adjWires h = {w₁, w₂} →
    D.adj ν w₁ → D.adj ν w₂ → False
  /-- No two distinct `H`-gates connect the same pair of spiders. -/
  no_parallel_H : ∀ h₁ h₂ w₁ w₂ w₁' w₂' ν₁ ν₂,
    D.IsHGate h₁ → D.IsHGate h₂ →
    w₁ ≠ w₂ → D.adjWires h₁ = {w₁, w₂} →
    w₁' ≠ w₂' → D.adjWires h₂ = {w₁', w₂'} →
    D.adj ν₁ w₁ → D.adj ν₂ w₂ →
    D.adj ν₁ w₁' → D.adj ν₂ w₂' →
    D.IsSpider ν₁ → D.IsSpider ν₂ →
    h₁ = h₂
  /-- Every input wire is a plain edge connected to a spider (and not an output wire). -/
  input_plain_spider : ∀ i : Fin n,
    D.inputs i ∉ D.outputSet ∧
      ∃ ν, D.IsSpider ν ∧ D.adjNodes (D.inputs i) = {ν}
  /-- Every output wire is a plain edge connected to a spider (and not an input wire). -/
  output_plain_spider : ∀ j : Fin m,
    D.outputs j ∉ D.inputSet ∧
      ∃ ν, D.IsSpider ν ∧ D.adjNodes (D.outputs j) = {ν}
  /-- Every spider is adjacent to at most one input wire. -/
  spider_at_most_one_input : ∀ ν i₁ i₂,
    D.IsSpider ν → D.adj ν (D.inputs i₁) → D.adj ν (D.inputs i₂) → i₁ = i₂
  /-- Every spider is adjacent to at most one output wire. -/
  spider_at_most_one_output : ∀ ν j₁ j₂,
    D.IsSpider ν → D.adj ν (D.outputs j₁) → D.adj ν (D.outputs j₂) → j₁ = j₂

/-- In a graph-like diagram, no two `H`-gates share a wire. -/
theorem IsGraphLike.noAdjacentH {D : ZXDiagram.{u} n m} (hGL : D.IsGraphLike) :
    D.NoAdjacentH := by
  rw [D.noAdjacentH_iff]
  intro w h₁ h₂ hh₁ hh₂ hadj₁ hadj₂
  by_cases hi : w ∈ D.inputSet
  · obtain ⟨i, rfl⟩ := (D.mem_inputSet_iff w).mp hi
    obtain ⟨_, ν, hν, hnodes⟩ := hGL.input_plain_spider i
    have hm : h₁ ∈ D.adjNodes (D.inputs i) := (D.mem_adjNodes_iff _ _).mpr hadj₁
    rw [hnodes, Finset.mem_singleton] at hm
    subst hm
    exact (D.not_isSpider_and_isHGate h₁ ⟨hν, hh₁⟩).elim
  · by_cases ho : w ∈ D.outputSet
    · obtain ⟨j, rfl⟩ := (D.mem_outputSet_iff w).mp ho
      obtain ⟨_, ν, hν, hnodes⟩ := hGL.output_plain_spider j
      have hm : h₁ ∈ D.adjNodes (D.outputs j) := (D.mem_adjNodes_iff _ _).mpr hadj₁
      rw [hnodes, Finset.mem_singleton] at hm
      subst hm
      exact (D.not_isSpider_and_isHGate h₁ ⟨hν, hh₁⟩).elim
    · obtain ⟨ν, h, hνZ, _, hnodes⟩ := hGL.internal_Z_H w hi ho
      have hm₁ : h₁ ∈ D.adjNodes w := (D.mem_adjNodes_iff _ _).mpr hadj₁
      have hm₂ : h₂ ∈ D.adjNodes w := (D.mem_adjNodes_iff _ _).mpr hadj₂
      rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl
      · exact (D.not_isSpider_and_isHGate _ ⟨(D.isSpider_iff _).mpr (.inl hνZ), hh₁⟩).elim
      · rcases hm₂ with rfl | rfl
        · exact (D.not_isSpider_and_isHGate _ ⟨(D.isSpider_iff _).mpr (.inl hνZ), hh₂⟩).elim
        · rfl

/-- The subtype of spider nodes in `D`. -/
abbrev SpiderNode (D : ZXDiagram.{u} n m) := {ν : D.Node // D.IsSpider ν}

/-- Whether two spiders in `D` are connected by an `H`-edge. -/
def HConnected (D : ZXDiagram.{u} n m) (u v : D.SpiderNode) : Prop :=
  u ≠ v ∧ ∃ h w₁ w₂, D.IsHGate h ∧ w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} ∧
    D.adj u.1 w₁ ∧ D.adj v.1 w₂

/-- Characterization of `HConnected`. -/
theorem hConnected_iff (D : ZXDiagram.{u} n m) (u v : D.SpiderNode) :
    D.HConnected u v ↔
      u ≠ v ∧ ∃ h w₁ w₂, D.IsHGate h ∧ w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} ∧
        D.adj u.1 w₁ ∧ D.adj v.1 w₂ :=
  Iff.rfl

/-- The simple graph of `H`-edge connections among spiders of `D`. -/
def inducedSimpleGraph (D : ZXDiagram.{u} n m) : SimpleGraph D.SpiderNode where
  Adj u v := D.HConnected u v
  symm := ⟨fun u v h ↦ by
    obtain ⟨hne, hgate, w₁, w₂, hh, hwne, hpair, ha₁, ha₂⟩ := h
    refine ⟨hne.symm, hgate, w₂, w₁, hh, hwne.symm, ?_, ha₂, ha₁⟩
    rw [hpair, Finset.pair_comm]⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- The open graph `(G_D, I_G, O_G)` induced by a ZX-diagram `D` (Section 2.3): vertices are
spiders, edges are `H`-edge connections, input vertices are spiders adjacent to an input wire,
and output vertices are spiders adjacent to an output wire. -/
def inducedOpenGraph (D : ZXDiagram.{u} n m) : OpenGraph D.SpiderNode where
  graph := D.inducedSimpleGraph
  inputs := Finset.univ.filter fun u ↦ ∃ i : Fin n, D.adj u.1 (D.inputs i)
  outputs := Finset.univ.filter fun u ↦ ∃ j : Fin m, D.adj u.1 (D.outputs j)

/-- Adjacency in `D.inducedOpenGraph.graph` is `H`-edge connection between spiders. -/
theorem inducedOpenGraph_adj_iff (D : ZXDiagram.{u} n m) (u v : D.SpiderNode) :
    D.inducedOpenGraph.graph.Adj u v ↔ D.HConnected u v :=
  Iff.rfl

/-- Membership in `D.inducedOpenGraph.inputs`. -/
theorem mem_inducedOpenGraph_inputs_iff (D : ZXDiagram.{u} n m) (u : D.SpiderNode) :
    u ∈ D.inducedOpenGraph.inputs ↔ ∃ i : Fin n, D.adj u.1 (D.inputs i) := by
  simp [inducedOpenGraph]

/-- Membership in `D.inducedOpenGraph.outputs`. -/
theorem mem_inducedOpenGraph_outputs_iff (D : ZXDiagram.{u} n m) (u : D.SpiderNode) :
    u ∈ D.inducedOpenGraph.outputs ↔ ∃ j : Fin m, D.adj u.1 (D.outputs j) := by
  simp [inducedOpenGraph]

/-- Measurement label assignment `μ_D` for spiders of a graph-like ZX-diagram (Section 2.3):
multiples of `π` receive `X`, odd multiples of `π / 2` receive `Y`, and non-Clifford spiders
receive `XY`. -/
noncomputable def inducedMeasLabel (D : ZXDiagram.{u} n m) (u : D.SpiderNode) : MeasLabel := by
  classical
  exact if IsPiMultiple (D.phase u.1) then .X
    else if IsOddHalfPiMultiple (D.phase u.1) then .Y
    else .XY

/-- `inducedMeasLabel` returns `X` iff the spider's phase is a multiple of `π`. -/
theorem inducedMeasLabel_eq_X_iff (D : ZXDiagram.{u} n m) (u : D.SpiderNode) :
    D.inducedMeasLabel u = .X ↔ IsPiMultiple (D.phase u.1) := by
  classical
  simp only [inducedMeasLabel]
  split_ifs with h1 h2 <;> simp [h1]

/-- `inducedMeasLabel` returns `Y` iff the spider's phase is an odd multiple of `π / 2`. -/
theorem inducedMeasLabel_eq_Y_iff (D : ZXDiagram.{u} n m) (u : D.SpiderNode) :
    D.inducedMeasLabel u = .Y ↔ IsOddHalfPiMultiple (D.phase u.1) := by
  classical
  simp only [inducedMeasLabel]
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; exact (not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨h1, h⟩).elim
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h2 h).elim

/-- `inducedMeasLabel` returns `XY` iff the spider's phase is non-Clifford. -/
theorem inducedMeasLabel_eq_XY_iff (D : ZXDiagram.{u} n m) (u : D.SpiderNode) :
    D.inducedMeasLabel u = .XY ↔ ¬ IsCliffordPhase (D.phase u.1) := by
  classical
  rw [isCliffordPhase_iff, not_or]
  simp only [inducedMeasLabel]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

end ZXDiagram

end Papers.arxiv_2603_09580
