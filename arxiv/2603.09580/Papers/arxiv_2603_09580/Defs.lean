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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Semantics of Combinatorial ZX-Diagrams

This module formalizes Section 2.1 (`sec:diagrams`) and Definition 2.2 of Aleks Kissinger and
John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with
ZX-Diagrams"* (`arXiv:2603.09580`):

* Phase classifications (`IsPiMultiple`, `IsOddHalfPiMultiple`, `IsCliffordPhase`) and their
  complex-exponential characterizations.
* Combinatorial ZX-diagrams (`ZXDiagram`) with finite node and wire sets, binary adjacency
  relation, node types `{Z, X, H}`, real phases, totally ordered input/output subsets, and
  global scalar factor.
* Plain edges, $H$-edges, and spider adjacency (`def:edge`).
* Local states `|ν⟩` (Definition 2.2), twisted local states `|ν_α⟩` (Section 3), tensor
  contraction semantics `⟦D⟧` (`ZXDiagram.eval`), diagram isomorphisms (`DiagramIso`), and
  explicit generator evaluations ($Z$-spider, $X$-spider, $H$-gate, identity wire, swap).
-/

public section

open Complex Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2603_09580

universe u

/-! ### 1. Phase classification (Clifford vs. non-Clifford phases) -/

/-- A real phase `φ` is an integer multiple of `π`. -/
def IsPiMultiple (φ : ℝ) : Prop :=
  ∃ k : ℤ, φ = (k : ℝ) * Real.pi

/-- Characterization of `IsPiMultiple`. -/
theorem isPiMultiple_iff (φ : ℝ) : IsPiMultiple φ ↔ ∃ k : ℤ, φ = (k : ℝ) * Real.pi :=
  Iff.rfl

/-- A real phase `φ` is an odd integer multiple of `π / 2`. -/
def IsOddHalfPiMultiple (φ : ℝ) : Prop :=
  ∃ k : ℤ, φ = (2 * (k : ℝ) + 1) * (Real.pi / 2)

/-- Characterization of `IsOddHalfPiMultiple`. -/
theorem isOddHalfPiMultiple_iff (φ : ℝ) :
    IsOddHalfPiMultiple φ ↔ ∃ k : ℤ, φ = (2 * (k : ℝ) + 1) * (Real.pi / 2) :=
  Iff.rfl

/-- A real phase `φ` is Clifford iff it is an integer multiple of `π / 2`. -/
def IsCliffordPhase (φ : ℝ) : Prop :=
  ∃ k : ℤ, φ = (k : ℝ) * (Real.pi / 2)

/-- Characterization of `IsCliffordPhase` as an integer multiple of `π / 2`. -/
theorem isCliffordPhase_iff_exists (φ : ℝ) :
    IsCliffordPhase φ ↔ ∃ k : ℤ, φ = (k : ℝ) * (Real.pi / 2) :=
  Iff.rfl

/-- A phase is Clifford iff it is either a multiple of `π` or an odd multiple of `π / 2`. -/
theorem isCliffordPhase_iff (φ : ℝ) :
    IsCliffordPhase φ ↔ IsPiMultiple φ ∨ IsOddHalfPiMultiple φ := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      refine ⟨m, ?_⟩
      push_cast
      ring
    · right
      refine ⟨m, ?_⟩
      push_cast
      ring
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨2 * k, ?_⟩
      push_cast
      ring
    · refine ⟨2 * k + 1, ?_⟩
      push_cast
      ring

/-- No real phase is both an integer multiple of `π` and an odd multiple of `π / 2`. -/
theorem not_isPiMultiple_and_isOddHalfPiMultiple (φ : ℝ) :
    ¬ (IsPiMultiple φ ∧ IsOddHalfPiMultiple φ) := by
  rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (k : ℝ) * Real.pi = (2 * (m : ℝ) + 1) * (Real.pi / 2) := hk.symm.trans hm
  have h2 : (2 * (k : ℝ)) * Real.pi = (2 * (m : ℝ) + 1) * Real.pi := by linarith
  have hreal : (2 * (k : ℝ)) = 2 * (m : ℝ) + 1 := mul_right_cancel₀ hpi h2
  have hint : (2 * k : ℤ) = 2 * m + 1 := by exact_mod_cast hreal
  omega

/-- `0` is a multiple of `π`. -/
@[simp]
theorem isPiMultiple_zero : IsPiMultiple 0 :=
  ⟨0, by simp⟩

/-- `π` is a multiple of `π`. -/
@[simp]
theorem isPiMultiple_pi : IsPiMultiple Real.pi :=
  ⟨1, by simp⟩

/-- `0` is a Clifford phase. -/
@[simp]
theorem isCliffordPhase_zero : IsCliffordPhase 0 :=
  ⟨0, by simp⟩

/-- `π / 2` is an odd multiple of `π / 2`. -/
@[simp]
theorem isOddHalfPiMultiple_pi_div_two : IsOddHalfPiMultiple (Real.pi / 2) :=
  ⟨0, by simp⟩

/-- `π / 4` is not a Clifford phase. -/
theorem not_isCliffordPhase_pi_div_four : ¬ IsCliffordPhase (Real.pi / 4) := by
  rintro ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (1 : ℝ) * Real.pi = (2 * (k : ℝ)) * Real.pi := by linarith
  have h2 : (1 : ℝ) = 2 * (k : ℝ) := mul_right_cancel₀ hpi h1
  have hint : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- Negation preserves multiples of `π`. -/
theorem isPiMultiple_neg_iff (φ : ℝ) : IsPiMultiple (-φ) ↔ IsPiMultiple φ := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩; push_cast; linarith
  · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; push_cast; ring

/-- Negation preserves odd multiples of `π / 2`. -/
theorem isOddHalfPiMultiple_neg_iff (φ : ℝ) :
    IsOddHalfPiMultiple (-φ) ↔ IsOddHalfPiMultiple φ := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-(k + 1), ?_⟩; push_cast; linarith
  · rintro ⟨k, rfl⟩; refine ⟨-(k + 1), ?_⟩; push_cast; ring

/-- Negation preserves Clifford phases. -/
theorem isCliffordPhase_neg_iff (φ : ℝ) : IsCliffordPhase (-φ) ↔ IsCliffordPhase φ := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩; push_cast; linarith
  · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; push_cast; ring

/-- Adding a Clifford phase preserves whether a phase is Clifford. -/
theorem isCliffordPhase_add_of_right {φ ψ : ℝ} (hψ : IsCliffordPhase ψ) :
    IsCliffordPhase (φ + ψ) ↔ IsCliffordPhase φ := by
  rcases hψ with ⟨m, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - m, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k + m, ?_⟩
    push_cast
    ring

/-- Adding `π` preserves `IsPiMultiple`. -/
theorem isPiMultiple_add_pi_iff (φ : ℝ) : IsPiMultiple (φ + Real.pi) ↔ IsPiMultiple φ := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linarith
  · rintro ⟨k, rfl⟩; refine ⟨k + 1, ?_⟩; push_cast; ring

/-- `exp (I * (2 * φ)) = 1` iff `φ` is a multiple of `π`. -/
theorem exp_I_two_mul_eq_one_iff (φ : ℝ) :
    Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = 1 ↔ IsPiMultiple φ := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hmul : ((2 * φ : ℝ) : ℂ) = ((n : ℝ) * (2 * Real.pi) : ℝ) := by
      apply mul_left_cancel₀ hI
      calc
        Complex.I * ((2 * φ : ℝ) : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
        _ = Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    have hr : 2 * φ = (n : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hmul
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- `exp (I * (2 * φ)) = -1` iff `φ` is an odd multiple of `π / 2`. -/
theorem exp_I_two_mul_eq_neg_one_iff (φ : ℝ) :
    Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = -1 ↔ IsOddHalfPiMultiple φ := by
  have hshift : Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = -1 ↔
      Complex.exp (Complex.I * ((2 * (φ - Real.pi / 2) : ℝ) : ℂ)) = 1 := by
    have h : Complex.I * ((2 * (φ - Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * ((2 * φ : ℝ) : ℂ) - Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [h, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, div_neg,
      div_one]
    exact neg_eq_iff_eq_neg.symm
  rw [hshift, exp_I_two_mul_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ring

/-- `exp (I * φ) = exp (-I * φ)` iff `φ` is a multiple of `π`. -/
theorem exp_I_eq_exp_neg_I_iff (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = Complex.exp (-(Complex.I * (φ : ℂ))) ↔
      IsPiMultiple φ := by
  rw [← exp_I_two_mul_eq_one_iff]
  have h2 : Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · intro h
    calc
      Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))
          = Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := h2
      _ = Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
          rw [← h]
      _ = 1 := by rw [← Complex.exp_add]; simp
  · intro h
    have hne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hne
    rw [← h2, h, ← Complex.exp_add]
    simp

/-- `exp (I * φ) = -exp (-I * φ)` iff `φ` is an odd multiple of `π / 2`. -/
theorem exp_I_eq_neg_exp_neg_I_iff (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = -Complex.exp (-(Complex.I * (φ : ℂ))) ↔
      IsOddHalfPiMultiple φ := by
  rw [← exp_I_two_mul_eq_neg_one_iff]
  have h2 : Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · intro h
    calc
      Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))
          = Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := h2
      _ = Complex.exp (Complex.I * (φ : ℂ)) * (-Complex.exp (-(Complex.I * (φ : ℂ)))) := by
          rw [← h]
      _ = -(Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) := by ring
      _ = -1 := by rw [← Complex.exp_add]; simp
  · intro h
    have hne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hne
    calc
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))
          = Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) := h2.symm
      _ = -1 := h
      _ = -(Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) := by
          rw [← Complex.exp_add]; simp
      _ = Complex.exp (Complex.I * (φ : ℂ)) * (-Complex.exp (-(Complex.I * (φ : ℂ)))) := by ring

/-- `exp (I * α) = 1` iff `α` is an integer multiple of `2π`. -/
theorem exp_I_eq_one_iff (α : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) = 1 ↔ ∃ k : ℤ, α = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hmul : (α : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hI
      calc
        Complex.I * (α : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
        _ = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective hmul
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- `exp (I * α) = -1` iff `α` is an odd integer multiple of `π`. -/
theorem exp_I_eq_neg_one_iff (α : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) = -1 ↔ ∃ k : ℤ, α = (2 * (k : ℝ) + 1) * Real.pi := by
  have hshift : Complex.exp (Complex.I * (α : ℂ)) = -1 ↔
      Complex.exp (Complex.I * ((α - Real.pi : ℝ) : ℂ)) = 1 := by
    have h : Complex.I * ((α - Real.pi : ℝ) : ℂ) =
        Complex.I * (α : ℂ) - Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [h, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, div_neg,
      div_one]
    exact neg_eq_iff_eq_neg.symm
  rw [hshift, exp_I_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; ring

/-! ### 2. Combinatorial ZX-diagrams -/

/-- The type of a node in a ZX-diagram: a $Z$-spider, an $X$-spider, or a Hadamard gate. -/
inductive NodeType : Type
  | Z
  | X
  | H
  deriving DecidableEq, Repr

/-- Whether a node type is a spider (`Z` or `X`). -/
def NodeType.isSpider : NodeType → Bool
  | .Z => true
  | .X => true
  | .H => false

/-- Opposite spider colour (`Z ↔ X`; fixes `H`). -/
def NodeType.flipColor : NodeType → NodeType
  | .Z => .X
  | .X => .Z
  | .H => .H

/-- Combinatorial representation of a ZX-diagram with `n` ordered inputs and `m` ordered outputs
(Section 2.1 of `arXiv:2603.09580`). -/
structure ZXDiagram (n m : ℕ) : Type (u + 1) where
  /-- Finite set of nodes `N_D`. -/
  Node : Type u
  /-- Finite set of wires `W_D`. -/
  Wire : Type u
  /-- Finiteness of the node set `N_D`. -/
  [fintypeNode : Fintype Node]
  /-- Decidable equality on the node set `N_D`. -/
  [decEqNode : DecidableEq Node]
  /-- Finiteness of the wire set `W_D`. -/
  [fintypeWire : Fintype Wire]
  /-- Decidable equality on the wire set `W_D`. -/
  [decEqWire : DecidableEq Wire]
  /-- Binary adjacency relation `a_D ⊆ N_D × W_D`. -/
  adj : Node → Wire → Prop
  /-- Decidability of the adjacency relation `a_D`. -/
  [decAdj : DecidableRel adj]
  /-- Node type `t_D(ν) ∈ {Z, X, H}`. -/
  nodeType : Node → NodeType
  /-- Real phase `φ_D(ν) ∈ ℝ`. -/
  phase : Node → ℝ
  /-- Totally ordered subset of input wires `I_D ⊆ W_D`. -/
  inputs : Fin n ↪ Wire
  /-- Totally ordered subset of output wires `O_D ⊆ W_D`. -/
  outputs : Fin m ↪ Wire
  /-- Global scalar factor `λ_D ∈ ℂ`. -/
  scalar : ℂ
  /-- Every Hadamard gate has phase `0`. -/
  phase_H : ∀ ν, nodeType ν = .H → phase ν = 0
  /-- Every Hadamard gate is adjacent to precisely two wires. -/
  card_adj_H : ∀ ν, nodeType ν = .H → (Finset.univ.filter (adj ν)).card = 2
  /-- Every wire has exactly two endpoints among adjacent nodes, inputs, and outputs. -/
  wire_endpoints : ∀ w,
    (Finset.univ.filter (fun ν ↦ adj ν w)).card +
      (if w ∈ Set.range inputs then 1 else 0) +
      (if w ∈ Set.range outputs then 1 else 0) = 2

namespace ZXDiagram

variable {n m : ℕ}

/-- `Fintype` instance on the node carrier of a ZX-diagram. -/
instance instFintypeNode (D : ZXDiagram.{u} n m) : Fintype D.Node := D.fintypeNode

/-- `DecidableEq` instance on the node carrier of a ZX-diagram. -/
instance instDecidableEqNode (D : ZXDiagram.{u} n m) : DecidableEq D.Node := D.decEqNode

/-- `Fintype` instance on the wire carrier of a ZX-diagram. -/
instance instFintypeWire (D : ZXDiagram.{u} n m) : Fintype D.Wire := D.fintypeWire

/-- `DecidableEq` instance on the wire carrier of a ZX-diagram. -/
instance instDecidableEqWire (D : ZXDiagram.{u} n m) : DecidableEq D.Wire := D.decEqWire

/-- `DecidableRel` instance on the adjacency relation of a ZX-diagram. -/
instance instDecidableRelAdj (D : ZXDiagram.{u} n m) : DecidableRel D.adj := D.decAdj

/-- The finset of wires adjacent to a node `ν`. -/
def adjWires (D : ZXDiagram.{u} n m) (ν : D.Node) : Finset D.Wire :=
  Finset.univ.filter (D.adj ν)

/-- Membership in `D.adjWires ν`. -/
@[simp]
theorem mem_adjWires_iff (D : ZXDiagram.{u} n m) (ν : D.Node) (w : D.Wire) :
    w ∈ D.adjWires ν ↔ D.adj ν w := by
  simp [adjWires]

/-- The finset of nodes adjacent to a wire `w`. -/
def adjNodes (D : ZXDiagram.{u} n m) (w : D.Wire) : Finset D.Node :=
  Finset.univ.filter (fun ν ↦ D.adj ν w)

/-- Membership in `D.adjNodes w`. -/
@[simp]
theorem mem_adjNodes_iff (D : ZXDiagram.{u} n m) (w : D.Wire) (ν : D.Node) :
    ν ∈ D.adjNodes w ↔ D.adj ν w := by
  simp [adjNodes]

/-- The finset of input wires `I_D`. -/
def inputSet (D : ZXDiagram.{u} n m) : Finset D.Wire :=
  Finset.univ.map D.inputs

/-- The finset of output wires `O_D`. -/
def outputSet (D : ZXDiagram.{u} n m) : Finset D.Wire :=
  Finset.univ.map D.outputs

/-- Membership in `D.inputSet`. -/
@[simp]
theorem mem_inputSet_iff (D : ZXDiagram.{u} n m) (w : D.Wire) :
    w ∈ D.inputSet ↔ ∃ i : Fin n, D.inputs i = w := by
  simp [inputSet]

/-- Membership in `D.outputSet`. -/
@[simp]
theorem mem_outputSet_iff (D : ZXDiagram.{u} n m) (w : D.Wire) :
    w ∈ D.outputSet ↔ ∃ j : Fin m, D.outputs j = w := by
  simp [outputSet]

/-- Whether a node is a spider (`Z` or `X`). -/
def IsSpider (D : ZXDiagram.{u} n m) (ν : D.Node) : Prop :=
  D.nodeType ν = .Z ∨ D.nodeType ν = .X

/-- Characterization of `IsSpider`. -/
theorem isSpider_iff (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsSpider ν ↔ D.nodeType ν = .Z ∨ D.nodeType ν = .X :=
  Iff.rfl

instance instDecidablePredIsSpider (D : ZXDiagram.{u} n m) : DecidablePred D.IsSpider :=
  fun ν ↦ inferInstanceAs (Decidable (D.nodeType ν = .Z ∨ D.nodeType ν = .X))

/-- Whether a node is a Hadamard gate. -/
def IsHGate (D : ZXDiagram.{u} n m) (ν : D.Node) : Prop :=
  D.nodeType ν = .H

/-- Characterization of `IsHGate`. -/
theorem isHGate_iff (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsHGate ν ↔ D.nodeType ν = .H :=
  Iff.rfl

instance instDecidablePredIsHGate (D : ZXDiagram.{u} n m) : DecidablePred D.IsHGate :=
  fun ν ↦ inferInstanceAs (Decidable (D.nodeType ν = .H))

/-- Every node is either a spider or an `H`-gate. -/
theorem isSpider_or_isHGate (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsSpider ν ∨ D.IsHGate ν := by
  cases h : D.nodeType ν <;> simp [IsSpider, IsHGate, h]

/-- No node is both a spider and an `H`-gate. -/
theorem not_isSpider_and_isHGate (D : ZXDiagram.{u} n m) (ν : D.Node) :
    ¬ (D.IsSpider ν ∧ D.IsHGate ν) := by
  rintro ⟨h1 | h1, h2⟩ <;> simp_all [IsHGate]

/-- Whether a spider is Clifford (a spider with phase a multiple of `π / 2`). -/
def IsCliffordSpider (D : ZXDiagram.{u} n m) (ν : D.Node) : Prop :=
  D.IsSpider ν ∧ IsCliffordPhase (D.phase ν)

/-- Characterization of `IsCliffordSpider`. -/
theorem isCliffordSpider_iff (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsCliffordSpider ν ↔ D.IsSpider ν ∧ IsCliffordPhase (D.phase ν) :=
  Iff.rfl

/-- Whether a spider is non-Clifford (a spider whose phase is not a multiple of `π / 2`). -/
def IsNonCliffordSpider (D : ZXDiagram.{u} n m) (ν : D.Node) : Prop :=
  D.IsSpider ν ∧ ¬ IsCliffordPhase (D.phase ν)

/-- Characterization of `IsNonCliffordSpider`. -/
theorem isNonCliffordSpider_iff (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsNonCliffordSpider ν ↔ D.IsSpider ν ∧ ¬ IsCliffordPhase (D.phase ν) :=
  Iff.rfl

/-- A ZX-diagram is Clifford iff every spider in it is Clifford. -/
def IsClifford (D : ZXDiagram.{u} n m) : Prop :=
  ∀ ν : D.Node, D.IsSpider ν → IsCliffordPhase (D.phase ν)

/-- Characterization of `IsClifford`. -/
theorem isClifford_iff (D : ZXDiagram.{u} n m) :
    D.IsClifford ↔ ∀ ν : D.Node, D.IsSpider ν → IsCliffordPhase (D.phase ν) :=
  Iff.rfl

/-- Every wire is adjacent to at most one `H`-gate (no two `H`-gates directly share a wire). -/
def NoAdjacentH (D : ZXDiagram.{u} n m) : Prop :=
  ∀ w : D.Wire, ∀ h₁ h₂ : D.Node,
    D.IsHGate h₁ → D.IsHGate h₂ → D.adj h₁ w → D.adj h₂ w → h₁ = h₂

/-- Characterization of `NoAdjacentH`. -/
theorem noAdjacentH_iff (D : ZXDiagram.{u} n m) :
    D.NoAdjacentH ↔ ∀ w : D.Wire, ∀ h₁ h₂ : D.Node,
      D.IsHGate h₁ → D.IsHGate h₂ → D.adj h₁ w → D.adj h₂ w → h₁ = h₂ :=
  Iff.rfl

/-- A wire is adjacent to at most two nodes. -/
theorem card_adjNodes_le_two (D : ZXDiagram.{u} n m) (w : D.Wire) :
    (D.adjNodes w).card ≤ 2 := by
  have h := D.wire_endpoints w
  change (D.adjNodes w).card + _ + _ = 2 at h
  omega

/-- Every `H`-gate is adjacent to two distinct wires `w₁ ≠ w₂`. -/
theorem exists_pair_adj_H (D : ZXDiagram.{u} n m) {h : D.Node} (hh : D.IsHGate h) :
    ∃ w₁ w₂ : D.Wire, w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} :=
  Finset.card_eq_two.mp (D.card_adj_H h hh)

/-! ### 3. Plain edges, H-edges, and spider adjacency (Definition 2.1, `def:edge`) -/

/-- A subset `e ⊆ W_D` is an *$H$-edge* if `e = {w₁, w₂}` for the two wires adjacent to some
`H`-gate (Definition 2.1, `def:edge`). -/
def IsHEdge (D : ZXDiagram.{u} n m) (e : Finset D.Wire) : Prop :=
  ∃ h : D.Node, D.IsHGate h ∧ D.adjWires h = e

/-- A subset `e ⊆ W_D` is a *plain edge* if `e = {w}` for a wire `w` not adjacent to any `H`-gate
(Definition 2.1, `def:edge`). -/
def IsPlainEdge (D : ZXDiagram.{u} n m) (e : Finset D.Wire) : Prop :=
  ∃ w : D.Wire, e = {w} ∧ ∀ h : D.Node, D.IsHGate h → ¬ D.adj h w

/-- The set `E_D ⊆ 2^W` of all plain edges and `H`-edges in `D` (Definition 2.1, `def:edge`). -/
def edges (D : ZXDiagram.{u} n m) : Set (Finset D.Wire) :=
  {e | D.IsPlainEdge e ∨ D.IsHEdge e}

/-- Two spiders `ν₁, ν₂` are adjacent in `D` if they are connected via a plain edge or an
`H`-edge (Definition 2.1, `def:edge`). -/
def SpiderAdj (D : ZXDiagram.{u} n m) (ν₁ ν₂ : D.Node) : Prop :=
  D.IsSpider ν₁ ∧ D.IsSpider ν₂ ∧
    ((∃ w : D.Wire, D.IsPlainEdge {w} ∧ D.adj ν₁ w ∧ D.adj ν₂ w) ∨
      (∃ h w₁ w₂, D.IsHGate h ∧ w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} ∧ D.adj ν₁ w₁ ∧ D.adj ν₂ w₂))

/-! ### 4. Local states, twisted local states, and tensor-contraction semantics -/

/-- The twisted local state `|ν_α⟩` on the adjacent wires of node `ν` (Definition 2.2 and
Section 3):
* `|0⟩^{⊗k} + e^{i(φ(ν) + α)} |1⟩^{⊗k}` for a `Z`-spider,
* `|+⟩^{⊗k} + e^{i(φ(ν) + α)} |-⟩^{⊗k}` for an `X`-spider,
* `|0+⟩ + |1-⟩` for an `H`-gate (unaffected by `α`). -/
noncomputable def twistedLocalState (D : ZXDiagram.{u} n m) (ν : D.Node) (α : ℝ)
    (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) : ℂ :=
  match D.nodeType ν with
  | .Z =>
    (if ∀ w, b w = 0 then (1 : ℂ) else 0) +
      Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
        (if ∀ w, b w = 1 then (1 : ℂ) else 0)
  | .X =>
    ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card *
      (1 + Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
        (-1 : ℂ) ^ (∑ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val)
  | .H =>
    ((Real.sqrt 2 : ℂ)⁻¹) *
      (-1 : ℂ) ^ (∏ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val

/-- The local state `|ν⟩ = |ν_0⟩` of a node `ν` (Definition 2.2). -/
noncomputable def localState (D : ZXDiagram.{u} n m) (ν : D.Node)
    (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) : ℂ :=
  D.twistedLocalState ν 0 b

/-- Twisting by `0` gives the untwisted local state: `|ν_0⟩ = |ν⟩`. -/
@[simp]
theorem twistedLocalState_zero (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.twistedLocalState ν 0 = D.localState ν := by
  rfl

/-- Twisting a Hadamard gate has no effect. -/
@[simp]
theorem twistedLocalState_H (D : ZXDiagram.{u} n m) {ν : D.Node} (hν : D.IsHGate ν) (α : ℝ) :
    D.twistedLocalState ν α = D.localState ν := by
  ext b
  rw [IsHGate] at hν
  simp [localState, twistedLocalState, hν]

/-- Explicit `Z`-spider evaluation of `twistedLocalState`. -/
theorem twistedLocalState_Z (D : ZXDiagram.{u} n m) {ν : D.Node} (hZ : D.nodeType ν = .Z)
    (α : ℝ) (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.twistedLocalState ν α b =
      (if ∀ w, b w = 0 then (1 : ℂ) else 0) +
        Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
          (if ∀ w, b w = 1 then (1 : ℂ) else 0) := by
  simp [twistedLocalState, hZ]

/-- Explicit `X`-spider evaluation of `twistedLocalState`. -/
theorem twistedLocalState_X (D : ZXDiagram.{u} n m) {ν : D.Node} (hX : D.nodeType ν = .X)
    (α : ℝ) (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.twistedLocalState ν α b =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card *
        (1 + Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
          (-1 : ℂ) ^ (∑ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val) := by
  simp [twistedLocalState, hX]

/-- Explicit `H`-gate evaluation of `twistedLocalState`. -/
theorem twistedLocalState_H_apply (D : ZXDiagram.{u} n m) {ν : D.Node} (hH : D.nodeType ν = .H)
    (α : ℝ) (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.twistedLocalState ν α b =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (-1 : ℂ) ^ (∏ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val := by
  simp [twistedLocalState, hH]

/-- Explicit `Z`-spider evaluation of `localState`. -/
theorem localState_Z (D : ZXDiagram.{u} n m) {ν : D.Node} (hZ : D.nodeType ν = .Z)
    (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.localState ν b =
      (if ∀ w, b w = 0 then (1 : ℂ) else 0) +
        Complex.exp (Complex.I * (D.phase ν : ℂ)) *
          (if ∀ w, b w = 1 then (1 : ℂ) else 0) := by
  simpa using D.twistedLocalState_Z hZ 0 b

/-- Explicit `X`-spider evaluation of `localState`. -/
theorem localState_X (D : ZXDiagram.{u} n m) {ν : D.Node} (hX : D.nodeType ν = .X)
    (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.localState ν b =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card *
        (1 + Complex.exp (Complex.I * (D.phase ν : ℂ)) *
          (-1 : ℂ) ^ (∑ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val) := by
  simpa using D.twistedLocalState_X hX 0 b

/-- Explicit `H`-gate evaluation of `localState`. -/
theorem localState_H_apply (D : ZXDiagram.{u} n m) {ν : D.Node} (hH : D.nodeType ν = .H)
    (b : {w : D.Wire // w ∈ D.adjWires ν} → ZMod 2) :
    D.localState ν b =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (-1 : ℂ) ^ (∏ w : {w : D.Wire // w ∈ D.adjWires ν}, b w).val := by
  simpa using D.twistedLocalState_H_apply hH 0 b

/-- Local amplitude of a node `ν` under a global wire bit assignment `c : D.Wire → ZMod 2`. -/
noncomputable def localAmp (D : ZXDiagram.{u} n m) (ν : D.Node) (c : D.Wire → ZMod 2) : ℂ :=
  D.localState ν (fun w ↦ c w.1)

/-- Evaluation of `localAmp` in terms of `localState`. -/
theorem localAmp_eq_localState (D : ZXDiagram.{u} n m) (ν : D.Node) (c : D.Wire → ZMod 2) :
    D.localAmp ν c = D.localState ν (fun w ↦ c w.1) := by
  rfl

/-- Explicit `Z`-spider formula for `localAmp`. -/
theorem localAmp_Z (D : ZXDiagram.{u} n m) {ν : D.Node} (hν : D.nodeType ν = .Z)
    (c : D.Wire → ZMod 2) :
    D.localAmp ν c =
      (if ∀ w ∈ D.adjWires ν, c w = 0 then (1 : ℂ) else 0) +
        Complex.exp (Complex.I * (D.phase ν : ℂ)) *
          (if ∀ w ∈ D.adjWires ν, c w = 1 then (1 : ℂ) else 0) := by
  simp [localAmp, localState, twistedLocalState, hν]

/-- Explicit `X`-spider formula for `localAmp`. -/
theorem localAmp_X (D : ZXDiagram.{u} n m) {ν : D.Node} (hν : D.nodeType ν = .X)
    (c : D.Wire → ZMod 2) :
    D.localAmp ν c =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card *
        (1 + Complex.exp (Complex.I * (D.phase ν : ℂ)) *
          (-1 : ℂ) ^ (∑ w ∈ D.adjWires ν, c w).val) := by
  simp only [localAmp, localState, twistedLocalState, hν, add_zero]
  congr 4
  exact congrArg ZMod.val (Finset.sum_attach (D.adjWires ν) c)

/-- Explicit `H`-gate formula for `localAmp` in terms of its two adjacent wires `w₁ ≠ w₂`. -/
theorem localAmp_H_pair (D : ZXDiagram.{u} n m) {h : D.Node} (hh : D.nodeType h = .H)
    {w₁ w₂ : D.Wire} (hne : w₁ ≠ w₂) (hadj : D.adjWires h = {w₁, w₂})
    (c : D.Wire → ZMod 2) :
    D.localAmp h c = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (c w₁ * c w₂).val := by
  simp only [localAmp, localState, twistedLocalState, hh]
  congr 2
  have hprod : (∏ w : {w : D.Wire // w ∈ D.adjWires h}, c w.1) = ∏ w ∈ D.adjWires h, c w :=
    Finset.prod_attach (D.adjWires h) c
  rw [hprod, hadj, Finset.prod_pair hne]

/-- The linear-map semantics `⟦D⟧ : (ℂ²)^{⊗n} → (ℂ²)^{⊗m}` of a ZX-diagram `D`, represented as
a `2^m × 2^n` complex matrix in the computational basis (Section 2.1). -/
noncomputable def eval (D : ZXDiagram.{u} n m) :
    Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun y x ↦
    D.scalar * ∑ c : D.Wire → ZMod 2,
      if (∀ i : Fin n, c (D.inputs i) = x i) ∧ (∀ j : Fin m, c (D.outputs j) = y j) then
        ∏ ν : D.Node, D.localAmp ν c
      else 0

/-- Matrix entry formula for `D.eval`. -/
theorem eval_apply (D : ZXDiagram.{u} n m) (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    D.eval y x = D.scalar * ∑ c : D.Wire → ZMod 2,
      if (∀ i : Fin n, c (D.inputs i) = x i) ∧ (∀ j : Fin m, c (D.outputs j) = y j) then
        ∏ ν : D.Node, D.localAmp ν c
      else 0 := by
  rfl

/-- The linear map on `QubitHilbert` represented by `D`. -/
noncomputable def evalLin (D : ZXDiagram.{u} n m) :
    InformationTheory.Coding.QubitHilbert (Fin n) →ₗ[ℂ]
      InformationTheory.Coding.QubitHilbert (Fin m) :=
  Matrix.toEuclideanLin D.eval

/-- Zero scalar meta-rule: any diagram with scalar `0` evaluates to the zero matrix. -/
theorem eval_eq_zero_of_scalar_zero {D : ZXDiagram.{u} n m} (h : D.scalar = 0) :
    D.eval = 0 := by
  ext y x
  simp [eval_apply, h]

/-- Scaling the global scalar multiplies `D.eval` by the same scalar. -/
def scaleScalar (D : ZXDiagram.{u} n m) (c : ℂ) : ZXDiagram.{u} n m where
  Node := D.Node
  Wire := D.Wire
  adj := D.adj
  nodeType := D.nodeType
  phase := D.phase
  inputs := D.inputs
  outputs := D.outputs
  scalar := c * D.scalar
  phase_H := D.phase_H
  card_adj_H := D.card_adj_H
  wire_endpoints := D.wire_endpoints

/-- Scaling the global scalar multiplies `D.eval` by `c`. -/
@[simp]
theorem eval_scaleScalar (D : ZXDiagram.{u} n m) (c : ℂ) :
    (D.scaleScalar c).eval = c • D.eval := by
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, eval_apply, eval_apply]
  change (c * D.scalar) * ∑ f : D.Wire → ZMod 2,
      (if (∀ i : Fin n, f (D.inputs i) = x i) ∧ (∀ j : Fin m, f (D.outputs j) = y j) then
        ∏ ν : D.Node, D.localAmp ν f else 0) = _
  rw [mul_assoc]

/-! ### 5. Diagram isomorphisms ("only connectivity matters") -/

/-- Combinatorial isomorphism of ZX-diagrams preserving adjacency, node types, phases, ordered
inputs/outputs, and global scalar. -/
structure DiagramIso (D₁ D₂ : ZXDiagram.{u} n m) where
  /-- Bijection between node sets. -/
  nodeEquiv : D₁.Node ≃ D₂.Node
  /-- Bijection between wire sets. -/
  wireEquiv : D₁.Wire ≃ D₂.Wire
  /-- Preservation of adjacency. -/
  adj_iff : ∀ ν w, D₁.adj ν w ↔ D₂.adj (nodeEquiv ν) (wireEquiv w)
  /-- Preservation of node types. -/
  nodeType_eq : ∀ ν, D₂.nodeType (nodeEquiv ν) = D₁.nodeType ν
  /-- Preservation of node phases. -/
  phase_eq : ∀ ν, D₂.phase (nodeEquiv ν) = D₁.phase ν
  /-- Preservation of ordered inputs. -/
  inputs_eq : ∀ i, wireEquiv (D₁.inputs i) = D₂.inputs i
  /-- Preservation of ordered outputs. -/
  outputs_eq : ∀ j, wireEquiv (D₁.outputs j) = D₂.outputs j
  /-- Equality of scalars. -/
  scalar_eq : D₁.scalar = D₂.scalar

/-- Reflexive diagram isomorphism. -/
def DiagramIso.refl (D : ZXDiagram.{u} n m) : DiagramIso D D where
  nodeEquiv := Equiv.refl _
  wireEquiv := Equiv.refl _
  adj_iff _ _ := Iff.rfl
  nodeType_eq _ := rfl
  phase_eq _ := rfl
  inputs_eq _ := rfl
  outputs_eq _ := rfl
  scalar_eq := rfl

/-- Symmetric diagram isomorphism. -/
def DiagramIso.symm {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂) : DiagramIso D₂ D₁ where
  nodeEquiv := e.nodeEquiv.symm
  wireEquiv := e.wireEquiv.symm
  adj_iff ν w := by
    have h := e.adj_iff (e.nodeEquiv.symm ν) (e.wireEquiv.symm w)
    simpa using h.symm
  nodeType_eq ν := by
    have h := e.nodeType_eq (e.nodeEquiv.symm ν)
    simpa using h.symm
  phase_eq ν := by
    have h := e.phase_eq (e.nodeEquiv.symm ν)
    simpa using h.symm
  inputs_eq i := by
    apply e.wireEquiv.injective
    simpa using (e.inputs_eq i).symm
  outputs_eq j := by
    apply e.wireEquiv.injective
    simpa using (e.outputs_eq j).symm
  scalar_eq := e.scalar_eq.symm

/-- Transitive composition of diagram isomorphisms. -/
def DiagramIso.trans {D₁ D₂ D₃ : ZXDiagram.{u} n m}
    (e₁ : DiagramIso D₁ D₂) (e₂ : DiagramIso D₂ D₃) : DiagramIso D₁ D₃ where
  nodeEquiv := e₁.nodeEquiv.trans e₂.nodeEquiv
  wireEquiv := e₁.wireEquiv.trans e₂.wireEquiv
  adj_iff ν w := (e₁.adj_iff ν w).trans (e₂.adj_iff _ _)
  nodeType_eq ν := (e₂.nodeType_eq _).trans (e₁.nodeType_eq ν)
  phase_eq ν := (e₂.phase_eq _).trans (e₁.phase_eq ν)
  inputs_eq i := by simp [e₁.inputs_eq, e₂.inputs_eq]
  outputs_eq j := by simp [e₁.outputs_eq, e₂.outputs_eq]
  scalar_eq := e₁.scalar_eq.trans e₂.scalar_eq

/-- Only connectivity matters: isomorphic ZX-diagrams evaluate to the exact same linear map. -/
theorem DiagramIso.eval_eq {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂) :
    D₁.eval = D₂.eval := by
  ext y x
  simp only [eval_apply, e.scalar_eq]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr e.wireEquiv (Equiv.refl (ZMod 2))) _ _ fun c ↦ ?_
  have hIO :
      ((∀ i, c (D₁.inputs i) = x i) ∧ (∀ j, c (D₁.outputs j) = y j)) ↔
      ((∀ i, c (e.wireEquiv.symm (D₂.inputs i)) = x i) ∧
        (∀ j, c (e.wireEquiv.symm (D₂.outputs j)) = y j)) := by
    constructor <;> rintro ⟨hi, ho⟩ <;> refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [← e.inputs_eq i] using hi i
    · simpa [← e.outputs_eq j] using ho j
    · simpa [← e.inputs_eq i] using hi i
    · simpa [← e.outputs_eq j] using ho j
  change (if (∀ i, c (D₁.inputs i) = x i) ∧ (∀ j, c (D₁.outputs j) = y j) then
      ∏ ν : D₁.Node, D₁.localAmp ν c else 0) =
    if (∀ i, c (e.wireEquiv.symm (D₂.inputs i)) = x i) ∧
        (∀ j, c (e.wireEquiv.symm (D₂.outputs j)) = y j) then
      ∏ ν : D₂.Node, D₂.localAmp ν (fun w ↦ c (e.wireEquiv.symm w)) else 0
  refine if_congr hIO ?_ rfl
  refine Fintype.prod_equiv e.nodeEquiv _ _ fun ν ↦ ?_
  have hadjMap : (D₁.adjWires ν).map e.wireEquiv.toEmbedding = D₂.adjWires (e.nodeEquiv ν) := by
    ext w
    simp only [Finset.mem_map, mem_adjWires_iff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w', hw', rfl⟩; exact (e.adj_iff ν w').mp hw'
    · intro hw; exact ⟨e.wireEquiv.symm w, (e.adj_iff ν _).mpr (by simpa using hw), by simp⟩
  have hcard : (D₂.adjWires (e.nodeEquiv ν)).card = (D₁.adjWires ν).card := by
    rw [← hadjMap, Finset.card_map]
  cases ht : D₁.nodeType ν
  · have ht2 : D₂.nodeType (e.nodeEquiv ν) = .Z := (e.nodeType_eq ν).trans ht
    rw [D₁.localAmp_Z ht, D₂.localAmp_Z ht2, e.phase_eq ν]
    have h0 : (∀ w ∈ D₁.adjWires ν, c w = 0) ↔
        (∀ w ∈ D₂.adjWires (e.nodeEquiv ν), c (e.wireEquiv.symm w) = 0) := by
      rw [← hadjMap]
      constructor
      · intro h w hw
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
        simpa using h w' hw'
      · intro h w hw
        simpa using h (e.wireEquiv w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    have h1 : (∀ w ∈ D₁.adjWires ν, c w = 1) ↔
        (∀ w ∈ D₂.adjWires (e.nodeEquiv ν), c (e.wireEquiv.symm w) = 1) := by
      rw [← hadjMap]
      constructor
      · intro h w hw
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
        simpa using h w' hw'
      · intro h w hw
        simpa using h (e.wireEquiv w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    simp only [h0, h1]
  · have ht2 : D₂.nodeType (e.nodeEquiv ν) = .X := (e.nodeType_eq ν).trans ht
    rw [D₁.localAmp_X ht, D₂.localAmp_X ht2, hcard, e.phase_eq ν]
    congr 4
    rw [← hadjMap, Finset.sum_map]
    simp
  · have ht2 : D₂.nodeType (e.nodeEquiv ν) = .H := (e.nodeType_eq ν).trans ht
    obtain ⟨w₁, w₂, hne, hpair⟩ := D₁.exists_pair_adj_H ht
    have hpair2 : D₂.adjWires (e.nodeEquiv ν) = {e.wireEquiv w₁, e.wireEquiv w₂} := by
      rw [← hadjMap, hpair]
      simp
    rw [D₁.localAmp_H_pair ht hne hpair,
      D₂.localAmp_H_pair ht2 (e.wireEquiv.injective.ne hne) hpair2]
    simp

/-! ### 6. Basic ZX-diagram generators and their semantics -/

/-- A single `Z`-spider with `n` inputs, `m` outputs, and phase `α`. -/
@[expose]
def zSpiderDiagram (n m : ℕ) (α : ℝ) : ZXDiagram.{0} n m where
  Node := Unit
  Wire := Fin n ⊕ Fin m
  adj _ _ := True
  nodeType _ := .Z
  phase _ := α
  inputs := ⟨Sum.inl, Sum.inl_injective⟩
  outputs := ⟨Sum.inr, Sum.inr_injective⟩
  scalar := 1
  phase_H _ h := by cases h
  card_adj_H _ h := by cases h
  wire_endpoints w := by
    cases w <;> simp

/-- Semantics of a `Z`-spider: `|0⟩^{⊗m}⟨0|^{⊗n} + e^{iα}|1⟩^{⊗m}⟨1|^{⊗n}`. -/
theorem eval_zSpiderDiagram (n m : ℕ) (α : ℝ) (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    (zSpiderDiagram n m α).eval y x =
      (if (∀ i, x i = 0) ∧ (∀ j, y j = 0) then (1 : ℂ) else 0) +
        Complex.exp (Complex.I * (α : ℂ)) *
          (if (∀ i, x i = 1) ∧ (∀ j, y j = 1) then (1 : ℂ) else 0) := by
  set D := zSpiderDiagram n m α
  let c₀ : D.Wire → ZMod 2 := Sum.elim x y
  let ν₀ : D.Node := ()
  rw [eval_apply]
  have hsc : D.scalar = 1 := rfl
  rw [hsc, one_mul, Fintype.sum_eq_single c₀]
  · have hIO : (∀ i, c₀ (D.inputs i) = x i) ∧ (∀ j, c₀ (D.outputs j) = y j) :=
      ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left hIO]
    have hprod : (∏ ν : D.Node, D.localAmp ν c₀) = D.localAmp ν₀ c₀ :=
      Fintype.prod_eq_single ν₀ fun ν hν ↦ (hν (Subsingleton.elim (α := Unit) ν ν₀)).elim
    rw [hprod, D.localAmp_Z (ν := ν₀) rfl c₀]
    have hW : D.adjWires ν₀ = Finset.univ := Finset.filter_true_of_mem fun _ _ ↦ trivial
    have h0 : (∀ w ∈ D.adjWires ν₀, c₀ w = 0) ↔ (∀ i, x i = 0) ∧ (∀ j, y j = 0) := by
      rw [hW]
      refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i) (Finset.mem_univ _),
        fun j ↦ h (Sum.inr j) (Finset.mem_univ _)⟩, fun ⟨hx, hy⟩ w _ ↦ ?_⟩
      cases w with
      | inl i => exact hx i
      | inr j => exact hy j
    have h1 : (∀ w ∈ D.adjWires ν₀, c₀ w = 1) ↔ (∀ i, x i = 1) ∧ (∀ j, y j = 1) := by
      rw [hW]
      refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i) (Finset.mem_univ _),
        fun j ↦ h (Sum.inr j) (Finset.mem_univ _)⟩, fun ⟨hx, hy⟩ w _ ↦ ?_⟩
      cases w with
      | inl i => exact hx i
      | inr j => exact hy j
    have hph : D.phase ν₀ = α := rfl
    rw [hph, ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · intro c hne
    have hnot : ¬ ((∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j)) := by
      rintro ⟨hi, ho⟩
      apply hne
      funext w
      cases w with
      | inl i => exact hi i
      | inr j => exact ho j
    simp only [hnot, ↓reduceIte]

/-- A single `X`-spider with `n` inputs, `m` outputs, and phase `α`. -/
@[expose]
def xSpiderDiagram (n m : ℕ) (α : ℝ) : ZXDiagram.{0} n m where
  Node := Unit
  Wire := Fin n ⊕ Fin m
  adj _ _ := True
  nodeType _ := .X
  phase _ := α
  inputs := ⟨Sum.inl, Sum.inl_injective⟩
  outputs := ⟨Sum.inr, Sum.inr_injective⟩
  scalar := 1
  phase_H _ h := by cases h
  card_adj_H _ h := by cases h
  wire_endpoints w := by
    cases w <;> simp

/-- Semantics of an `X`-spider: `|+⟩^{⊗m}⟨+|^{⊗n} + e^{iα}|-⟩^{⊗m}⟨-|^{⊗n}`. -/
theorem eval_xSpiderDiagram (n m : ℕ) (α : ℝ) (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    (xSpiderDiagram n m α).eval y x =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (n + m) *
        (1 + Complex.exp (Complex.I * (α : ℂ)) *
          (-1 : ℂ) ^ (∑ i : Fin n, x i + ∑ j : Fin m, y j).val) := by
  set D := xSpiderDiagram n m α
  let c₀ : D.Wire → ZMod 2 := Sum.elim x y
  let ν₀ : D.Node := ()
  rw [eval_apply]
  have hsc : D.scalar = 1 := rfl
  rw [hsc, one_mul, Fintype.sum_eq_single c₀]
  · have hIO : (∀ i, c₀ (D.inputs i) = x i) ∧ (∀ j, c₀ (D.outputs j) = y j) :=
      ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left hIO]
    have hprod : (∏ ν : D.Node, D.localAmp ν c₀) = D.localAmp ν₀ c₀ :=
      Fintype.prod_eq_single ν₀ fun ν hν ↦ (hν (Subsingleton.elim (α := Unit) ν ν₀)).elim
    rw [hprod, D.localAmp_X (ν := ν₀) rfl c₀]
    have hW : D.adjWires ν₀ = Finset.univ := Finset.filter_true_of_mem fun _ _ ↦ trivial
    have hcard : (D.adjWires ν₀).card = n + m := by
      rw [hW, Finset.card_univ]
      exact Fintype.card_sum.trans (by simp)
    have hsum : (∑ w ∈ D.adjWires ν₀, c₀ w) = ∑ i : Fin n, x i + ∑ j : Fin m, y j := by
      rw [hW]
      exact Fintype.sum_sum_type c₀
    have hph : D.phase ν₀ = α := rfl
    rw [hcard, hsum, hph]
  · intro c hne
    have hnot : ¬ ((∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j)) := by
      rintro ⟨hi, ho⟩
      apply hne
      funext w
      cases w with
      | inl i => exact hi i
      | inr j => exact ho j
    simp only [hnot, ↓reduceIte]

/-- A single Hadamard gate diagram (`1` input, `1` output). -/
@[expose]
def hGateDiagram : ZXDiagram.{0} 1 1 where
  Node := Unit
  Wire := Bool
  adj _ _ := True
  nodeType _ := .H
  phase _ := 0
  inputs := ⟨fun _ ↦ false, fun a b _ ↦ Subsingleton.elim a b⟩
  outputs := ⟨fun _ ↦ true, fun a b _ ↦ Subsingleton.elim a b⟩
  scalar := 1
  phase_H _ _ := rfl
  card_adj_H _ _ := by decide
  wire_endpoints w := by cases w <;> decide

/-- Semantics of the Hadamard gate diagram: `H_{y, x} = (1 / √2) (-1)^{y₀ x₀}`. -/
theorem eval_hGateDiagram (y x : Fin 1 → ZMod 2) :
    hGateDiagram.eval y x =
      ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (x 0 * y 0).val := by
  set D := hGateDiagram
  let c₀ : D.Wire → ZMod 2 := fun b ↦ Bool.rec (x 0) (y 0) b
  let ν₀ : D.Node := ()
  rw [eval_apply]
  have hsc : D.scalar = 1 := rfl
  rw [hsc, one_mul, Fintype.sum_eq_single c₀]
  · have hIO : (∀ i : Fin 1, c₀ (D.inputs i) = x i) ∧ (∀ j : Fin 1, c₀ (D.outputs j) = y j) := by
      constructor <;> intro i <;> fin_cases i <;> rfl
    rw [ite_eq_left hIO]
    have hprod : (∏ ν : D.Node, D.localAmp ν c₀) = D.localAmp ν₀ c₀ :=
      Fintype.prod_eq_single ν₀ fun ν hν ↦ (hν (Subsingleton.elim (α := Unit) ν ν₀)).elim
    let w₁ : D.Wire := false
    let w₂ : D.Wire := true
    have hadj : D.adjWires ν₀ = {w₁, w₂} := by decide
    rw [hprod, D.localAmp_H_pair (h := ν₀) rfl Bool.false_ne_true hadj c₀]
  · intro c hne
    have hnot : ¬ ((∀ i : Fin 1, c (D.inputs i) = x i) ∧ (∀ j : Fin 1, c (D.outputs j) = y j)) := by
      rintro ⟨hi, ho⟩
      apply hne
      funext (b : Bool)
      cases b
      · exact hi 0
      · exact ho 0
    simp only [hnot, ↓reduceIte]

/-- An `n`-wire identity diagram (zero nodes, every wire both input and output). -/
@[expose]
def idDiagram (n : ℕ) : ZXDiagram.{0} n n where
  Node := Empty
  Wire := Fin n
  adj e _ := e.elim
  decAdj e _ := e.elim
  nodeType e := e.elim
  phase e := e.elim
  inputs := Function.Embedding.refl _
  outputs := Function.Embedding.refl _
  scalar := 1
  phase_H e := e.elim
  card_adj_H e := e.elim
  wire_endpoints w := by simp

/-- Semantics of the `n`-wire identity diagram is the identity matrix. -/
@[simp]
theorem eval_idDiagram (n : ℕ) : (idDiagram n).eval = 1 := by
  ext y x
  set D := idDiagram n
  rw [eval_apply, Matrix.one_apply]
  have hsc : D.scalar = 1 := rfl
  rw [hsc, one_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    let c₀ : D.Wire → ZMod 2 := y
    rw [Fintype.sum_eq_single c₀]
    · have hIO : (∀ i : Fin n, c₀ (D.inputs i) = y i) ∧ (∀ j : Fin n, c₀ (D.outputs j) = y j) :=
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [ite_eq_left hIO]
      exact Finset.prod_empty
    · intro c hne
      have hnot : ¬ ((∀ i : Fin n, c (D.inputs i) = y i) ∧
          (∀ j : Fin n, c (D.outputs j) = y j)) := by
        rintro ⟨hi, _⟩
        exact hne (funext hi)
      simp only [hnot, ↓reduceIte]
  · simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot : ¬ ((∀ i : Fin n, c (D.inputs i) = x i) ∧
        (∀ j : Fin n, c (D.outputs j) = y j)) := by
      rintro ⟨hi, ho⟩
      exact hyx (funext fun i ↦ (ho i).symm.trans (hi i))
    simp only [hnot, ↓reduceIte]

/-- A 2-qubit swap diagram. -/
@[expose]
def swapDiagram : ZXDiagram.{0} 2 2 where
  Node := Empty
  Wire := Fin 2
  adj e _ := e.elim
  decAdj e _ := e.elim
  nodeType e := e.elim
  phase e := e.elim
  inputs := Function.Embedding.refl _
  outputs := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  scalar := 1
  phase_H e := e.elim
  card_adj_H e := e.elim
  wire_endpoints w := by
    have h1 : w ∈ Set.range (Function.Embedding.refl (Fin 2)) := ⟨w, rfl⟩
    simp [h1]

/-- Semantics of the 2-qubit swap diagram: `|y₀ y₁⟩⟨x₀ x₁|` iff `y₀ = x₁ ∧ y₁ = x₀`. -/
theorem eval_swapDiagram (y x : Fin 2 → ZMod 2) :
    swapDiagram.eval y x = if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  set D := swapDiagram
  rw [eval_apply]
  have hsc : D.scalar = 1 := rfl
  rw [hsc, one_mul]
  by_cases h : y 0 = x 1 ∧ y 1 = x 0
  · rw [ite_eq_left h]
    let c₀ : D.Wire → ZMod 2 := x
    rw [Fintype.sum_eq_single c₀]
    · have hIO : (∀ i : Fin 2, c₀ (D.inputs i) = x i) ∧ (∀ j : Fin 2, c₀ (D.outputs j) = y j) := by
        refine ⟨fun _ ↦ rfl, fun j ↦ ?_⟩
        fin_cases j
        · exact h.1.symm
        · exact h.2.symm
      rw [ite_eq_left hIO]
      exact Finset.prod_empty
    · intro c hne
      have hnot : ¬ ((∀ i : Fin 2, c (D.inputs i) = x i) ∧
          (∀ j : Fin 2, c (D.outputs j) = y j)) := by
        rintro ⟨hi, _⟩
        exact hne (funext hi)
      simp only [hnot, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot : ¬ ((∀ i : Fin 2, c (D.inputs i) = x i) ∧
        (∀ j : Fin 2, c (D.outputs j) = y j)) := by
      rintro ⟨hi, ho⟩
      apply h
      refine ⟨?_, ?_⟩
      · have h0 := ho 0
        exact h0.symm.trans (hi 1)
      · have h1 := ho 1
        exact h1.symm.trans (hi 0)
    simp only [hnot, ↓reduceIte]

/-- A single `Z`-spider diagram is Clifford iff its phase is Clifford. -/
theorem isClifford_zSpiderDiagram_iff (n m : ℕ) (α : ℝ) :
    (zSpiderDiagram n m α).IsClifford ↔ IsCliffordPhase α := by
  rw [isClifford_iff]
  constructor
  · intro h; exact h () (Or.inl rfl)
  · intro h _ _; exact h

/-- A single `X`-spider diagram is Clifford iff its phase is Clifford. -/
theorem isClifford_xSpiderDiagram_iff (n m : ℕ) (α : ℝ) :
    (xSpiderDiagram n m α).IsClifford ↔ IsCliffordPhase α := by
  rw [isClifford_iff]
  constructor
  · intro h; exact h () (Or.inr rfl)
  · intro h _ _; exact h

/-- The single Hadamard gate diagram is Clifford. -/
theorem isClifford_hGateDiagram : hGateDiagram.IsClifford := by
  rw [isClifford_iff]
  intro ν hsp
  exact ((hGateDiagram.isSpider_iff ν).mp hsp).elim (by intro h; cases h) (by intro h; cases h)

/-- The `n`-wire identity diagram is Clifford. -/
theorem isClifford_idDiagram (n : ℕ) : (idDiagram n).IsClifford := by
  rw [isClifford_iff]; intro ν; exact ν.elim

/-- The 2-qubit swap diagram is Clifford. -/
theorem isClifford_swapDiagram : swapDiagram.IsClifford := by
  rw [isClifford_iff]; intro ν; exact ν.elim

end ZXDiagram

end Papers.arxiv_2603_09580
