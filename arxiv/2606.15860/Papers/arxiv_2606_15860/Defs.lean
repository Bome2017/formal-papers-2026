module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Mizuno, "New lower bounds for the
   degree/diameter problem via interaction with a browser-accessible LLM", arXiv:2606.15860
   (v1), https://arxiv.org/abs/2606.15860v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Route-Chart Lifts and Voltage Controllers (`arXiv:2606.15860v1`)

This module formalizes the foundational definitions of Appendix A (`\S A.1`–`\S A.4`) and
Section 2.3 of Ryosuke Mizuno, *New lower bounds for the degree/diameter problem via interaction
with a browser-accessible LLM* (`arXiv:2606.15860v1`), stated on canonical `Mathlib` and `TauCeti`
graph and linear-algebra carriers under standard Lean axioms:

- **Loopless multigraphs and nonbacktracking walks**:
  boundary-map construction `multigraphOfBoundary` into `Graph V E`, nonbacktracking multigraph
  walks `IsNonbacktrackingMultigraphWalk` on `Graph.Walk`, nonbacktracking simple-graph walks
  `IsNonbacktrackingSimpleWalk` on `SimpleGraph.Walk`, and `IsExactNBController`.
- **Directed edges and abelian voltage lifts**: `DirectedEdge`,
  orientation reversal `DirectedEdge.reverse`, `VoltageAssignment`, orientation-independent edge
  quotient `VoltageLiftEdge`, regular voltage lift multigraph `voltageLift`, simple-graph view
  `voltageLiftSimpleGraph`, and walk voltage accumulation `voltageSum`.
- **Symmetric alphabets and inverse-consistent labelings**:
  `SymmetricAlphabet`, concrete four-symbol alphabet `fourSymbolAlphabet`, reduced words
  `IsReducedWord`, dart labelings `InverseConsistentLabeling`, and walk label sequences `walkWord`.
- **Route charts and route-chart lift graphs**:
  `RouteChart` over `Matrix.GeneralLinearGroup (Fin s) Fq`, transition product `wordMatrix`,
  controllability matrix `controllabilityMatrix`, universality `RouteChart.IsUniversal`,
  ring-equivalence transport `RouteChart.mapRingEquiv`, multigraph lift `routeChartLiftMultigraph`,
  and simple-graph lift `routeChartLift`.

## Main declarations

- `Papers.arxiv_2606_15860.multigraphOfBoundary`
- `Papers.arxiv_2606_15860.IsNonbacktrackingMultigraphWalk`,
  `Papers.arxiv_2606_15860.IsNonbacktrackingSimpleWalk`,
  `Papers.arxiv_2606_15860.IsExactNBController`
- `Papers.arxiv_2606_15860.DirectedEdge`, `Papers.arxiv_2606_15860.VoltageAssignment`,
  `Papers.arxiv_2606_15860.voltageLift`, `Papers.arxiv_2606_15860.voltageLiftSimpleGraph`,
  `Papers.arxiv_2606_15860.voltageSum`
- `Papers.arxiv_2606_15860.SymmetricAlphabet`, `Papers.arxiv_2606_15860.fourSymbolAlphabet`,
  `Papers.arxiv_2606_15860.IsReducedWord`, `Papers.arxiv_2606_15860.InverseConsistentLabeling`
- `Papers.arxiv_2606_15860.RouteChart`, `Papers.arxiv_2606_15860.wordMatrix`,
  `Papers.arxiv_2606_15860.controllabilityMatrix`,
  `Papers.arxiv_2606_15860.RouteChart.IsUniversal`,
  `Papers.arxiv_2606_15860.routeChartLiftMultigraph`, `Papers.arxiv_2606_15860.routeChartLift`

## Source correspondence

- `paper.tex:1152-1161`: `multigraphOfBoundary`,
  `instLooplessMultigraphOfBoundary`.
- `paper.tex:1163-1173`: `IsNonbacktrackingMultigraphWalk`,
  `IsNonbacktrackingSimpleWalk`.
- `paper.tex:1186-1223, 1247-1248`: `DirectedEdge`, `VoltageAssignment`,
  `VoltageLiftEdge`, `voltageLift`, `voltageLiftSimpleGraph`, `voltageSum`, `IsExactNBController`.
- `paper.tex:1253-1280`: `SymmetricAlphabet`, `fourSymbolAlphabet`,
  `IsReducedWord`, `InverseConsistentLabeling`, `walkWord`.
- `paper.tex:1315-1360`: `RouteChart`, `wordMatrix`,
  `controllabilityMatrix`, `RouteChart.IsUniversal`, `routeChartLiftMultigraph`, `routeChartLift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15860

open scoped Graph Matrix

/-! ### 1. Loopless Multigraphs and Nonbacktracking Walks (`\S A.1`) -/

section MultigraphsAndWalks

variable {V E : Type*}

/-- A loopless multigraph constructed from a boundary map `∂ : E → {p : Sym2 V // ¬ p.IsDiag}`
assigning a two-element endpoint set in $\binom{V}{2}$ to each edge `e : E`. -/
def multigraphOfBoundary (boundary : E → {p : Sym2 V // ¬ p.IsDiag}) : Graph V E where
  vertexSet := Set.univ
  IsLink e u v := (boundary e).1 = s(u, v)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun u v h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e u v w z h₁ h₂
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact Sym2.ind (f := fun p ↦ ∃ x y, p = s(x, y)) (fun x y ↦ ⟨x, y, rfl⟩) (boundary e).1
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

theorem multigraphOfBoundary_def (boundary : E → {p : Sym2 V // ¬ p.IsDiag}) :
    (multigraphOfBoundary boundary).vertexSet = Set.univ ∧
      (multigraphOfBoundary boundary).edgeSet = Set.univ ∧
      ∀ e u v, (multigraphOfBoundary boundary).IsLink e u v ↔ (boundary e).1 = s(u, v) := by
  exact ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

@[simp, grind =]
theorem vertexSet_multigraphOfBoundary (boundary : E → {p : Sym2 V // ¬ p.IsDiag}) :
    V(multigraphOfBoundary boundary) = Set.univ := by
  rfl

@[simp, grind =]
theorem edgeSet_multigraphOfBoundary (boundary : E → {p : Sym2 V // ¬ p.IsDiag}) :
    E(multigraphOfBoundary boundary) = Set.univ := by
  rfl

@[simp, grind =]
theorem isLink_multigraphOfBoundary_iff (boundary : E → {p : Sym2 V // ¬ p.IsDiag})
    (e : E) (u v : V) :
    (multigraphOfBoundary boundary).IsLink e u v ↔ (boundary e).1 = s(u, v) := by
  rfl

/-- Every multigraph constructed from a two-element boundary map is loopless. -/
instance instLooplessMultigraphOfBoundary (boundary : E → {p : Sym2 V // ¬ p.IsDiag}) :
    (multigraphOfBoundary boundary).Loopless where
  not_isLoopAt e x h := (boundary e).2 (by
    change (boundary e).1 = s(x, x) at h
    rw [h]
    exact Sym2.mk_isDiag_iff.mpr rfl)

/-- A walk `p : B.Walk u v` in a multigraph `B : Graph V E` is **nonbacktracking** if no two
consecutive traversed edges have the same edge identifier (`e_{i+1} ≠ e_i`). -/
def IsNonbacktrackingMultigraphWalk {B : Graph V E} {u v : V} (p : B.Walk u v) : Prop :=
  p.edges.IsChain (· ≠ ·)

theorem isNonbacktrackingMultigraphWalk_def {B : Graph V E} {u v : V} (p : B.Walk u v) :
    IsNonbacktrackingMultigraphWalk p = p.edges.IsChain (· ≠ ·) := by
  rfl

@[simp, grind =]
theorem isNonbacktrackingMultigraphWalk_iff {B : Graph V E} {u v : V} (p : B.Walk u v) :
    IsNonbacktrackingMultigraphWalk p ↔ p.edges.IsChain (· ≠ ·) := by
  rfl

theorem isNonbacktrackingMultigraphWalk_nil {B : Graph V E} (u : V) :
    IsNonbacktrackingMultigraphWalk (.nil : B.Walk u u) := by
  simp [IsNonbacktrackingMultigraphWalk]

theorem isNonbacktrackingMultigraphWalk_singleton {B : Graph V E} {u v : V} (e : E)
    (h : B.IsLink e u v) :
    IsNonbacktrackingMultigraphWalk (.cons e h .nil) := by
  simp [IsNonbacktrackingMultigraphWalk]

theorem isNonbacktrackingMultigraphWalk_cons_cons {B : Graph V E} {u v w z : V}
    (e₁ e₂ : E) (h₁ : B.IsLink e₁ u v) (h₂ : B.IsLink e₂ v w) (p : B.Walk w z) :
    IsNonbacktrackingMultigraphWalk (.cons e₁ h₁ (.cons e₂ h₂ p)) ↔
      e₁ ≠ e₂ ∧ IsNonbacktrackingMultigraphWalk (.cons e₂ h₂ p) := by
  simp [IsNonbacktrackingMultigraphWalk]

/-- A walk `p : C.Walk u v` in a simple graph `C : SimpleGraph V` is **nonbacktracking** if no two
consecutive undirected edges coincide (`e_{i+1} ≠ e_i`). -/
def IsNonbacktrackingSimpleWalk {C : SimpleGraph V} {u v : V} (p : C.Walk u v) : Prop :=
  p.edges.IsChain (· ≠ ·)

theorem isNonbacktrackingSimpleWalk_def {C : SimpleGraph V} {u v : V} (p : C.Walk u v) :
    IsNonbacktrackingSimpleWalk p = p.edges.IsChain (· ≠ ·) := by
  rfl

@[simp, grind =]
theorem isNonbacktrackingSimpleWalk_iff {C : SimpleGraph V} {u v : V} (p : C.Walk u v) :
    IsNonbacktrackingSimpleWalk p ↔ p.edges.IsChain (· ≠ ·) := by
  rfl

theorem isNonbacktrackingSimpleWalk_nil {C : SimpleGraph V} (u : V) :
    IsNonbacktrackingSimpleWalk (.nil : C.Walk u u) := by
  simp [IsNonbacktrackingSimpleWalk]

theorem isNonbacktrackingSimpleWalk_singleton {C : SimpleGraph V} {u v : V} (h : C.Adj u v) :
    IsNonbacktrackingSimpleWalk (.cons h .nil) := by
  simp [IsNonbacktrackingSimpleWalk]

theorem isNonbacktrackingSimpleWalk_cons_cons {C : SimpleGraph V} {u v w z : V}
    (h₁ : C.Adj u v) (h₂ : C.Adj v w) (p : C.Walk w z) :
    IsNonbacktrackingSimpleWalk (.cons h₁ (.cons h₂ p)) ↔
      s(u, v) ≠ s(v, w) ∧ IsNonbacktrackingSimpleWalk (.cons h₂ p) := by
  simp [IsNonbacktrackingSimpleWalk]

/-- A simple graph `C : SimpleGraph V` is an **exact-NB-`s` controller** if every ordered pair of
vertices `(c, d)` is joined by a nonbacktracking walk of length exactly `s`. -/
def IsExactNBController (C : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ c d : V, ∃ p : C.Walk c d, p.length = s ∧ IsNonbacktrackingSimpleWalk p

theorem isExactNBController_def (C : SimpleGraph V) (s : ℕ) :
    IsExactNBController C s =
      (∀ c d : V, ∃ p : C.Walk c d, p.length = s ∧ IsNonbacktrackingSimpleWalk p) := by
  rfl

@[simp, grind =]
theorem isExactNBController_iff (C : SimpleGraph V) (s : ℕ) :
    IsExactNBController C s ↔
      ∀ c d : V, ∃ p : C.Walk c d, p.length = s ∧ IsNonbacktrackingSimpleWalk p := by
  rfl

end MultigraphsAndWalks

/-! ### 2. Directed Edges and Abelian Voltage Lifts (`\S A.2`) -/

section VoltageLifts

variable {V E H : Type*}

/-- A directed edge `(src, edge, dst)` of a multigraph `B : Graph V E` witnessing
`B.IsLink edge src dst`. -/
@[ext]
structure DirectedEdge (B : Graph V E) where
  /-- Source vertex of the directed edge. -/
  src : V
  /-- Underlying undirected edge identifier. -/
  edge : E
  /-- Destination vertex of the directed edge. -/
  dst : V
  /-- Proof that `edge` links `src` and `dst` in `B`. -/
  isLink : B.IsLink edge src dst

/-- Reversal $\overline{\vec{e}} = (v, e, u)$ of a directed edge $\vec{e} = (u, e, v)$. -/
def DirectedEdge.reverse {B : Graph V E} (d : DirectedEdge B) : DirectedEdge B where
  src := d.dst
  edge := d.edge
  dst := d.src
  isLink := d.isLink.symm

@[simp]
theorem DirectedEdge.src_reverse {B : Graph V E} (d : DirectedEdge B) :
    d.reverse.src = d.dst := by
  rfl

@[simp]
theorem DirectedEdge.edge_reverse {B : Graph V E} (d : DirectedEdge B) :
    d.reverse.edge = d.edge := by
  rfl

@[simp]
theorem DirectedEdge.dst_reverse {B : Graph V E} (d : DirectedEdge B) :
    d.reverse.dst = d.src := by
  rfl

@[simp]
theorem DirectedEdge.reverse_reverse {B : Graph V E} (d : DirectedEdge B) :
    d.reverse.reverse = d := by
  rfl

theorem DirectedEdge.reverse_ne {B : Graph V E} [B.Loopless] (d : DirectedEdge B) :
    d.reverse ≠ d := by
  intro h
  exact d.isLink.ne (congrArg DirectedEdge.src h).symm

/-- An `H`-valued **voltage assignment** on a multigraph `B : Graph V E` with values in an additive
abelian group `H`, satisfying $\gamma(\overline{\vec{e}}) = -\gamma(\vec{e})$ for every directed
edge $\vec{e}$. -/
@[ext]
structure VoltageAssignment (B : Graph V E) (H : Type*) [AddCommGroup H] where
  /-- Voltage assigned to each directed edge. -/
  toFun : DirectedEdge B → H
  /-- Orientation-reversal law $\gamma(\overline{\vec{e}}) = -\gamma(\vec{e})$. -/
  map_reverse : ∀ d : DirectedEdge B, toFun d.reverse = -toFun d

instance instCoeFunVoltageAssignment (B : Graph V E) (H : Type*) [AddCommGroup H] :
    CoeFun (VoltageAssignment B H) (fun _ ↦ DirectedEdge B → H) where
  coe := VoltageAssignment.toFun

@[simp]
theorem VoltageAssignment.coe_mk {B : Graph V E} [AddCommGroup H]
    (f : DirectedEdge B → H) (hf : ∀ d, f d.reverse = -f d) (d : DirectedEdge B) :
    (VoltageAssignment.mk f hf) d = f d := by
  rfl

@[simp]
theorem VoltageAssignment.apply_reverse {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) (d : DirectedEdge B) :
    γ d.reverse = -γ d := by
  exact γ.map_reverse d

/-- Equivalence relation identifying the two opposite orientations of a lifted edge in the regular
voltage lift $B^\gamma$: `((u, e, v), h)` and `((v, e, u), h + γ(u, e, v))` represent the same
undirected edge. -/
def voltageLiftEdgeSetoid {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) : Setoid (DirectedEdge B × H) where
  r p q := p = q ∨ (q.1 = p.1.reverse ∧ q.2 = p.2 + γ p.1)
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by
      rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ (h | ⟨hd, hh⟩)
      · exact Or.inl h.symm
      · dsimp only at hd hh ⊢
        refine Or.inr ⟨by rw [hd, DirectedEdge.reverse_reverse], ?_⟩
        rw [hd, hh, γ.apply_reverse, add_neg_cancel_right]
    trans := by
      rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ⟨d₃, h₃⟩ (h₁₂ | ⟨hd₁, hh₁⟩) (h₂₃ | ⟨hd₂, hh₂⟩)
      · exact Or.inl (h₁₂.trans h₂₃)
      · rw [h₁₂]; exact Or.inr ⟨hd₂, hh₂⟩
      · rw [← h₂₃]; exact Or.inr ⟨hd₁, hh₁⟩
      · dsimp only at hd₁ hh₁ hd₂ hh₂
        left
        refine Prod.ext ?_ ?_
        · rw [hd₂, hd₁, DirectedEdge.reverse_reverse]
        · rw [hh₂, hd₁, hh₁, γ.apply_reverse, add_neg_cancel_right]
  }

theorem voltageLiftEdgeSetoid_r_iff {B : Graph V E} [AddCommGroup H]
    (γ : VoltageAssignment B H) (p q : DirectedEdge B × H) :
    (voltageLiftEdgeSetoid γ).r p q ↔
      p = q ∨ (q.1 = p.1.reverse ∧ q.2 = p.2 + γ p.1) := by
  rfl

/-- Orientation-independent undirected edge type of the regular voltage lift $B^\gamma$. -/
def VoltageLiftEdge {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H) : Type _ :=
  Quotient (voltageLiftEdgeSetoid γ)

/-- Canonical constructor of an undirected lifted edge from a directed base edge `d` and fiber
element `h : H`. -/
def VoltageLiftEdge.mk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (d : DirectedEdge B) (h : H) : VoltageLiftEdge γ :=
  Quotient.mk (voltageLiftEdgeSetoid γ) (d, h)

@[simp]
theorem VoltageLiftEdge.mk_reverse {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (d : DirectedEdge B) (h : H) :
    VoltageLiftEdge.mk γ d.reverse (h + γ d) = VoltageLiftEdge.mk γ d h := by
  exact (Quotient.sound (Or.inr ⟨rfl, rfl⟩)).symm

theorem VoltageLiftEdge.mk_eq_mk_iff {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (d₁ d₂ : DirectedEdge B) (h₁ h₂ : H) :
    VoltageLiftEdge.mk γ d₁ h₁ = VoltageLiftEdge.mk γ d₂ h₂ ↔
      (d₁ = d₂ ∧ h₁ = h₂) ∨ (d₂ = d₁.reverse ∧ h₂ = h₁ + γ d₁) := by
  change Quotient.mk (voltageLiftEdgeSetoid γ) (d₁, h₁) =
      Quotient.mk (voltageLiftEdgeSetoid γ) (d₂, h₂) ↔ _
  rw [Quotient.eq, voltageLiftEdgeSetoid_r_iff, Prod.ext_iff]

/-- Every undirected lifted edge in `VoltageLiftEdge γ` is represented by some directed base edge
`d` and fiber element `h : H`. -/
theorem VoltageLiftEdge.exists_mk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (e : VoltageLiftEdge γ) :
    ∃ (d : DirectedEdge B) (h : H), e = VoltageLiftEdge.mk γ d h := by
  exact Quotient.inductionOn e fun ⟨d, h⟩ ↦ ⟨d, h, rfl⟩

/-- Underlying base edge identifier of a lifted edge in `VoltageLiftEdge γ`. -/
def VoltageLiftEdge.baseEdge {B : Graph V E} [AddCommGroup H] {γ : VoltageAssignment B H} :
    VoltageLiftEdge γ → E :=
  Quotient.lift (fun p ↦ p.1.edge) (by
    rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ (h | ⟨hd, -⟩)
    · rw [h]
    · dsimp only at hd ⊢
      rw [hd, DirectedEdge.edge_reverse])

@[simp, grind =]
theorem VoltageLiftEdge.baseEdge_mk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (d : DirectedEdge B) (h : H) :
    (VoltageLiftEdge.mk γ d h).baseEdge = d.edge := by
  rfl

/-- Unordered endpoint pair in `Sym2 (V × H)` of a lifted edge in `VoltageLiftEdge γ`. -/
def VoltageLiftEdge.ends {B : Graph V E} [AddCommGroup H] {γ : VoltageAssignment B H} :
    VoltageLiftEdge γ → Sym2 (V × H) :=
  Quotient.lift (fun p ↦ s((p.1.src, p.2), (p.1.dst, p.2 + γ p.1))) (by
    rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ (h | ⟨hd, hh⟩)
    · rw [h]
    · dsimp only at hd hh ⊢
      rw [hd, hh, DirectedEdge.src_reverse, DirectedEdge.dst_reverse,
        VoltageAssignment.apply_reverse, add_neg_cancel_right]
      exact Sym2.eq_swap)

@[simp, grind =]
theorem VoltageLiftEdge.ends_mk {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    (d : DirectedEdge B) (h : H) :
    (VoltageLiftEdge.mk γ d h).ends = s((d.src, h), (d.dst, h + γ d)) := by
  rfl

/-- The regular voltage lift multigraph $B^\gamma$ on vertex set `V × H` (`\S A.2`), joining
`(u, h)` and `(v, h + γ(u, e, v))` for every directed edge `(u, e, v)` of `B` and `h : H`. -/
def voltageLift (B : Graph V E) [AddCommGroup H] (γ : VoltageAssignment B H) :
    Graph (V × H) (VoltageLiftEdge γ) where
  vertexSet := Set.univ
  IsLink e p q := e.ends = s(p, q)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun p q h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e p q r s h₁ h₂
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    refine Quotient.inductionOn e fun ⟨d, h⟩ ↦ ⟨(d.src, h), (d.dst, h + γ d), rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem vertexSet_voltageLift (B : Graph V E) [AddCommGroup H] (γ : VoltageAssignment B H) :
    V(voltageLift B γ) = Set.univ := by
  rfl

@[simp, grind =]
theorem edgeSet_voltageLift (B : Graph V E) [AddCommGroup H] (γ : VoltageAssignment B H) :
    E(voltageLift B γ) = Set.univ := by
  rfl

@[simp, grind =]
theorem isLink_voltageLift_iff (B : Graph V E) [AddCommGroup H] (γ : VoltageAssignment B H)
    (e : VoltageLiftEdge γ) (p q : V × H) :
    (voltageLift B γ).IsLink e p q ↔ e.ends = s(p, q) := by
  rfl

/-- Simple undirected graph on `V × H` induced by a loopless voltage-equipped multigraph
`(B, γ)`. -/
def voltageLiftSimpleGraph (B : Graph V E) [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) : SimpleGraph (V × H) where
  Adj p q := ∃ d : DirectedEdge B, d.src = p.1 ∧ d.dst = q.1 ∧ q.2 = p.2 + γ d
  symm := ⟨by
    rintro ⟨u, h₁⟩ ⟨v, h₂⟩ ⟨d, rfl, rfl, rfl⟩
    exact ⟨d.reverse, rfl, rfl, by simp⟩⟩
  loopless := ⟨by
    rintro ⟨u, h⟩ ⟨d, hsrc, hdst, -⟩
    exact d.isLink.ne (hsrc.trans hdst.symm)⟩

theorem voltageLiftSimpleGraph_def (B : Graph V E) [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) (p q : V × H) :
    (voltageLiftSimpleGraph B γ).Adj p q =
      (∃ d : DirectedEdge B, d.src = p.1 ∧ d.dst = q.1 ∧ q.2 = p.2 + γ d) := by
  rfl

@[simp, grind =]
theorem voltageLiftSimpleGraph_adj_iff (B : Graph V E) [B.Loopless] [AddCommGroup H]
    (γ : VoltageAssignment B H) (p q : V × H) :
    (voltageLiftSimpleGraph B γ).Adj p q ↔
      ∃ d : DirectedEdge B, d.src = p.1 ∧ d.dst = q.1 ∧ q.2 = p.2 + γ d := by
  rfl

/-- Accumulated **voltage sum** $\sum_{i=1}^\ell \gamma(\vec{e}_i) \in H$ along a walk `p` in
`B`. -/
def voltageSum {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H) :
    {u v : V} → B.Walk u v → H
  | _, _, .nil => 0
  | _, _, .cons e h rest => γ ⟨_, e, _, h⟩ + voltageSum γ rest

@[simp, grind =]
theorem voltageSum_nil {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H) (u : V) :
    voltageSum γ (.nil : B.Walk u u) = 0 := by
  rfl

@[simp, grind =]
theorem voltageSum_cons {B : Graph V E} [AddCommGroup H] (γ : VoltageAssignment B H)
    {u v w : V} (e : E) (h : B.IsLink e u v) (rest : B.Walk v w) :
    voltageSum γ (.cons e h rest) = γ ⟨u, e, v, h⟩ + voltageSum γ rest := by
  rfl

end VoltageLifts

/-! ### 3. Symmetric Alphabets and Inverse-Consistent Labelings (`\S A.3`) -/

section SymmetricAlphabets

/-- A **symmetric alphabet**: a type `S` equipped with a fixed-point-free
involution $t \mapsto t^{-1}$. -/
@[ext]
structure SymmetricAlphabet (S : Type*) where
  /-- Fixed-point-free involution $t \mapsto t^{-1}$. -/
  inv : S → S
  /-- Involutive law $(t^{-1})^{-1} = t$. -/
  inv_inv : Function.Involutive inv
  /-- Fixed-point-freeness $t^{-1} \ne t$. -/
  inv_ne : ∀ t : S, inv t ≠ t

@[simp, grind =]
theorem SymmetricAlphabet.inv_inv_apply {S : Type*} (α : SymmetricAlphabet S) (t : S) :
    α.inv (α.inv t) = t := by
  exact α.inv_inv t

theorem SymmetricAlphabet.inv_bijective {S : Type*} (α : SymmetricAlphabet S) :
    Function.Bijective α.inv := by
  exact α.inv_inv.bijective

/-- Concrete four-symbol symmetric alphabet on `Fin 4` (`0 ↔ 1`, `2 ↔ 3`) used in `\S A.6` for
$\{a, a^{-1}, b, b^{-1}\}$. -/
def fourSymbolAlphabet : SymmetricAlphabet (Fin 4) where
  inv := ![1, 0, 3, 2]
  inv_inv t := by fin_cases t <;> rfl
  inv_ne t := by fin_cases t <;> decide

@[simp]
theorem fourSymbolAlphabet_inv_zero : fourSymbolAlphabet.inv 0 = 1 := by
  rfl

@[simp]
theorem fourSymbolAlphabet_inv_one : fourSymbolAlphabet.inv 1 = 0 := by
  rfl

@[simp]
theorem fourSymbolAlphabet_inv_two : fourSymbolAlphabet.inv 2 = 3 := by
  rfl

@[simp]
theorem fourSymbolAlphabet_inv_three : fourSymbolAlphabet.inv 3 = 2 := by
  rfl

/-- A word `w : Fin s → S` of length `s` over a symmetric alphabet `α` is **reduced** if
$w(i + 1) \ne w(i)^{-1}$ for all $0 \le i < s - 1$. -/
def IsReducedWord {S : Type*} (α : SymmetricAlphabet S) {s : ℕ} (w : Fin s → S) : Prop :=
  ∀ (i : Fin s) (hi : i.val + 1 < s), w ⟨i.val + 1, hi⟩ ≠ α.inv (w i)

theorem isReducedWord_def {S : Type*} (α : SymmetricAlphabet S) {s : ℕ} (w : Fin s → S) :
    IsReducedWord α w =
      (∀ (i : Fin s) (hi : i.val + 1 < s), w ⟨i.val + 1, hi⟩ ≠ α.inv (w i)) := by
  rfl

@[simp, grind =]
theorem isReducedWord_iff {S : Type*} (α : SymmetricAlphabet S) {s : ℕ} (w : Fin s → S) :
    IsReducedWord α w ↔
      ∀ (i : Fin s) (hi : i.val + 1 < s), w ⟨i.val + 1, hi⟩ ≠ α.inv (w i) := by
  rfl

instance instDecidableIsReducedWord {S : Type*} [DecidableEq S] (α : SymmetricAlphabet S)
    {s : ℕ} (w : Fin s → S) : Decidable (IsReducedWord α w) := by
  rw [isReducedWord_def]
  infer_instance

/-- An **inverse-consistent labeling** of the directed edges (`SimpleGraph.Dart`) of a simple graph
`C : SimpleGraph V` by a symmetric alphabet `α : SymmetricAlphabet S`:
1. At every vertex `u : V`, outgoing darts `u → v` take each label in `S` bijectively.
2. Reversing a dart inverts its label: $\ell(v \to u) = \ell(u \to v)^{-1}$. -/
@[ext]
structure InverseConsistentLabeling {V S : Type*} (C : SimpleGraph V)
    (α : SymmetricAlphabet S) where
  /-- Symbol assigned to each directed edge (`C.Dart`). -/
  label : C.Dart → S
  /-- At each vertex `u`, outgoing neighbors receive every symbol in `S` bijectively. -/
  bijective_out : ∀ u : V, Function.Bijective (fun v : C.neighborSet u ↦ label ⟨(u, v.1), v.2⟩)
  /-- Reversing the orientation of an edge applies the alphabet involution. -/
  label_symm : ∀ d : C.Dart, label d.symm = α.inv (label d)

@[simp]
theorem InverseConsistentLabeling.label_symm_apply {V S : Type*} {C : SimpleGraph V}
    {α : SymmetricAlphabet S} (ℓ : InverseConsistentLabeling C α) (d : C.Dart) :
    ℓ.label d.symm = α.inv (ℓ.label d) := by
  exact ℓ.label_symm d

/-- The word `Fin p.length → S` of edge labels traversed along a walk `p : C.Walk u v`. -/
def walkWord {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    (ℓ : InverseConsistentLabeling C α) {u v : V} (p : C.Walk u v) (i : Fin p.length) : S :=
  ℓ.label (p.darts[i.val]'(by rw [SimpleGraph.Walk.length_darts]; exact i.isLt))

@[simp, grind =]
theorem walkWord_apply {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    (ℓ : InverseConsistentLabeling C α) {u v : V} (p : C.Walk u v) (i : Fin p.length) :
    walkWord ℓ p i =
      ℓ.label (p.darts[i.val]'(by rw [SimpleGraph.Walk.length_darts]; exact i.isLt)) := by
  rfl

end SymmetricAlphabets

/-! ### 4. Route Charts and Route-Chart Lift Graphs (`\S A.4`) -/

section RouteCharts

/-- A **route chart** on `Fin s → Fq` over a symmetric alphabet `α`:
assigns $A_t \in \mathrm{GL}_s(\mathbb{F}_q)$ and $b_t \in \mathbb{F}_q^s$ to each symbol $t \in S$
satisfying the inverse-symbol identities $A_{t^{-1}} = A_t^{-1}$ and $b_{t^{-1}} = A_t^{-1} b_t$. -/
@[ext]
structure RouteChart {S : Type*} (α : SymmetricAlphabet S) (s : ℕ)
    (Fq : Type*) [CommRing Fq] where
  /-- Invertible transition matrix $A_t \in \mathrm{GL}_s(\mathbb{F}_q)$ for each symbol $t$. -/
  A : S → Matrix.GeneralLinearGroup (Fin s) Fq
  /-- Control vector $b_t \in \mathbb{F}_q^s$ for each symbol $t$. -/
  b : S → (Fin s → Fq)
  /-- Inverse-symbol matrix condition $A_{t^{-1}} = A_t^{-1}$ (`(A.1)`). -/
  map_inv_A : ∀ t : S, A (α.inv t) = (A t)⁻¹
  /-- Inverse-symbol vector condition $b_{t^{-1}} = A_t^{-1} b_t$ (`(A.1)`). -/
  map_inv_b : ∀ t : S, b (α.inv t) = (((A t)⁻¹).1 : Matrix (Fin s) (Fin s) Fq).mulVec (b t)

@[simp]
theorem RouteChart.A_inv_sym {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (t : S) :
    chart.A (α.inv t) = (chart.A t)⁻¹ := by
  exact chart.map_inv_A t

@[simp]
theorem RouteChart.b_inv_sym {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (t : S) :
    chart.b (α.inv t) = (((chart.A t)⁻¹).1 : Matrix (Fin s) (Fin s) Fq).mulVec (chart.b t) := by
  exact chart.map_inv_b t

/-- Product of transition matrices along the suffix $(t_{k+1}, \ldots, t_s)$ of a word `w`
(`k : ℕ`, multiplying `(A (w (s - 1))) * ⋯ * (A (w k))`). -/
def suffixMatrix {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (w : Fin s → S) : ℕ → Matrix (Fin s) (Fin s) Fq :=
  fun k ↦ ((List.finRange s).drop k).reverse.foldr
    (fun idx acc ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq) * acc) 1

/-- Full word transition matrix $A_w = A_{t_s} A_{t_{s-1}} \cdots A_{t_1}$. -/
def wordMatrix {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (w : Fin s → S) : Matrix (Fin s) (Fin s) Fq :=
  ((List.finRange s).reverse.map fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq)).prod

theorem wordMatrix_def {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (w : Fin s → S) :
    wordMatrix chart w =
      ((List.finRange s).reverse.map
        fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq)).prod := by
  rfl

/-- Suffix matrix product $\prod_{m = j+1}^{s-1} A_{w(m)} = A_{t_s} \cdots A_{t_{j+2}}$ appearing
before $b_{t_{j+1}}$ in column `j` of the controllability matrix `(A.2)`. -/
def controllabilityColumnMatrix {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (w : Fin s → S) (j : Fin s) :
    Matrix (Fin s) (Fin s) Fq :=
  (((List.finRange s).drop (j.val + 1)).reverse.map
    fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq)).prod

theorem controllabilityColumnMatrix_def {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (w : Fin s → S) (j : Fin s) :
    controllabilityColumnMatrix chart w j =
      (((List.finRange s).drop (j.val + 1)).reverse.map
        fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq)).prod := by
  rfl

/-- The **controllability matrix** $M_w \in M_s(\mathbb{F}_q)$ (`(A.2)` in `\label{def:chart}`),
whose `j`-th column is $A_{t_s} \cdots A_{t_{j+2}} b_{t_{j+1}}$. -/
def controllabilityMatrix {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (w : Fin s → S) :
    Matrix (Fin s) (Fin s) Fq :=
  Matrix.of fun r j ↦ ((controllabilityColumnMatrix chart w j).mulVec (chart.b (w j))) r

theorem controllabilityMatrix_def {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (w : Fin s → S) :
    controllabilityMatrix chart w =
      Matrix.of fun r j ↦ ((controllabilityColumnMatrix chart w j).mulVec (chart.b (w j))) r := by
  rfl

@[simp, grind =]
theorem controllabilityMatrix_apply {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) (w : Fin s → S) (r j : Fin s) :
    controllabilityMatrix chart w r j =
      ((controllabilityColumnMatrix chart w j).mulVec (chart.b (w j))) r := by
  rfl

/-- A route chart on `Fin s → Fq` is **universal** if for every reduced word
`w` of length `s`, the controllability matrix $M_w$ is nonsingular (`IsUnit (M_w).det`). -/
def RouteChart.IsUniversal {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) : Prop :=
  ∀ w : Fin s → S, IsReducedWord α w → IsUnit (controllabilityMatrix chart w).det

theorem RouteChart.isUniversal_def {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) :
    chart.IsUniversal =
      (∀ w : Fin s → S, IsReducedWord α w → IsUnit (controllabilityMatrix chart w).det) := by
  rfl

@[simp, grind =]
theorem RouteChart.isUniversal_iff {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) :
    chart.IsUniversal ↔
      ∀ w : Fin s → S, IsReducedWord α w → IsUnit (controllabilityMatrix chart w).det := by
  rfl

/-- Transport of a `RouteChart` along a ring isomorphism `e : F₁ ≃+* F₂`. -/
def RouteChart.mapRingEquiv {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) : RouteChart α s F₂ where
  A t := Matrix.GeneralLinearGroup.map e.toRingHom (chart.A t)
  b t i := e (chart.b t i)
  map_inv_A t := by
    rw [chart.map_inv_A, map_inv]
  map_inv_b t := by
    ext i
    have hb := congrFun (chart.map_inv_b t) i
    have hinv : Matrix.GeneralLinearGroup.map e.toRingHom (chart.A t)⁻¹ =
        (Matrix.GeneralLinearGroup.map e.toRingHom (chart.A t))⁻¹ :=
      map_inv (Matrix.GeneralLinearGroup.map e.toRingHom) (chart.A t)
    simp only [Matrix.mulVec, dotProduct] at hb ⊢
    rw [hb, map_sum, ← hinv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    rfl

@[simp]
theorem RouteChart.mapRingEquiv_A_coe {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) (t : S) :
    (((chart.mapRingEquiv e).A t).1 : Matrix (Fin s) (Fin s) F₂) =
      (((chart.A t).1 : Matrix (Fin s) (Fin s) F₁).map e) := by
  rfl

@[simp]
theorem RouteChart.mapRingEquiv_b {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) (t : S) (i : Fin s) :
    (chart.mapRingEquiv e).b t i = e (chart.b t i) := by
  rfl

/-- Single affine fiber step $x \mapsto A_t x + \lambda b_t$ along symbol `t` with control
parameter `λ : Fq`. -/
def chartStep {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (t : S) (lam : Fq) (x : Fin s → Fq) : Fin s → Fq :=
  ((chart.A t).1 : Matrix (Fin s) (Fin s) Fq).mulVec x + lam • chart.b t

theorem chartStep_def {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (t : S) (lam : Fq) (x : Fin s → Fq) :
    chartStep chart t lam x =
      ((chart.A t).1 : Matrix (Fin s) (Fin s) Fq).mulVec x + lam • chart.b t := by
  rfl

@[simp, grind =]
theorem chartStep_apply {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (t : S) (lam : Fq) (x : Fin s → Fq) (i : Fin s) :
    chartStep chart t lam x i =
      (((chart.A t).1 : Matrix (Fin s) (Fin s) Fq).mulVec x) i + lam * chart.b t i := by
  rfl

theorem chartStep_inv {S : Type*} {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (chart : RouteChart α s Fq) (t : S) (lam : Fq) (x : Fin s → Fq) :
    chartStep chart (α.inv t) (-lam) (chartStep chart t lam x) = x := by
  simp only [chartStep, chart.map_inv_A, chart.map_inv_b, Matrix.mulVec_add,
    Matrix.mulVec_smul]
  have hmul : (((chart.A t)⁻¹).1 : Matrix (Fin s) (Fin s) Fq) *
      ((chart.A t).1 : Matrix (Fin s) (Fin s) Fq) = 1 :=
    Units.inv_mul (chart.A t)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, neg_smul, add_neg_cancel_right]

/-- Equivalence relation identifying the two opposite orientations `(d, x, λ)` and
`(d.symm, A_{ℓ(d)} x + λ b_{ℓ(d)}, -λ)` of an undirected edge added in `\label{def:lift}`. -/
def routeChartEdgeSetoid {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) :
    Setoid (C.Dart × (Fin s → Fq) × Fq) where
  r p q := p = q ∨
    (q.1 = p.1.symm ∧ q.2.1 = chartStep chart (ℓ.label p.1) p.2.2 p.2.1 ∧ q.2.2 = -p.2.2)
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by
      rintro ⟨d₁, x₁, l₁⟩ ⟨d₂, x₂, l₂⟩ (h | ⟨hd, hx, hl⟩)
      · exact Or.inl h.symm
      · dsimp only at hd hx hl ⊢
        refine Or.inr ⟨by rw [hd, SimpleGraph.Dart.symm_symm], ?_, by rw [hl, neg_neg]⟩
        rw [hd, ℓ.label_symm, hl, hx, chartStep_inv]
    trans := by
      rintro ⟨d₁, x₁, l₁⟩ ⟨d₂, x₂, l₂⟩ ⟨d₃, x₃, l₃⟩
        (h₁₂ | ⟨hd₁, hx₁, hl₁⟩) (h₂₃ | ⟨hd₂, hh₂⟩)
      · exact Or.inl (h₁₂.trans h₂₃)
      · rw [h₁₂]; exact Or.inr ⟨hd₂, hh₂⟩
      · rw [← h₂₃]; exact Or.inr ⟨hd₁, hx₁, hl₁⟩
      · rcases hh₂ with ⟨hx₂, hl₂⟩
        dsimp only at hd₁ hx₁ hl₁ hd₂ hx₂ hl₂
        left
        refine Prod.ext (by rw [hd₂, hd₁, SimpleGraph.Dart.symm_symm])
          (Prod.ext ?_ (by rw [hl₂, hl₁, neg_neg]))
        rw [hx₂, hd₁, ℓ.label_symm, hl₁, hx₁, chartStep_inv]
  }

/-- Undirected edge type of the multigraph produced by the edge-adding rule of
`\label{def:lift}`. -/
def RouteChartLiftEdge {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) : Type _ :=
  Quotient (routeChartEdgeSetoid ℓ chart)

/-- Canonical constructor for an edge of `routeChartLiftMultigraph`. -/
def RouteChartLiftEdge.mk {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (d : C.Dart) (x : Fin s → Fq) (lam : Fq) : RouteChartLiftEdge ℓ chart :=
  Quotient.mk (routeChartEdgeSetoid ℓ chart) (d, x, lam)

theorem RouteChartLiftEdge.mk_eq_mk_iff {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (d₁ d₂ : C.Dart) (x₁ x₂ : Fin s → Fq) (l₁ l₂ : Fq) :
    RouteChartLiftEdge.mk ℓ chart d₁ x₁ l₁ = RouteChartLiftEdge.mk ℓ chart d₂ x₂ l₂ ↔
      (d₁ = d₂ ∧ x₁ = x₂ ∧ l₁ = l₂) ∨
        (d₂ = d₁.symm ∧ x₂ = chartStep chart (ℓ.label d₁) l₁ x₁ ∧ l₂ = -l₁) := by
  change Quotient.mk (routeChartEdgeSetoid ℓ chart) (d₁, x₁, l₁) =
      Quotient.mk (routeChartEdgeSetoid ℓ chart) (d₂, x₂, l₂) ↔ _
  rw [Quotient.eq]
  change (d₁, x₁, l₁) = (d₂, x₂, l₂) ∨ _ ↔ _
  simp only [Prod.ext_iff]

/-- Every edge of `routeChartLiftMultigraph` is represented by some dart `d : C.Dart`, fiber point
`x : Fin s → Fq`, and control parameter `lam : Fq`. -/
theorem RouteChartLiftEdge.exists_mk {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (e : RouteChartLiftEdge ℓ chart) :
    ∃ (d : C.Dart) (x : Fin s → Fq) (lam : Fq), e = RouteChartLiftEdge.mk ℓ chart d x lam := by
  exact Quotient.inductionOn e fun ⟨d, x, lam⟩ ↦ ⟨d, x, lam, rfl⟩

/-- Unordered endpoint pair in `Sym2 (V × (Fin s → Fq))` of a `RouteChartLiftEdge`. -/
def RouteChartLiftEdge.ends {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    {ℓ : InverseConsistentLabeling C α} {chart : RouteChart α s Fq} :
    RouteChartLiftEdge ℓ chart → Sym2 (V × (Fin s → Fq)) :=
  Quotient.lift
    (fun p ↦ s((p.1.fst, p.2.1), (p.1.snd, chartStep chart (ℓ.label p.1) p.2.2 p.2.1)))
    (by
      rintro ⟨d₁, x₁, l₁⟩ ⟨d₂, x₂, l₂⟩ (h | ⟨hd, hx, hl⟩)
      · rw [h]
      · dsimp only at hd hx hl ⊢
        have hsnd : d₁.symm.snd = d₁.fst := rfl
        rw [hd, SimpleGraph.Dart.fst_symm, hsnd, ℓ.label_symm, hl, hx, chartStep_inv]
        exact Sym2.eq_swap)

@[simp, grind =]
theorem RouteChartLiftEdge.ends_mk {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (d : C.Dart) (x : Fin s → Fq) (lam : Fq) :
    (RouteChartLiftEdge.mk ℓ chart d x lam).ends =
      s((d.fst, x), (d.snd, chartStep chart (ℓ.label d) lam x)) := by
  rfl

/-- Multigraph produced directly by the edge-adding rule of `\label{def:lift}` before proving
simplicity in `\label{lem:lift}`(1). -/
def routeChartLiftMultigraph {V S : Type*} (C : SimpleGraph V) (α : SymmetricAlphabet S)
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) :
    Graph (V × (Fin s → Fq)) (RouteChartLiftEdge ℓ chart) where
  vertexSet := Set.univ
  IsLink e p q := e.ends = s(p, q)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun p q h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e p q r s' h₁ h₂
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    refine Quotient.inductionOn e fun ⟨d, x, lam⟩ ↦
      ⟨(d.fst, x), (d.snd, chartStep chart (ℓ.label d) lam x), rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem isLink_routeChartLiftMultigraph_iff {V S : Type*} (C : SimpleGraph V)
    (α : SymmetricAlphabet S) {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (e : RouteChartLiftEdge ℓ chart) (p q : V × (Fin s → Fq)) :
    (routeChartLiftMultigraph C α ℓ chart).IsLink e p q ↔ e.ends = s(p, q) := by
  rfl

/-- The **route-chart lift simple graph** $G(C, S, \ell, A, b)$ on vertex set
$V(C) \times \mathbb{F}_q^s$: vertices `(u, x)` and `(v, y)` are adjacent iff there exist an
adjacency `h : C.Adj u v` and control parameter `λ : Fq` such that
$y = A_{\ell(u \to v)} x + \lambda b_{\ell(u \to v)}$. -/
def routeChartLift {V S : Type*} (C : SimpleGraph V) (α : SymmetricAlphabet S)
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) :
    SimpleGraph (V × (Fin s → Fq)) where
  Adj p q := ∃ (h : C.Adj p.1 q.1) (lam : Fq),
    q.2 = chartStep chart (ℓ.label ⟨(p.1, q.1), h⟩) lam p.2
  symm := ⟨by
    rintro ⟨u, x⟩ ⟨v, y⟩ ⟨h, lam, hy⟩
    dsimp only at h hy ⊢
    refine ⟨h.symm, -lam, ?_⟩
    have hsymm : (⟨(v, u), h.symm⟩ : C.Dart) = (⟨(u, v), h⟩ : C.Dart).symm := rfl
    rw [hy, hsymm, ℓ.label_symm, chartStep_inv]⟩
  loopless := ⟨by
    rintro ⟨u, x⟩ ⟨h, -, -⟩
    exact C.loopless.irrefl u h⟩

theorem routeChartLift_def {V S : Type*} (C : SimpleGraph V) (α : SymmetricAlphabet S)
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (p q : V × (Fin s → Fq)) :
    (routeChartLift C α ℓ chart).Adj p q =
      (∃ (h : C.Adj p.1 q.1) (lam : Fq),
        q.2 = chartStep chart (ℓ.label ⟨(p.1, q.1), h⟩) lam p.2) := by
  rfl

@[simp, grind =]
theorem routeChartLift_adj_iff {V S : Type*} (C : SimpleGraph V) (α : SymmetricAlphabet S)
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (p q : V × (Fin s → Fq)) :
    (routeChartLift C α ℓ chart).Adj p q ↔
      ∃ (h : C.Adj p.1 q.1) (lam : Fq),
        q.2 = chartStep chart (ℓ.label ⟨(p.1, q.1), h⟩) lam p.2 := by
  rfl

end RouteCharts

end Papers.arxiv_2606_15860
