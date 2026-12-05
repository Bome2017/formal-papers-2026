module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2611_23018.BuildingBlockD
public import Papers.arxiv_2611_23018.LadderGraph

/-!
# The Combined Gadget X(S): Definition, Bipartition, and Degrees

This module formalizes the center graph admissibility specification (`CenterGraph.IsAdmissible`),
its instantiation on the empty graph and on ladder supergraphs $L_r \le S \le K_{r,r}$ ($r \ge 1$),
and the combined gadget $X(S)$ built from two copies $D_L, D_R$ of the 20-vertex building block
$D$ and an admissible center graph $S$, together with its balanced bipartition, vertex degrees,
and exact edge counts.

## Main declarations

* `Papers.arxiv_2611_23018.CenterGraph`, `Papers.arxiv_2611_23018.CenterGraph.Vertex`,
  `Papers.arxiv_2611_23018.CenterGraph.IsAdmissible`: the center graph parameter $S$ and its
  admissibility conditions `(a)` and `(b)`.
* `Papers.arxiv_2611_23018.isAdmissible_empty`, `Papers.arxiv_2611_23018.centerGraphLadder`,
  `Papers.arxiv_2611_23018.isAdmissible_centerGraphLadder`: admissibility of the empty center graph
  and of all bipartite ladder supergraphs $L_r \le S \le K_{r,r}$ ($r \ge 1$).
* `Papers.arxiv_2611_23018.XVertex`, `Papers.arxiv_2611_23018.xGraph`,
  `Papers.arxiv_2611_23018.xTermCL`, `Papers.arxiv_2611_23018.xTermDL`,
  `Papers.arxiv_2611_23018.xTermCR`, `Papers.arxiv_2611_23018.xTermDR`: vertex type, graph $X(S)$,
  and the four terminals.
* `Papers.arxiv_2611_23018.xPartA`, `Papers.arxiv_2611_23018.xPartB`,
  `Papers.arxiv_2611_23018.isBipartiteWith_xGraph`, `Papers.arxiv_2611_23018.degree_xGraph_left`,
  `Papers.arxiv_2611_23018.degree_xGraph_right`, `Papers.arxiv_2611_23018.degree_xGraph_center`,
  `Papers.arxiv_2611_23018.card_edgeFinset_xGraph_empty`,
  `Papers.arxiv_2611_23018.card_edgeFinset_xGraph_nonempty`: bipartition, vertex degrees, and edge
  counts.

## Source correspondence

Anchored to `main.tex` (`arXiv:2611.23018v1`, Sections 2.2–2.3):

* Center graph specification (`subsec:X`, conditions (`\ref{cond:S-paths}`) and
  (`\ref{cond:S-deletion}`)): `CenterGraph`, `CenterGraph.IsAdmissible`.
* Construction of $X(S)$ and Figure 2 (`fig:X`): `XVertex`, `xGraph`, `xPartA`, `xPartB`,
  `isBipartiteWith_xGraph`.
* Ladder supergraph admissibility (`subsec:consequences`): `centerGraphLadder`,
  `isAdmissible_centerGraphLadder`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

universe u

section CenterGraphSpec

/-- A center graph configuration for the gadget `X(S)`: either empty (`X(∅)`), or a simple graph
`graph` on a vertex type `V` equipped with partite sets `partU`, `partW` and four terminal vertices
`xL, xR, yL, yR`. -/
inductive CenterGraph : Type (u + 1)
  | empty : CenterGraph
  | nonempty {V : Type u} (graph : SimpleGraph V) (partU partW : Set V)
      (xL xR yL yR : V) : CenterGraph

/-- The vertex type of a `CenterGraph`. -/
@[reducible]
def CenterGraph.Vertex : CenterGraph.{u} → Type u
  | .empty => PEmpty.{u + 1}
  | @CenterGraph.nonempty V _ _ _ _ _ _ _ => V

/-- Admissibility conditions for a `CenterGraph`: `empty` is always admissible, while a nonempty
`CenterGraph` must be a balanced bipartite graph with `xL, xR ∈ partU`, `yL, yR ∈ partW` (either
all four terminals distinct, or `S ≃g K_2` with `xL = xR` and `yL = yR`) satisfying conditions (a)
and (b) of Section 2.2. -/
def CenterGraph.IsAdmissible : CenterGraph.{u} → Prop
  | .empty => True
  | .nonempty S U W xL xR yL yR =>
    S.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧ U.ncard = W.ncard ∧
      xL ∈ U ∧ xR ∈ U ∧ yL ∈ W ∧ yR ∈ W ∧
      ((xL ≠ xR ∧ yL ≠ yR) ∨
        (Nonempty (S ≃g (⊤ : SimpleGraph (Fin 2))) ∧ xL = xR ∧ yL = yR)) ∧
      HasHamPathBetween S xL yR ∧ HasHamPathBetween S yL xR ∧
      (∀ z ∈ U, ∀ (hyL : yL ≠ z) (hyR : yR ≠ z),
        HasHamPathBetween (S.induce {v | v ≠ z}) ⟨yL, hyL⟩ ⟨yR, hyR⟩) ∧
      (∀ z ∈ W, ∀ (hxL : xL ≠ z) (hxR : xR ≠ z),
        HasHamPathBetween (S.induce {v | v ≠ z}) ⟨xL, hxL⟩ ⟨xR, hxR⟩)

/-- The empty center graph is admissible. -/
theorem isAdmissible_empty : (CenterGraph.empty : CenterGraph.{u}).IsAdmissible := trivial

/-- Characterization of admissibility for a nonempty `CenterGraph`. -/
theorem isAdmissible_nonempty_iff {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (CenterGraph.nonempty S U W xL xR yL yR).IsAdmissible ↔
      S.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧ U.ncard = W.ncard ∧
        xL ∈ U ∧ xR ∈ U ∧ yL ∈ W ∧ yR ∈ W ∧
        ((xL ≠ xR ∧ yL ≠ yR) ∨
          (Nonempty (S ≃g (⊤ : SimpleGraph (Fin 2))) ∧ xL = xR ∧ yL = yR)) ∧
        HasHamPathBetween S xL yR ∧ HasHamPathBetween S yL xR ∧
        (∀ z ∈ U, ∀ (hyL : yL ≠ z) (hyR : yR ≠ z),
          HasHamPathBetween (S.induce {v | v ≠ z}) ⟨yL, hyL⟩ ⟨yR, hyR⟩) ∧
        (∀ z ∈ W, ∀ (hxL : xL ≠ z) (hxR : xR ≠ z),
          HasHamPathBetween (S.induce {v | v ≠ z}) ⟨xL, hxL⟩ ⟨xR, hxR⟩) :=
  Iff.rfl

/-- An admissible `CenterGraph` has finitely many vertices. -/
theorem CenterGraph.IsAdmissible.finite {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    Finite C.Vertex := by
  cases C with
  | empty => exact Finite.of_fintype PEmpty.{u + 1}
  | nonempty S _ _ _ _ _ _ =>
    exact hC.2.2.2.2.2.2.2.2.1.finite

/-- The `CenterGraph` associated to a bipartite supergraph `S` of `ladderGraph r` on
`Fin r × Bool` for `1 ≤ r`. -/
def centerGraphLadder (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) : CenterGraph.{0} :=
  .nonempty S ↑(ladderPartX r) ↑(ladderPartY r)
    (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr)

/-- The vertex type of `CenterGraph.empty` is `PEmpty`. -/
theorem centerGraph_empty_vertex : (CenterGraph.empty : CenterGraph.{u}).Vertex = PEmpty.{u + 1} :=
  rfl

/-- The vertex type of `CenterGraph.nonempty S ...` is `V`. -/
theorem centerGraph_nonempty_vertex {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (CenterGraph.nonempty S U W xL xR yL yR).Vertex = V :=
  rfl

/-- The vertex type of `centerGraphLadder r S hr` is `Fin r × Bool`. -/
@[simp]
theorem centerGraphLadder_vertex (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    (centerGraphLadder r S hr).Vertex = (Fin r × Bool) :=
  rfl

/-- Definitional expansion of `centerGraphLadder r S hr`. -/
theorem centerGraphLadder_eq (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    centerGraphLadder r S hr = .nonempty S ↑(ladderPartX r) ↑(ladderPartY r)
      (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr) :=
  rfl

/-- Every bipartite supergraph `S` satisfying `ladderGraph r ≤ S ≤ completeBipartiteFinBool r`
(`1 ≤ r`) yields an admissible `CenterGraph`. -/
theorem isAdmissible_centerGraphLadder {r : ℕ} {S : SimpleGraph (Fin r × Bool)} (hr : 1 ≤ r)
    (hLS : ladderGraph r ≤ S) (hSK : S ≤ completeBipartiteFinBool r) :
    (centerGraphLadder r S hr).IsAdmissible := by
  rw [centerGraphLadder, isAdmissible_nonempty_iff]
  have hbip : S.IsBipartiteWith ↑(ladderPartX r) ↑(ladderPartY r) :=
    le_completeBipartiteFinBool_iff_isBipartiteWith.mp hSK
  have huniv : (↑(ladderPartX r) : Set (Fin r × Bool)) ∪ ↑(ladderPartY r) = Set.univ := by
    rw [← Finset.coe_union, ladderPartX_union_ladderPartY, Finset.coe_univ]
  have hncard : (↑(ladderPartX r) : Set (Fin r × Bool)).ncard =
      (↑(ladderPartY r) : Set (Fin r × Bool)).ncard := by
    simp only [Set.ncard_coe_finset, card_ladderPartX, card_ladderPartY]
  have hxL : ladderXL hr ∈ (↑(ladderPartX r) : Set (Fin r × Bool)) :=
    Finset.mem_coe.mpr (mem_ladderPartX.mpr rfl)
  have hxR : ladderXR hr ∈ (↑(ladderPartX r) : Set (Fin r × Bool)) :=
    Finset.mem_coe.mpr (mem_ladderPartX.mpr rfl)
  have hyL : ladderYL hr ∈ (↑(ladderPartY r) : Set (Fin r × Bool)) :=
    Finset.mem_coe.mpr (mem_ladderPartY.mpr rfl)
  have hyR : ladderYR hr ∈ (↑(ladderPartY r) : Set (Fin r × Bool)) :=
    Finset.mem_coe.mpr (mem_ladderPartY.mpr rfl)
  have hcases : (ladderXL hr ≠ ladderXR hr ∧ ladderYL hr ≠ ladderYR hr) ∨
      (Nonempty (S ≃g (⊤ : SimpleGraph (Fin 2))) ∧
        ladderXL hr = ladderXR hr ∧ ladderYL hr = ladderYR hr) := by
    by_cases hr1 : r = 1
    · subst hr1
      have hSL : S ≤ ladderGraph 1 := by
        intro u v hadj
        have hadjK : (completeBipartiteFinBool 1).Adj u v := hSK hadj
        rw [completeBipartiteFinBool_adj] at hadjK
        rw [ladderGraph_adj]
        refine ⟨hadjK, ?_⟩
        rcases u with ⟨i, bu⟩
        rcases v with ⟨j, bv⟩
        fin_cases i
        fin_cases j
        cases bu <;> cases bv <;> decide
      have hSeq : S = ladderGraph 1 := le_antisymm hSL hLS
      exact Or.inr ⟨⟨hSeq ▸ ladderGraphOneIsoTop⟩,
        ladderXL_eq_ladderXR hr rfl, ladderYL_eq_ladderYR hr rfl⟩
    · have hr2 : 2 ≤ r := by omega
      exact Or.inl ⟨ladderXL_ne_ladderXR hr2, ladderYL_ne_ladderYR hr2⟩
  refine ⟨hbip, huniv, hncard, hxL, hxR, hyL, hyR, hcases,
    hasHamPathBetween_xL_yR_of_ladderGraph_le hr hLS,
    hasHamPathBetween_yL_xR_of_ladderGraph_le hr hLS, ?_, ?_⟩
  · intro z hz _ _
    rcases z with ⟨i, b⟩
    have hb : b = false := mem_ladderPartX.mp (Finset.mem_coe.mp hz)
    subst hb
    exact induce_ne_x_hasHamPathBetween_yL_yR_of_ladderGraph_le hr hLS i
  · intro z hz _ _
    rcases z with ⟨i, b⟩
    have hb : b = true := mem_ladderPartY.mp (Finset.mem_coe.mp hz)
    subst hb
    exact induce_ne_y_hasHamPathBetween_xL_xR_of_ladderGraph_le hr hLS i

end CenterGraphSpec

section GadgetDefinition

/-- The vertex type of the combined gadget `X(S)`, consisting of a left copy of `BlockDVertex`,
a center copy of `V`, and a right copy of `BlockDVertex`. -/
inductive XVertex (V : Type*) : Type _
  | left (v : BlockDVertex)
  | center (v : V)
  | right (v : BlockDVertex)
  deriving DecidableEq

/-- Equivalence between `XVertex V` and `BlockDVertex ⊕ V ⊕ BlockDVertex`. -/
def xVertexEquivSum (V : Type*) : XVertex V ≃ BlockDVertex ⊕ V ⊕ BlockDVertex where
  toFun
    | .left v => .inl v
    | .center v => .inr (.inl v)
    | .right v => .inr (.inr v)
  invFun
    | .inl v => .left v
    | .inr (.inl v) => .center v
    | .inr (.inr v) => .right v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- `Fintype` instance on `XVertex V` inherited from `[Fintype V]`. -/
instance (V : Type*) [Fintype V] : Fintype (XVertex V) :=
  Fintype.ofEquiv _ (xVertexEquivSum V).symm

/-- `XVertex V` has cardinality `40 + Fintype.card V`. -/
theorem card_xVertex (V : Type*) [Fintype V] :
    Fintype.card (XVertex V) = 40 + Fintype.card V := by
  rw [Fintype.card_congr (xVertexEquivSum V)]
  simp only [Fintype.card_sum, card_blockDVertex]
  omega

/-- `XVertex PEmpty` has cardinality `40`. -/
theorem card_xVertex_empty : Fintype.card (XVertex PEmpty.{u + 1}) = 40 := by
  simp [card_xVertex]

/-- The combined gadget graph `X(C)` associated to a `CenterGraph` configuration `C`. -/
def xGraph : (C : CenterGraph.{u}) → SimpleGraph (XVertex C.Vertex)
  | .empty =>
    { Adj := fun x y ↦ match x, y with
        | .left u, .left v => graphD.Adj u v
        | .right u, .right v => graphD.Adj u v
        | .left u, .right v => (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a)
        | .right u, .left v => (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .b)
        | _, _ => False
      symm.symm x y h := by
        cases x with
        | left u =>
          cases y with
          | left v => exact h.symm
          | center v => exact PEmpty.elim v
          | right v => dsimp only at h ⊢; tauto
        | center u => exact PEmpty.elim u
        | right u =>
          cases y with
          | left v => dsimp only at h ⊢; tauto
          | center v => exact PEmpty.elim v
          | right v => exact h.symm
      loopless.irrefl x h := by
        cases x with
        | left u => exact graphD.loopless.irrefl u h
        | center u => exact PEmpty.elim u
        | right u => exact graphD.loopless.irrefl u h }
  | .nonempty S _ _ xL xR yL yR =>
    { Adj := fun x y ↦ match x, y with
        | .left u, .left v => graphD.Adj u v
        | .right u, .right v => graphD.Adj u v
        | .center u, .center v => S.Adj u v
        | .left u, .center v => (u = .a ∧ v = yL) ∨ (u = .b ∧ v = xL)
        | .center u, .left v => (v = .a ∧ u = yL) ∨ (v = .b ∧ u = xL)
        | .right u, .center v => (u = .a ∧ v = yR) ∨ (u = .b ∧ v = xR)
        | .center u, .right v => (v = .a ∧ u = yR) ∨ (v = .b ∧ u = xR)
        | _, _ => False
      symm.symm x y h := by
        cases x with
        | left u =>
          cases y with
          | left v => exact h.symm
          | center v => exact h
          | right v => exact False.elim h
        | center u =>
          cases y with
          | left v => exact h
          | center v => exact h.symm
          | right v => exact h
        | right u =>
          cases y with
          | left v => exact False.elim h
          | center v => exact h
          | right v => exact h.symm
      loopless.irrefl x h := by
        cases x <;> dsimp only at h
        · exact graphD.loopless.irrefl _ h
        · exact S.loopless.irrefl _ h
        · exact graphD.loopless.irrefl _ h }

/-- Decidable adjacency for `xGraph .empty`. -/
instance instDecidableRelXGraphEmptyAdj :
    DecidableRel (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj
  | .left u, .left v => inferInstanceAs (Decidable (graphD.Adj u v))
  | .right u, .right v => inferInstanceAs (Decidable (graphD.Adj u v))
  | .left u, .right v =>
    inferInstanceAs (Decidable ((u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a)))
  | .right u, .left v =>
    inferInstanceAs (Decidable ((u = .b ∧ v = .a) ∨ (u = .a ∧ v = .b)))
  | .left _, .center _ => Decidable.isFalse False.elim
  | .right _, .center _ => Decidable.isFalse False.elim
  | .center v, _ => PEmpty.elim v

/-- Decidable adjacency for `xGraph (.nonempty S U W xL xR yL yR)`. -/
instance instDecidableRelXGraphNonemptyAdj {V : Type u} (S : SimpleGraph V)
    [DecidableEq V] [DecidableRel S.Adj] (U W : Set V) (xL xR yL yR : V) :
    DecidableRel (xGraph (.nonempty S U W xL xR yL yR)).Adj
  | .left u, .left v => inferInstanceAs (Decidable (graphD.Adj u v))
  | .right u, .right v => inferInstanceAs (Decidable (graphD.Adj u v))
  | .center u, .center v => inferInstanceAs (Decidable (S.Adj u v))
  | .left u, .center v =>
    inferInstanceAs (Decidable ((u = .a ∧ v = yL) ∨ (u = .b ∧ v = xL)))
  | .center u, .left v =>
    inferInstanceAs (Decidable ((v = .a ∧ u = yL) ∨ (v = .b ∧ u = xL)))
  | .right u, .center v =>
    inferInstanceAs (Decidable ((u = .a ∧ v = yR) ∨ (u = .b ∧ v = xR)))
  | .center u, .right v =>
    inferInstanceAs (Decidable ((v = .a ∧ u = yR) ∨ (v = .b ∧ u = xR)))
  | .left _, .right _ => Decidable.isFalse id
  | .right _, .left _ => Decidable.isFalse id

/-- Adjacency between two left-block vertices in `xGraph C`. -/
@[simp]
theorem xGraph_adj_left_left (C : CenterGraph.{u}) (u v : BlockDVertex) :
    (xGraph C).Adj (.left u) (.left v) ↔ graphD.Adj u v := by
  cases C <;> rfl

/-- Adjacency between two right-block vertices in `xGraph C`. -/
@[simp]
theorem xGraph_adj_right_right (C : CenterGraph.{u}) (u v : BlockDVertex) :
    (xGraph C).Adj (.right u) (.right v) ↔ graphD.Adj u v := by
  cases C <;> rfl

/-- Adjacency between a left-block vertex and a right-block vertex in `xGraph .empty`. -/
theorem xGraph_empty_adj_left_right (u v : BlockDVertex) :
    (xGraph .empty).Adj (.left u) (.right v) ↔ (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a) :=
  Iff.rfl

/-- Adjacency between a right-block vertex and a left-block vertex in `xGraph .empty`. -/
theorem xGraph_empty_adj_right_left (u v : BlockDVertex) :
    (xGraph .empty).Adj (.right u) (.left v) ↔ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .b) :=
  Iff.rfl

/-- Adjacency between two center vertices in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_adj_center_center {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u v : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.center u) (.center v) ↔ S.Adj u v :=
  Iff.rfl

/-- Adjacency between a left-block vertex and a center vertex in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_adj_left_center {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u : BlockDVertex) (v : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left u) (.center v) ↔
      (u = .a ∧ v = yL) ∨ (u = .b ∧ v = xL) :=
  Iff.rfl

/-- Adjacency between a center vertex and a left-block vertex in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_adj_center_left {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u : V) (v : BlockDVertex) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.center u) (.left v) ↔
      (v = .a ∧ u = yL) ∨ (v = .b ∧ u = xL) :=
  Iff.rfl

/-- Adjacency between a right-block vertex and a center vertex in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_adj_right_center {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u : BlockDVertex) (v : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.right u) (.center v) ↔
      (u = .a ∧ v = yR) ∨ (u = .b ∧ v = xR) :=
  Iff.rfl

/-- Adjacency between a center vertex and a right-block vertex in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_adj_center_right {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u : V) (v : BlockDVertex) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.center u) (.right v) ↔
      (v = .a ∧ u = yR) ∨ (v = .b ∧ u = xR) :=
  Iff.rfl

/-- Left-block and right-block vertices are non-adjacent in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_not_adj_left_right {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u v : BlockDVertex) :
    ¬ (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left u) (.right v) :=
  id

/-- Right-block and left-block vertices are non-adjacent in `xGraph (.nonempty S ...)`. -/
theorem xGraph_nonempty_not_adj_right_left {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) (u v : BlockDVertex) :
    ¬ (xGraph (.nonempty S U W xL xR yL yR)).Adj (.right u) (.left v) :=
  id

/-- The terminal `c_L` of `xGraph C`. -/
def xTermCL {C : CenterGraph.{u}} : XVertex C.Vertex := .left (.ofB .c)

/-- The terminal `d_L` of `xGraph C`. -/
def xTermDL {C : CenterGraph.{u}} : XVertex C.Vertex := .left (.ofB .d)

/-- The terminal `c_R` of `xGraph C`. -/
def xTermCR {C : CenterGraph.{u}} : XVertex C.Vertex := .right (.ofB .c)

/-- The terminal `d_R` of `xGraph C`. -/
def xTermDR {C : CenterGraph.{u}} : XVertex C.Vertex := .right (.ofB .d)

/-- Definitional expansion of `xTermCL`. -/
theorem xTermCL_def (C : CenterGraph.{u}) : (xTermCL (C := C)) = .left (.ofB .c) := rfl

/-- Definitional expansion of `xTermDL`. -/
theorem xTermDL_def (C : CenterGraph.{u}) : (xTermDL (C := C)) = .left (.ofB .d) := rfl

/-- Definitional expansion of `xTermCR`. -/
theorem xTermCR_def (C : CenterGraph.{u}) : (xTermCR (C := C)) = .right (.ofB .c) := rfl

/-- Definitional expansion of `xTermDR`. -/
theorem xTermDR_def (C : CenterGraph.{u}) : (xTermDR (C := C)) = .right (.ofB .d) := rfl

/-- `xTermCL ≠ xTermDL`. -/
@[simp]
theorem xTermCL_ne_xTermDL (C : CenterGraph.{u}) :
    (xTermCL (C := C)) ≠ xTermDL := by
  intro h; cases h

/-- `xTermCL ≠ xTermCR`. -/
@[simp]
theorem xTermCL_ne_xTermCR (C : CenterGraph.{u}) :
    (xTermCL (C := C)) ≠ xTermCR := by
  intro h; cases h

/-- `xTermCL ≠ xTermDR`. -/
@[simp]
theorem xTermCL_ne_xTermDR (C : CenterGraph.{u}) :
    (xTermCL (C := C)) ≠ xTermDR := by
  intro h; cases h

/-- `xTermDL ≠ xTermCR`. -/
@[simp]
theorem xTermDL_ne_xTermCR (C : CenterGraph.{u}) :
    (xTermDL (C := C)) ≠ xTermCR := by
  intro h; cases h

/-- `xTermDL ≠ xTermDR`. -/
@[simp]
theorem xTermDL_ne_xTermDR (C : CenterGraph.{u}) :
    (xTermDL (C := C)) ≠ xTermDR := by
  intro h; cases h

/-- `xTermCR ≠ xTermDR`. -/
@[simp]
theorem xTermCR_ne_xTermDR (C : CenterGraph.{u}) :
    (xTermCR (C := C)) ≠ xTermDR := by
  intro h; cases h

end GadgetDefinition

section BipartitionAndDegrees

/-- The first partite set `A_X = A_L ∪ U ∪ A_R` of `xGraph C`. -/
def xPartA (C : CenterGraph.{u}) : Set (XVertex C.Vertex) :=
  { x | match x with
    | .left v => v ∈ blockDPartA
    | .center v =>
      match C with
      | .empty => False
      | .nonempty _ U _ _ _ _ _ => v ∈ U
    | .right v => v ∈ blockDPartA }

/-- The second partite set `B_X = B_L ∪ W ∪ B_R` of `xGraph C`. -/
def xPartB (C : CenterGraph.{u}) : Set (XVertex C.Vertex) :=
  { x | match x with
    | .left v => v ∈ blockDPartB
    | .center v =>
      match C with
      | .empty => False
      | .nonempty _ _ W _ _ _ _ => v ∈ W
    | .right v => v ∈ blockDPartB }

/-- Membership of a left-block vertex in `xPartA C`. -/
@[simp]
theorem mem_xPartA_left (C : CenterGraph.{u}) (v : BlockDVertex) :
    .left v ∈ xPartA C ↔ v ∈ blockDPartA :=
  Iff.rfl

/-- Membership of a right-block vertex in `xPartA C`. -/
@[simp]
theorem mem_xPartA_right (C : CenterGraph.{u}) (v : BlockDVertex) :
    .right v ∈ xPartA C ↔ v ∈ blockDPartA :=
  Iff.rfl

/-- Membership of a center vertex in `xPartA (.nonempty S ...)`. -/
theorem mem_xPartA_center_nonempty {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR v : V) :
    .center v ∈ xPartA (.nonempty S U W xL xR yL yR) ↔ v ∈ U :=
  Iff.rfl

/-- Membership of a left-block vertex in `xPartB C`. -/
@[simp]
theorem mem_xPartB_left (C : CenterGraph.{u}) (v : BlockDVertex) :
    .left v ∈ xPartB C ↔ v ∈ blockDPartB :=
  Iff.rfl

/-- Membership of a right-block vertex in `xPartB C`. -/
@[simp]
theorem mem_xPartB_right (C : CenterGraph.{u}) (v : BlockDVertex) :
    .right v ∈ xPartB C ↔ v ∈ blockDPartB :=
  Iff.rfl

/-- Membership of a center vertex in `xPartB (.nonempty S ...)`. -/
theorem mem_xPartB_center_nonempty {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR v : V) :
    .center v ∈ xPartB (.nonempty S U W xL xR yL yR) ↔ v ∈ W :=
  Iff.rfl

/-- `xTermCL` lies in `xPartA C`. -/
theorem xTermCL_mem_xPartA (C : CenterGraph.{u}) : (xTermCL (C := C)) ∈ xPartA C := by
  rw [xTermCL, mem_xPartA_left]
  decide

/-- `xTermCR` lies in `xPartA C`. -/
theorem xTermCR_mem_xPartA (C : CenterGraph.{u}) : (xTermCR (C := C)) ∈ xPartA C := by
  rw [xTermCR, mem_xPartA_right]
  decide

/-- `xTermDL` lies in `xPartB C`. -/
theorem xTermDL_mem_xPartB (C : CenterGraph.{u}) : (xTermDL (C := C)) ∈ xPartB C := by
  rw [xTermDL, mem_xPartB_left]
  decide

/-- `xTermDR` lies in `xPartB C`. -/
theorem xTermDR_mem_xPartB (C : CenterGraph.{u}) : (xTermDR (C := C)) ∈ xPartB C := by
  rw [xTermDR, mem_xPartB_right]
  decide

/-- `xTermDL` does not lie in `xPartA C`. -/
theorem xTermDL_notMem_xPartA (C : CenterGraph.{u}) : (xTermDL (C := C)) ∉ xPartA C := by
  rw [xTermDL, mem_xPartA_left]
  decide

/-- `xTermDR` does not lie in `xPartA C`. -/
theorem xTermDR_notMem_xPartA (C : CenterGraph.{u}) : (xTermDR (C := C)) ∉ xPartA C := by
  rw [xTermDR, mem_xPartA_right]
  decide

/-- `xTermCL` does not lie in `xPartB C`. -/
theorem xTermCL_notMem_xPartB (C : CenterGraph.{u}) : (xTermCL (C := C)) ∉ xPartB C := by
  rw [xTermCL, mem_xPartB_left]
  decide

/-- `xTermCR` does not lie in `xPartB C`. -/
theorem xTermCR_notMem_xPartB (C : CenterGraph.{u}) : (xTermCR (C := C)) ∉ xPartB C := by
  rw [xTermCR, mem_xPartB_right]
  decide

/-- `xPartA C` and `xPartB C` form a bipartition of `xGraph C` whenever `C` is admissible. -/
theorem isBipartiteWith_xGraph {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    (xGraph C).IsBipartiteWith (xPartA C) (xPartB C) := by
  have haA : BlockDVertex.a ∈ blockDPartA := by decide
  have hbB : BlockDVertex.b ∈ blockDPartB := by decide
  cases C with
  | empty =>
    refine ⟨Set.disjoint_left.mpr fun v hvA hvB ↦ ?_, fun x y hadj ↦ ?_⟩
    · cases v with
      | left u => exact Set.disjoint_left.mp isBipartiteWith_graphD.disjoint hvA hvB
      | center u => exact PEmpty.elim u
      | right u => exact Set.disjoint_left.mp isBipartiteWith_graphD.disjoint hvA hvB
    · cases x <;> cases y
      · exact isBipartiteWith_graphD.mem_of_adj hadj
      · exact PEmpty.elim (by assumption)
      · rw [xGraph_empty_adj_left_right] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨haA, hbB⟩
        · exact Or.inr ⟨hbB, haA⟩
      · exact PEmpty.elim (by assumption)
      · exact PEmpty.elim (by assumption)
      · exact PEmpty.elim (by assumption)
      · rw [xGraph_empty_adj_right_left] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hbB, haA⟩
        · exact Or.inl ⟨haA, hbB⟩
      · exact PEmpty.elim (by assumption)
      · exact isBipartiteWith_graphD.mem_of_adj hadj
  | nonempty S U W xL xR yL yR =>
    rcases hC with ⟨hbip, _, _, hxL, hxR, hyL, hyR, _⟩
    refine ⟨Set.disjoint_left.mpr fun v hvA hvB ↦ ?_, fun x y hadj ↦ ?_⟩
    · cases v with
      | left u => exact Set.disjoint_left.mp isBipartiteWith_graphD.disjoint hvA hvB
      | center u => exact Set.disjoint_left.mp hbip.disjoint hvA hvB
      | right u => exact Set.disjoint_left.mp isBipartiteWith_graphD.disjoint hvA hvB
    · cases x <;> cases y
      · exact isBipartiteWith_graphD.mem_of_adj hadj
      · rw [xGraph_nonempty_adj_left_center] at hadj
        rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact Or.inl ⟨haA, hyL⟩
        · rw [hx, hy]; exact Or.inr ⟨hbB, hxL⟩
      · exact False.elim ((xGraph_nonempty_not_adj_left_right S U W xL xR yL yR _ _) hadj)
      · rw [xGraph_nonempty_adj_center_left] at hadj
        rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact Or.inr ⟨hyL, haA⟩
        · rw [hx, hy]; exact Or.inl ⟨hxL, hbB⟩
      · exact hbip.mem_of_adj hadj
      · rw [xGraph_nonempty_adj_center_right] at hadj
        rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact Or.inr ⟨hyR, haA⟩
        · rw [hx, hy]; exact Or.inl ⟨hxR, hbB⟩
      · exact False.elim ((xGraph_nonempty_not_adj_right_left S U W xL xR yL yR _ _) hadj)
      · rw [xGraph_nonempty_adj_right_center] at hadj
        rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact Or.inl ⟨haA, hyR⟩
        · rw [hx, hy]; exact Or.inr ⟨hbB, hxR⟩
      · exact isBipartiteWith_graphD.mem_of_adj hadj

/-- `xGraph C` is bipartite whenever `C` is admissible. -/
theorem isBipartite_xGraph {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    (xGraph C).IsBipartite :=
  (isBipartiteWith_xGraph hC).isBipartite

/-- The partite sets `xPartA C` and `xPartB C` are disjoint whenever `C` is admissible. -/
theorem disjoint_xPartA_xPartB {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    Disjoint (xPartA C) (xPartB C) :=
  (isBipartiteWith_xGraph hC).disjoint

/-- The partite sets `xPartA C` and `xPartB C` cover all vertices of `XVertex C.Vertex`. -/
theorem xPartA_union_xPartB {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    xPartA C ∪ xPartB C = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  cases C with
  | empty =>
    cases v with
    | left u =>
      have : u ∈ blockDPartA ∪ blockDPartB := by rw [blockDPartA_union_blockDPartB]; simp
      exact Finset.mem_union.mp this
    | center u => exact PEmpty.elim u
    | right u =>
      have : u ∈ blockDPartA ∪ blockDPartB := by rw [blockDPartA_union_blockDPartB]; simp
      exact Finset.mem_union.mp this
  | nonempty S U W xL xR yL yR =>
    have huniv : U ∪ W = Set.univ := hC.2.1
    cases v with
    | left u =>
      have : u ∈ blockDPartA ∪ blockDPartB := by rw [blockDPartA_union_blockDPartB]; simp
      exact Finset.mem_union.mp this
    | center u =>
      have : u ∈ U ∪ W := by rw [huniv]; trivial
      exact this
    | right u =>
      have : u ∈ blockDPartA ∪ blockDPartB := by rw [blockDPartA_union_blockDPartB]; simp
      exact Finset.mem_union.mp this

private lemma finite_xVertex {V : Type u} [Finite V] : Finite (XVertex V) := by
  have : Fintype V := Fintype.ofFinite V
  exact Finite.of_fintype (XVertex V)

private theorem ncard_part_eq_add {V : Type u} (hfin : Finite V) (P : Set V) :
    ({x : XVertex V | match x with
      | .left v => v ∈ blockDPartA
      | .center v => v ∈ P
      | .right v => v ∈ blockDPartA} : Set (XVertex V)).ncard = 20 + P.ncard := by
  have : Finite (XVertex V) := @finite_xVertex V hfin
  let SL : Set (XVertex V) := XVertex.left '' (↑blockDPartA : Set BlockDVertex)
  let SR : Set (XVertex V) := XVertex.right '' (↑blockDPartA : Set BlockDVertex)
  let SC : Set (XVertex V) := XVertex.center '' P
  have hset : ({x : XVertex V | match x with
      | .left v => v ∈ blockDPartA
      | .center v => v ∈ P
      | .right v => v ∈ blockDPartA} : Set (XVertex V)) = (SL ∪ SR) ∪ SC := by
    ext x
    cases x <;> simp [SL, SR, SC]
  have hSL : SL.ncard = 10 := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h)]
    simp [card_blockDPartA]
  have hSR : SR.ncard = 10 := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h)]
    simp [card_blockDPartA]
  have hSC : SC.ncard = P.ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h)
  have hdisjLR : Disjoint SL SR := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  have hdisjC : Disjoint (SL ∪ SR) SC := by
    rw [Set.disjoint_left]
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨_, _, h⟩ <;> cases h
  rw [hset, Set.ncard_union_eq hdisjC (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisjLR (Set.toFinite _) (Set.toFinite _), hSL, hSR, hSC]

/-- The two partite sets `xPartA C` and `xPartB C` have equal cardinality whenever `C` is
admissible. -/
theorem xPartA_ncard_eq_xPartB_ncard {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    (xPartA C).ncard = (xPartB C).ncard := by
  have hfin : Finite C.Vertex := hC.finite
  have : Finite (XVertex C.Vertex) := @finite_xVertex C.Vertex hfin
  cases C with
  | empty =>
    have hA : xPartA (CenterGraph.empty : CenterGraph.{u}) =
        (XVertex.left '' (↑blockDPartA : Set BlockDVertex)) ∪
          (XVertex.right '' (↑blockDPartA : Set BlockDVertex)) := by
      ext x; cases x with
      | left _ => rw [mem_xPartA_left]; simp
      | center u => exact PEmpty.elim u
      | right _ => rw [mem_xPartA_right]; simp
    have hB : xPartB (CenterGraph.empty : CenterGraph.{u}) =
        (XVertex.left '' (↑blockDPartB : Set BlockDVertex)) ∪
          (XVertex.right '' (↑blockDPartB : Set BlockDVertex)) := by
      ext x; cases x with
      | left _ => rw [mem_xPartB_left]; simp
      | center u => exact PEmpty.elim u
      | right _ => rw [mem_xPartB_right]; simp
    have hdisjA : Disjoint
        (XVertex.left '' (↑blockDPartA : Set BlockDVertex) : Set (XVertex PEmpty.{u + 1}))
        (XVertex.right '' (↑blockDPartA : Set BlockDVertex)) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    have hdisjB : Disjoint
        (XVertex.left '' (↑blockDPartB : Set BlockDVertex) : Set (XVertex PEmpty.{u + 1}))
        (XVertex.right '' (↑blockDPartB : Set BlockDVertex)) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    rw [hA, hB, Set.ncard_union_eq hdisjA (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjB (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by injection h)]
    simp [card_blockDPartA, card_blockDPartB]
  | @nonempty V S U W xL xR yL yR =>
    have hUW : U.ncard = W.ncard := hC.2.2.1
    let e : XVertex V ≃ XVertex V :=
      { toFun
          | .left v => .left (blockDSymm v)
          | .center v => .center v
          | .right v => .right (blockDSymm v)
        invFun
          | .left v => .left (blockDSymm v)
          | .center v => .center v
          | .right v => .right (blockDSymm v)
        left_inv x := by cases x <;> simp
        right_inv x := by cases x <;> simp }
    have he_img : e '' xPartB (.nonempty S U W xL xR yL yR) =
        {x : XVertex V | match x with
          | .left v => v ∈ blockDPartA
          | .center v => v ∈ W
          | .right v => v ∈ blockDPartA} := by
      ext x
      cases x with
      | left v =>
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, hyx⟩
          cases y with
          | left w =>
            simp only [e, Equiv.coe_fn_mk, XVertex.left.injEq] at hyx
            rw [← hyx]
            rw [mem_xPartB_left] at hy
            simpa using hy
          | center _ => cases hyx
          | right _ => cases hyx
        · intro hv
          refine ⟨.left (blockDSymm v), ?_, by simp [e]⟩
          rw [mem_xPartB_left]
          simpa using hv
      | center v =>
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, hyx⟩
          cases y with
          | center w =>
            simp only [e, Equiv.coe_fn_mk, XVertex.center.injEq] at hyx
            rw [← hyx]
            exact (mem_xPartB_center_nonempty S U W xL xR yL yR w).mp hy
          | left _ => cases hyx
          | right _ => cases hyx
        · intro hv
          exact ⟨.center v, (mem_xPartB_center_nonempty S U W xL xR yL yR v).mpr hv, rfl⟩
      | right v =>
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, hyx⟩
          cases y with
          | right w =>
            simp only [e, Equiv.coe_fn_mk, XVertex.right.injEq] at hyx
            rw [← hyx]
            rw [mem_xPartB_right] at hy
            simpa using hy
          | left _ => cases hyx
          | center _ => cases hyx
        · intro hv
          refine ⟨.right (blockDSymm v), ?_, by simp [e]⟩
          rw [mem_xPartB_right]
          simpa using hv
    have hA_eq : xPartA (.nonempty S U W xL xR yL yR) =
        {x : XVertex V | match x with
          | .left v => v ∈ blockDPartA
          | .center v => v ∈ U
          | .right v => v ∈ blockDPartA} := by
      ext x; cases x <;> rfl
    have hA_nc : (xPartA (.nonempty S U W xL xR yL yR)).ncard = 20 + U.ncard := by
      rw [hA_eq]
      exact ncard_part_eq_add hfin U
    have hB_nc : (xPartB (.nonempty S U W xL xR yL yR)).ncard = 20 + W.ncard := by
      rw [← Set.ncard_image_of_injective (xPartB (.nonempty S U W xL xR yL yR)) e.injective,
        he_img]
      exact ncard_part_eq_add hfin W
    rw [hA_nc, hB_nc, hUW]

private lemma card_unit_subtype_ite (P : Prop) [Decidable P] :
    Fintype.card { _u : Unit // P } = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

/-- Every vertex `.left v` in `xGraph C` has degree `3`. -/
theorem degree_xGraph_left (C : CenterGraph.{u}) [Fintype C.Vertex]
    [DecidableRel (xGraph C).Adj] (v : BlockDVertex) :
    (xGraph C).degree (.left v) = 3 := by
  classical
  rw [← card_neighborSet_eq_degree]
  cases C with
  | empty =>
    cases v with
    | a =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.left .a)) ≃
          graphD.neighborSet .a ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => .inl ⟨u, (xGraph_adj_left_left.{u} .empty .a u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .right .b, _ => .inr ()
            | .right .a, hw => False.elim (by
                have h := (xGraph_empty_adj_left_right.{u} .a .a).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0)
            | .right (.ofB u), hw => False.elim (by
                have h := (xGraph_empty_adj_left_right.{u} .a (.ofB u)).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0)
          invFun
            | .inl ⟨u, hu⟩ => ⟨.left u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_left_left.{u} .empty .a u).mpr hu)⟩
            | .inr () => ⟨.right .b, (mem_neighborSet _ _ _).mpr
                ((xGraph_empty_adj_left_right.{u} .a .b).mpr (Or.inl ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u => exact PEmpty.elim u
            | right u =>
              have h := (xGraph_empty_adj_left_right.{u} .a u).mp ((mem_neighborSet _ _ _).mp hw)
              cases u with
              | b => rfl
              | a => rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0
              | ofB _ => rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_a]
    | b =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.left .b)) ≃
          graphD.neighborSet .b ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => .inl ⟨u, (xGraph_adj_left_left.{u} .empty .b u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .right .a, _ => .inr ()
            | .right .b, hw => False.elim (by
                have h := (xGraph_empty_adj_left_right.{u} .b .b).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0)
            | .right (.ofB u), hw => False.elim (by
                have h := (xGraph_empty_adj_left_right.{u} .b (.ofB u)).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0)
          invFun
            | .inl ⟨u, hu⟩ => ⟨.left u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_left_left.{u} .empty .b u).mpr hu)⟩
            | .inr () => ⟨.right .a, (mem_neighborSet _ _ _).mpr
                ((xGraph_empty_adj_left_right.{u} .b .a).mpr (Or.inr ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u => exact PEmpty.elim u
            | right u =>
              have h := (xGraph_empty_adj_left_right.{u} .b u).mp ((mem_neighborSet _ _ _).mp hw)
              cases u with
              | a => rfl
              | b => rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0
              | ofB _ => rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_b]
    | ofB x =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.left (.ofB x))) ≃
          graphD.neighborSet (.ofB x) :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => ⟨u, (xGraph_adj_left_left.{u} .empty (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .right u, hw => False.elim (by
                have h := (xGraph_empty_adj_left_right.{u} (.ofB x) u).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
          invFun := fun ⟨u, hu⟩ ↦ ⟨.left u, (mem_neighborSet _ _ _).mpr
              ((xGraph_adj_left_left.{u} .empty (.ofB x) u).mpr hu)⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u => exact PEmpty.elim u
            | right u =>
              have h := (xGraph_empty_adj_left_right.{u} (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, card_neighborSet_eq_degree, graphD_degree_ofB]
  | nonempty S U W xL xR yL yR =>
    cases v with
    | a =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.left .a)) ≃
          graphD.neighborSet .a ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => .inl ⟨u, (xGraph_adj_left_left _ .a u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center _, _ => .inr ()
            | .right u, hw => False.elim
                (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR .a u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun
            | .inl ⟨u, hu⟩ => ⟨.left u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_left_left _ .a u).mpr hu)⟩
            | .inr () => ⟨.center yL, (mem_neighborSet _ _ _).mpr
                ((xGraph_nonempty_adj_left_center S U W xL xR yL yR .a yL).mpr
                  (Or.inl ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_left_center S U W xL xR yL yR .a u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨_, hu⟩ | ⟨h0, _⟩
              · exact Subtype.ext (congrArg XVertex.center hu.symm)
              · cases h0
            | right u =>
              exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR .a u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_a]
    | b =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.left .b)) ≃
          graphD.neighborSet .b ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => .inl ⟨u, (xGraph_adj_left_left _ .b u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center _, _ => .inr ()
            | .right u, hw => False.elim
                (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR .b u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun
            | .inl ⟨u, hu⟩ => ⟨.left u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_left_left _ .b u).mpr hu)⟩
            | .inr () => ⟨.center xL, (mem_neighborSet _ _ _).mpr
                ((xGraph_nonempty_adj_left_center S U W xL xR yL yR .b xL).mpr
                  (Or.inr ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_left_center S U W xL xR yL yR .b u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨_, hu⟩
              · cases h0
              · exact Subtype.ext (congrArg XVertex.center hu.symm)
            | right u =>
              exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR .b u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_b]
    | ofB x =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.left (.ofB x))) ≃
          graphD.neighborSet (.ofB x) :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .left u, hw => ⟨u, (xGraph_adj_left_left _ (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, hw => False.elim (by
                have h := (xGraph_nonempty_adj_left_center S U W xL xR yL yR (.ofB x) u).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
            | .right u, hw => False.elim
                (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR (.ofB x) u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun := fun ⟨u, hu⟩ ↦ ⟨.left u, (mem_neighborSet _ _ _).mpr
              ((xGraph_adj_left_left _ (.ofB x) u).mpr hu)⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | left _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_left_center S U W xL xR yL yR (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
            | right u =>
              exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR (.ofB x) u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, card_neighborSet_eq_degree, graphD_degree_ofB]

/-- Every vertex `.right v` in `xGraph C` has degree `3`. -/
theorem degree_xGraph_right (C : CenterGraph.{u}) [Fintype C.Vertex]
    [DecidableRel (xGraph C).Adj] (v : BlockDVertex) :
    (xGraph C).degree (.right v) = 3 := by
  classical
  rw [← card_neighborSet_eq_degree]
  cases C with
  | empty =>
    cases v with
    | a =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.right .a)) ≃
          graphD.neighborSet .a ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => .inl ⟨u, (xGraph_adj_right_right.{u} .empty .a u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .left .b, _ => .inr ()
            | .left .a, hw => False.elim (by
                have h := (xGraph_empty_adj_right_left.{u} .a .a).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0)
            | .left (.ofB u), hw => False.elim (by
                have h := (xGraph_empty_adj_right_left.{u} .a (.ofB u)).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0)
          invFun
            | .inl ⟨u, hu⟩ => ⟨.right u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_right_right.{u} .empty .a u).mpr hu)⟩
            | .inr () => ⟨.left .b, (mem_neighborSet _ _ _).mpr
                ((xGraph_empty_adj_right_left.{u} .a .b).mpr (Or.inr ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u => exact PEmpty.elim u
            | left u =>
              have h := (xGraph_empty_adj_right_left.{u} .a u).mp ((mem_neighborSet _ _ _).mp hw)
              cases u with
              | b => rfl
              | a => rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0
              | ofB _ => rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_a]
    | b =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.right .b)) ≃
          graphD.neighborSet .b ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => .inl ⟨u, (xGraph_adj_right_right.{u} .empty .b u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .left .a, _ => .inr ()
            | .left .b, hw => False.elim (by
                have h := (xGraph_empty_adj_right_left.{u} .b .b).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0)
            | .left (.ofB u), hw => False.elim (by
                have h := (xGraph_empty_adj_right_left.{u} .b (.ofB u)).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0)
          invFun
            | .inl ⟨u, hu⟩ => ⟨.right u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_right_right.{u} .empty .b u).mpr hu)⟩
            | .inr () => ⟨.left .a, (mem_neighborSet _ _ _).mpr
                ((xGraph_empty_adj_right_left.{u} .b .a).mpr (Or.inl ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u => exact PEmpty.elim u
            | left u =>
              have h := (xGraph_empty_adj_right_left.{u} .b u).mp ((mem_neighborSet _ _ _).mp hw)
              cases u with
              | a => rfl
              | b => rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0
              | ofB _ => rcases h with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_b]
    | ofB x =>
      let e : ((xGraph (CenterGraph.empty : CenterGraph.{u})).neighborSet (.right (.ofB x))) ≃
          graphD.neighborSet (.ofB x) :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => ⟨u, (xGraph_adj_right_right.{u} .empty (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, _ => PEmpty.elim u
            | .left u, hw => False.elim (by
                have h := (xGraph_empty_adj_right_left.{u} (.ofB x) u).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
          invFun := fun ⟨u, hu⟩ ↦ ⟨.right u, (mem_neighborSet _ _ _).mpr
              ((xGraph_adj_right_right.{u} .empty (.ofB x) u).mpr hu)⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u => exact PEmpty.elim u
            | left u =>
              have h := (xGraph_empty_adj_right_left.{u} (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, card_neighborSet_eq_degree, graphD_degree_ofB]
  | nonempty S U W xL xR yL yR =>
    cases v with
    | a =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.right .a)) ≃
          graphD.neighborSet .a ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => .inl ⟨u, (xGraph_adj_right_right _ .a u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center _, _ => .inr ()
            | .left u, hw => False.elim
                (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR .a u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun
            | .inl ⟨u, hu⟩ => ⟨.right u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_right_right _ .a u).mpr hu)⟩
            | .inr () => ⟨.center yR, (mem_neighborSet _ _ _).mpr
                ((xGraph_nonempty_adj_right_center S U W xL xR yL yR .a yR).mpr
                  (Or.inl ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_right_center S U W xL xR yL yR .a u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨_, hu⟩ | ⟨h0, _⟩
              · exact Subtype.ext (congrArg XVertex.center hu.symm)
              · cases h0
            | left u =>
              exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR .a u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_a]
    | b =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.right .b)) ≃
          graphD.neighborSet .b ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => .inl ⟨u, (xGraph_adj_right_right _ .b u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center _, _ => .inr ()
            | .left u, hw => False.elim
                (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR .b u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun
            | .inl ⟨u, hu⟩ => ⟨.right u, (mem_neighborSet _ _ _).mpr
                ((xGraph_adj_right_right _ .b u).mpr hu)⟩
            | .inr () => ⟨.center xR, (mem_neighborSet _ _ _).mpr
                ((xGraph_nonempty_adj_right_center S U W xL xR yL yR .b xR).mpr
                  (Or.inr ⟨rfl, rfl⟩))⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_right_center S U W xL xR yL yR .b u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨_, hu⟩
              · cases h0
              · exact Subtype.ext (congrArg XVertex.center hu.symm)
            | left u =>
              exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR .b u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit,
        card_neighborSet_eq_degree, graphD_degree_b]
    | ofB x =>
      let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.right (.ofB x))) ≃
          graphD.neighborSet (.ofB x) :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .right u, hw => ⟨u, (xGraph_adj_right_right _ (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)⟩
            | .center u, hw => False.elim (by
                have h := (xGraph_nonempty_adj_right_center S U W xL xR yL yR (.ofB x) u).mp
                  ((mem_neighborSet _ _ _).mp hw)
                rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
            | .left u, hw => False.elim
                (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR (.ofB x) u
                  ((mem_neighborSet _ _ _).mp hw))
          invFun := fun ⟨u, hu⟩ ↦ ⟨.right u, (mem_neighborSet _ _ _).mpr
              ((xGraph_adj_right_right _ (.ofB x) u).mpr hu)⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | right _ => rfl
            | center u =>
              have h := (xGraph_nonempty_adj_right_center S U W xL xR yL yR (.ofB x) u).mp
                ((mem_neighborSet _ _ _).mp hw)
              rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
            | left u =>
              exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR (.ofB x) u
                ((mem_neighborSet _ _ _).mp hw))
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, card_neighborSet_eq_degree, graphD_degree_ofB]

/-- The degree of `.center v` in `xGraph (.nonempty S U W xL xR yL yR)` equals its degree in `S`
plus the number of terminal roles among `{xL, xR, yL, yR}` equal to `v`. -/
theorem degree_xGraph_center {V : Type u} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (U W : Set V) (xL xR yL yR : V) (v : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).degree (.center v) =
      S.degree v + (if v = xL then 1 else 0) + (if v = xR then 1 else 0) +
        (if v = yL then 1 else 0) + (if v = yR then 1 else 0) := by
  classical
  rw [← card_neighborSet_eq_degree]
  let T := S.neighborSet v ⊕ { _u : Unit // v = xL } ⊕ { _u : Unit // v = xR } ⊕
    { _u : Unit // v = yL } ⊕ { _u : Unit // v = yR }
  let e : ((xGraph (.nonempty S U W xL xR yL yR)).neighborSet (.center v)) ≃ T :=
    { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .center u, hu => .inl ⟨u, (xGraph_nonempty_adj_center_center S U W xL xR yL yR v u).mp
            ((mem_neighborSet _ _ _).mp hu)⟩
        | .left .b, hu => .inr (.inl ⟨(), by
            have h := (xGraph_nonempty_adj_center_left S U W xL xR yL yR v .b).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
            · cases h0
            · exact h1⟩)
        | .right .b, hu => .inr (.inr (.inl ⟨(), by
            have h := (xGraph_nonempty_adj_center_right S U W xL xR yL yR v .b).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
            · cases h0
            · exact h1⟩))
        | .left .a, hu => .inr (.inr (.inr (.inl ⟨(), by
            have h := (xGraph_nonempty_adj_center_left S U W xL xR yL yR v .a).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
            · exact h1
            · cases h0⟩)))
        | .right .a, hu => .inr (.inr (.inr (.inr ⟨(), by
            have h := (xGraph_nonempty_adj_center_right S U W xL xR yL yR v .a).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
            · exact h1
            · cases h0⟩)))
        | .left (.ofB u), hu => False.elim (by
            have h := (xGraph_nonempty_adj_center_left S U W xL xR yL yR v (.ofB u)).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
        | .right (.ofB u), hu => False.elim (by
            have h := (xGraph_nonempty_adj_center_right S U W xL xR yL yR v (.ofB u)).mp
              ((mem_neighborSet _ _ _).mp hu)
            rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
      invFun
        | .inl ⟨u, hu⟩ => ⟨.center u, (mem_neighborSet _ _ _).mpr
            ((xGraph_nonempty_adj_center_center S U W xL xR yL yR v u).mpr hu)⟩
        | .inr (.inl ⟨(), h⟩) => ⟨.left .b, (mem_neighborSet _ _ _).mpr
            ((xGraph_nonempty_adj_center_left S U W xL xR yL yR v .b).mpr (Or.inr ⟨rfl, h⟩))⟩
        | .inr (.inr (.inl ⟨(), h⟩)) => ⟨.right .b, (mem_neighborSet _ _ _).mpr
            ((xGraph_nonempty_adj_center_right S U W xL xR yL yR v .b).mpr (Or.inr ⟨rfl, h⟩))⟩
        | .inr (.inr (.inr (.inl ⟨(), h⟩))) => ⟨.left .a, (mem_neighborSet _ _ _).mpr
            ((xGraph_nonempty_adj_center_left S U W xL xR yL yR v .a).mpr (Or.inl ⟨rfl, h⟩))⟩
        | .inr (.inr (.inr (.inr ⟨(), h⟩))) => ⟨.right .a, (mem_neighborSet _ _ _).mpr
            ((xGraph_nonempty_adj_center_right S U W xL xR yL yR v .a).mpr (Or.inl ⟨rfl, h⟩))⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | center _ => rfl
        | left u => cases u with
          | ofB _ =>
            have h := (xGraph_nonempty_adj_center_left S U W xL xR yL yR v (.ofB _)).mp
              ((mem_neighborSet _ _ _).mp hw)
            rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
          | a => rfl
          | b => rfl
        | right u => cases u with
          | ofB _ =>
            have h := (xGraph_nonempty_adj_center_right S U W xL xR yL yR v (.ofB _)).mp
              ((mem_neighborSet _ _ _).mp hw)
            rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
          | a => rfl
          | b => rfl
      right_inv := fun x ↦ by
        rcases x with ⟨_, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [T, Fintype.card_sum, card_neighborSet_eq_degree, card_unit_subtype_ite]
  omega

/-- The empty gadget `xGraph .empty` has `60` edges. -/
theorem card_edgeFinset_xGraph_empty :
    #(xGraph (CenterGraph.empty : CenterGraph.{u})).edgeFinset = 60 := by
  have hdeg := sum_degrees_eq_twice_card_edges (xGraph (CenterGraph.empty : CenterGraph.{u}))
  have hsum : ∑ x : XVertex PEmpty.{u + 1},
      (xGraph (CenterGraph.empty : CenterGraph.{u})).degree x = 120 := by
    rw [Fintype.sum_equiv (xVertexEquivSum PEmpty.{u + 1}) _ (fun s ↦ match s with
      | .inl v => (xGraph (CenterGraph.empty : CenterGraph.{u})).degree (.left v)
      | .inr (.inl u) => PEmpty.elim u
      | .inr (.inr v) => (xGraph (CenterGraph.empty : CenterGraph.{u})).degree (.right v))
      (fun x ↦ by cases x with
      | left _ => rfl
      | center u => exact PEmpty.elim u
      | right _ => rfl)]
    have hL : ∀ v : BlockDVertex,
        (xGraph (CenterGraph.empty : CenterGraph.{u})).degree (.left v) = 3 :=
      fun v ↦ degree_xGraph_left _ v
    have hR : ∀ v : BlockDVertex,
        (xGraph (CenterGraph.empty : CenterGraph.{u})).degree (.right v) = 3 :=
      fun v ↦ degree_xGraph_right _ v
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, hL, hR, Finset.sum_const,
      Finset.card_univ, card_blockDVertex, smul_eq_mul]
    decide
  rw [hsum] at hdeg
  omega

/-- For any finite center graph `S`, `xGraph (.nonempty S U W xL xR yL yR)` has `62 + #S.edgeFinset`
edges. -/
theorem card_edgeFinset_xGraph_nonempty {V : Type u} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (U W : Set V) (xL xR yL yR : V) :
    #(xGraph (.nonempty S U W xL xR yL yR)).edgeFinset = 62 + #S.edgeFinset := by
  let G := xGraph (.nonempty S U W xL xR yL yR)
  have hdeg := sum_degrees_eq_twice_card_edges G
  have hsum : ∑ x : XVertex V, G.degree x =
      (∑ v : BlockDVertex, G.degree (.left v)) +
        ((∑ v : V, G.degree (.center v)) + (∑ v : BlockDVertex, G.degree (.right v))) := by
    rw [Fintype.sum_equiv (xVertexEquivSum V) _ (fun s ↦ match s with
      | .inl v => G.degree (.left v)
      | .inr (.inl v) => G.degree (.center v)
      | .inr (.inr v) => G.degree (.right v)) (fun x ↦ by cases x <;> rfl)]
    simp only [Fintype.sum_sum_type]
  have hL : ∑ v : BlockDVertex, G.degree (.left v) = 60 := by
    have hpt : ∀ v : BlockDVertex, G.degree (.left v) = 3 :=
      fun v ↦ degree_xGraph_left _ v
    simp only [hpt, Finset.sum_const, Finset.card_univ, card_blockDVertex, smul_eq_mul]
  have hR : ∑ v : BlockDVertex, G.degree (.right v) = 60 := by
    have hpt : ∀ v : BlockDVertex, G.degree (.right v) = 3 :=
      fun v ↦ degree_xGraph_right _ v
    simp only [hpt, Finset.sum_const, Finset.card_univ, card_blockDVertex, smul_eq_mul]
  have hC : ∑ v : V, G.degree (.center v) = 2 * #S.edgeFinset + 4 := by
    have hpt : ∀ v : V, G.degree (.center v) = S.degree v +
        (if v = xL then 1 else 0) + (if v = xR then 1 else 0) +
        (if v = yL then 1 else 0) + (if v = yR then 1 else 0) :=
      fun v ↦ degree_xGraph_center S U W xL xR yL yR v
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sum_degrees_eq_twice_card_edges]
  dsimp only [G] at hdeg hsum
  rw [hsum, hL, hR, hC] at hdeg
  omega

end BipartitionAndDegrees

end Papers.arxiv_2611_23018
