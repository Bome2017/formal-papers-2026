module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FinCases

/-!
# Diamond/Digon Replacement Operations and Base Cubic Graphs

This module defines the edge-replacement constructions (`diamondReplace` and `digonReplace`) and
the base claw-free cubic graphs (`k4Graph`, `k2ThreeGraph`, and `ringOfDiamonds`) used in
Jean Paul Zerafa's paper *A tris of perfect matchings in bridgeless claw-free cubic graphs*
(`arXiv:2609.28118`).

## Main declarations

* `Papers.arxiv_2609_28118.DiamondVert`, `DiamondEdge`, `diamondReplace`: replacing an edge
  `uv` by a diamond `K₄ - e` with head `x`, middle vertices `p, q`, and tail `y`.
* `Papers.arxiv_2609_28118.DigonVert`, `DigonEdge`, `digonReplace`: replacing an edge `uv` by
  a digon (two parallel edges between new vertices `x, y`).
* `Papers.arxiv_2609_28118.k4Graph`, `k2ThreeGraph`, `RingDiamondEdge`, `ringOfDiamonds`:
  the complete graph `K₄`, the triple-edge graph `K₂³`, and the ring of `k ≥ 2` diamonds.

## Source correspondence

Corresponds to Figures `fig:diamond`, `fig:string-of-diamonds`, `fig:diamond-replacement`,
`fig:ring-of-diamonds`, and `fig:digon-replacement` (`Manuscript.tex:209-495`) of
`arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2609_28118

/-! ### Finite Vertex and Edge Index Types for Diamonds and Digons -/

/-- The four vertices of a diamond: head `x`, middle vertices `p, q`, and tail `y`. -/
inductive DiamondVert : Type
  | head | midP | midQ | tail
  deriving DecidableEq

/-- Equivalence `DiamondVert ≃ Fin 4` giving finiteness. -/
def diamondVertEquivFin : DiamondVert ≃ Fin 4 where
  toFun
    | .head => 0
    | .midP => 1
    | .midQ => 2
    | .tail => 3
  invFun
    | ⟨0, _⟩ => .head
    | ⟨1, _⟩ => .midP
    | ⟨2, _⟩ => .midQ
    | ⟨3, _⟩ => .tail
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance instFintypeDiamondVert : Fintype DiamondVert :=
  Fintype.ofEquiv (Fin 4) diamondVertEquivFin.symm

/-- The seven edges introduced when replacing an edge `uv` by a diamond (`ux, xp, xq, pq, yp, yq,
yv`). -/
inductive DiamondEdge : Type
  | ux | xp | xq | pq | yp | yq | yv
  deriving DecidableEq

/-- Equivalence `DiamondEdge ≃ Fin 7` giving finiteness. -/
def diamondEdgeEquivFin : DiamondEdge ≃ Fin 7 where
  toFun
    | .ux => 0
    | .xp => 1
    | .xq => 2
    | .pq => 3
    | .yp => 4
    | .yq => 5
    | .yv => 6
  invFun
    | ⟨0, _⟩ => .ux
    | ⟨1, _⟩ => .xp
    | ⟨2, _⟩ => .xq
    | ⟨3, _⟩ => .pq
    | ⟨4, _⟩ => .yp
    | ⟨5, _⟩ => .yq
    | ⟨6, _⟩ => .yv
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance instFintypeDiamondEdge : Fintype DiamondEdge :=
  Fintype.ofEquiv (Fin 7) diamondEdgeEquivFin.symm

/-- The two vertices of a digon: head `x` and tail `y`. -/
inductive DigonVert : Type
  | head | tail
  deriving DecidableEq

/-- Equivalence `DigonVert ≃ Bool` giving finiteness. -/
def digonVertEquivBool : DigonVert ≃ Bool where
  toFun
    | .head => false
    | .tail => true
  invFun
    | false => .head
    | true => .tail
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

instance instFintypeDigonVert : Fintype DigonVert :=
  Fintype.ofEquiv Bool digonVertEquivBool.symm

/-- The four edges introduced when replacing an edge `uv` by a digon (`ux, e₁, e₂, yv`). -/
inductive DigonEdge : Type
  | ux | e1 | e2 | yv
  deriving DecidableEq

/-- Equivalence `DigonEdge ≃ Fin 4` giving finiteness. -/
def digonEdgeEquivFin : DigonEdge ≃ Fin 4 where
  toFun
    | .ux => 0
    | .e1 => 1
    | .e2 => 2
    | .yv => 3
  invFun
    | ⟨0, _⟩ => .ux
    | ⟨1, _⟩ => .e1
    | ⟨2, _⟩ => .e2
    | ⟨3, _⟩ => .yv
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance instFintypeDigonEdge : Fintype DigonEdge :=
  Fintype.ofEquiv (Fin 4) digonEdgeEquivFin.symm

/-! ### Diamond Replacement `G^{\diamond(\{e₀\})}` and Digon Replacement -/

section ReplacementGraphs

variable {α : Type u} {β : Type v}

private def symPair {γ : Type*} (a b x y : γ) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private def diamondEdgeEnds (u v : α) : DiamondEdge → (α ⊕ DiamondVert) × (α ⊕ DiamondVert)
  | .ux => (Sum.inl u, Sum.inr .head)
  | .xp => (Sum.inr .head, Sum.inr .midP)
  | .xq => (Sum.inr .head, Sum.inr .midQ)
  | .pq => (Sum.inr .midP, Sum.inr .midQ)
  | .yp => (Sum.inr .tail, Sum.inr .midP)
  | .yq => (Sum.inr .tail, Sum.inr .midQ)
  | .yv => (Sum.inr .tail, Sum.inl v)

private def diamondReplaceIsLink (G : Graph α β) (e₀ : β) (u v : α) :
    (β ⊕ DiamondEdge) → (α ⊕ DiamondVert) → (α ⊕ DiamondVert) → Prop
  | Sum.inl e, Sum.inl a, Sum.inl b => e ≠ e₀ ∧ G.IsLink e a b
  | Sum.inl _, _, _ => False
  | Sum.inr de, x, y => symPair (diamondEdgeEnds u v de).1 (diamondEdgeEnds u v de).2 x y

/-- The multigraph `G^{\diamond(\{e₀\})}` obtained from `G` by deleting edge `e₀` (linking `u`
and `v`), inserting a diamond on `{x, p, q, y}`, and adding the edges `ux, xp, xq, pq, yp, yq,
yv`. -/
def diamondReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    Graph (α ⊕ DiamondVert) (β ⊕ DiamondEdge) where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' Set.univ
  IsLink := diamondReplaceIsLink G e₀ u v
  isLink_symm := by
    intro e _
    refine ⟨fun x y h ↦ ?_⟩
    cases e with
    | inl e' =>
      cases x <;> cases y <;> simp only [diamondReplaceIsLink] at h ⊢
      exact ⟨h.1, h.2.symm⟩
    | inr de =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h1 h2
    cases e with
    | inl e' =>
      cases x <;> cases y <;> cases z <;> cases w <;>
        simp only [diamondReplaceIsLink] at h1 h2
      rcases h1.2.left_eq_or_eq h2.2 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | inr de =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
  left_mem_of_isLink := by
    intro e x y h
    cases e with
    | inl e' =>
      cases x <;> cases y <;> simp only [diamondReplaceIsLink] at h
      exact .inl ⟨_, h.2.left_mem, rfl⟩
    | inr de =>
      cases de <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨u, huv.left_mem, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.midP, trivial, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.midQ, trivial, rfl⟩
      · exact .inr ⟨.midP, trivial, rfl⟩
      · exact .inr ⟨.midQ, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inr ⟨.midP, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inr ⟨.midQ, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inl ⟨v, huv.right_mem, rfl⟩

@[simp]
theorem vertexSet_diamondReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    V(diamondReplace G huv) = Sum.inl '' V(G) ∪ Sum.inr '' Set.univ := by rfl

@[simp]
theorem diamondReplace_isLink_inl_inl_inl (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (a b : α) :
    (diamondReplace G huv).IsLink (Sum.inl e) (Sum.inl a) (Sum.inl b) ↔
      e ≠ e₀ ∧ G.IsLink e a b := by rfl

@[simp]
theorem diamondReplace_not_isLink_inl_inr_left (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (d : DiamondVert) (y : α ⊕ DiamondVert) :
    ¬ (diamondReplace G huv).IsLink (Sum.inl e) (Sum.inr d) y := by
  cases y <;> exact id

@[simp]
theorem diamondReplace_not_isLink_inl_inr_right (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (x : α ⊕ DiamondVert) (d : DiamondVert) :
    ¬ (diamondReplace G huv).IsLink (Sum.inl e) x (Sum.inr d) := by
  cases x <;> exact id

@[simp]
theorem diamondReplace_isLink_inr (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (de : DiamondEdge) (x y : α ⊕ DiamondVert) :
    (diamondReplace G huv).IsLink (Sum.inr de) x y ↔
      let p := match de with
        | .ux => (Sum.inl u, Sum.inr DiamondVert.head)
        | .xp => (Sum.inr DiamondVert.head, Sum.inr DiamondVert.midP)
        | .xq => (Sum.inr DiamondVert.head, Sum.inr DiamondVert.midQ)
        | .pq => (Sum.inr DiamondVert.midP, Sum.inr DiamondVert.midQ)
        | .yp => (Sum.inr DiamondVert.tail, Sum.inr DiamondVert.midP)
        | .yq => (Sum.inr DiamondVert.tail, Sum.inr DiamondVert.midQ)
        | .yv => (Sum.inr DiamondVert.tail, Sum.inl v)
      (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := by
  cases de <;> rfl

@[simp]
theorem edgeSet_diamondReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    E(diamondReplace G huv) = Sum.inl '' (E(G) \ {e₀}) ∪ Sum.inr '' Set.univ := by
  ext e
  cases e with
  | inl e' =>
    constructor
    · intro h
      obtain ⟨x, y, hxy⟩ := (diamondReplace G huv).exists_isLink_of_mem_edgeSet h
      cases x <;> cases y <;> simp only [diamondReplace_isLink_inl_inl_inl,
        diamondReplace_not_isLink_inl_inr_left, diamondReplace_not_isLink_inl_inr_right] at hxy
      exact .inl ⟨e', ⟨hxy.2.edge_mem, hxy.1⟩, rfl⟩
    · rintro (⟨e'', ⟨he'', hne⟩, heq⟩ | ⟨_, _, h⟩)
      · cases heq
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he''
        exact ((diamondReplace_isLink_inl_inl_inl G huv e' a b).mpr ⟨hne, hab⟩).edge_mem
      · cases h
  | inr de =>
    constructor
    · intro _; exact .inr ⟨de, trivial, rfl⟩
    · intro _
      refine ((diamondReplace G huv).edge_mem_iff_exists_isLink _).mpr ?_
      exact ⟨(diamondEdgeEnds u v de).1, (diamondEdgeEnds u v de).2, .inl ⟨rfl, rfl⟩⟩

instance instLooplessDiamondReplace (G : Graph α β) [G.Loopless] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) : (diamondReplace G huv).Loopless where
  not_isLoopAt := by
    intro e x h
    rw [← Graph.isLink_self_iff] at h
    cases e with
    | inl e' =>
      cases x
      · exact G.not_isLoopAt e' _ h.2
      · exact h
    | inr de =>
      cases de <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have heq := h1.symm.trans h2 <;> simp [diamondEdgeEnds] at heq

private def digonEdgeEnds (u v : α) : DigonEdge → (α ⊕ DigonVert) × (α ⊕ DigonVert)
  | .ux => (Sum.inl u, Sum.inr .head)
  | .e1 => (Sum.inr .head, Sum.inr .tail)
  | .e2 => (Sum.inr .head, Sum.inr .tail)
  | .yv => (Sum.inr .tail, Sum.inl v)

private def digonReplaceIsLink (G : Graph α β) (e₀ : β) (u v : α) :
    (β ⊕ DigonEdge) → (α ⊕ DigonVert) → (α ⊕ DigonVert) → Prop
  | Sum.inl e, Sum.inl a, Sum.inl b => e ≠ e₀ ∧ G.IsLink e a b
  | Sum.inl _, _, _ => False
  | Sum.inr de, x, y => symPair (digonEdgeEnds u v de).1 (digonEdgeEnds u v de).2 x y

/-- The multigraph obtained from `G` by deleting edge `e₀` (linking `u` and `v`), introducing two
new vertices `x, y` joined by two parallel edges `e₁, e₂`, and adding edges `ux, yv`. -/
def digonReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    Graph (α ⊕ DigonVert) (β ⊕ DigonEdge) where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' Set.univ
  IsLink := digonReplaceIsLink G e₀ u v
  isLink_symm := by
    intro e _
    refine ⟨fun x y h ↦ ?_⟩
    cases e with
    | inl e' =>
      cases x <;> cases y <;> simp only [digonReplaceIsLink] at h ⊢
      exact ⟨h.1, h.2.symm⟩
    | inr de =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h1 h2
    cases e with
    | inl e' =>
      cases x <;> cases y <;> cases z <;> cases w <;>
        simp only [digonReplaceIsLink] at h1 h2
      rcases h1.2.left_eq_or_eq h2.2 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | inr de =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
  left_mem_of_isLink := by
    intro e x y h
    cases e with
    | inl e' =>
      cases x <;> cases y <;> simp only [digonReplaceIsLink] at h
      exact .inl ⟨_, h.2.left_mem, rfl⟩
    | inr de =>
      cases de <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨u, huv.left_mem, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inr ⟨.head, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inr ⟨.tail, trivial, rfl⟩
      · exact .inl ⟨v, huv.right_mem, rfl⟩

@[simp]
theorem vertexSet_digonReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    V(digonReplace G huv) = Sum.inl '' V(G) ∪ Sum.inr '' Set.univ := by rfl

@[simp]
theorem digonReplace_isLink_inl_inl_inl (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (a b : α) :
    (digonReplace G huv).IsLink (Sum.inl e) (Sum.inl a) (Sum.inl b) ↔
      e ≠ e₀ ∧ G.IsLink e a b := by rfl

@[simp]
theorem digonReplace_not_isLink_inl_inr_left (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (d : DigonVert) (y : α ⊕ DigonVert) :
    ¬ (digonReplace G huv).IsLink (Sum.inl e) (Sum.inr d) y := by
  cases y <;> exact id

@[simp]
theorem digonReplace_not_isLink_inl_inr_right (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (x : α ⊕ DigonVert) (d : DigonVert) :
    ¬ (digonReplace G huv).IsLink (Sum.inl e) x (Sum.inr d) := by
  cases x <;> exact id

@[simp]
theorem digonReplace_isLink_inr (G : Graph α β) {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (de : DigonEdge) (x y : α ⊕ DigonVert) :
    (digonReplace G huv).IsLink (Sum.inr de) x y ↔
      let p := match de with
        | .ux => (Sum.inl u, Sum.inr DigonVert.head)
        | .e1 => (Sum.inr DigonVert.head, Sum.inr DigonVert.tail)
        | .e2 => (Sum.inr DigonVert.head, Sum.inr DigonVert.tail)
        | .yv => (Sum.inr DigonVert.tail, Sum.inl v)
      (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := by
  cases de <;> rfl

@[simp]
theorem edgeSet_digonReplace (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
    E(digonReplace G huv) = Sum.inl '' (E(G) \ {e₀}) ∪ Sum.inr '' Set.univ := by
  ext e
  cases e with
  | inl e' =>
    constructor
    · intro h
      obtain ⟨x, y, hxy⟩ := (digonReplace G huv).exists_isLink_of_mem_edgeSet h
      cases x <;> cases y <;> simp only [digonReplace_isLink_inl_inl_inl,
        digonReplace_not_isLink_inl_inr_left, digonReplace_not_isLink_inl_inr_right] at hxy
      exact .inl ⟨e', ⟨hxy.2.edge_mem, hxy.1⟩, rfl⟩
    · rintro (⟨e'', ⟨he'', hne⟩, heq⟩ | ⟨_, _, h⟩)
      · cases heq
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he''
        exact ((digonReplace_isLink_inl_inl_inl G huv e' a b).mpr ⟨hne, hab⟩).edge_mem
      · cases h
  | inr de =>
    constructor
    · intro _; exact .inr ⟨de, trivial, rfl⟩
    · intro _
      refine ((digonReplace G huv).edge_mem_iff_exists_isLink _).mpr ?_
      exact ⟨(digonEdgeEnds u v de).1, (digonEdgeEnds u v de).2, .inl ⟨rfl, rfl⟩⟩

instance instLooplessDigonReplace (G : Graph α β) [G.Loopless] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) : (digonReplace G huv).Loopless where
  not_isLoopAt := by
    intro e x h
    rw [← Graph.isLink_self_iff] at h
    cases e with
    | inl e' =>
      cases x
      · exact G.not_isLoopAt e' _ h.2
      · exact h
    | inr de =>
      cases de <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have heq := h1.symm.trans h2 <;> simp [digonEdgeEnds] at heq

end ReplacementGraphs

/-! ### Base Graphs `K₄`, `K₂³`, and Rings of Diamonds -/

section BaseGraphs

/-- The complete graph `K₄` as a multigraph `Graph (Fin 4) (Sym2 (Fin 4))`. -/
def k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

/-- Unfolding lemma for `k4Graph`. -/
theorem k4Graph_def : k4Graph = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) := by rfl

/-- The triple-edge multigraph `K₂³` on two vertices joined by three parallel edges. -/
def k2ThreeGraph : Graph Bool (Fin 3) :=
  Graph.banana false true Set.univ

/-- Unfolding lemma for `k2ThreeGraph`. -/
theorem k2ThreeGraph_def : k2ThreeGraph = Graph.banana false true Set.univ := by rfl

/-- Edge types inside each block of a ring of diamonds: the five intra-diamond edges plus the
link edge from the block's tail to the next block's head. -/
inductive RingDiamondEdge : Type
  | xp | xq | pq | yp | yq | link
  deriving DecidableEq

/-- Equivalence `RingDiamondEdge ≃ Fin 6` giving finiteness. -/
def ringDiamondEdgeEquivFin : RingDiamondEdge ≃ Fin 6 where
  toFun
    | .xp => 0
    | .xq => 1
    | .pq => 2
    | .yp => 3
    | .yq => 4
    | .link => 5
  invFun
    | ⟨0, _⟩ => .xp
    | ⟨1, _⟩ => .xq
    | ⟨2, _⟩ => .pq
    | ⟨3, _⟩ => .yp
    | ⟨4, _⟩ => .yq
    | ⟨5, _⟩ => .link
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance instFintypeRingDiamondEdge : Fintype RingDiamondEdge :=
  Fintype.ofEquiv (Fin 6) ringDiamondEdgeEquivFin.symm

private def ringNext {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

private def ringEdgeEnds {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    RingDiamondEdge → (Fin k × DiamondVert) × (Fin k × DiamondVert)
  | .xp => ((i, .head), (i, .midP))
  | .xq => ((i, .head), (i, .midQ))
  | .pq => ((i, .midP), (i, .midQ))
  | .yp => ((i, .tail), (i, .midP))
  | .yq => ((i, .tail), (i, .midQ))
  | .link => ((i, .tail), (ringNext hk i, .head))

/-- A ring of `k ≥ 2` diamonds: `k` diamonds cyclically joined by linking the tail of diamond `i`
to the head of diamond `(i + 1) mod k`. -/
def ringOfDiamonds (k : ℕ) (hk : 2 ≤ k) :
    Graph (Fin k × DiamondVert) (Fin k × RingDiamondEdge) where
  vertexSet := Set.univ
  IsLink := fun e x y ↦ symPair (ringEdgeEnds hk e.1 e.2).1 (ringEdgeEnds hk e.1 e.2).2 x y
  isLink_symm := by
    intro e _
    refine ⟨fun x y h ↦ ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem vertexSet_ringOfDiamonds (k : ℕ) (hk : 2 ≤ k) :
    V(ringOfDiamonds k hk) = Set.univ := by rfl

@[simp]
theorem edgeSet_ringOfDiamonds (k : ℕ) (hk : 2 ≤ k) :
    E(ringOfDiamonds k hk) = Set.univ := by
  ext e
  simp only [Graph.edge_mem_iff_exists_isLink, Set.mem_univ, iff_true]
  exact ⟨(ringEdgeEnds hk e.1 e.2).1, (ringEdgeEnds hk e.1 e.2).2, .inl ⟨rfl, rfl⟩⟩

@[simp]
theorem ringOfDiamonds_isLink (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (re : RingDiamondEdge)
    (x y : Fin k × DiamondVert) :
    (ringOfDiamonds k hk).IsLink (i, re) x y ↔
      let p := match re with
        | .xp => ((i, DiamondVert.head), (i, DiamondVert.midP))
        | .xq => ((i, DiamondVert.head), (i, DiamondVert.midQ))
        | .pq => ((i, DiamondVert.midP), (i, DiamondVert.midQ))
        | .yp => ((i, DiamondVert.tail), (i, DiamondVert.midP))
        | .yq => ((i, DiamondVert.tail), (i, DiamondVert.midQ))
        | .link => ((i, DiamondVert.tail), (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩,
            DiamondVert.head))
      (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := by
  cases re <;> rfl

instance instLooplessRingOfDiamonds (k : ℕ) (hk : 2 ≤ k) :
    (ringOfDiamonds k hk).Loopless where
  not_isLoopAt := by
    intro ⟨i, re⟩ x h
    rw [← Graph.isLink_self_iff, ringOfDiamonds_isLink] at h
    cases re <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have heq := congrArg Prod.snd (h1.symm.trans h2) <;> simp at heq

end BaseGraphs

end Papers.arxiv_2609_28118
