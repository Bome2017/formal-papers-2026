module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.DiamondStructure.Ring
public import Papers.arxiv_2610_09565.DiamondStructure.Expansion
public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Extended Oum Decomposition and Bridgeless Specialization for Claw-Free Cubic Graphs

This module proves Proposition 3 (`connected_clawFree_cubic_structure`) and Corollary 6
(`connected_bridgeless_clawFree_cubic_structure`) of Gutierrez and Ugarte (`arXiv:2610.09565`),
combining the ring-of-diamonds case (`DiamondStructure.Ring`) and the triangle-diamond expansion
case (`DiamondStructure.Expansion`) under standard Lean axioms, and showing that bridgelessness of
`G` forces the contracted `3`-regular multigraph `H` to be both loopless and bridgeless.

## Main declarations

- `connected_clawFree_cubic_structure`: Proposition 3, characterizing every finite connected
  claw-free `3`-regular simple
  graph as $K_4$, a ring of diamonds, or a triangle-diamond expansion of a finite connected
  `3`-regular multigraph whose loops carry nonempty diamond strings.
- `connected_bridgeless_clawFree_cubic_structure`: Corollary 6, specializing to connected
  bridgeless claw-free `3`-regular graphs
  neither isomorphic to $K_4$ nor rings of diamonds, proving that the underlying `3`-regular
  multigraph `H` is loopless and bridgeless.

## Source correspondence

Corresponds to `sections/cubic.tex`:

- Lines 131--183: `connected_clawFree_cubic_structure`.
- Lines 276--286: `connected_bridgeless_clawFree_cubic_structure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

/-! ### 1. Proposition 3: Extended Oum Decomposition -/

section ExtendedOum

/-- Proposition 3: every finite connected claw-free `3`-regular
simple graph `G` is either isomorphic to $K_4$, a ring of diamonds, or obtained from a finite
connected `3`-regular multigraph `H` by replacing every vertex of `H` with a triangle and every
edge of `H` with a possibly empty string of diamonds (with every loop of `H` replaced by a nonempty
string of diamonds). -/
theorem connected_clawFree_cubic_structure {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      IsRingOfDiamonds G ∨
      ∃ (α β : Type) (H : Graph α β)
        (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ),
        Finite V(H) ∧ Finite E(H) ∧ H.Connected ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
          IsTriangleDiamondExpansion G H srcPort tgtPort diamondCount := by
  by_cases hK4 : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))
  · exact Or.inl hK4
  · refine Or.inr ?_
    by_cases hHasTri : ∃ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3
    · exact Or.inr (expansion_of_exists_triangle_block hconn hcf hreg hK4 hHasTri)
    · push Not at hHasTri
      exact Or.inl (isRingOfDiamonds_of_all_diamond_blocks hconn hcf hreg hK4 hHasTri)

end ExtendedOum

/-! ### 2. Corollary 6: Bridgeless Claw-Free Cubic Structure -/

section BridgelessOum

/-- Projecting a vertex of `triangleDiamondGraph H srcPort tgtPort diamondCount` to `V(H)` (sending
internal nodes of edge `e` to `(tgtPort e₀).1` when `e = e₀` and `(srcPort e).1` otherwise) maps
adjacent vertices to `H.deleteEdges {e₀.1}`-reachable vertices whenever the walk avoids the
boundary edge attached to `srcPort e₀`. -/
private lemma reachable_deleteEdges_of_triangleDiamondGraph_walk {α β : Type*}
    {H : Graph α β} {srcPort tgtPort : E(H) → V(H) × Fin 3} {diamondCount : E(H) → ℕ}
    [DecidableEq E(H)]
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (e₀ : E(H)) :
    let TG := triangleDiamondGraph H srcPort tgtPort diamondCount
    let bdry : Sym2 ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
      if h0 : diamondCount e₀ = 0 then
        s(.inl (srcPort e₀), .inl (tgtPort e₀))
      else
        s(.inl (srcPort e₀), .inr ⟨e₀, 0, 0, Nat.pos_of_ne_zero h0⟩)
    let proj : (V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount → α := fun z ↦
      match z with
      | .inl p => p.1.1
      | .inr n =>
        if n.edge = e₀ then (tgtPort e₀).1.1 else (srcPort n.edge).1.1
    ∀ {u w} (p : TG.Walk u w), bdry ∉ p.edges →
      proj u ∈ V(H) → (H.deleteEdges {e₀.1}).Reachable (proj u) (proj w) := by
  intro TG bdry proj
  have hstep : ∀ {u w}, TG.Adj u w → s(u, w) ≠ bdry → proj u ∈ V(H) →
      (H.deleteEdges {e₀.1}).Reachable (proj u) (proj w) := by
    have hlink_del : ∀ e : E(H), e ≠ e₀ →
        (H.deleteEdges {e₀.1}).Reachable (srcPort e).1.1 (tgtPort e).1.1 := by
      intro e hne
      have he_ne : e.1 ≠ e₀.1 := fun h ↦ hne (Subtype.ext h)
      have hl : (H.deleteEdges {e₀.1}).IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1 := by
        rw [Graph.deleteEdges_isLink]
        exact ⟨hlink e, he_ne⟩
      exact hl.reachable
    have hrefl_mem : ∀ {x : α}, x ∈ V(H) → (H.deleteEdges {e₀.1}).Reachable x x := by
      intro x hx
      exact Graph.Reachable.refl hx
    intro u w hadj hne_bdry hu_mem
    cases u with
    | inl p => cases w with
      | inl q =>
        rw [triangleDiamondGraph_adj_inl_inl] at hadj
        rcases hadj.2 with ⟨h1, _⟩ | ⟨e, he0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · dsimp only [proj]; rw [← h1]; exact hrefl_mem hu_mem
        · by_cases hee : e = e₀
          · subst hee
            exfalso; apply hne_bdry
            simp [bdry, he0]
          · exact hlink_del e hee
        · by_cases hee : e = e₀
          · subst hee
            exfalso; apply hne_bdry
            simp [bdry, he0, Sym2.eq_swap]
          · exact (hlink_del e hee).symm
      | inr n =>
        rw [triangleDiamondGraph_adj_inl_inr] at hadj
        rcases hadj with ⟨rfl, hn0, hnv0⟩ | ⟨rfl, _, _⟩
        · by_cases hee : n.edge = e₀
          · exfalso; apply hne_bdry
            cases n with
            | mk edge idx vert idx_lt =>
              dsimp only at hee hn0 hnv0
              subst hee hn0 hnv0
              have hne0 : diamondCount edge ≠ 0 := Nat.ne_of_gt idx_lt
              simp [bdry, hne0]
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact hrefl_mem hu_mem
        · by_cases hee : n.edge = e₀
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact hrefl_mem (tgtPort e₀).1.2
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact (hlink_del n.edge hee).symm
    | inr n => cases w with
      | inl q =>
        rw [triangleDiamondGraph_adj_inr_inl] at hadj
        rcases hadj with ⟨rfl, hn0, hnv0⟩ | ⟨rfl, _, _⟩
        · by_cases hee : n.edge = e₀
          · exfalso; apply hne_bdry
            cases n with
            | mk edge idx vert idx_lt =>
              dsimp only at hee hn0 hnv0
              subst hee hn0 hnv0
              have hne0 : diamondCount edge ≠ 0 := Nat.ne_of_gt idx_lt
              simp [bdry, hne0, Sym2.eq_swap]
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact hrefl_mem (srcPort n.edge).1.2
        · by_cases hee : n.edge = e₀
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact hrefl_mem (tgtPort e₀).1.2
          · dsimp only [proj]
            simp only [hee, ↓reduceIte]
            exact hlink_del n.edge hee
      | inr m =>
        rw [triangleDiamondGraph_adj_inr_inr] at hadj
        have hproj_nm : proj (.inr m) = proj (.inr n) := by
          dsimp only [proj]
          rw [hadj.1]
        rw [hproj_nm]
        exact hrefl_mem hu_mem
  have hproj_mem : ∀ z, proj z ∈ V(H) := by
    rintro (p | n)
    · exact p.1.2
    · dsimp only [proj]
      by_cases hee : n.edge = e₀
      · simp [hee, (tgtPort e₀).1.2]
      · simp [hee, (srcPort n.edge).1.2]
  intro u w p hp hu_mem
  induction p with
  | nil => exact Graph.Reachable.refl hu_mem
  | @cons a b c hadj tail ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hp
    exact (hstep hadj (Ne.symm hp.1) hu_mem).trans (ih hp.2 (hproj_mem b))

/-- Every bridge of `H` gives rise to a bridge in `triangleDiamondGraph H srcPort tgtPort
diamondCount`. -/
private lemma exists_isBridge_triangleDiamondGraph_of_isBridge {α β : Type*}
    {H : Graph α β} {srcPort tgtPort : E(H) → V(H) × Fin 3} {diamondCount : E(H) → ℕ}
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    {e : β} (he_bridge : H.IsBridge e) :
    ∃ f, (triangleDiamondGraph H srcPort tgtPort diamondCount).IsBridge f := by
  classical
  obtain ⟨x, y, hxy, hnot_reach⟩ := Graph.isBridge_iff_exists_not_reachable_deleteEdges.mp he_bridge
  let e₀ : E(H) := ⟨e, hxy.edge_mem⟩
  have hnot_src_tgt : ¬ (H.deleteEdges {e₀.1}).Reachable (srcPort e₀).1.1 (tgtPort e₀).1.1 := by
    have heq := (hlink e₀).eq_and_eq_or_eq_and_eq hxy
    rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; exact hnot_reach
    · rw [hx, hy]; exact fun hr ↦ hnot_reach hr.symm
  by_cases h0 : diamondCount e₀ = 0
  · refine ⟨s(.inl (srcPort e₀), .inl (tgtPort e₀)), ?_⟩
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot_mem
    have hreach := reachable_deleteEdges_of_triangleDiamondGraph_walk hlink e₀ p
      (by simpa [h0] using hnot_mem) (srcPort e₀).1.2
    exact hnot_src_tgt hreach
  · have hpos : 0 < diamondCount e₀ := Nat.pos_of_ne_zero h0
    refine ⟨s(.inl (srcPort e₀), .inr ⟨e₀, 0, 0, hpos⟩), ?_⟩
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot_mem
    have hreach := reachable_deleteEdges_of_triangleDiamondGraph_walk hlink e₀ p
      (by simpa [h0] using hnot_mem) (srcPort e₀).1.2
    exact hnot_src_tgt (by simpa using hreach)

/-- In a finite connected `3`-regular multigraph `H`, any loop forces `H` to contain a bridge: a
vertex `x` with a loop has `nonloopIncidenceCount x = 1` (since `3 = nonloop + 2 * loops`), and its
unique nonloop incident edge separates `x` from its other endpoint. -/
private lemma exists_isBridge_of_not_loopless_of_cubic {α β : Type*} {H : Graph α β}
    [Finite E(H)] (hdeg : ∀ x ∈ V(H), H.degree x = 3)
    (hnot_loopless : ¬ H.Loopless) :
    ∃ e : β, H.IsBridge e := by
  rw [Graph.loopless_iff] at hnot_loopless
  push Not at hnot_loopless
  obtain ⟨e_loop, x, hloop⟩ := hnot_loopless
  have hx_mem : x ∈ V(H) := hloop.vertex_mem
  have hdeg_x : H.degree x = 3 := hdeg x hx_mem
  have hfin_inc : (H.incidenceSet x).Finite := H.finite_incidenceSet x
  have hdeg_eq := H.degree_eq_nonloopIncidenceCount_add_two_mul hfin_inc
  have hloop_pos : 1 ≤ (H.loopSet x).ncard :=
    Set.ncard_pos (H.finite_loopSet x) |>.mpr ⟨e_loop, hloop⟩
  have hnl_eq_one : H.nonloopIncidenceCount x = 1 := by omega
  rw [Graph.nonloopIncidenceCount_def, Set.ncard_eq_one] at hnl_eq_one
  obtain ⟨f, hf_set⟩ := hnl_eq_one
  have hf_mem : f ∈ H.incidenceSet x \ H.loopSet x := hf_set ▸ Set.mem_singleton f
  have hf_inc : H.Inc f x := hf_mem.1
  have hf_nloop : ¬ H.IsLoopAt f x := hf_mem.2
  let y := hf_inc.other
  have hf_link : H.IsLink f x y := hf_inc.isLink_other
  have hxy_ne : x ≠ y := fun h ↦ hf_nloop (h ▸ hf_link)
  refine ⟨f, (hf_link.isBridge_iff_not_reachable_deleteEdges).mpr ?_⟩
  intro hr
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  have hstay : ∀ {u w : α} (q : (H.deleteEdges {f}).Walk u w), u = x → w = x := by
    intro u w q hu
    induction q with
    | nil => exact hu
    | @cons a b c e' he' tail ih =>
      subst hu
      rw [Graph.deleteEdges_isLink] at he'
      obtain ⟨he'_H, he'_nef⟩ := he'
      by_cases hab : a = b
      · exact ih hab.symm
      · exfalso
        have he'_inc : e' ∈ H.incidenceSet a \ H.loopSet a := by
          refine ⟨he'_H.inc_left, fun hl ↦ hab ?_⟩
          exact hl.eq_of_inc he'_H.inc_right
        rw [hf_set, Set.mem_singleton_iff] at he'_inc
        exact he'_nef he'_inc
  exact hxy_ne (hstay p rfl).symm

/-- Isomorphism invariance of bridgelessness on `SimpleGraph`. -/
private lemma not_isBridge_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (hno : ∀ e, ¬ G.IsBridge e) : ∀ f, ¬ G'.IsBridge f := by
  intro f hf
  induction f using Sym2.ind with
  | h u' v' =>
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges] at hf
    apply hno s(φ.symm u', φ.symm v')
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    have hp' := hf ((p.map φ.toHom).copy (φ.apply_symm_apply u') (φ.apply_symm_apply v'))
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hp'
    obtain ⟨e, he_mem, he_eq⟩ := hp'
    induction e using Sym2.ind with
    | h a b =>
      have hs : s(a, b) = s(φ.symm u', φ.symm v') := by
        change s(φ a, φ b) = s(u', v') at he_eq
        rw [Sym2.eq_iff] at he_eq ⊢
        rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(φ.symm_apply_eq.mpr h1.symm).symm, (φ.symm_apply_eq.mpr h2.symm).symm⟩
        · exact Or.inr ⟨(φ.symm_apply_eq.mpr h1.symm).symm, (φ.symm_apply_eq.mpr h2.symm).symm⟩
      rwa [← hs]

/-- Corollary 6: every finite connected bridgeless claw-free
`3`-regular simple graph `G` that is neither isomorphic to $K_4$ nor a ring of diamonds is obtained
from a finite connected loopless bridgeless `3`-regular multigraph `H` by replacing every vertex of
`H` with a triangle and every edge of `H` with a possibly empty string of diamonds. -/
theorem connected_bridgeless_clawFree_cubic_structure {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hbridgeless : ∀ e, ¬ G.IsBridge e)
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hnotRing : ¬ IsRingOfDiamonds G) :
    ∃ (α β : Type) (H : Graph α β)
      (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ),
      Finite V(H) ∧ Finite E(H) ∧ H.Connected ∧ H.Loopless ∧ (∀ e, ¬ H.IsBridge e) ∧
        (∀ x ∈ V(H), H.degree x = 3) ∧
        IsTriangleDiamondExpansion G H srcPort tgtPort diamondCount := by
  rcases connected_clawFree_cubic_structure hconn hcf hreg with hK4 | hRing | hexp
  · exact absurd hK4 hnotK4
  · exact absurd hRing hnotRing
  · obtain ⟨α, β, H, srcPort, tgtPort, diamondCount, hFV, hFE, hHconn, hHdeg, hExp⟩ := hexp
    obtain ⟨hlink, hsrc_ne_tgt, hsrc_inj, htgt_inj, hsrc_ne_tgt2, hloop_ne, ⟨isoG⟩⟩ := hExp
    have hTG_bridgeless :
        ∀ f, ¬ (triangleDiamondGraph H srcPort tgtPort diamondCount).IsBridge f :=
      not_isBridge_of_iso isoG hbridgeless
    have hH_bridgeless : ∀ e, ¬ H.IsBridge e := fun e he ↦ by
      obtain ⟨f, hf⟩ := exists_isBridge_triangleDiamondGraph_of_isBridge hlink he
      exact hTG_bridgeless f hf
    have hH_loopless : H.Loopless := by
      by_contra hnotL
      obtain ⟨e, he⟩ := exists_isBridge_of_not_loopless_of_cubic hHdeg hnotL
      exact hH_bridgeless e he
    exact ⟨α, β, H, srcPort, tgtPort, diamondCount, hFV, hFE, hHconn, hH_loopless,
      hH_bridgeless, hHdeg,
      ⟨hlink, hsrc_ne_tgt, hsrc_inj, htgt_inj, hsrc_ne_tgt2, hloop_ne, ⟨isoG⟩⟩⟩

end BridgelessOum

end Papers.arxiv_2610_09565
