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
public import Papers.arxiv_2610_09565.DiamondStructure.Local
public import Papers.arxiv_2610_09565.DiamondStructure.Ring
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Port-Contraction Graph and Boundary Interface for Claw-Free Cubic Expansions

This module defines the `3`-regular port-contraction multigraph `portContractGraph` obtained from a
fixed-point-free involution on `Fin N × Fin 3`, proves `3`-regularity (`portContractGraph_degree`),
transfers connectivity from `triangleDiamondGraph` back to `H`
(`connected_of_triangleDiamondGraph_connected`), and defines `Internal.PortContractData` together
with its port-edge uniqueness lemmas.

## Main declarations

- `Papers.arxiv_2610_09565.portContractGraph`: `3`-regular contraction multigraph on `Fin N`
  with edge type `Sym2 (Fin N × Fin 3)`.
- `Papers.arxiv_2610_09565.portContractGraph_degree`: every vertex of `portContractGraph` has
  degree `3`.
- `Papers.arxiv_2610_09565.connected_of_triangleDiamondGraph_connected`: connectedness of the
  base multigraph `H` from connectedness of `triangleDiamondGraph H srcPort tgtPort diamondCount`.
- `Papers.arxiv_2610_09565.Internal.PortContractData`: bundled boundary involution and
  return-length chain invariants used by `BoundaryWalk` and `Expansion`.

## Source correspondence

Corresponds to the multigraph contraction setup in
`sections/cubic.tex` (lines 168--183).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section PortContractGraph

/-- The `3`-regular contraction multigraph on `Fin N` induced by an involution
`f : Fin N × Fin 3 → Fin N × Fin 3` pairing half-edges (ports). -/
def portContractGraph (N : ℕ) (f : Fin N × Fin 3 → Fin N × Fin 3)
    (hf_invol : ∀ p, f (f p) = p) : Graph (Fin N) (Sym2 (Fin N × Fin 3)) where
  vertexSet := Set.univ
  edgeSet := { e | ∃ p : Fin N × Fin 3, e = s(p, f p) }
  IsLink e u v := ∃ p : Fin N × Fin 3, e = s(p, f p) ∧
    ((u = p.1 ∧ v = (f p).1) ∨ (u = (f p).1 ∧ v = p.1))
  isLink_symm _ _ := ⟨fun _ _ ⟨p, hp, huv⟩ ↦
    ⟨p, hp, huv.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    obtain ⟨p, hp, hxy⟩ := h1
    obtain ⟨q, hq, hvw⟩ := h2
    have hpq : s(p, f p) = s(q, f q) := hp.symm.trans hq
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨hp1, _⟩ | ⟨hp1, _⟩
    · rw [hp1] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [hp1, hf_invol] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink _ :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, (f p).1, p, hp, Or.inl ⟨rfl, rfl⟩⟩,
     fun ⟨_, _, p, hp, _⟩ ↦ ⟨p, hp⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Every vertex of `portContractGraph N f hf_invol` has multigraph degree `3` whenever `f` has no
fixed points. -/
lemma portContractGraph_degree {N : ℕ} (f : Fin N × Fin 3 → Fin N × Fin 3)
    (hf_invol : ∀ p, f (f p) = p) (hf_ne : ∀ p, f p ≠ p)
    (C : Fin N) : (portContractGraph N f hf_invol).degree C = 3 := by
  classical
  let H := portContractGraph N f hf_invol
  rw [H.degree_eq_nonloopIncidenceCount_add_two_mul (H.finite_incidenceSet C),
    Graph.nonloopIncidenceCount_def]
  let Lset : Finset (Fin 3) := Finset.univ.filter fun i ↦ (f (C, i)).1 = C
  let NLset : Finset (Fin 3) := Finset.univ.filter fun i ↦ (f (C, i)).1 ≠ C
  have hNL_card : NLset.card + Lset.card = 3 := by
    simpa [NLset, Lset, add_comm] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (p := fun i ↦ (f (C, i)).1 = C)
  have hnl_eq : (H.incidenceSet C \ H.loopSet C).ncard = NLset.card := by
    let g : NLset → Sym2 (Fin N × Fin 3) := fun i ↦ s((C, i.1), f (C, i.1))
    have hg_mem : ∀ i : NLset, g i ∈ H.incidenceSet C \ H.loopSet C := fun i ↦ by
      have hi : (f (C, i.1)).1 ≠ C := (Finset.mem_filter.mp i.2).2
      refine ⟨⟨(f (C, i.1)).1, (C, i.1), rfl, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨p, hp, hCC⟩ ↦ ?_⟩
      rw [Sym2.eq_iff] at hp
      rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hq1 : (f p).1 = (f (C, i.1)).1 := congrArg Prod.fst h2.symm
        rcases hCC with ⟨_, hc2⟩ | ⟨hc1, _⟩
        · exact absurd (hq1.symm.trans hc2.symm) hi
        · exact absurd (hq1.symm.trans hc1.symm) hi
      · have hp1 : p.1 = (f (C, i.1)).1 := congrArg Prod.fst h2.symm
        rcases hCC with ⟨hc1, _⟩ | ⟨_, hc2⟩
        · exact absurd (hp1.symm.trans hc1.symm) hi
        · exact absurd (hp1.symm.trans hc2.symm) hi
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hi : (f (C, i.1)).1 ≠ C := (Finset.mem_filter.mp i.2).2
      simp only [g, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.mk.inj h1).2
      · have h1' := congrArg f h1
        rw [hf_invol] at h1'
        exact absurd (congrArg Prod.fst h1') hi
    have hg_surj : ∀ e ∈ H.incidenceSet C \ H.loopSet C, ∃ i : NLset, g i = e := by
      rintro e ⟨⟨y, p, rfl, hCy⟩, hnot_loop⟩
      have hne_yC : y ≠ C := fun h ↦ hnot_loop ⟨p, rfl, by
        rcases hCy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]⟩
      rcases hCy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_yC⟩⟩, rfl⟩
      · have hpe : p = f (f p) := (hf_invol p).symm
        refine ⟨⟨(f p).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · rw [← hpe]; exact hne_yC
        · dsimp only [g]; rw [← hpe, Sym2.eq_swap]
    have hbij := Set.ncard_congr (fun i _ ↦ g i) (fun i _ ↦ hg_mem i)
      (fun i j _ _ h ↦ hg_inj h) (fun e he ↦ by
        obtain ⟨i, hi⟩ := hg_surj e he; exact ⟨i, Set.mem_univ _, hi⟩)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at hbij
    exact hbij.symm
  have hl_eq : 2 * (H.loopSet C).ncard = Lset.card := by
    have : Fintype (H.loopSet C) := Fintype.ofFinite _
    let fL : Fin 3 → Sym2 (Fin N × Fin 3) := fun i ↦ s((C, i), f (C, i))
    have hfL_mem : ∀ i ∈ Lset, fL i ∈ (H.loopSet C).toFinset := fun i hi ↦ by
      rw [Set.mem_toFinset]
      exact ⟨(C, i), rfl, Or.inl ⟨rfl, (Finset.mem_filter.mp hi).2.symm⟩⟩
    have hfiber : ∀ e ∈ (H.loopSet C).toFinset,
        (Lset.filter fun i ↦ fL i = e).card = 2 := fun e he ↦ by
      rw [Set.mem_toFinset] at he
      obtain ⟨p, rfl, hCC⟩ := he
      have hp1 : p.1 = C := hCC.elim (fun h ↦ h.1.symm) (fun h ↦ h.2.symm)
      have hq1 : (f p).1 = C := hCC.elim (fun h ↦ h.2.symm) (fun h ↦ h.1.symm)
      have hne_pq : p.2 ≠ (f p).2 := fun h2 ↦
        hf_ne p (Prod.ext (hq1.trans hp1.symm) h2.symm)
      have hsub_eq : (Lset.filter fun i ↦ fL i = s(p, f p)) = {p.2, (f p).2} := by
        ext i
        simp only [Finset.mem_filter, Lset, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, fL, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact Or.inl (congrArg Prod.snd h1)
          · exact Or.inr (congrArg Prod.snd h1)
        · rintro (rfl | rfl)
          · have hp_eq : (C, p.2) = p := Prod.ext hp1.symm rfl
            exact ⟨by rw [hp_eq]; exact hq1, Or.inl ⟨hp_eq, congrArg f hp_eq⟩⟩
          · have hq_eq : (C, (f p).2) = f p := Prod.ext hq1.symm rfl
            exact ⟨by rw [hq_eq, hf_invol]; exact hp1,
              Or.inr ⟨hq_eq, by rw [hq_eq, hf_invol]⟩⟩
      rw [hsub_eq, Finset.card_pair hne_pq]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fL) (s := Lset)
      (t := (H.loopSet C).toFinset) hfL_mem
    have hcard_loop : (H.loopSet C).toFinset.card = (H.loopSet C).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm, hcard_loop] at hsum
    exact hsum.symm
  omega

/-- If `triangleDiamondGraph H srcPort tgtPort diamondCount` is connected and `V(H)` is nonempty,
then the base multigraph `H` is connected. -/
lemma connected_of_triangleDiamondGraph_connected {α β : Type*} {H : Graph α β}
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {diamondCount : E(H) → ℕ}
    (hne : V(H).Nonempty)
    (hIsLink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (hconn : (triangleDiamondGraph H srcPort tgtPort diamondCount).Connected) : H.Connected := by
  obtain ⟨c₀, hc₀⟩ := hne
  rw [Graph.connected_iff_forall_closed_ge ⟨c₀, hc₀⟩]
  intro K hKG hKne
  have hVK_closed : ∀ e : E(H), (srcPort e).1.1 ∈ V(K) ∨ (tgtPort e).1.1 ∈ V(K) →
      (srcPort e).1.1 ∈ V(K) ∧ (tgtPort e).1.1 ∈ V(K) := fun e he ↦ by
    have hlink : H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1 := hIsLink e
    rcases he with hs | ht
    · exact ⟨hs, (hKG.mem_iff_of_isLink hlink).mp hs⟩
    · exact ⟨(hKG.mem_iff_of_isLink hlink).mpr ht, ht⟩
  let S_T : Set ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
    { z | match z with
      | .inl p => p.1.1 ∈ V(K)
      | .inr n => (srcPort n.edge).1.1 ∈ V(K) }
  obtain ⟨k₀, hk₀⟩ := hKne
  have hST_ne : S_T.Nonempty := ⟨.inl (⟨k₀, hKG.le.vertexSet_mono hk₀⟩, 0), hk₀⟩
  have hST_closed : ∀ u ∈ S_T, ∀ w,
      (triangleDiamondGraph H srcPort tgtPort diamondCount).Adj u w → w ∈ S_T := by
    intro u hu w huw
    cases u with
    | inl p => cases w with
      | inl q =>
        rw [triangleDiamondGraph_adj_inl_inl] at huw
        rcases huw.2 with ⟨h1, _⟩ | ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · change q.1.1 ∈ V(K); rw [← h1]; exact hu
        · exact (hVK_closed e (Or.inl hu)).2
        · exact (hVK_closed e (Or.inr hu)).1
      | inr n =>
        rw [triangleDiamondGraph_adj_inl_inr] at huw
        rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu
        · exact (hVK_closed n.edge (Or.inr hu)).1
    | inr n => cases w with
      | inl q =>
        rw [triangleDiamondGraph_adj_inr_inl] at huw
        rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu
        · exact (hVK_closed n.edge (Or.inl hu)).2
      | inr m =>
        rw [triangleDiamondGraph_adj_inr_inr] at huw
        change (srcPort m.edge).1.1 ∈ V(K); rw [← huw.1]; exact hu
  have hall_T : ∀ z, z ∈ S_T := fun z ↦ by
    obtain ⟨u₀, hu₀⟩ := hST_ne
    obtain ⟨p⟩ := hconn u₀ z
    suffices ∀ {a b} (q : (triangleDiamondGraph H srcPort tgtPort diamondCount).Walk a b),
        a ∈ S_T → b ∈ S_T from this p hu₀
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hST_closed _ ha _ hadj)
  exact hKG.isInducedSubgraph.le_of_le_subset le_rfl fun c hc ↦
    hall_T (.inl (⟨c, hc⟩, 0))

end PortContractGraph

namespace Internal

/-- Subtype of triangle components (`ncard = 3`) in `triGraph G`. -/
abbrev TriComp {V : Type*} (G : SimpleGraph V) :=
  { C : (triGraph G).ConnectedComponent // C.supp.ncard = 3 }

/-- Subtype of diamond components (`ncard ≠ 3`) in `triGraph G`. -/
abbrev DiaComp {V : Type*} (G : SimpleGraph V) :=
  { C : (triGraph G).ConnectedComponent // C.supp.ncard ≠ 3 }

/-- Boundary half-edges of triangle and diamond blocks. -/
abbrev Boundary {V : Type*} (G : SimpleGraph V) :=
  (TriComp G × Fin 3) ⊕ (DiaComp G × Bool)

/-- Endpoint selector `0` (for `false`) or `3` (for `true`) inside a diamond block. -/
def diaEndIdx (b : Bool) : Fin 4 :=
  if b then 3 else 0

@[simp]
lemma diaEndIdx_false : diaEndIdx false = 0 := rfl

@[simp]
lemma diaEndIdx_true : diaEndIdx true = 3 := rfl

/-- Flip the active endpoint within a diamond boundary, leaving triangle ports unchanged. -/
def flipEnd {V : Type*} {G : SimpleGraph V} : Boundary G → Boundary G :=
  Sum.elim Sum.inl (fun d ↦ .inr (d.1, !d.2))

@[simp]
lemma flipEnd_inl {V : Type*} {G : SimpleGraph V} (p : TriComp G × Fin 3) :
    flipEnd (.inl p) = .inl p := rfl

@[simp]
lemma flipEnd_inr {V : Type*} {G : SimpleGraph V} (d : DiaComp G × Bool) :
    flipEnd (.inr d) = .inr (d.1, !d.2) := rfl

@[simp]
lemma flipEnd_flipEnd {V : Type*} {G : SimpleGraph V} (x : Boundary G) :
    flipEnd (flipEnd x) = x := by
  rcases x with p | ⟨D, b⟩ <;> simp

/-- Connected component in `triGraph G` underlying a boundary half-edge. -/
def toComp {V : Type*} {G : SimpleGraph V} :
    Boundary G → (triGraph G).ConnectedComponent :=
  Sum.elim (fun p ↦ p.1.1) (fun x ↦ x.1.1)

/-- Selects vertex `0`, `1`, or `2` of a triangle block. -/
def triVertOf {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (C : TriComp G) (i : Fin 3) : V :=
  match i with
  | 0 => (triData C.1 C.2).v0
  | 1 => (triData C.1 C.2).v1
  | 2 => (triData C.1 C.2).v2

@[simp]
lemma triVertOf_zero {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (C : TriComp G) : triVertOf triData C 0 = (triData C.1 C.2).v0 := rfl

@[simp]
lemma triVertOf_one {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (C : TriComp G) : triVertOf triData C 1 = (triData C.1 C.2).v1 := rfl

@[simp]
lemma triVertOf_two {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (C : TriComp G) : triVertOf triData C 2 = (triData C.1 C.2).v2 := rfl

/-- Selects vertex `0..3` of a diamond block. -/
def diaVertOf {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) (j : Fin 4) : V :=
  match j with
  | 0 => (diaData D.1 D.2).d0
  | 1 => (diaData D.1 D.2).d1
  | 2 => (diaData D.1 D.2).d2
  | 3 => (diaData D.1 D.2).d3

@[simp]
lemma diaVertOf_zero {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) : diaVertOf diaData D 0 = (diaData D.1 D.2).d0 := rfl

@[simp]
lemma diaVertOf_one {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) : diaVertOf diaData D 1 = (diaData D.1 D.2).d1 := rfl

@[simp]
lemma diaVertOf_two {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) : diaVertOf diaData D 2 = (diaData D.1 D.2).d2 := rfl

@[simp]
lemma diaVertOf_three {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) : diaVertOf diaData D 3 = (diaData D.1 D.2).d3 := rfl

/-- Selects external neighbor `0`, `1`, or `2` of a triangle block. -/
def extTriOf {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (C : TriComp G) (i : Fin 3) : V :=
  match i with
  | 0 => (triData C.1 C.2).w0
  | 1 => (triData C.1 C.2).w1
  | 2 => (triData C.1 C.2).w2

/-- Selects external neighbor `u0` (`false`) or `u3` (`true`) of a diamond block. -/
def extDiaOf {V : Type*} {G : SimpleGraph V}
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C)
    (D : DiaComp G) (b : Bool) : V :=
  if b then (diaData D.1 D.2).u3 else (diaData D.1 D.2).u0

/-- Boundary vertex in `G` attached to a boundary half-edge. -/
def toVOf {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C) :
    Boundary G → V :=
  Sum.elim (fun p ↦ triVertOf triData p.1 p.2)
    (fun x ↦ diaVertOf diaData x.1 (diaEndIdx x.2))

/-- External neighbor in `G` across a boundary half-edge. -/
def extVOf {V : Type*} {G : SimpleGraph V}
    (triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C)
    (diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C) :
    Boundary G → V :=
  Sum.elim (fun p ↦ extTriOf triData p.1 p.2) (fun x ↦ extDiaOf diaData x.1 x.2)

/-- Conjugates a port involution `portEnd` across `eTri : Fin N ≃ TriComp G`. -/
def portEndFinOf {V : Type*} {G : SimpleGraph V} (N : ℕ) (eTri : Fin N ≃ TriComp G)
    (portEnd : TriComp G × Fin 3 → TriComp G × Fin 3) (p : Fin N × Fin 3) : Fin N × Fin 3 :=
  let q := portEnd (eTri p.1, p.2)
  (eTri.symm q.1, q.2)

lemma portEndFinOf_invol {V : Type*} {G : SimpleGraph V} (N : ℕ) (eTri : Fin N ≃ TriComp G)
    (portEnd : TriComp G × Fin 3 → TriComp G × Fin 3)
    (h : ∀ p, portEnd (portEnd p) = p) (p : Fin N × Fin 3) :
    portEndFinOf N eTri portEnd (portEndFinOf N eTri portEnd p) = p := by
  simp [portEndFinOf, h]

/-- Boundary walk transition `x ↦ mate (flipEnd x)`. -/
def stepOf {V : Type*} {G : SimpleGraph V} (mate : Boundary G → Boundary G)
    (x : Boundary G) : Boundary G :=
  mate (flipEnd x)

@[simp]
lemma stepOf_apply {V : Type*} {G : SimpleGraph V} (mate : Boundary G → Boundary G)
    (x : Boundary G) : stepOf mate x = mate (flipEnd x) := rfl

/-- Bundled port-contraction state and chain invariants for a claw-free cubic graph with a
triangle block. -/
structure PortContractData {V : Type*} (G : SimpleGraph V) where
  /-- Extracted triangle-block data for each `3`-vertex `triGraph` component. -/
  triData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3 → TriBlock G C
  /-- Extracted diamond-block data for each `4`-vertex `triGraph` component. -/
  diaData : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3 → DiaBlock G C
  /-- Number of triangle components of `triGraph G`. -/
  N : ℕ
  /-- Enumeration of the triangle components of `triGraph G`. -/
  eTri : Fin N ≃ TriComp G
  /-- Boundary-port involution pairing across inter-block edges. -/
  mate : Boundary G → Boundary G
  /-- First positive return length of `stepOf mate` to a triangle port. -/
  retLen : Boundary G → ℕ
  /-- Induced fixed-point-free involution on triangle ports `TriComp G × Fin 3`. -/
  portEnd : TriComp G × Fin 3 → TriComp G × Fin 3
  /-- Involution property of `portEnd`. -/
  portEnd_invol : ∀ p, portEnd (portEnd p) = p
  /-- Fixed-point-freeness of `portEnd`. -/
  portEnd_ne : ∀ p, portEnd p ≠ p
  /-- Chosen source port representative for each edge of `portContractGraph`. -/
  srcFin : E(portContractGraph N (portEndFinOf N eTri portEnd)
    (portEndFinOf_invol N eTri portEnd portEnd_invol)) → Fin N × Fin 3
  /-- Every triangle block vertex belongs to its `triGraph` component support. -/
  htri_mem : ∀ (C : TriComp G) (i : Fin 3), triVertOf triData C i ∈ C.1.supp
  /-- Every diamond block vertex belongs to its `triGraph` component support. -/
  hdia_mem : ∀ (D : DiaComp G) (j : Fin 4), diaVertOf diaData D j ∈ D.1.supp
  /-- Injectivity of vertex indexing within each triangle block. -/
  htri_inj : ∀ C : TriComp G, Function.Injective (triVertOf triData C)
  /-- Injectivity of vertex indexing within each diamond block. -/
  hdia_inj : ∀ D : DiaComp G, Function.Injective (diaVertOf diaData D)
  /-- Uniqueness of the external neighbor at each triangle port. -/
  hextTri_uniq : ∀ (C : TriComp G) (i : Fin 3) w,
    G.Adj (triVertOf triData C i) w → w ∉ C.1.supp → w = extTriOf triData C i
  /-- Uniqueness of the external neighbor at each diamond endpoint. -/
  hextDia_uniq : ∀ (D : DiaComp G) (b : Bool) w,
    G.Adj (diaVertOf diaData D (diaEndIdx b)) w → w ∉ D.1.supp → w = extDiaOf diaData D b
  /-- Mid-vertices `1, 2` of a diamond block have no neighbors outside the block. -/
  hdia_mid_no_ext : ∀ (D : DiaComp G) (j : Fin 4) w,
    j = 1 ∨ j = 2 → G.Adj (diaVertOf diaData D j) w → w ∈ D.1.supp
  /-- Existence and uniqueness of the mate boundary port across an inter-block edge. -/
  hex_mate : ∀ x : Boundary G,
    ∃! y : Boundary G, toVOf triData diaData y = extVOf triData diaData x ∧
      extVOf triData diaData y = toVOf triData diaData x
  /-- Defining specification of `mate` via `hex_mate`. -/
  hmate_spec : ∀ x, mate x = (hex_mate x).choose
  /-- Involution property of `mate`. -/
  hmate_invol : ∀ x, mate (mate x) = x
  /-- Fixed-point-freeness of `mate`. -/
  hmate_ne : ∀ x, mate x ≠ x
  /-- Injectivity of the boundary transition `stepOf mate`. -/
  hstep_inj : Function.Injective (stepOf mate)
  /-- Positivity of the return length `retLen`. -/
  hretLen_pos : ∀ x, 0 < retLen x
  /-- After `retLen x` steps, `stepOf mate` reaches a triangle port. -/
  hretLen_left : ∀ x, ((stepOf mate)^[retLen x] x).isLeft
  /-- Minimality of `retLen x`: intermediate steps stay in diamond blocks. -/
  hretLen_min : ∀ x k, 0 < k → k < retLen x → ¬ ((stepOf mate)^[k] x).isLeft
  /-- Minimality bound of `retLen x` against any positive return time. -/
  hretLen_find_min : ∀ x k, 0 < k → ((stepOf mate)^[k] x).isLeft → retLen x ≤ k
  /-- Defining equation of `portEnd` at `retLen (.inl p)`. -/
  hportEnd_inl : ∀ p, (stepOf mate)^[retLen (.inl p)] (.inl p) = .inl (portEnd p)
  /-- Reversal identity along every maximal diamond chain between `p` and `portEnd p`. -/
  hchain_rev : ∀ (p : TriComp G × Fin 3),
    (∀ k : ℕ, 1 ≤ k → k < retLen (.inl p) →
      ∃ d, (stepOf mate)^[k] (.inl p) = .inr d) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ retLen (.inl p) →
      (stepOf mate)^[k] (.inl (portEnd p)) =
        flipEnd ((stepOf mate)^[retLen (.inl p) - k] (.inl p)))
  /-- Symmetry of `retLen` across `portEnd`. -/
  hportEnd_retLen : ∀ p, retLen (.inl (portEnd p)) = retLen (.inl p)
  /-- Edge representation in `portContractGraph` from `srcFin`. -/
  hsrc_tgt_eq : ∀ e, e.1 = s(srcFin e, portEndFinOf N eTri portEnd (srcFin e))

namespace PortContractData

variable {V : Type*} {G : SimpleGraph V} (d : PortContractData G)

/-- Vertex `i : Fin 3` of triangle component `C`. -/
def triVert : TriComp G → Fin 3 → V := triVertOf d.triData
/-- Vertex `j : Fin 4` of diamond component `D`. -/
def diaVert : DiaComp G → Fin 4 → V := diaVertOf d.diaData
/-- External neighbor of port `i` of triangle component `C`. -/
def extTri : TriComp G → Fin 3 → V := extTriOf d.triData
/-- External neighbor of end `b` of diamond component `D`. -/
def extDia : DiaComp G → Bool → V := extDiaOf d.diaData
/-- Underlying vertex of `G` at a boundary port. -/
def toV : Boundary G → V := toVOf d.triData d.diaData
/-- External neighbor in `G` of a boundary port. -/
def extV : Boundary G → V := extVOf d.triData d.diaData
/-- Forward boundary walk step `mate ∘ flipEnd`. -/
def step : Boundary G → Boundary G := stepOf d.mate
/-- Inverse boundary walk step `flipEnd ∘ mate`. -/
def stepInv : Boundary G → Boundary G := fun y ↦ flipEnd (d.mate y)

/-- Induced port involution on `Fin d.N × Fin 3`. -/
def portEndFin : Fin d.N × Fin 3 → Fin d.N × Fin 3 := portEndFinOf d.N d.eTri d.portEnd

lemma portEndFin_invol (p : Fin d.N × Fin 3) : d.portEndFin (d.portEndFin p) = p :=
  portEndFinOf_invol d.N d.eTri d.portEnd d.portEnd_invol p

lemma portEndFin_ne (p : Fin d.N × Fin 3) : d.portEndFin p ≠ p := fun h ↦ by
  apply d.portEnd_ne (d.eTri p.1, p.2)
  have h1 : (d.portEnd (d.eTri p.1, p.2)).1 = d.eTri p.1 := by
    have h' := congrArg (d.eTri ∘ Prod.fst) h
    dsimp only [Function.comp_apply, portEndFin, portEndFinOf] at h'
    rwa [d.eTri.apply_symm_apply] at h'
  exact Prod.ext h1 (by simpa [portEndFin, portEndFinOf] using congrArg Prod.snd h)

/-- Contracted `3`-regular multigraph on `Fin d.N`. -/
abbrev H : Graph (Fin d.N) (Sym2 (Fin d.N × Fin 3)) :=
  portContractGraph d.N d.portEndFin d.portEndFin_invol

/-- Target port index in `Fin d.N × Fin 3` for an edge of `d.H`. -/
def tgtFin (e : E(d.H)) : Fin d.N × Fin 3 := d.portEndFin (d.srcFin e)
/-- Source port in `TriComp G × Fin 3` for an edge of `d.H`. -/
def srcRaw (e : E(d.H)) : TriComp G × Fin 3 := (d.eTri (d.srcFin e).1, (d.srcFin e).2)
/-- Target port in `TriComp G × Fin 3` for an edge of `d.H`. -/
def tgtRaw (e : E(d.H)) : TriComp G × Fin 3 := d.portEnd (d.srcRaw e)

lemma tgtRaw_eq (e : E(d.H)) : d.tgtRaw e = (d.eTri (d.tgtFin e).1, (d.tgtFin e).2) := by
  simp [tgtRaw, tgtFin, portEndFin, portEndFinOf, srcRaw]

/-- Source port in `V(d.H) × Fin 3` for `triangleDiamondGraph`. -/
def srcPort (e : E(d.H)) : V(d.H) × Fin 3 := (⟨(d.srcFin e).1, Set.mem_univ _⟩, (d.srcFin e).2)
/-- Target port in `V(d.H) × Fin 3` for `triangleDiamondGraph`. -/
def tgtPort (e : E(d.H)) : V(d.H) × Fin 3 := (⟨(d.tgtFin e).1, Set.mem_univ _⟩, (d.tgtFin e).2)
/-- Number of internal diamonds along edge `e` of `d.H`. -/
def diamondCount (e : E(d.H)) : ℕ := d.retLen (.inl (d.srcRaw e)) - 1

lemma htoV_mem (x : Boundary G) : d.toV x ∈ (toComp x).supp := by
  rcases x with ⟨C, i⟩ | ⟨D, b⟩
  · exact d.htri_mem C i
  · exact d.hdia_mem D (diaEndIdx b)

lemma hextV_adj (x : Boundary G) : G.Adj (d.toV x) (d.extV x) := by
  rcases x with ⟨C, i⟩ | ⟨D, b⟩
  · fin_cases i
    · have hw : (d.triData C.1 C.2).w0 ∈ G.neighborSet (d.triData C.1 C.2).v0 := by
        rw [(d.triData C.1 C.2).hw0_nbr]; simp
      exact hw
    · have hw : (d.triData C.1 C.2).w1 ∈ G.neighborSet (d.triData C.1 C.2).v1 := by
        rw [(d.triData C.1 C.2).hw1_nbr]; simp
      exact hw
    · have hw : (d.triData C.1 C.2).w2 ∈ G.neighborSet (d.triData C.1 C.2).v2 := by
        rw [(d.triData C.1 C.2).hw2_nbr]; simp
      exact hw
  · cases b
    · have hw : (d.diaData D.1 D.2).u0 ∈ G.neighborSet (d.diaData D.1 D.2).d0 := by
        rw [(d.diaData D.1 D.2).hu0_nbr]; simp
      exact hw
    · have hw : (d.diaData D.1 D.2).u3 ∈ G.neighborSet (d.diaData D.1 D.2).d3 := by
        rw [(d.diaData D.1 D.2).hu3_nbr]; simp
      exact hw

lemma hextV_not (x : Boundary G) : d.extV x ∉ (toComp x).supp := by
  rcases x with ⟨C, i⟩ | ⟨D, b⟩
  · fin_cases i
    exacts [(d.triData C.1 C.2).hw0_not, (d.triData C.1 C.2).hw1_not,
      (d.triData C.1 C.2).hw2_not]
  · cases b
    exacts [(d.diaData D.1 D.2).hu0_not, (d.diaData D.1 D.2).hu3_not]

lemma hmate_toV (x : Boundary G) : d.toV (d.mate x) = d.extV x := by
  have hs := (d.hex_mate x).choose_spec.1.1
  rwa [← d.hmate_spec x] at hs

lemma hmate_eq_of_toV_extV {x y : Boundary G} (h1 : d.toV y = d.extV x)
    (h2 : d.extV y = d.toV x) : d.mate x = y := by
  rw [d.hmate_spec x]
  exact ((d.hex_mate x).choose_spec.2 y ⟨h1, h2⟩).symm

lemma hstepInv_left (x : Boundary G) : d.stepInv (d.step x) = x := by
  simp [stepInv, step, stepOf, d.hmate_invol]

lemma hIsLink_ports (e : E(d.H)) : d.H.IsLink e.1 (d.srcPort e).1.1 (d.tgtPort e).1.1 :=
  ⟨d.srcFin e, d.hsrc_tgt_eq e, Or.inl ⟨rfl, rfl⟩⟩

lemma hsrc_ne_tgt (e : E(d.H)) : d.srcPort e ≠ d.tgtPort e := fun h ↦ by
  have h1 : (d.srcFin e).1 = (d.tgtFin e).1 := congrArg (fun x ↦ x.1.1) h
  have h2 : (d.srcFin e).2 = (d.tgtFin e).2 := congrArg (fun p ↦ p.2) h
  exact d.portEndFin_ne (d.srcFin e) (Prod.ext h1 h2).symm

lemma hsrc_inj (e₁ e₂ : E(d.H)) (h : d.srcPort e₁ = d.srcPort e₂) : e₁ = e₂ := by
  have hfin : d.srcFin e₁ = d.srcFin e₂ :=
    Prod.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun p ↦ p.2) h)
  exact Subtype.ext (by rw [d.hsrc_tgt_eq e₁, d.hsrc_tgt_eq e₂, hfin])

lemma htgt_inj (e₁ e₂ : E(d.H)) (h : d.tgtPort e₁ = d.tgtPort e₂) : e₁ = e₂ := by
  have hfin : d.tgtFin e₁ = d.tgtFin e₂ :=
    Prod.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun p ↦ p.2) h)
  have hsrc : d.srcFin e₁ = d.srcFin e₂ := by
    simpa [tgtFin, portEndFin_invol] using congrArg d.portEndFin hfin
  exact Subtype.ext (by rw [d.hsrc_tgt_eq e₁, d.hsrc_tgt_eq e₂, hsrc])

lemma hsrc_ne_tgt2 (e₁ e₂ : E(d.H)) : d.srcPort e₁ ≠ d.tgtPort e₂ := fun h ↦ by
  have hfin : d.srcFin e₁ = d.tgtFin e₂ :=
    Prod.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun p ↦ p.2) h)
  have hsrc2 : d.srcFin e₂ = d.tgtFin e₁ := by
    simpa [tgtFin, portEndFin_invol] using (congrArg d.portEndFin hfin).symm
  have he : e₁ = e₂ := Subtype.ext (by
    have hs1 : e₁.1 = s(d.srcFin e₁, d.tgtFin e₁) := d.hsrc_tgt_eq e₁
    have hs2 : e₂.1 = s(d.srcFin e₂, d.tgtFin e₂) := d.hsrc_tgt_eq e₂
    rw [hs1, hs2, ← hfin, ← hsrc2, Sym2.eq_swap])
  subst he; exact d.hsrc_ne_tgt e₁ h

lemma hsrcRaw_inj (e₁ e₂ : E(d.H)) (h : d.srcRaw e₁ = d.srcRaw e₂) : e₁ = e₂ := by
  have h1 : (⟨(d.srcFin e₁).1, Set.mem_univ _⟩ : V(d.H)) =
      ⟨(d.srcFin e₂).1, Set.mem_univ _⟩ :=
    Subtype.ext (d.eTri.injective (congrArg Prod.fst h))
  have h2 := congrArg Prod.snd h
  exact d.hsrc_inj e₁ e₂ (Prod.ext h1 h2)

lemma hsrc_ne_tgtRaw (e₁ e₂ : E(d.H)) : d.srcRaw e₁ ≠ d.tgtRaw e₂ := fun h ↦ by
  rw [d.tgtRaw_eq] at h
  have h1 : (⟨(d.srcFin e₁).1, Set.mem_univ _⟩ : V(d.H)) =
      ⟨(d.tgtFin e₂).1, Set.mem_univ _⟩ :=
    Subtype.ext (d.eTri.injective (congrArg Prod.fst h))
  have h2 := congrArg Prod.snd h
  exact d.hsrc_ne_tgt2 e₁ e₂ (Prod.ext h1 h2)

lemma hloop_nonempty (e : E(d.H)) (hC : (d.srcPort e).1 = (d.tgtPort e).1) :
    1 ≤ d.diamondCount e := by
  have hC' : (d.srcRaw e).1 = (d.portEnd (d.srcRaw e)).1 := by
    have h1 : (d.srcFin e).1 = (d.tgtFin e).1 := Subtype.ext_iff.mp hC
    simpa [srcRaw, tgtFin, portEndFin, portEndFinOf] using congrArg d.eTri h1
  by_contra hlt
  have hd0 : d.diamondCount e = 0 := by omega
  have hr1 : d.retLen (.inl (d.srcRaw e)) = 1 := by
    have := d.hretLen_pos (.inl (d.srcRaw e)); dsimp only [diamondCount] at hd0; omega
  have hm_eq := d.hportEnd_inl (d.srcRaw e)
  rw [hr1, Function.iterate_one] at hm_eq
  change d.mate (.inl (d.srcRaw e)) = .inl (d.portEnd (d.srcRaw e)) at hm_eq
  have hmem := d.htoV_mem (.inl (d.portEnd (d.srcRaw e)))
  have hnot := d.hextV_not (.inl (d.srcRaw e))
  rw [← d.hmate_toV, hm_eq] at hnot
  change d.toV (.inl (d.portEnd (d.srcRaw e))) ∈ (d.portEnd (d.srcRaw e)).1.1.supp at hmem
  rw [← hC'] at hmem
  exact hnot hmem

lemma hport_unique_edge (p : TriComp G × Fin 3) :
    ∃! e : E(d.H), p = d.srcRaw e ∨ p = d.tgtRaw e := by
  let pFin : Fin d.N × Fin 3 := (d.eTri.symm p.1, p.2)
  let e0 : E(d.H) := ⟨s(pFin, d.portEndFin pFin), ⟨pFin, rfl⟩⟩
  have hp_eq : p = (d.eTri pFin.1, pFin.2) := Prod.ext (d.eTri.apply_symm_apply _).symm rfl
  refine ⟨e0, ?_, ?_⟩
  · have hs := d.hsrc_tgt_eq e0
    change s(pFin, d.portEndFin pFin) = s(d.srcFin e0, d.tgtFin e0) at hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (by rw [hp_eq, h1]; rfl)
    · exact Or.inr (by rw [d.tgtRaw_eq, hp_eq, h1])
  · rintro e (rfl | rfl)
    · have hpFin : pFin = d.srcFin e := Prod.ext (d.eTri.symm_apply_apply _) rfl
      exact Subtype.ext (by rw [d.hsrc_tgt_eq e]; dsimp only [e0]; rw [hpFin]; rfl)
    · have hpFin : pFin = d.tgtFin e := rfl
      exact Subtype.ext (by
        have hs : e.1 = s(d.srcFin e, d.tgtFin e) := d.hsrc_tgt_eq e
        rw [hs, Sym2.eq_swap]; dsimp only [e0]
        rw [hpFin]; dsimp only [tgtFin]; rw [d.portEndFin_invol])

end PortContractData

end Internal

end Papers.arxiv_2610_09565
