module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington, "Counts of Hamiltonian Paths and
Cycles for Complete Multipartite Graphs" (listed as "Enumerating Hamiltonian Paths and Cycles"
in source metadata), arXiv:2610.06644 (2026-10-05), https://arxiv.org/abs/2610.06644. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Words.Smirnov
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Definitions and Structural APIs for Hamiltonian Paths, Cycles, and Smirnov Counting Formulas

This module defines the graph-theoretic objects and combinatorial counting expressions used to
enumerate directed Hamiltonian paths and directed Hamiltonian cycles in finite simple graphs and
complete multipartite graphs, all scoped inside `namespace Papers.arxiv_2610_06644`:

1. **Directed Hamiltonian paths (`DirectedHamiltonianPath`)**:
   directed Hamiltonian walks `Σ (a b : V), {p : G.Walk a b // p.IsHamiltonian}`, equipped with
   a canonical `Fintype` instance built from `SimpleGraph.finsetWalkLength`, the support-chain
   equivalence `directedHamiltonianPathEquivChain`, and graph-isomorphism transfer
   `Iso.directedHamiltonianPathEquiv`.
2. **Directed Hamiltonian cycles (`DirectedHamiltonianCycleOrder`, `DirectedHamiltonianCycle`)**:
   cyclic-order representatives `DirectedHamiltonianCycleOrder G` on `Cycle V` and
   rotation-quotiented closed Hamiltonian walks `DirectedHamiltonianCycle G`, their
   equivalence for `3 ≤ Fintype.card V`, emptiness for `Fintype.card V ≤ 2`, the exact
   `|V|`-to-1 bijection `directedHamiltonianPathAdjEquivCycleOrder` between
   cycle-closing directed Hamiltonian paths and `V × DirectedHamiltonianCycleOrder G`, parity via
   cycle reversal, and graph-isomorphism invariance.
3. **Word counts and closed-form expressions**:
   boundary-distinct colored words (`boundaryDistinctWords`, `tildeE`),
   circular Smirnov words (`circularSmirnovWords`, `tildeSmirnov`), and
   the closed-form expressions `smirnovFormula`, `tildeEFormula`, `tildeEQuadFormula`,
   `tildeSmirnovFormula`, `tildeSmirnovAltFormula`, and `hamiltonianCycleExpandedFormula`.

## Main declarations

- `Papers.arxiv_2610_06644.DirectedHamiltonianPath`,
  `Papers.arxiv_2610_06644.instFintypeDirectedHamiltonianPath`,
  `Papers.arxiv_2610_06644.directedHamiltonianPathEquivChain`,
  `Papers.arxiv_2610_06644.Iso.directedHamiltonianPathEquiv`,
  `Papers.arxiv_2610_06644.card_directedHamiltonianPath_iso`.
- `Papers.arxiv_2610_06644.DirectedHamiltonianCycleOrder`,
  `Papers.arxiv_2610_06644.Walk.hamiltonianCycleRotateSetoid`,
  `Papers.arxiv_2610_06644.DirectedHamiltonianCycle`,
  `Papers.arxiv_2610_06644.directedHamiltonianCycleEquivOrderOfThreeLe`,
  `Papers.arxiv_2610_06644.directedHamiltonianCycle_isEmpty_of_card_le_two`,
  `Papers.arxiv_2610_06644.instFintypeDirectedHamiltonianCycle`,
  `Papers.arxiv_2610_06644.directedHamiltonianPathAdjEquivCycleOrder`,
  `Papers.arxiv_2610_06644.card_directedHamiltonianPathAdj_eq_card_mul_cycleOrder`,
  `Papers.arxiv_2610_06644.even_card_directedHamiltonianCycleOrder`,
  `Papers.arxiv_2610_06644.Iso.directedHamiltonianCycleOrderEquiv`,
  `Papers.arxiv_2610_06644.Iso.directedHamiltonianCycleEquiv`.
- `Papers.arxiv_2610_06644.boundaryDistinctWords`, `Papers.arxiv_2610_06644.tildeE`,
  `Papers.arxiv_2610_06644.circularSmirnovWords`, `Papers.arxiv_2610_06644.tildeSmirnov`,
  `Papers.arxiv_2610_06644.smirnovFormula`, `Papers.arxiv_2610_06644.tildeEFormula`,
  `Papers.arxiv_2610_06644.tildeEQuadFormula`, `Papers.arxiv_2610_06644.tildeSmirnovFormula`,
  `Papers.arxiv_2610_06644.tildeSmirnovAltFormula`,
  `Papers.arxiv_2610_06644.hamiltonianCycleExpandedFormula`.

## Source correspondence

Corresponds to `HPCwithCMG.tex` (`arXiv:2610.06644v1`):
- Section 1 (Eq. (1)): `smirnovFormula`.
- Section 2 (Theorem 1): `DirectedHamiltonianPath`, `directedHamiltonianPathEquivChain`.
- Section 3 (Lemma 1, Theorem 2, Theorem 3, and Remark 3):
  `DirectedHamiltonianCycleOrder`, `DirectedHamiltonianCycle`,
  `directedHamiltonianPathAdjEquivCycleOrder`, `boundaryDistinctWords`, `tildeE`,
  `circularSmirnovWords`, `tildeSmirnov`, `tildeEFormula`, `tildeEQuadFormula`,
  `tildeSmirnovFormula`, `tildeSmirnovAltFormula`, `hamiltonianCycleExpandedFormula`.
-/

@[expose] public section

open scoped Finset Nat
open SimpleGraph Combinatorics

namespace Papers.arxiv_2610_06644

section DirectedHamiltonianPath

/-- A directed Hamiltonian path in a simple graph `G : SimpleGraph V` is a Hamiltonian walk
together with its start and end vertices. -/
abbrev DirectedHamiltonianPath {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  Σ (a b : V), {p : G.Walk a b // p.IsHamiltonian}

/-- Definitional unfolding of `SimpleGraph.DirectedHamiltonianPath`. -/
theorem directedHamiltonianPath_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DirectedHamiltonianPath G = Σ (a b : V), {p : G.Walk a b // p.IsHamiltonian} :=
  rfl

private theorem sigma_walk_ext {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ b₁ a₂ b₂ : V} {p₁ : G.Walk a₁ b₁} {h₁ : p₁.IsHamiltonian}
    {p₂ : G.Walk a₂ b₂} {h₂ : p₂.IsHamiltonian}
    (hsupp : p₁.support = p₂.support) :
    (⟨a₁, b₁, ⟨p₁, h₁⟩⟩ : DirectedHamiltonianPath G) = ⟨a₂, b₂, ⟨p₂, h₂⟩⟩ := by
  have ha : a₁ = a₂ := by
    rw [← Walk.head_support p₁, ← Walk.head_support p₂]
    simp [hsupp]
  have hb : b₁ = b₂ := by
    rw [← Walk.getLast_support p₁, ← Walk.getLast_support p₂]
    simp [hsupp]
  subst ha hb
  congr 2
  exact Subtype.ext (Walk.ext_support hsupp)

/-- Fintype instance on Hamiltonian walks between fixed endpoints, built from
`SimpleGraph.finsetWalkLength (Fintype.card V - 1) a b`. -/
instance instFintypeWalkIsHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    Fintype {p : G.Walk a b // p.IsHamiltonian} :=
  let _ : DecidablePred (fun p : G.Walk a b ↦ p.IsHamiltonian) := fun p ↦
    decidable_of_iff (p.IsPath ∧ ∀ w, w ∈ p.support)
      Walk.isHamiltonian_iff_isPath_and_forall_mem_support.symm
  Fintype.subtype ((G.finsetWalkLength (Fintype.card V - 1) a b).filter (·.IsHamiltonian))
    fun p ↦ by
      simp only [Finset.mem_filter, mem_finsetWalkLength_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.length_eq, h⟩⟩

/-- Fintype instance on `SimpleGraph.DirectedHamiltonianPath G`. -/
instance instFintypeDirectedHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (DirectedHamiltonianPath G) :=
  Sigma.instFintype

/-- Explicit bijection between `SimpleGraph.DirectedHamiltonianPath G` and spanning, duplicate-free
vertex chains in `G`. -/
def directedHamiltonianPathEquivChain {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    DirectedHamiltonianPath G ≃ {l : List V // l.IsChain G.Adj ∧ l.Nodup ∧ ∀ v, v ∈ l} where
  toFun p :=
    ⟨p.2.2.1.support, p.2.2.1.isChain_adj_support, p.2.2.2.isPath.support_nodup,
      p.2.2.2.mem_support⟩
  invFun l :=
    let hne : l.1 ≠ [] :=
      Nonempty.elim ‹Nonempty V› fun v ↦ List.ne_nil_of_mem (l.2.2.2 v)
    let p := Walk.ofSupport l.1 hne l.2.1
    ⟨l.1.head hne, l.1.getLast hne, p, by
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨Walk.IsPath.mk' (by simpa [p] using l.2.2.1), ?_⟩
      have hfin : l.1.toFinset = Finset.univ := by
        ext v
        simp [l.2.2.2 v]
      have hlen : l.1.length = Fintype.card V := by
        rw [← List.toFinset_card_of_nodup l.2.2.1, hfin, Finset.card_univ]
      rw [Walk.length_ofSupport, hlen]⟩
  left_inv p := by
    exact sigma_walk_ext (Walk.support_ofSupport _ _)
  right_inv l := by
    apply Subtype.ext
    exact Walk.support_ofSupport _ _

@[simp]
theorem directedHamiltonianPathEquivChain_apply {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) (p : DirectedHamiltonianPath G) :
    (directedHamiltonianPathEquivChain G p).1 = p.2.2.1.support :=
  rfl

@[simp]
theorem directedHamiltonianPathEquivChain_symm_apply {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V)
    (l : {l : List V // l.IsChain G.Adj ∧ l.Nodup ∧ ∀ v, v ∈ l}) :
    ((directedHamiltonianPathEquivChain G).symm l).2.2.1.support = l.1 :=
  Walk.support_ofSupport _ _

theorem directedHamiltonianPathEquivChain_symm_apply_fst {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V)
    (l : {l : List V // l.IsChain G.Adj ∧ l.Nodup ∧ ∀ v, v ∈ l}) (hne : l.1 ≠ []) :
    ((directedHamiltonianPathEquivChain G).symm l).1 = l.1.head hne :=
  rfl

theorem directedHamiltonianPathEquivChain_symm_apply_snd {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V)
    (l : {l : List V // l.IsChain G.Adj ∧ l.Nodup ∧ ∀ v, v ∈ l}) (hne : l.1 ≠ []) :
    ((directedHamiltonianPathEquivChain G).symm l).2.1 = l.1.getLast hne :=
  rfl

/-- A graph isomorphism `e : G ≃g H` induces an equivalence of directed Hamiltonian paths. -/
def Iso.directedHamiltonianPathEquiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    DirectedHamiltonianPath G ≃ DirectedHamiltonianPath H where
  toFun p := ⟨e p.1, e p.2.1, p.2.2.1.map e.toHom, p.2.2.2.map e.bijective⟩
  invFun q := ⟨e.symm q.1, e.symm q.2.1, q.2.2.1.map e.symm.toHom, q.2.2.2.map e.symm.bijective⟩
  left_inv p := by
    apply sigma_walk_ext
    rw [Walk.support_map, Walk.support_map, List.map_map]
    have hid : (⇑e.symm.toHom ∘ ⇑e.toHom : V → V) = id := funext e.symm_apply_apply
    rw [hid, List.map_id]
  right_inv q := by
    apply sigma_walk_ext
    rw [Walk.support_map, Walk.support_map, List.map_map]
    have hid : (⇑e.toHom ∘ ⇑e.symm.toHom : W → W) = id := funext e.apply_symm_apply
    rw [hid, List.map_id]

@[simp]
theorem Iso.directedHamiltonianPathEquiv_apply_fst {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : DirectedHamiltonianPath G) :
    (Iso.directedHamiltonianPathEquiv e p).1 = e p.1 :=
  rfl

@[simp]
theorem Iso.directedHamiltonianPathEquiv_apply_snd {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : DirectedHamiltonianPath G) :
    (Iso.directedHamiltonianPathEquiv e p).2.1 = e p.2.1 :=
  rfl

@[simp]
theorem Iso.directedHamiltonianPathEquiv_apply_walk {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : DirectedHamiltonianPath G) :
    (Iso.directedHamiltonianPathEquiv e p).2.2.1 = p.2.2.1.map e.toHom :=
  rfl

@[simp]
theorem Iso.directedHamiltonianPathEquiv_symm {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.directedHamiltonianPathEquiv e).symm = Iso.directedHamiltonianPathEquiv e.symm :=
  rfl

/-- Isomorphic finite simple graphs have the same number of directed Hamiltonian paths. -/
theorem card_directedHamiltonianPath_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    Fintype.card (DirectedHamiltonianPath G) = Fintype.card (DirectedHamiltonianPath H) :=
  Fintype.card_congr (Iso.directedHamiltonianPathEquiv e)

end DirectedHamiltonianPath

section DirectedHamiltonianCycle

/-- Cyclic-order model of directed Hamiltonian cycles in `G`: `Cycle V` terms that form an
adjacency chain, have no duplicates, and contain every vertex. -/
def DirectedHamiltonianCycleOrder {V : Type*} (G : SimpleGraph V) : Type _ :=
  {c : Cycle V // c.Chain G.Adj ∧ c.Nodup ∧ ∀ v, v ∈ c}

/-- Definitional unfolding of `SimpleGraph.DirectedHamiltonianCycleOrder`. -/
theorem directedHamiltonianCycleOrder_def {V : Type*} (G : SimpleGraph V) :
    DirectedHamiltonianCycleOrder G = {c : Cycle V // c.Chain G.Adj ∧ c.Nodup ∧ ∀ v, v ∈ c} :=
  rfl

instance instDecidableEqDirectedHamiltonianCycleOrder {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : DecidableEq (DirectedHamiltonianCycleOrder G) :=
  inferInstanceAs <| DecidableEq {c : Cycle V // c.Chain G.Adj ∧ c.Nodup ∧ ∀ v, v ∈ c}

noncomputable instance instFintypeDirectedHamiltonianCycleOrder {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : Fintype (DirectedHamiltonianCycleOrder G) := by
  classical
  exact Fintype.ofEquiv
    {s : {c : Cycle V // c.Nodup} // s.1.Chain G.Adj ∧ ∀ v, v ∈ s.1}
    { toFun := fun ⟨⟨c, hc⟩, h⟩ ↦ ⟨c, h.1, hc, h.2⟩
      invFun := fun ⟨c, h1, h2, h3⟩ ↦ ⟨⟨c, h2⟩, h1, h3⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Rotational equivalence on closed Hamiltonian walks `Σ a : V, {p : G.Walk a a //
p.IsHamiltonianCycle}`, relating two walks whenever the `dropLast` of their vertex supports are
cyclic rotations of one another. -/
def Walk.hamiltonianCycleRotateSetoid {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Setoid (Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle}) where
  r x y := x.2.1.support.dropLast ~r y.2.1.support.dropLast
  iseqv := ⟨fun _ ↦ List.IsRotated.refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem Walk.hamiltonianCycleRotateSetoid_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (x y : Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle}) :
    (Walk.hamiltonianCycleRotateSetoid G).r x y ↔
      x.2.1.support.dropLast ~r y.2.1.support.dropLast :=
  Iff.rfl

/-- A directed Hamiltonian cycle in `G` is an equivalence class of closed Hamiltonian walks up to
cyclic rotation of their basepoint. -/
def DirectedHamiltonianCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  Quotient (Walk.hamiltonianCycleRotateSetoid G)

/-- Definitional unfolding of `SimpleGraph.DirectedHamiltonianCycle`. -/
theorem directedHamiltonianCycle_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DirectedHamiltonianCycle G = Quotient (Walk.hamiltonianCycleRotateSetoid G) :=
  rfl

@[simp]
theorem DirectedHamiltonianCycle.mk_eq_mk_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (x y : Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle}) :
    (Quotient.mk (Walk.hamiltonianCycleRotateSetoid G) x : DirectedHamiltonianCycle G) =
        Quotient.mk (Walk.hamiltonianCycleRotateSetoid G) y ↔
      x.2.1.support.dropLast ~r y.2.1.support.dropLast :=
  Quotient.eq (r := Walk.hamiltonianCycleRotateSetoid G)

instance instDecidableEqDirectedHamiltonianCycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : DecidableEq (DirectedHamiltonianCycle G) := fun c₁ c₂ ↦
  Quotient.recOnSubsingleton₂ c₁ c₂ fun x y ↦
    decidable_of_iff' _ (DirectedHamiltonianCycle.mk_eq_mk_iff G x y)

/-- Graphs on at most `2` vertices have no directed Hamiltonian cycles. -/
theorem directedHamiltonianCycle_isEmpty_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2 : Fintype.card V ≤ 2) : IsEmpty (DirectedHamiltonianCycle G) := by
  refine ⟨fun c ↦ ?_⟩
  induction c using Quotient.ind with | _ x
  rcases x with ⟨a, p, hp⟩
  have hlen3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have hcard : p.length = Fintype.card V := hp.length_eq
  omega

private theorem cycle_list_length_eq_card {V : Type*} [Fintype V]
    {l : List V} (hnodup : l.Nodup) (hmem : ∀ v, v ∈ l) : l.length = Fintype.card V := by
  classical
  have hfin : l.toFinset = Finset.univ := by
    ext v
    simp [hmem v]
  rw [← List.toFinset_card_of_nodup hnodup, hfin, Finset.card_univ]

/-- On graphs with at least `3` vertices, `SimpleGraph.DirectedHamiltonianCycle G` is canonically
equivalent to `SimpleGraph.DirectedHamiltonianCycleOrder G`. -/
def directedHamiltonianCycleEquivOrderOfThreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) :
    DirectedHamiltonianCycle G ≃ DirectedHamiltonianCycleOrder G where
  toFun := Quotient.lift
    (fun x ↦
      have hne : x.2.1.support.dropLast ≠ [] := by
        have hdl : x.2.1.support.dropLast.length = x.2.1.support.length - 1 := List.length_dropLast
        have hsup := x.2.1.length_support
        have hc := x.2.2.length_eq
        rw [← List.length_pos_iff_ne_nil]
        omega
      let l := x.2.1.support.dropLast
      have hhead : l.head hne = x.1 := by
        have hs : l = x.2.1.dropLast.support := (Walk.support_dropLast x.2.2.not_nil).symm
        rw [List.head_eq_iff_head?_eq_some, hs, List.head?_eq_some_head (Walk.support_ne_nil _),
          Walk.head_support]
      ⟨(l : Cycle V), by
        have hcon : l = x.1 :: l.tail := by
          rw [← hhead, List.cons_head_tail hne]
        have hchain_cyc : (l : Cycle V).Chain G.Adj := by
          conv_rhs => rw [hcon]
          rw [Cycle.chain_coe_cons]
          have happ : x.1 :: (l.tail ++ [x.1]) = x.2.1.support := by
            rw [← List.cons_append, ← hcon]
            exact Walk.dropLast_support_concat x.2.1
          rw [happ]
          exact x.2.1.isChain_adj_support
        refine ⟨hchain_cyc, Cycle.nodup_coe_iff.mpr x.2.2.isCycle.nodup_dropLast_support,
          fun v ↦ ?_⟩
        dsimp only [l]
        rw [Cycle.mem_coe_iff, ← Walk.support_dropLast x.2.2.not_nil]
        exact x.2.2.isHamiltonian_dropLast.mem_support v⟩)
    (fun _ _ h ↦ Subtype.ext (Cycle.coe_eq_coe.mpr h))
  invFun c :=
    let rep (l : List V)
        (hl : (l : Cycle V).Chain G.Adj ∧ (l : Cycle V).Nodup ∧ ∀ v, v ∈ (l : Cycle V)) :
        Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle} :=
      have hne : l ≠ [] := by
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        exact List.ne_nil_of_mem (Cycle.mem_coe_iff.mp (hl.2.2 v₀))
      let a := l.head hne
      have ha_tail : l = a :: l.tail := (List.cons_head_tail hne).symm
      have hchain_cyc : Cycle.Chain G.Adj ((a :: l.tail : List V) : Cycle V) := by
        simpa only [← ha_tail] using hl.1
      have hchain_list : (l ++ [a]).IsChain G.Adj := by
        rw [Cycle.chain_coe_cons] at hchain_cyc
        simpa only [← List.cons_append, ← ha_tail] using hchain_cyc
      have hne' : l ++ [a] ≠ [] := by simp
      have hhead : (l ++ [a]).head hne' = a := by rw [List.head_append_of_ne_nil hne]
      have hlast : (l ++ [a]).getLast hne' = a := by simp
      let p : G.Walk a a := (Walk.ofSupport (l ++ [a]) hne' hchain_list).copy hhead hlast
      have hsupp : p.support = l ++ [a] := by
        dsimp only [p]; rw [Walk.support_copy, Walk.support_ofSupport]
      have hdrop : p.support.dropLast = l := by rw [hsupp, List.dropLast_concat]
      have hnodup_l : l.Nodup := Cycle.nodup_coe_iff.mp hl.2.1
      have hmem_l : ∀ v, v ∈ l := fun v ↦ Cycle.mem_coe_iff.mp (hl.2.2 v)
      have hlen_p : p.length = Fintype.card V := by
        have h1 := Walk.length_support p
        have hfin : l.toFinset = Finset.univ := by ext v; simp [hmem_l v]
        have hlen_l : l.length = Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hnodup_l, hfin, Finset.card_univ]
        rw [hsupp, List.length_append, List.length_singleton, hlen_l] at h1
        omega
      have hcyc : p.IsCycle := by
        rw [Walk.isCycle_iff_isPath_dropLast_and_le_length, Walk.isPath_def]
        refine ⟨?_, by omega⟩
        have hnot_nil : ¬p.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
        rw [Walk.support_dropLast hnot_nil, hdrop]
        exact hnodup_l
      ⟨a, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
        ⟨hcyc, fun v ↦ by rw [hsupp]; exact List.mem_append_left _ (hmem_l v)⟩⟩
    Quot.hrecOn (motive := fun s : Cycle V ↦
        s.Chain G.Adj ∧ s.Nodup ∧ (∀ v, v ∈ s) → DirectedHamiltonianCycle G)
      c.1
      (fun l hl ↦ Quotient.mk (Walk.hamiltonianCycleRotateSetoid G) (rep l hl))
      (fun l₁ l₂ h ↦
        Function.hfunext
          (congrArg (fun s : Cycle V ↦ s.Chain G.Adj ∧ s.Nodup ∧ ∀ v, v ∈ s) (Quot.sound h))
          fun h₁ h₂ _ ↦ by
            refine heq_of_eq (Quotient.sound ?_)
            change (rep l₁ h₁).2.1.support.dropLast ~r (rep l₂ h₂).2.1.support.dropLast
            have hd1 : (rep l₁ h₁).2.1.support.dropLast = l₁ := by
              dsimp only [rep]; rw [Walk.support_copy, Walk.support_ofSupport, List.dropLast_concat]
            have hd2 : (rep l₂ h₂).2.1.support.dropLast = l₂ := by
              dsimp only [rep]; rw [Walk.support_copy, Walk.support_ofSupport, List.dropLast_concat]
            rw [hd1, hd2]
            exact h)
      c.2
  left_inv c := by
    rcases Quotient.exists_rep c with ⟨x, rfl⟩
    apply Quotient.sound
    change ((Walk.ofSupport _ _ _).copy _ _).support.dropLast ~r x.2.1.support.dropLast
    rw [Walk.support_copy, Walk.support_ofSupport, List.dropLast_concat]
  right_inv c := by
    rcases c with ⟨c, hc⟩
    rcases Quot.exists_rep c with ⟨l, rfl⟩
    apply Subtype.ext
    change Cycle.ofList ((Walk.ofSupport _ _ _).copy _ _).support.dropLast = Quot.mk _ l
    rw [Walk.support_copy, Walk.support_ofSupport, List.dropLast_concat]
    rfl

@[simp]
theorem directedHamiltonianCycleEquivOrderOfThreeLe_apply_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V)
    (x : Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle}) :
    (directedHamiltonianCycleEquivOrderOfThreeLe G h3
      (Quotient.mk (Walk.hamiltonianCycleRotateSetoid G) x : DirectedHamiltonianCycle G)).1 =
      (x.2.1.support.dropLast : Cycle V) := by
  dsimp [directedHamiltonianCycleEquivOrderOfThreeLe]
  rfl

noncomputable instance instFintypeDirectedHamiltonianCycle {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : Fintype (DirectedHamiltonianCycle G) :=
  if h3 : 3 ≤ Fintype.card V then
    Fintype.ofEquiv (DirectedHamiltonianCycleOrder G)
      (directedHamiltonianCycleEquivOrderOfThreeLe G h3).symm
  else
    have : IsEmpty (DirectedHamiltonianCycle G) :=
      directedHamiltonianCycle_isEmpty_of_card_le_two G (by omega)
    Fintype.ofIsEmpty

/-- On graphs with at least `3` vertices, `DirectedHamiltonianCycle G` and
`DirectedHamiltonianCycleOrder G` have the same cardinality. -/
theorem card_directedHamiltonianCycle_eq_order_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) :
    Fintype.card (DirectedHamiltonianCycle G) =
      Fintype.card (DirectedHamiltonianCycleOrder G) :=
  Fintype.card_congr (directedHamiltonianCycleEquivOrderOfThreeLe G h3)

/-- Graphs on at most `2` vertices have zero directed Hamiltonian cycles. -/
theorem card_directedHamiltonianCycle_eq_zero_of_card_le_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (h2 : Fintype.card V ≤ 2) :
    Fintype.card (DirectedHamiltonianCycle G) = 0 := by
  have := directedHamiltonianCycle_isEmpty_of_card_le_two G h2
  exact Fintype.card_eq_zero

private theorem isRotated_rotate_idxOf_eq {V : Type*} [DecidableEq V] {l₁ l₂ : List V}
    (h : l₁ ~r l₂) (hnodup : l₁.Nodup) {a : V} (ha₁ : a ∈ l₁) :
    l₁.rotate (l₁.idxOf a) = l₂.rotate (l₂.idxOf a) := by
  have ha₂ : a ∈ l₂ := h.mem_iff.mp ha₁
  obtain ⟨n, rfl⟩ := h
  have hpos : 0 < l₁.length := List.length_pos_of_mem ha₁
  let k₁ := l₁.idxOf a % l₁.length
  let k₂ := (n + (l₁.rotate n).idxOf a) % l₁.length
  have hk₁ : k₁ < l₁.length := Nat.mod_lt _ hpos
  have hk₂ : k₂ < l₁.length := Nat.mod_lt _ hpos
  have helem₁ : l₁[k₁]? = some a := by
    rw [← List.head?_rotate hk₁, List.rotate_mod,
      List.head?_rotate (List.idxOf_lt_length_of_mem ha₁), List.getElem?_idxOf ha₁]
  have helem₂ : l₁[k₂]? = some a := by
    have hidx₂ : (l₁.rotate n).idxOf a < (l₁.rotate n).length :=
      List.idxOf_lt_length_of_mem ha₂
    rw [← List.head?_rotate hk₂, List.rotate_mod, ← List.rotate_rotate,
      List.head?_rotate hidx₂, List.getElem?_idxOf ha₂]
  have hval : l₁[k₁] = l₁[k₂] := by
    have h1 := List.getElem?_eq_getElem hk₁
    have h2 := List.getElem?_eq_getElem hk₂
    rw [helem₁] at h1
    rw [helem₂] at h2
    exact Option.some_injective _ (h1.symm.trans h2)
  have hk_eq : k₁ = k₂ := hnodup.getElem_inj_iff.mp hval
  calc
    l₁.rotate (l₁.idxOf a) = l₁.rotate k₁ := (List.rotate_mod _ _).symm
    _ = l₁.rotate k₂ := by rw [hk_eq]
    _ = l₁.rotate (n + (l₁.rotate n).idxOf a) := List.rotate_mod _ _
    _ = (l₁.rotate n).rotate ((l₁.rotate n).idxOf a) := (List.rotate_rotate _ _ _).symm

/-- Exact `|V|`-to-1 bijection between cycle-closing directed Hamiltonian paths and pairs
`(a, c) : V × DirectedHamiltonianCycleOrder G`. -/
def directedHamiltonianPathAdjEquivCycleOrder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1} ≃
      V × DirectedHamiltonianCycleOrder G where
  toFun p :=
    (p.1.1, ⟨(p.1.2.2.1.support : Cycle V), by
      have hne : p.1.2.2.1.support ≠ [] := Walk.support_ne_nil _
      have hchain : (p.1.2.2.1.support : Cycle V).Chain G.Adj := by
        rw [Cycle.chain_ne_nil G.Adj hne]
        refine List.IsChain.cons p.1.2.2.1.isChain_adj_support fun x hx ↦ ?_
        rw [List.head?_eq_some_head hne, Walk.head_support, Option.mem_some_iff] at hx
        rcases p with ⟨⟨a, b, w, hw⟩, hadj⟩
        dsimp only at hx hadj ⊢
        subst x
        rw [Walk.getLast_support]
        exact hadj
      exact ⟨hchain, Cycle.nodup_coe_iff.mpr p.1.2.2.2.isPath.support_nodup,
        fun v ↦ Cycle.mem_coe_iff.mpr (p.1.2.2.2.mem_support v)⟩⟩)
  invFun ac :=
    let rep (a : V) (l : List V)
        (hl : (l : Cycle V).Chain G.Adj ∧ (l : Cycle V).Nodup ∧ ∀ v, v ∈ (l : Cycle V)) :
        {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1} :=
      have ha : a ∈ l := Cycle.mem_coe_iff.mp (hl.2.2 a)
      let l' := l.rotate (l.idxOf a)
      have hne' : l' ≠ [] := by
        dsimp only [l']; rw [ne_eq, List.rotate_eq_nil_iff]; exact List.ne_nil_of_mem ha
      have hhead?_l' : l'.head? = some a := by
        rw [List.head?_rotate (List.idxOf_lt_length_of_mem ha), List.getElem?_idxOf ha]
      have hhead_l' : l'.head hne' = a := by rw [List.head_eq_iff_head?_eq_some, hhead?_l']
      have hcyc' : (l' : Cycle V).Chain G.Adj := by
        have hrot : (l' : Cycle V) = (l : Cycle V) :=
          Cycle.coe_eq_coe.mpr (List.IsRotated.forall _ _)
        rw [hrot]; exact hl.1
      have hisChain_cons : (l'.getLast hne' :: l').IsChain G.Adj :=
        (Cycle.chain_ne_nil G.Adj hne').mp hcyc'
      have hadj_last : G.Adj (l'.getLast hne') a :=
        (List.isChain_cons.mp hisChain_cons).1 a hhead?_l'
      let p := (Walk.ofSupport l' hne' hisChain_cons.of_cons).copy hhead_l' rfl
      have hsupp : p.support = l' := by
        dsimp only [p]; rw [Walk.support_copy, Walk.support_ofSupport]
      have hnodup_l' : l'.Nodup := List.nodup_rotate.mpr (Cycle.nodup_coe_iff.mp hl.2.1)
      have hp_ham : p.IsHamiltonian := by
        rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
        refine ⟨Walk.IsPath.mk' (by rw [hsupp]; exact hnodup_l'), ?_⟩
        have hlen_l : l.length = Fintype.card V :=
          cycle_list_length_eq_card (Cycle.nodup_coe_iff.mp hl.2.1)
            (fun v ↦ Cycle.mem_coe_iff.mp (hl.2.2 v))
        have hlen_p : p.length = l'.length - 1 := by
          have hs := Walk.length_support p; rw [hsupp] at hs; omega
        rw [hlen_p, List.length_rotate, hlen_l]
      ⟨⟨a, l'.getLast hne', p, hp_ham⟩, hadj_last⟩
    Quot.hrecOn (motive := fun s : Cycle V ↦
        s.Chain G.Adj ∧ s.Nodup ∧ (∀ v, v ∈ s) →
          {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1})
      ac.2.1
      (fun l hl ↦ rep ac.1 l hl)
      (fun l₁ l₂ (h : l₁ ~r l₂) ↦
        Function.hfunext
          (congrArg (fun s : Cycle V ↦ s.Chain G.Adj ∧ s.Nodup ∧ ∀ v, v ∈ s) (Quot.sound h))
          fun h₁ h₂ _ ↦ by
            refine heq_of_eq (Subtype.ext (sigma_walk_ext ?_))
            have hs1 : (rep ac.1 l₁ h₁).1.2.2.1.support = l₁.rotate (l₁.idxOf ac.1) := by
              dsimp only [rep]; rw [Walk.support_copy, Walk.support_ofSupport]
            have hs2 : (rep ac.1 l₂ h₂).1.2.2.1.support = l₂.rotate (l₂.idxOf ac.1) := by
              dsimp only [rep]; rw [Walk.support_copy, Walk.support_ofSupport]
            rw [hs1, hs2]
            exact isRotated_rotate_idxOf_eq h (Cycle.nodup_coe_iff.mp h₁.2.1)
              (Cycle.mem_coe_iff.mp (h₁.2.2 ac.1)))
      ac.2.2
  left_inv p := by
    rcases p with ⟨⟨a, b, w, hw⟩, hadj⟩
    refine Subtype.ext (sigma_walk_ext ?_)
    rw [Walk.support_copy, Walk.support_ofSupport]
    have hhead : w.support = a :: w.support.tail := by cases w <;> simp
    conv_lhs => rw [hhead, List.idxOf_cons_self, ← hhead, List.rotate_zero]
  right_inv ac := by
    rcases ac with ⟨a, ⟨c, hc⟩⟩
    rcases Quot.exists_rep c with ⟨l, rfl⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    dsimp only
    rw [Walk.support_copy, Walk.support_ofSupport, Cycle.mk_eq_coe, Cycle.coe_eq_coe]
    exact List.IsRotated.forall _ _

@[simp]
theorem directedHamiltonianPathAdjEquivCycleOrder_apply_fst {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V)
    (p : {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1}) :
    (directedHamiltonianPathAdjEquivCycleOrder G p).1 = p.1.1 := by
  dsimp [directedHamiltonianPathAdjEquivCycleOrder]; rfl

@[simp]
theorem directedHamiltonianPathAdjEquivCycleOrder_apply_snd_val {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V)
    (p : {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1}) :
    (directedHamiltonianPathAdjEquivCycleOrder G p).2.1 = (p.1.2.2.1.support : Cycle V) := by
  dsimp [directedHamiltonianPathAdjEquivCycleOrder]; rfl

/-- The number of cycle-closing directed Hamiltonian paths equals `Fintype.card V` times the
number of directed Hamiltonian cycles (as cyclic orders). -/
theorem card_directedHamiltonianPathAdj_eq_card_mul_cycleOrder {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #{p : DirectedHamiltonianPath G | G.Adj p.2.1 p.1} =
      Fintype.card V * Fintype.card (DirectedHamiltonianCycleOrder G) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (directedHamiltonianPathAdjEquivCycleOrder G),
    Fintype.card_prod]

/-- Subtype-cardinality form of `card_directedHamiltonianPathAdj_eq_card_mul_cycleOrder`. -/
theorem card_subtype_directedHamiltonianPathAdj_eq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card {p : DirectedHamiltonianPath G // G.Adj p.2.1 p.1} =
      Fintype.card V * Fintype.card (DirectedHamiltonianCycleOrder G) := by
  rw [Fintype.card_congr (directedHamiltonianPathAdjEquivCycleOrder G), Fintype.card_prod]

private theorem even_card_of_involutive_ne {α : Type*} [Fintype α]
    (f : α → α) (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) : Even (Fintype.card α) := by
  classical
  have hfin : ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → Even #s := by
    intro s
    induction s using Finset.strongInduction with | H s ih =>
    intro hclosed
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · simp
    · let s' := (s.erase a).erase (f a)
      have hsub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro heq
          have ha' : a ∈ s' := heq.symm ▸ ha
          exact Finset.notMem_erase a s (Finset.mem_of_mem_erase ha')
      have hclosed' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxfa, hx'⟩
        rcases Finset.mem_erase.mp hx' with ⟨hxa, hxs⟩
        refine Finset.mem_erase.mpr ⟨fun hfxfa ↦ hxa (hf.injective hfxfa),
          Finset.mem_erase.mpr ⟨fun hfxa ↦ hxfa (by simpa [hf x] using congrArg f hfxa),
            hclosed x hxs⟩⟩
      have hcard : #s = #s' + 2 := by
        have hfa : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a, hclosed a ha⟩
        rw [Finset.card_erase_of_mem hfa, Finset.card_erase_of_mem ha]
        have h1 : 1 ≤ #s := Finset.one_le_card.mpr ⟨a, ha⟩
        have h2 : 2 ≤ #s := by
          have hpair : ({a, f a} : Finset α) ⊆ s := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ha
            · rw [Finset.mem_singleton.mp hx]; exact hclosed a ha
          simpa [Finset.card_pair (hne a).symm] using Finset.card_le_card hpair
        omega
      obtain ⟨k, hk⟩ := ih s' hsub hclosed'
      exact ⟨k + 1, by omega⟩
  rw [← Finset.card_univ]
  exact hfin Finset.univ fun _ _ ↦ Finset.mem_univ _

private theorem cycle_reverse_chain {V : Type*} {G : SimpleGraph V} {c : Cycle V}
    (hc : c.Chain G.Adj) : c.reverse.Chain G.Adj := by
  induction c using Cycle.induction_on with
  | nil => simp
  | cons a t _ =>
    rw [Cycle.chain_coe_cons] at hc
    rw [Cycle.reverse_coe, List.reverse_cons, ← Cycle.coe_cons_eq_coe_append, Cycle.chain_coe_cons]
    have hrev : a :: (t.reverse ++ [a]) = (a :: (t ++ [a])).reverse := by simp [List.reverse_cons]
    rw [hrev, List.isChain_reverse]
    exact hc.imp fun _ _ h ↦ h.symm

private theorem cycle_reverse_ne_self_of_three_le {V : Type*} [Fintype V]
    (h3 : 3 ≤ Fintype.card V) {c : Cycle V} (hnodup : c.Nodup) (hmem : ∀ v, v ∈ c) :
    c.reverse ≠ c := by
  classical
  intro heq
  induction c using Cycle.induction_on with
  | nil =>
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact Cycle.notMem_nil v₀ (hmem v₀)
  | cons a t _ =>
    let l := a :: t
    have hnd : l.Nodup := Cycle.nodup_coe_iff.mp hnodup
    have hlen : l.length = Fintype.card V :=
      cycle_list_length_eq_card hnd fun v ↦ Cycle.mem_coe_iff.mp (hmem v)
    have h1 : 1 < l.length := by omega
    have h2 : 2 < l.length := by omega
    let x := l[1]
    have hx : x ∈ (l : Cycle V) := Cycle.mem_coe_iff.mpr (List.getElem_mem h1)
    have hnext_rev := Cycle.next_reverse_eq_prev (l : Cycle V) hnodup x hx
    have hnext_eq : ((l : Cycle V).reverse).next (Cycle.nodup_reverse_iff.mpr hnodup) x
        (Cycle.mem_reverse_iff.mpr hx) = (l : Cycle V).next hnodup x hx := by
      have hfn : ∀ (s₁ s₂ : Cycle V) (hs : s₁ = s₂) (hn₁ : s₁.Nodup) (hn₂ : s₂.Nodup)
          (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂), s₁.next hn₁ x hx₁ = s₂.next hn₂ x hx₂ := by
        intro s₁ s₂ hs hn₁ hn₂ hx₁ hx₂; subst hs; rfl
      exact hfn (l : Cycle V).reverse (l : Cycle V) heq _ hnodup _ hx
    rw [hnext_eq] at hnext_rev
    have hnext_l : (l : Cycle V).next hnodup x hx =
        l[(1 + 1) % l.length]'(Nat.mod_lt _ (by omega)) := List.next_getElem l hnd 1 h1
    have hprev_l : (l : Cycle V).prev hnodup x hx =
        l[(1 + (l.length - 1)) % l.length]'(Nat.mod_lt _ (by omega)) := List.prev_getElem l hnd 1 h1
    rw [hnext_l, hprev_l] at hnext_rev
    have hidx := hnd.getElem_inj_iff.mp hnext_rev
    have hmod1 : (1 + 1) % l.length = 2 := Nat.mod_eq_of_lt h2
    have hmod2 : (1 + (l.length - 1)) % l.length = 0 := by
      have hadd : 1 + (l.length - 1) = l.length := by omega
      rw [hadd, Nat.mod_self]
    rw [hmod1, hmod2] at hidx
    omega

/-- On any graph with at least `3` vertices, the number of directed Hamiltonian cycles is even
since reversal is a fixed-point-free involution. -/
theorem even_card_directedHamiltonianCycleOrder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) :
    Even (Fintype.card (DirectedHamiltonianCycleOrder G)) := by
  let rev : DirectedHamiltonianCycleOrder G → DirectedHamiltonianCycleOrder G :=
    fun c ↦ ⟨c.1.reverse, cycle_reverse_chain c.2.1, Cycle.nodup_reverse_iff.mpr c.2.2.1,
      fun v ↦ Cycle.mem_reverse_iff.mpr (c.2.2.2 v)⟩
  refine even_card_of_involutive_ne rev (fun c ↦ Subtype.ext (Cycle.reverse_reverse c.1))
    fun c h ↦ cycle_reverse_ne_self_of_three_le h3 c.2.2.1 c.2.2.2 (congrArg Subtype.val h)

/-- A graph isomorphism `e : G ≃g H` induces an equivalence on cyclic-order directed Hamiltonian
cycles. -/
def Iso.directedHamiltonianCycleOrderEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    DirectedHamiltonianCycleOrder G ≃ DirectedHamiltonianCycleOrder H where
  toFun c := ⟨c.1.map e, by
    rcases c with ⟨c, hc_chain, hc_nodup, hc_mem⟩
    rw [Cycle.chain_map]
    refine ⟨hc_chain.imp fun a b hab ↦ e.map_adj_iff.mpr hab, ?_, fun w ↦ ?_⟩
    · induction c using Cycle.induction_on with
      | nil => simp
      | cons a t _ =>
        rw [Cycle.map_coe, Cycle.nodup_coe_iff, List.nodup_map_iff e.injective]
        exact Cycle.nodup_coe_iff.mp hc_nodup
    · rw [Cycle.mem_map]
      exact ⟨e.symm w, hc_mem (e.symm w), e.apply_symm_apply w⟩⟩
  invFun c := ⟨c.1.map e.symm, by
    rcases c with ⟨c, hc_chain, hc_nodup, hc_mem⟩
    rw [Cycle.chain_map]
    refine ⟨hc_chain.imp fun a b hab ↦ e.symm.map_adj_iff.mpr hab, ?_, fun v ↦ ?_⟩
    · induction c using Cycle.induction_on with
      | nil => simp
      | cons a t _ =>
        rw [Cycle.map_coe, Cycle.nodup_coe_iff, List.nodup_map_iff e.symm.injective]
        exact Cycle.nodup_coe_iff.mp hc_nodup
    · rw [Cycle.mem_map]
      exact ⟨e v, hc_mem (e v), e.symm_apply_apply v⟩⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    apply Subtype.ext
    induction c using Cycle.induction_on with
    | nil => simp
    | cons a t _ =>
      dsimp only
      rw [Cycle.map_coe, Cycle.map_coe, List.map_map]
      have hid : (⇑e.symm ∘ ⇑e : V → V) = id := funext e.symm_apply_apply
      rw [hid, List.map_id]
  right_inv c := by
    rcases c with ⟨c, hc⟩
    apply Subtype.ext
    induction c using Cycle.induction_on with
    | nil => simp
    | cons a t _ =>
      dsimp only
      rw [Cycle.map_coe, Cycle.map_coe, List.map_map]
      have hid : (⇑e ∘ ⇑e.symm : W → W) = id := funext e.apply_symm_apply
      rw [hid, List.map_id]

@[simp]
theorem Iso.directedHamiltonianCycleOrderEquiv_apply_val {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : DirectedHamiltonianCycleOrder G) :
    (Iso.directedHamiltonianCycleOrderEquiv e c).1 = c.1.map e :=
  rfl

@[simp]
theorem Iso.directedHamiltonianCycleOrderEquiv_symm {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.directedHamiltonianCycleOrderEquiv e).symm =
      Iso.directedHamiltonianCycleOrderEquiv e.symm :=
  rfl

/-- Isomorphic finite simple graphs have the same number of directed Hamiltonian cycle orders. -/
theorem card_directedHamiltonianCycleOrder_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Fintype.card (DirectedHamiltonianCycleOrder G) =
      Fintype.card (DirectedHamiltonianCycleOrder H) :=
  Fintype.card_congr (Iso.directedHamiltonianCycleOrderEquiv e)

/-- A graph isomorphism `e : G ≃g H` induces an equivalence on directed Hamiltonian cycles. -/
def Iso.directedHamiltonianCycleEquiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    DirectedHamiltonianCycle G ≃ DirectedHamiltonianCycle H where
  toFun := Quotient.map
    (fun x ↦ ⟨e x.1, x.2.1.map e.toHom, x.2.2.map e.bijective⟩)
    (fun x y h ↦ by
      change (x.2.1.map e.toHom).support.dropLast ~r (y.2.1.map e.toHom).support.dropLast
      simp only [Walk.support_map, ← List.map_dropLast]
      exact h.map e)
  invFun := Quotient.map
    (fun y ↦ ⟨e.symm y.1, y.2.1.map e.symm.toHom, y.2.2.map e.symm.bijective⟩)
    (fun x y h ↦ by
      change (x.2.1.map e.symm.toHom).support.dropLast ~r
        (y.2.1.map e.symm.toHom).support.dropLast
      simp only [Walk.support_map, ← List.map_dropLast]
      exact h.map e.symm)
  left_inv c := by
    induction c using Quotient.ind with | _ x
    apply Quotient.sound
    change ((x.2.1.map e.toHom).map e.symm.toHom).support.dropLast ~r x.2.1.support.dropLast
    simp only [Walk.support_map, List.map_map, ← List.map_dropLast]
    have hid : (⇑e.symm.toHom ∘ ⇑e.toHom : V → V) = id := funext e.symm_apply_apply
    rw [hid, List.map_id]
  right_inv c := by
    induction c using Quotient.ind with | _ y
    apply Quotient.sound
    change ((y.2.1.map e.symm.toHom).map e.toHom).support.dropLast ~r y.2.1.support.dropLast
    simp only [Walk.support_map, List.map_map, ← List.map_dropLast]
    have hid : (⇑e.toHom ∘ ⇑e.symm.toHom : W → W) = id := funext e.apply_symm_apply
    rw [hid, List.map_id]

@[simp]
theorem Iso.directedHamiltonianCycleEquiv_apply_mk {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : Σ a : V, {p : G.Walk a a // p.IsHamiltonianCycle}) :
    Iso.directedHamiltonianCycleEquiv e (Quotient.mk (Walk.hamiltonianCycleRotateSetoid G) x) =
      Quotient.mk (Walk.hamiltonianCycleRotateSetoid H)
        ⟨e x.1, x.2.1.map e.toHom, x.2.2.map e.bijective⟩ :=
  rfl

@[simp]
theorem Iso.directedHamiltonianCycleEquiv_symm {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.directedHamiltonianCycleEquiv e).symm = Iso.directedHamiltonianCycleEquiv e.symm :=
  rfl

/-- Isomorphic finite simple graphs have the same number of directed Hamiltonian cycles. -/
theorem card_directedHamiltonianCycle_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Fintype.card (DirectedHamiltonianCycle G) = Fintype.card (DirectedHamiltonianCycle H) :=
  Fintype.card_congr (Iso.directedHamiltonianCycleEquiv e)

end DirectedHamiltonianCycle

section CountingSetsAndFormulas

/-- Colored words with Parikh vector `n` whose first and last letters differ (or at least one
boundary option differs). -/
def boundaryDistinctWords {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : Finset (List ι) :=
  (List.coloredWords n).filter fun l ↦ l.head? ≠ l.getLast?

/-- Definitional unfolding of `Combinatorics.boundaryDistinctWords`. -/
theorem boundaryDistinctWords_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    boundaryDistinctWords n = (List.coloredWords n).filter fun l ↦ l.head? ≠ l.getLast? :=
  rfl

@[simp, grind =]
theorem mem_boundaryDistinctWords_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (l : List ι) :
    l ∈ boundaryDistinctWords n ↔ (∀ i, l.count i = n i) ∧ l.head? ≠ l.getLast? := by
  simp [boundaryDistinctWords]

/-- Count $\tilde E_n$ of colored words with Parikh vector `n` having distinct first and last
letters. -/
def tildeE {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℕ :=
  #(boundaryDistinctWords n)

/-- Definitional unfolding of `Combinatorics.tildeE`. -/
theorem tildeE_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    tildeE n = #(boundaryDistinctWords n) :=
  rfl

/-- Circular Smirnov words with Parikh vector `n`: Smirnov words whose first and last letters
differ. -/
def circularSmirnovWords {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : Finset (List ι) :=
  (List.smirnovWords n).filter fun l ↦ l.head? ≠ l.getLast?

/-- Definitional unfolding of `Combinatorics.circularSmirnovWords`. -/
theorem circularSmirnovWords_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    circularSmirnovWords n = (List.smirnovWords n).filter fun l ↦ l.head? ≠ l.getLast? :=
  rfl

@[simp, grind =]
theorem mem_circularSmirnovWords_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (l : List ι) :
    l ∈ circularSmirnovWords n ↔
      (∀ i, l.count i = n i) ∧ l.IsChain (· ≠ ·) ∧ l.head? ≠ l.getLast? := by
  simp [circularSmirnovWords, and_assoc]

/-- Count $\tilde e_n$ of circular Smirnov words with Parikh vector `n`. -/
def tildeSmirnov {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℕ :=
  #(circularSmirnovWords n)

/-- Definitional unfolding of `Combinatorics.tildeSmirnov`. -/
theorem tildeSmirnov_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    tildeSmirnov n = #(circularSmirnovWords n) :=
  rfl

/-- Alternating-sign multinomial formula for the number of Smirnov words with Parikh vector `n`. -/
def smirnovFormula {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℤ :=
  ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
    (-1) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
      (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℤ)

/-- Definitional unfolding of `Combinatorics.smirnovFormula`. -/
theorem smirnovFormula_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    smirnovFormula n =
      ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
        (-1) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
          (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℤ) :=
  rfl

/-- The number of Smirnov words with positive Parikh vector `n` equals
`Combinatorics.smirnovFormula n`. -/
theorem card_smirnovWords_eq_smirnovFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (#(List.smirnovWords n) : ℤ) = smirnovFormula n :=
  List.card_smirnovWords_eq hn

/-- Closed-form rational expression for $\tilde E_n$ when `2 ≤ ∑ i, n i`. -/
def tildeEFormula {ι : Type*} [Fintype ι] (n : ι → ℕ) : ℚ :=
  (Nat.multinomial Finset.univ n : ℚ) *
    (1 - (∑ i, (n i : ℚ) * ((n i : ℚ) - 1)) / ((∑ i, (n i : ℚ)) * ((∑ i, (n i : ℚ)) - 1)))

/-- Definitional unfolding of `Combinatorics.tildeEFormula`. -/
theorem tildeEFormula_def {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    tildeEFormula n =
      (Nat.multinomial Finset.univ n : ℚ) *
        (1 - (∑ i, (n i : ℚ) * ((n i : ℚ) - 1)) /
          ((∑ i, (n i : ℚ)) * ((∑ i, (n i : ℚ)) - 1))) :=
  rfl

/-- Equivalent quadratic rational expression for $\tilde E_n$ when `2 ≤ ∑ i, n i`. -/
def tildeEQuadFormula {ι : Type*} [Fintype ι] (n : ι → ℕ) : ℚ :=
  (Nat.multinomial Finset.univ n : ℚ) *
    (((∑ i, (n i : ℚ)) ^ 2 - ∑ i, (n i : ℚ) ^ 2) / ((∑ i, (n i : ℚ)) ^ 2 - ∑ i, (n i : ℚ)))

/-- Definitional unfolding of `Combinatorics.tildeEQuadFormula`. -/
theorem tildeEQuadFormula_def {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    tildeEQuadFormula n =
      (Nat.multinomial Finset.univ n : ℚ) *
        (((∑ i, (n i : ℚ)) ^ 2 - ∑ i, (n i : ℚ) ^ 2) /
          ((∑ i, (n i : ℚ)) ^ 2 - ∑ i, (n i : ℚ))) :=
  rfl

/-- Alternating-sign rational formula for $\tilde e_n$ in terms of `Combinatorics.tildeEFormula`
for `2 ≤ Fintype.card ι` and `1 ≤ n i`. -/
def tildeSmirnovFormula {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℚ :=
  ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
    (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℚ)) *
      tildeEFormula (fun i ↦ n i - k i)

/-- Definitional unfolding of `Combinatorics.tildeSmirnovFormula`. -/
theorem tildeSmirnovFormula_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    tildeSmirnovFormula n =
      ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
        (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℚ)) *
          tildeEFormula (fun i ↦ n i - k i) :=
  rfl

/-- Integer alternating-sign binomial inversion formula for $\tilde e_n$ in terms of
`Combinatorics.tildeE`. -/
def tildeSmirnovAltFormula {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℤ :=
  ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
    (-1 : ℤ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
      (tildeE (fun i ↦ n i - k i) : ℤ)

/-- Definitional unfolding of `Combinatorics.tildeSmirnovAltFormula`. -/
theorem tildeSmirnovAltFormula_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    tildeSmirnovAltFormula n =
      ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
        (-1 : ℤ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℤ)) *
          (tildeE (fun i ↦ n i - k i) : ℤ) :=
  rfl

/-- Expanded closed-form rational expression for the number of directed Hamiltonian cycles in a
complete multipartite graph with part sizes `n`, valid for `2 ≤ Fintype.card ι` and positive
part sizes `1 ≤ n i`. -/
def hamiltonianCycleExpandedFormula {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : ℚ :=
  ((∏ i, ((n i)! : ℚ)) / (∑ i, (n i : ℚ))) *
    ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
      (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℚ)) *
        (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℚ) *
        (1 - (∑ i, ((n i : ℚ) - (k i : ℚ)) * ((n i : ℚ) - (k i : ℚ) - 1)) /
          (((∑ i, (n i : ℚ)) - ∑ i, (k i : ℚ)) * ((∑ i, (n i : ℚ)) - 1 - ∑ i, (k i : ℚ))))

/-- Definitional unfolding of `Combinatorics.hamiltonianCycleExpandedFormula`. -/
theorem hamiltonianCycleExpandedFormula_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) :
    hamiltonianCycleExpandedFormula n =
      ((∏ i, ((n i)! : ℚ)) / (∑ i, (n i : ℚ))) *
        ∑ k ∈ piIcc (fun _ ↦ 0) (fun i ↦ n i - 1),
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((n i - 1).choose (k i) : ℚ)) *
            (Nat.multinomial Finset.univ (fun i ↦ n i - k i) : ℚ) *
            (1 - (∑ i, ((n i : ℚ) - (k i : ℚ)) * ((n i : ℚ) - (k i : ℚ) - 1)) /
              (((∑ i, (n i : ℚ)) - ∑ i, (k i : ℚ)) *
                ((∑ i, (n i : ℚ)) - 1 - ∑ i, (k i : ℚ)))) :=
  rfl

end CountingSetsAndFormulas

end Papers.arxiv_2610_06644
