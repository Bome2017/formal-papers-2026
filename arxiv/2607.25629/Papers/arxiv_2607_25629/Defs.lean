module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.ENat.Lattice

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Fintype.Card

/-!
# Edge-Girth Sequences: Definitions and Distance Properties

This module formalizes Section `sec:notation` of *On the Realizability of Edge-Girth Sequences*
(`arXiv:2607.25629`): edge-girth `edgeGirth G e`, edge-girth sequences `edgeGirthSeq G` as multisets
over `ℕ∞`, admissible values and realizability (`Realizable`, `FiniteRealizable`), maximum
diameter `maxDiam`, and the fundamental distance/overlap properties (`lem:closed-walk`,
`prop:realizing_shortest`, `prop:overlap`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.edgeGirth`: minimum length of a cycle containing an edge `e`, or `⊤`.
* `Papers.arxiv_2607_25629.edgeGirthSeq`: multiset of edge-girth values over all edges of a
  finite graph.
* `Papers.arxiv_2607_25629.Realizable`, `Papers.arxiv_2607_25629.FiniteRealizable`:
  realizability of an edge-girth sequence by a finite connected simple graph.
* `Papers.arxiv_2607_25629.maxDiam`: maximum diameter among connected realizations of a sequence.
* `Papers.arxiv_2607_25629.edgeGirth_eq_one_add_edist_deleteEdges`,
  `Papers.arxiv_2607_25629.edgeGirth_le_length_of_closed_walk`: edge-girth via edge deletion and
  closed walks (`lem:closed-walk`).
* `Papers.arxiv_2607_25629.dist_deleteEdges_eq_of_edgeGirth_eq`,
  `Papers.arxiv_2607_25629.dist_getVert_eq_of_realizing_cycle`,
  `Papers.arxiv_2607_25629.exists_dist_eq_of_realizing_cycle`: shortest-path properties along a
  realizing cycle (`prop:realizing_shortest`).
* `Papers.arxiv_2607_25629.card_inter_edges_le_half_of_realizing`: edge-overlap bound between
  two `g`-cycles (`prop:overlap`).

## Source correspondence

Corresponds to `main.tex` Section 2 (`sec:notation`):
`def:edge-girth`, `def:edge-girth-seq`, `def:seq-C`, `def:realizable`, `def:uplus`,
`def:realizing-cycle`, `def:diam`, `rem:diam-welldefined`, `lem:closed-walk`,
`prop:realizing_shortest`, and `prop:overlap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Edge-girth and edge-girth sequences -/

section EdgeGirthDef

variable {V W : Type*} {G H : SimpleGraph V}

/-- The *edge-girth* of an edge `e` in a simple graph `G` is the minimum length of a cycle of `G`
containing `e`, or `⊤` (`∞`) if no such cycle exists (`def:edge-girth`). -/
noncomputable def edgeGirth (G : SimpleGraph V) (e : Sym2 V) : ℕ∞ :=
  ⨅ (u : V) (w : G.Walk u u) (_ : w.IsCycle) (_ : e ∈ w.edges), (w.length : ℕ∞)

lemma edgeGirth_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeGirth G e =
      ⨅ (u : V) (w : G.Walk u u) (_ : w.IsCycle) (_ : e ∈ w.edges), (w.length : ℕ∞) :=
  rfl

@[simp]
lemma le_edgeGirth_iff {e : Sym2 V} {n : ℕ∞} :
    n ≤ edgeGirth G e ↔ ∀ (u : V) (w : G.Walk u u), w.IsCycle → e ∈ w.edges → n ≤ w.length := by
  simp [edgeGirth]

/-- Any cycle containing `e` has length at least `edgeGirth G e`. -/
lemma edgeGirth_le_length {u : V} {w : G.Walk u u} (hw : w.IsCycle) {e : Sym2 V}
    (he : e ∈ w.edges) : edgeGirth G e ≤ w.length :=
  le_edgeGirth_iff.mp le_rfl u w hw he

/-- Every edge-girth value is at least `3` (possibly `⊤`). -/
lemma three_le_edgeGirth (G : SimpleGraph V) (e : Sym2 V) : (3 : ℕ∞) ≤ edgeGirth G e := by
  rw [le_edgeGirth_iff]
  intro u w hw _
  exact Nat.cast_le.2 hw.three_le_length

/-- `edgeGirth G e = ⊤` if and only if no cycle of `G` contains `e`. -/
@[simp]
lemma edgeGirth_eq_top_iff {e : Sym2 V} :
    edgeGirth G e = ⊤ ↔ ∀ (u : V) (w : G.Walk u u), w.IsCycle → e ∉ w.edges := by
  simp [edgeGirth]

/-- If `edgeGirth G e ≠ ⊤`, there exists a realizing cycle of length `edgeGirth G e`
containing `e`. -/
lemma exists_isCycle_edgeGirth_eq {e : Sym2 V} (hne : edgeGirth G e ≠ ⊤) :
    ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ e ∈ w.edges ∧ (w.length : ℕ∞) = edgeGirth G e := by
  have hne' : Nonempty (Σ u : V, {w : G.Walk u u // w.IsCycle ∧ e ∈ w.edges}) := by
    by_contra hemp
    apply hne
    rw [edgeGirth_eq_top_iff]
    intro u w hw he
    exact hemp ⟨⟨u, w, hw, he⟩⟩
  have hval : (⨅ p : Σ u : V, {w : G.Walk u u // w.IsCycle ∧ e ∈ w.edges},
      (p.2.1.length : ℕ∞)) = edgeGirth G e := by
    rw [edgeGirth, iInf_sigma]
    refine iInf_congr fun u => ?_
    rw [iInf_subtype]
    refine iInf_congr fun w => ?_
    simp only [iInf_and]
  have hmem := ciInf_mem (fun p : Σ u : V, {w : G.Walk u u // w.IsCycle ∧ e ∈ w.edges} =>
    (p.2.1.length : ℕ∞))
  rw [hval] at hmem
  obtain ⟨⟨u, w, hw, he⟩, hlen⟩ := hmem
  exact ⟨u, w, hw, he, hlen⟩

/-- In a cycle `w : G.Walk u u` containing an edge `s(u, v)` with `u ≠ v`, either the first
vertex after `u` is `v` or the penultimate vertex is `v`. -/
private lemma cycle_getVert_one_or_last_eq {u v : V} {w : G.Walk u u}
    (hw : w.IsCycle) (he : s(u, v) ∈ w.edges) (huv_ne : u ≠ v) :
    w.getVert 1 = v ∨ w.getVert (w.length - 1) = v := by
  have hlen3 := hw.three_le_length
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 he
  have hi_lt : i < w.length := by simpa using hi
  have hget : w.edges[i]'hi = s(w.getVert i, w.getVert (i + 1)) := by
    simp [Walk.getElem_edges]
  rw [hget] at hei
  have hu_eq : u = w.getVert i ∨ u = w.getVert (i + 1) := by
    have hmem : u ∈ s(w.getVert i, w.getVert (i + 1)) := by
      rw [hei]; exact Sym2.mem_mk_left u v
    simpa [Sym2.mem_iff] using hmem
  rcases hu_eq with hu_i | hu_i1
  · have hi0 : i = 0 := by
      rcases (hw.getVert_endpoint_iff (by omega : i ≤ w.length)).mp hu_i.symm with
        rfl | hlen_eq
      · rfl
      · omega
    subst hi0
    rw [Walk.getVert_zero] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hv1⟩ | ⟨_, hvu'⟩
    · exact .inl hv1.symm
    · exact absurd hvu'.symm huv_ne
  · have hi1 : i + 1 = w.length := by
      rcases (hw.getVert_endpoint_iff (by omega : i + 1 ≤ w.length)).mp hu_i1.symm with
        h0 | hlen_eq
      · omega
      · exact hlen_eq
    have : i = w.length - 1 := by omega
    subst this
    rw [hi1, Walk.getVert_length] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hvu⟩ | ⟨_, hv1⟩
    · exact absurd hvu.symm huv_ne
    · exact .inr hv1.symm

/-- If `edgeGirth G s(u, v) ≠ ⊤`, there is a realizing cycle starting at `u` whose first step is
to `v` (`def:realizing-cycle`, `prop:realizing_shortest`). -/
lemma exists_isCycle_edgeGirth_eq_start_adj {u v : V} (hne : edgeGirth G s(u, v) ≠ ⊤) :
    ∃ (w : G.Walk u u), w.IsCycle ∧ s(u, v) ∈ w.edges ∧ (w.length : ℕ∞) = edgeGirth G s(u, v) ∧
      w.getVert 1 = v := by
  classical
  obtain ⟨u₀, w₀, hw₀, he₀, hlen₀⟩ := exists_isCycle_edgeGirth_eq hne
  have hu : u ∈ w₀.support := w₀.fst_mem_support_of_mem_edges he₀
  let w₁ := w₀.rotate u hu
  have hw₁ : w₁.IsCycle := hw₀.rotate hu
  have he₁ : s(u, v) ∈ w₁.edges := (w₀.rotate_edges u hu).mem_iff.mpr he₀
  have hlen₁ : (w₁.length : ℕ∞) = edgeGirth G s(u, v) := by
    rw [w₀.length_rotate u hu, hlen₀]
  have huv : G.Adj u v := w₁.adj_of_mem_edges he₁
  rcases cycle_getVert_one_or_last_eq hw₁ he₁ huv.ne with h1 | hlast
  · exact ⟨w₁, hw₁, he₁, hlen₁, h1⟩
  · refine ⟨w₁.reverse, hw₁.reverse, by simpa using he₁, by simpa using hlen₁, ?_⟩
    rw [Walk.getVert_reverse, hlast]

/-- Edge-girth is antitone with respect to graph inclusion. -/
lemma edgeGirth_anti (h : G ≤ H) (e : Sym2 V) : edgeGirth H e ≤ edgeGirth G e := by
  rw [le_edgeGirth_iff]
  intro u w hw he
  have hle : edgeGirth H e ≤ (w.mapLe h).length :=
    edgeGirth_le_length (hw.mapLe h) (by simpa [Walk.edges_mapLe_eq_edges] using he)
  simpa using hle

/-- Edge-girth is invariant under graph isomorphism. -/
@[simp]
lemma Iso.edgeGirth_eq {G : SimpleGraph V} {H' : SimpleGraph W} (φ : G ≃g H') (e : Sym2 V) :
    edgeGirth H' (Sym2.map φ e) = edgeGirth G e := by
  refine le_antisymm ?_ ?_
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have hmap : (w.map φ.toHom).IsCycle := hw.map φ.injective
    have he' : Sym2.map φ e ∈ (w.map φ.toHom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem he
    simpa using edgeGirth_le_length hmap he'
  · rw [le_edgeGirth_iff]
    intro u' w' hw' he'
    have hmap : (w'.map φ.symm.toHom).IsCycle := hw'.map φ.symm.injective
    have he : e ∈ (w'.map φ.symm.toHom).edges := by
      rw [Walk.edges_map]
      have hinv : Sym2.map φ.symm (Sym2.map φ e) = e := by
        induction e using Sym2.ind with
        | _ a b => simp
      rw [← hinv]
      exact List.mem_map_of_mem he'
    simpa using edgeGirth_le_length hmap he

/-- The *edge-girth sequence* of a finite simple graph `G`, represented as the multiset of
edge-girth values `(edgeGirth G e)_{e ∈ E(G)}` (`def:edge-girth-seq`). -/
noncomputable def edgeGirthSeq [Fintype V] (G : SimpleGraph V) : Multiset ℕ∞ := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  exact G.edgeFinset.val.map (edgeGirth G)

lemma edgeGirthSeq_eq_map [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeGirthSeq G = G.edgeFinset.val.map (edgeGirth G) := by
  classical
  rw [edgeGirthSeq]
  congr 2
  ext e
  simp

@[simp]
lemma card_edgeGirthSeq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (edgeGirthSeq G).card = G.edgeFinset.card := by
  rw [edgeGirthSeq_eq_map G, Multiset.card_map, Finset.card_def]

@[simp]
lemma edgeGirthSeq_bot [Fintype V] : edgeGirthSeq (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [edgeGirthSeq_eq_map (⊥ : SimpleGraph V)]
  simp

lemma edgeGirthSeq_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    edgeGirthSeq G = 0 ↔ G = ⊥ := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [← Multiset.card_eq_zero, card_edgeGirthSeq G, Finset.card_eq_zero,
    SimpleGraph.edgeFinset_eq_empty]

/-- Edge-girth sequences are invariant under graph isomorphism. -/
lemma Iso.edgeGirthSeq_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H' : SimpleGraph W}
    (φ : G ≃g H') : edgeGirthSeq G = edgeGirthSeq H' := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Fintype H'.edgeSet := Fintype.ofFinite _
  rw [edgeGirthSeq_eq_map G, edgeGirthSeq_eq_map H']
  have himg : G.edgeFinset.map φ.toEquiv.toEmbedding.sym2Map = H'.edgeFinset := by
    ext e
    simp only [Finset.mem_map, Function.Embedding.sym2Map_apply, mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.mpr he'
    · intro he
      refine ⟨Sym2.map φ.symm e, ?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact φ.symm.map_rel_iff.mpr he
      · induction e using Sym2.ind with
        | _ a b => simp
  rw [← himg, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  exact (Iso.edgeGirth_eq φ e).symm

end EdgeGirthDef

/-! ### 2. Admissible sequences, realizability, and maximum diameter -/

section Realizability

/-- Admissible edge-girth value: `g ∈ {3, 4, 5, ...} ∪ {∞}` (`def:edge-girth`). -/
def IsAdmissible (g : ℕ∞) : Prop := (3 : ℕ∞) ≤ g

/-- Finite admissible edge-girth value: `g ∈ {3, 4, 5, ...}` (`def:edge-girth`). -/
def IsFiniteAdmissible (g : ℕ∞) : Prop := (3 : ℕ∞) ≤ g ∧ g < ⊤

/-- A finite multiset over `ℕ∞` belongs to `Seq(𝒞)` iff every element is at least `3`
(`def:seq-C`). -/
def IsAdmissibleSeq (S : Multiset ℕ∞) : Prop := ∀ g ∈ S, IsAdmissible g

/-- A finite multiset over `ℕ∞` belongs to `Seq(𝒞*)` iff every element is finite and at least `3`
(`def:seq-C`, `def:realizable`). -/
def IsFiniteAdmissibleSeq (S : Multiset ℕ∞) : Prop := ∀ g ∈ S, IsFiniteAdmissible g

lemma IsFiniteAdmissibleSeq.isAdmissibleSeq {S : Multiset ℕ∞} (h : IsFiniteAdmissibleSeq S) :
    IsAdmissibleSeq S := fun g hg => (h g hg).1

lemma IsFiniteAdmissibleSeq.lt_top {S : Multiset ℕ∞} (h : IsFiniteAdmissibleSeq S)
    {g : ℕ∞} (hg : g ∈ S) : g < ⊤ := (h g hg).2

lemma isAdmissibleSeq_add {S₁ S₂ : Multiset ℕ∞} :
    IsAdmissibleSeq (S₁ + S₂) ↔ IsAdmissibleSeq S₁ ∧ IsAdmissibleSeq S₂ := by
  simp [IsAdmissibleSeq, or_imp, forall_and]

lemma isFiniteAdmissibleSeq_add {S₁ S₂ : Multiset ℕ∞} :
    IsFiniteAdmissibleSeq (S₁ + S₂) ↔ IsFiniteAdmissibleSeq S₁ ∧ IsFiniteAdmissibleSeq S₂ := by
  simp [IsFiniteAdmissibleSeq, or_imp, forall_and]

@[simp]
lemma isFiniteAdmissibleSeq_zero : IsFiniteAdmissibleSeq 0 := by
  simp [IsFiniteAdmissibleSeq]

@[simp]
lemma isAdmissibleSeq_zero : IsAdmissibleSeq 0 := by
  simp [IsAdmissibleSeq]

lemma isAdmissibleSeq_edgeGirthSeq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsAdmissibleSeq (edgeGirthSeq G) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  intro g hg
  rw [edgeGirthSeq_eq_map G, Multiset.mem_map] at hg
  obtain ⟨e, _, rfl⟩ := hg
  exact three_le_edgeGirth G e

/-- Maximum value `max(S)` of a sequence `S : Multiset ℕ∞`, returning `0` on the empty sequence
(`def:seq-C`). Always use with `S ≠ 0` to match the paper's `max(S)`. -/
noncomputable def maxSeq (S : Multiset ℕ∞) : ℕ∞ := S.fold max 0

@[simp] lemma maxSeq_zero : maxSeq 0 = 0 := by simp [maxSeq]

@[simp] lemma maxSeq_cons (a : ℕ∞) (S : Multiset ℕ∞) :
    maxSeq (a ::ₘ S) = max a (maxSeq S) := Multiset.fold_cons_left max 0 a S

lemma le_maxSeq {a : ℕ∞} {S : Multiset ℕ∞} (ha : a ∈ S) : a ≤ maxSeq S := by
  induction S using Multiset.induction_on with
  | empty => simp at ha
  | cons b S ih =>
    rw [maxSeq_cons]
    rcases Multiset.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

lemma maxSeq_le_iff {S : Multiset ℕ∞} {b : ℕ∞} :
    maxSeq S ≤ b ↔ ∀ a ∈ S, a ≤ b := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [maxSeq_cons, max_le_iff, ih]
    simp only [Multiset.mem_cons, forall_eq_or_imp]

lemma maxSeq_mem {S : Multiset ℕ∞} (hS : S ≠ 0) : maxSeq S ∈ S := by
  induction S using Multiset.induction_on with
  | empty => exact absurd rfl hS
  | cons a S ih =>
    rw [maxSeq_cons]
    by_cases hS0 : S = 0
    · subst hS0; simp
    · rcases le_total a (maxSeq S) with hle | hle
      · rw [max_eq_right hle]
        exact Multiset.mem_cons_of_mem (ih hS0)
      · rw [max_eq_left hle]
        exact Multiset.mem_cons_self a S

lemma maxSeq_add (S₁ S₂ : Multiset ℕ∞) :
    maxSeq (S₁ + S₂) = max (maxSeq S₁) (maxSeq S₂) := by
  refine le_antisymm ?_ ?_
  · rw [maxSeq_le_iff]
    intro a ha
    rcases Multiset.mem_add.1 ha with ha₁ | ha₂
    · exact (le_maxSeq ha₁).trans (le_max_left _ _)
    · exact (le_maxSeq ha₂).trans (le_max_right _ _)
  · rw [max_le_iff]
    constructor <;> rw [maxSeq_le_iff] <;> intro a ha
    · exact le_maxSeq (Multiset.mem_add.2 (.inl ha))
    · exact le_maxSeq (Multiset.mem_add.2 (.inr ha))

lemma maxSeq_replicate {m : ℕ} (hm : 0 < m) (g : ℕ∞) :
    maxSeq (Multiset.replicate m g) = g := by
  refine le_antisymm ?_ ?_
  · rw [maxSeq_le_iff]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    exact ha.2.le
  · apply le_maxSeq
    rw [Multiset.mem_replicate]
    exact ⟨hm.ne', rfl⟩

lemma maxSeq_lt_top_of_finite {S : Multiset ℕ∞} (hS : IsFiniteAdmissibleSeq S) :
    maxSeq S < ⊤ := by
  by_cases h0 : S = 0
  · subst h0; simp
  · exact hS.lt_top (maxSeq_mem h0)

lemma three_le_maxSeq {S : Multiset ℕ∞} (hS : IsAdmissibleSeq S) (hS_ne : S ≠ 0) :
    (3 : ℕ∞) ≤ maxSeq S :=
  hS _ (maxSeq_mem hS_ne)

/-- A sequence `S : Multiset ℕ∞` is *realizable* (`S ∈ 𝒮`) if there exists a finite simple
connected graph `G` with `edgeGirthSeq G = S` (`def:realizable`). -/
def Realizable (S : Multiset ℕ∞) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ edgeGirthSeq G = S

/-- A sequence `S : Multiset ℕ∞` is *finitely realizable* (`S ∈ 𝒮*`) if it is realizable and all
its entries are finite admissible values (`def:realizable`). -/
def FiniteRealizable (S : Multiset ℕ∞) : Prop :=
  Realizable S ∧ IsFiniteAdmissibleSeq S

lemma Realizable.isAdmissibleSeq {S : Multiset ℕ∞} (h : Realizable S) : IsAdmissibleSeq S := by
  obtain ⟨_, G, _, rfl⟩ := h
  exact isAdmissibleSeq_edgeGirthSeq G

lemma FiniteRealizable.realizable {S : Multiset ℕ∞} (h : FiniteRealizable S) : Realizable S :=
  h.1

lemma FiniteRealizable.isFiniteAdmissibleSeq {S : Multiset ℕ∞} (h : FiniteRealizable S) :
    IsFiniteAdmissibleSeq S := h.2

/-- Any finite connected simple graph on an arbitrary vertex type witnesses realizability of its
edge-girth sequence. -/
lemma realizable_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : Realizable (edgeGirthSeq G) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (SimpleGraph.map e.toEmbedding G).Adj (e a) (e b) ↔ G.Adj a b
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', h, ha, hb⟩
          have ha' : a' = a := e.injective ha
          have hb' : b' = b := e.injective hb
          rwa [← ha', ← hb']
        · exact fun h => ⟨a, b, h, rfl, rfl⟩ }
  exact ⟨n, G', (Iso.connected_iff φ).mp hconn, (Iso.edgeGirthSeq_eq φ).symm⟩

universe u in
/-- Equivalence between `Realizable S` and existence over arbitrary `Fintype` vertex types. -/
lemma realizable_iff_exists_fintype {S : Multiset ℕ∞} :
    Realizable S ↔ ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ edgeGirthSeq G = S := by
  constructor
  · rintro ⟨n, G, hconn, rfl⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
    let φ : G' ≃g G :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := Iff.rfl }
    exact ⟨ULift.{u} (Fin n), inferInstance, G', (Iso.connected_iff φ).mpr hconn,
      Iso.edgeGirthSeq_eq φ⟩
  · rintro ⟨V, _, G, hconn, rfl⟩
    exact realizable_of_connected hconn

/-- The empty sequence is finitely realizable, realized by the single-vertex graph `Fin 1`. -/
lemma empty_finiteRealizable : FiniteRealizable 0 := by
  refine ⟨⟨1, ⊥, ?_, edgeGirthSeq_bot⟩, isFiniteAdmissibleSeq_zero⟩
  exact Connected.of_subsingleton

/-- In any connected finite simple graph, the distance between any two vertices is at most the
number of edges (`rem:diam-welldefined`). -/
lemma dist_le_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) (u v : V) : G.dist u v ≤ G.edgeFinset.card := by
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  rw [← hlen]
  exact hp.isTrail.length_le_card_edgeFinset

/-- In any connected finite simple graph, `G.diam ≤ G.edgeFinset.card` (`rem:diam-welldefined`). -/
lemma diam_le_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) : G.diam ≤ G.edgeFinset.card := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  exact dist_le_card_edgeFinset hconn u v

/-- The *maximum diameter* `d*_S` of a realizable sequence `S` (`def:diam`).
Returns `0` if `S` is not realizable; all results using `maxDiam S` assume `Realizable S`. -/
noncomputable def maxDiam (S : Multiset ℕ∞) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected ∧ edgeGirthSeq G = S ∧ G.diam = d}

lemma diam_le_maxDiam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Multiset ℕ∞} (hS : edgeGirthSeq G = S) :
    G.diam ≤ maxDiam S := by
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (SimpleGraph.map e.toEmbedding G).Adj (e a) (e b) ↔ G.Adj a b
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', h, ha, hb⟩
          have ha' : a' = a := e.injective ha
          have hb' : b' = b := e.injective hb
          rwa [← ha', ← hb']
        · exact fun h => ⟨a, b, h, rfl, rfl⟩ }
  have hdiam_eq : G'.diam = G.diam := by
    have : Nonempty V := hconn.nonempty
    have : Nonempty (Fin n) := ⟨e hconn.nonempty.some⟩
    have hcongr : G'.ediam = G.ediam := by
      refine le_antisymm ?_ ?_ <;> rw [ediam_le_iff] <;> intro x y
      · have h1 := φ.edist_eq (φ.symm x) (φ.symm y)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
        rw [h1]
        exact edist_le_ediam
      · rw [← φ.edist_eq x y]
        exact edist_le_ediam
    simp [diam, hcongr]
  have hmem : G.diam ∈ {d : ℕ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      H.Connected ∧ edgeGirthSeq H = S ∧ H.diam = d} :=
    ⟨n, G', (Iso.connected_iff φ).mp hconn, (Iso.edgeGirthSeq_eq φ).symm.trans hS, hdiam_eq⟩
  have hbdd : BddAbove {d : ℕ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      H.Connected ∧ edgeGirthSeq H = S ∧ H.diam = d} := by
    refine ⟨S.card, ?_⟩
    rintro d ⟨m, H, hHconn, rfl, rfl⟩
    have : Fintype H.edgeSet := Fintype.ofFinite _
    rw [card_edgeGirthSeq H]
    exact diam_le_card_edgeFinset hHconn
  exact le_csSup hbdd hmem

/-- For any realizable sequence `S`, `maxDiam S` is attained by some connected realization on
`Fin n` (`rem:diam-welldefined`). -/
lemma maxDiam_attained {S : Multiset ℕ∞} (hS : Realizable S) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ edgeGirthSeq G = S ∧ G.diam = maxDiam S := by
  obtain ⟨n₀, G₀, hconn₀, hseq₀⟩ := hS
  have hne : {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ edgeGirthSeq G = S ∧ G.diam = d}.Nonempty :=
    ⟨G₀.diam, n₀, G₀, hconn₀, hseq₀, rfl⟩
  have hbdd : BddAbove {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ edgeGirthSeq G = S ∧ G.diam = d} := by
    refine ⟨S.card, ?_⟩
    rintro d ⟨m, H, hHconn, rfl, rfl⟩
    classical
    have : Fintype H.edgeSet := Fintype.ofFinite _
    rw [card_edgeGirthSeq H]
    exact diam_le_card_edgeFinset hHconn
  exact Nat.sSup_mem hne hbdd

lemma maxDiam_le_card {S : Multiset ℕ∞} (hS : Realizable S) : maxDiam S ≤ S.card := by
  obtain ⟨n, G, hconn, rfl, hdiam⟩ := maxDiam_attained hS
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [← hdiam, card_edgeGirthSeq G]
  exact diam_le_card_edgeFinset hconn

/-- Any non-empty realizable sequence has `1 ≤ maxDiam S`. -/
lemma one_le_maxDiam {S : Multiset ℕ∞} (hS : Realizable S) (hne : S ≠ 0) :
    1 ≤ maxDiam S := by
  classical
  obtain ⟨n, G, hconn, rfl⟩ := hS
  have hGne : G ≠ ⊥ := by
    intro hbot
    rw [hbot, edgeGirthSeq_bot] at hne
    exact hne rfl
  have hnt : Nontrivial (Fin n) := by
    rw [nontrivial_iff]
    by_contra h
    push Not at h
    apply hGne
    ext u v
    simp [h u v]
  have hle : 1 ≤ G.diam := by
    rw [Nat.one_le_iff_ne_zero]
    exact G.diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hconn)
  exact hle.trans (diam_le_maxDiam hconn rfl)

end Realizability

/-! ### 3. Edge-girth, distances, and cycle overlaps -/

section DistanceProps

variable {V : Type*} {G : SimpleGraph V}

/-- For an edge `e = s(u, v) ∈ E(G)`,
`edgeGirth G s(u, v) = 1 + (G.deleteEdges {s(u, v)}).edist u v` (`lem:closed-walk`). -/
theorem edgeGirth_eq_one_add_edist_deleteEdges {u v : V} (hadj : G.Adj u v) :
    edgeGirth G s(u, v) = 1 + (G.deleteEdges {s(u, v)}).edist u v := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases htop : (G.deleteEdges {s(u, v)}).edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp, hplen⟩ :=
        (reachable_of_edist_ne_top htop).exists_path_of_dist
      have hlen_coe : (p.length : ℕ∞) = (G.deleteEdges {s(u, v)}).edist u v := by
        rw [hplen]
        exact (reachable_of_edist_ne_top htop).coe_dist_eq_edist
      let pG : G.Walk u v := p.mapLe (deleteEdges_le _)
      have hpG : pG.IsPath := hp.mapLe (deleteEdges_le _)
      have he_not : s(u, v) ∉ pG.edges := by
        intro hmem
        have hmem' : s(u, v) ∈ (p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))).edges := hmem
        rw [Walk.edges_map] at hmem'
        obtain ⟨e', he', heq⟩ := List.mem_map.1 hmem'
        have he'_eq : e' = s(u, v) := by simpa using heq
        subst he'_eq
        have hadj' := p.adj_of_mem_edges he'
        rw [deleteEdges_adj] at hadj'
        exact hadj'.2 (Set.mem_singleton _)
      let c' : G.Walk u u := Walk.cons hadj pG.reverse
      have hc' : c'.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hpG.reverse, ?_⟩
        simpa [Sym2.eq_swap] using he_not
      have hec' : s(u, v) ∈ c'.edges := by simp [c']
      have hle := edgeGirth_le_length hc' hec'
      have hlen_c' : c'.length = 1 + p.length := by
        simp [c', pG, Nat.add_comm]
      rw [hlen_c', Nat.cast_add, Nat.cast_one, hlen_coe] at hle
      exact hle
  · rw [le_edgeGirth_iff]
    intro x w hw he
    have hu : u ∈ w.support := w.fst_mem_support_of_mem_edges he
    let w' := w.rotate u hu
    have hw' : w'.IsCycle := hw.rotate hu
    have he' : s(u, v) ∈ w'.edges := (w.rotate_edges u hu).mem_iff.mpr he
    have hcase : ∃ q : (G.deleteEdges {s(u, v)}).Walk u v, q.length + 1 = w'.length := by
      rcases cycle_getVert_one_or_last_eq hw' he' hadj.ne with h1 | hlast
      · cases hw'_eq : w' with
        | nil =>
          exfalso
          exact hw'.not_nil (by simp [hw'_eq])
        | @cons _ y _ hadjy p =>
          rw [hw'_eq, Walk.getVert_cons_succ, Walk.getVert_zero] at h1
          subst h1
          rw [hw'_eq] at hw'
          have hp_edges : s(u, y) ∉ p.edges := by
            have hnd := hw'.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            simpa [Sym2.eq_swap] using hnd.1
          have hp_del : ∀ e ∈ p.edges, e ∉ ({s(u, y)} : Set (Sym2 V)) := by
            intro e he_mem he_sing
            rw [Set.mem_singleton_iff] at he_sing
            subst he_sing
            exact hp_edges he_mem
          refine ⟨(p.toDeleteEdges {s(u, y)} hp_del).reverse, ?_⟩
          simp [Walk.length_cons]
      · have h1 : w'.reverse.getVert 1 = v := by
          rw [Walk.getVert_reverse]
          exact hlast
        have hw'_rev : w'.reverse.IsCycle := hw'.reverse
        cases hwr : w'.reverse with
        | nil => exact absurd (hwr ▸ hw'_rev.not_nil) (by simp)
        | @cons _ x _ hadjx p =>
          rw [hwr] at h1 hw'_rev
          simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1
          subst h1
          have hp_edges : s(u, x) ∉ p.edges := by
            have hnd := hw'_rev.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            simpa [Sym2.eq_swap] using hnd.1
          have hp_del : ∀ e ∈ p.edges, e ∉ ({s(u, x)} : Set (Sym2 V)) := by
            intro e he_mem he_sing
            rw [Set.mem_singleton_iff] at he_sing
            subst he_sing
            exact hp_edges he_mem
          refine ⟨(p.toDeleteEdges {s(u, x)} hp_del).reverse, ?_⟩
          have hlen_rev : w'.reverse.length = w'.length := Walk.length_reverse w'
          rw [← hlen_rev, hwr]
          simp [Walk.length_cons]
    obtain ⟨q, hqlen⟩ := hcase
    have hed : (G.deleteEdges {s(u, v)}).edist u v ≤ q.length := edist_le q
    have hle1 : 1 + (G.deleteEdges {s(u, v)}).edist u v ≤ 1 + (q.length : ℕ∞) :=
      add_le_add_right hed 1
    have hlen_eq : (w.length : ℕ∞) = 1 + (q.length : ℕ∞) := by
      rw [← w.length_rotate u hu]
      change (w'.length : ℕ∞) = 1 + (q.length : ℕ∞)
      norm_cast
      omega
    exact hlen_eq ▸ hle1

/-- If a closed walk `W` traverses `e` exactly once (`W.edges.count e = 1`), then
`edgeGirth G e ≤ W.length` (`lem:closed-walk`). -/
theorem edgeGirth_le_length_of_closed_walk [DecidableEq V] {u₀ : V} {W : G.Walk u₀ u₀}
    {e : Sym2 V} (hcount : W.edges.count e = 1) :
    edgeGirth G e ≤ W.length := by
  have he : e ∈ W.edges := List.count_pos_iff.1 (by omega)
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := W.adj_of_mem_edges he
    rw [edgeGirth_eq_one_add_edist_deleteEdges huv]
    have hsplit : ∃ q : (G.deleteEdges {s(u, v)}).Walk u v, q.length + 1 = W.length := by
      have hgen : ∀ {a b : V} (P : G.Walk a b), P.edges.count s(u, v) = 1 →
          ∃ (x y : V) (P₁ : (G.deleteEdges {s(u, v)}).Walk a x)
            (P₂ : (G.deleteEdges {s(u, v)}).Walk y b),
            s(x, y) = s(u, v) ∧ P₁.length + 1 + P₂.length = P.length := by
        intro a b P hP
        induction P with
        | nil => simp at hP
        | @cons a c b hadj_ac P' ih =>
          rw [Walk.edges_cons, List.count_cons] at hP
          by_cases heq : s(a, c) = s(u, v)
          · have hbeq : (s(a, c) == s(u, v)) = true := beq_iff_eq.mpr heq
            rw [hbeq] at hP
            simp only [↓reduceIte] at hP
            have hnot : s(u, v) ∉ P'.edges := List.count_eq_zero.1 (by omega)
            have hp_del : ∀ e ∈ P'.edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro e he_mem he_sing
              rw [Set.mem_singleton_iff] at he_sing
              subst he_sing
              exact hnot he_mem
            exact ⟨a, c, Walk.nil, P'.toDeleteEdges {s(u, v)} hp_del, heq,
              by simp [Nat.add_comm]⟩
          · have hbeq : (s(a, c) == s(u, v)) = false := beq_false_of_ne heq
            rw [hbeq] at hP
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP
            obtain ⟨x, y, P₁, P₂, hxy, hlen⟩ := ih hP
            have hac_del : (G.deleteEdges {s(u, v)}).Adj a c := by
              rw [deleteEdges_adj]
              exact ⟨hadj_ac, fun hmem => heq (Set.mem_singleton_iff.1 hmem)⟩
            refine ⟨x, y, Walk.cons hac_del P₁, P₂, hxy, ?_⟩
            rw [Walk.length_cons, Walk.length_cons, ← hlen]
            omega
      obtain ⟨x, y, P₁, P₂, hxy, hlen⟩ := hgen W hcount
      rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(P₂.append P₁).reverse, ?_⟩
        rw [Walk.length_reverse, Walk.length_append, ← hlen]
        omega
      · refine ⟨P₂.append P₁, ?_⟩
        rw [Walk.length_append, ← hlen]
        omega
    obtain ⟨q, hqlen⟩ := hsplit
    have hed : (G.deleteEdges {s(u, v)}).edist u v ≤ q.length := edist_le q
    calc 1 + (G.deleteEdges {s(u, v)}).edist u v ≤ 1 + (q.length : ℕ∞) := add_le_add_right hed 1
      _ = (W.length : ℕ∞) := by norm_cast; omega

/-- If `edgeGirth G s(u, v) = g < ∞`, then `(G.deleteEdges {s(u, v)}).dist u v = g - 1` and
`u, v` are reachable there (`prop:realizing_shortest`). -/
theorem dist_deleteEdges_eq_of_edgeGirth_eq {u v : V} {g : ℕ} (hadj : G.Adj u v)
    (hg : edgeGirth G s(u, v) = g) :
    (G.deleteEdges {s(u, v)}).Reachable u v ∧ (G.deleteEdges {s(u, v)}).dist u v = g - 1 := by
  have hed : 1 + (G.deleteEdges {s(u, v)}).edist u v = g := by
    rw [← edgeGirth_eq_one_add_edist_deleteEdges hadj, hg]
  have hne_top : (G.deleteEdges {s(u, v)}).edist u v ≠ ⊤ := by
    intro htop
    rw [htop] at hed
    simp at hed
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v := reachable_of_edist_ne_top hne_top
  refine ⟨hreach, ?_⟩
  have hcoe : ((G.deleteEdges {s(u, v)}).dist u v : ℕ∞) = (G.deleteEdges {s(u, v)}).edist u v :=
    hreach.coe_dist_eq_edist
  rw [← hcoe] at hed
  norm_cast at hed
  omega

/-- Along a realizing cycle `C` of an edge `e` with `edgeGirth G e = C.length < ∞`, for all
`i, j ≤ C.length`, `G.dist (C.getVert i) (C.getVert j) = min (|i - j|) (C.length - |i - j|)`
(`prop:realizing_shortest`). -/
theorem dist_getVert_eq_of_realizing_cycle {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    {e : Sym2 V} (he : e ∈ C.edges) (hreal : (C.length : ℕ∞) = edgeGirth G e)
    {i j : ℕ} (hi : i ≤ C.length) (hj : j ≤ C.length) :
    G.dist (C.getVert i) (C.getVert j) =
      min (Int.natAbs ((i : ℤ) - j)) (C.length - Int.natAbs ((i : ℤ) - j)) := by
  classical
  wlog hij : i ≤ j generalizing i j
  · have hswap := this hj hi (le_of_not_ge hij)
    rw [dist_comm] at hswap
    have habs : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
      rw [← Int.natAbs_neg, neg_sub]
    rwa [habs]
  have hdiff : Int.natAbs ((i : ℤ) - j) = j - i := by omega
  rw [hdiff]
  have hvi_j : (C.drop i).getVert (j - i) = C.getVert j := by
    rw [Walk.drop_getVert]
    congr 1; omega
  let A : G.Walk (C.getVert i) (C.getVert j) :=
    ((C.drop i).take (j - i)).copy rfl hvi_j
  let B : G.Walk (C.getVert j) (C.getVert i) :=
    (((C.drop i).drop (j - i)).copy hvi_j rfl).append (C.take i)
  have hAlen : A.length = j - i := by
    simp [A, Walk.take_length, Walk.drop_length]
    omega
  have hBlen : B.length = C.length - (j - i) := by
    simp [B, Walk.length_append, Walk.drop_length, Walk.take_length]
    omega
  have hupper : G.dist (C.getVert i) (C.getVert j) ≤ min (j - i) (C.length - (j - i)) := by
    rw [le_min_iff]
    exact ⟨hAlen ▸ dist_le A, hBlen ▸ (dist_comm.symm ▸ dist_le B)⟩
  obtain ⟨P, hP_path, hPlen⟩ := A.reachable.exists_path_of_dist
  have hC_split :
      (C.take i).append (((C.drop i).take (j - i)).append ((C.drop i).drop (j - i))) = C := by
    rw [Walk.append_take_drop_eq, Walk.append_take_drop_eq]
  have hAB_edges : (A.append B).edges ~r C.edges := by
    have h1 : (A.append B).edges = A.edges ++ B.edges := Walk.edges_append A B
    have h2 : C.edges = (C.take i).edges ++ (((C.drop i).take (j - i)).edges ++
        ((C.drop i).drop (j - i)).edges) := by
      conv_lhs => rw [← hC_split, Walk.edges_append, Walk.edges_append]
    have hA_eq : A.edges = ((C.drop i).take (j - i)).edges := by simp [A]
    have hB_eq : B.edges = ((C.drop i).drop (j - i)).edges ++ (C.take i).edges := by
      simp [B, Walk.edges_append]
    rw [h1, hA_eq, hB_eq, h2, ← List.append_assoc]
    have hrot : (((C.drop i).take (j - i)).edges ++
        ((C.drop i).drop (j - i)).edges) ++ (C.take i).edges ~r
        (C.take i).edges ++ (((C.drop i).take (j - i)).edges ++
          ((C.drop i).drop (j - i)).edges) :=
      List.isRotated_append
    simpa [List.append_assoc] using hrot
  have he_AB : e ∈ A.edges ∨ e ∈ B.edges := by
    have hmem : e ∈ (A.append B).edges := hAB_edges.mem_iff.mpr he
    simpa [Walk.edges_append] using hmem
  have hnodup_AB : (A.append B).edges.Nodup :=
    hAB_edges.perm.nodup_iff.mpr hC.edges_nodup
  have hdisj_AB : A.edges.Disjoint B.edges := by
    rw [Walk.edges_append] at hnodup_AB
    exact List.disjoint_of_nodup_append hnodup_AB
  have hnodup_A : A.edges.Nodup := by
    rw [Walk.edges_append] at hnodup_AB
    exact (List.nodup_append.1 hnodup_AB).1
  have hnodup_B : B.edges.Nodup := by
    rw [Walk.edges_append] at hnodup_AB
    exact (List.nodup_append.1 hnodup_AB).2.1
  have hlower : min (j - i) (C.length - (j - i)) ≤ P.length := by
    by_cases hPe : e ∈ P.edges
    · rcases he_AB with heA | heB
      · have heB' : e ∉ B.edges := fun h => hdisj_AB heA h
        have hcount : (P.append B).edges.count e = 1 := by
          rw [Walk.edges_append, List.count_append, List.count_eq_zero.2 heB',
            List.count_eq_one_of_mem hP_path.isTrail.edges_nodup hPe]
        have hge := edgeGirth_le_length_of_closed_walk hcount
        rw [← hreal, Walk.length_append, hBlen] at hge
        norm_cast at hge
        omega
      · have heA' : e ∉ A.edges := fun h => hdisj_AB.symm heB h
        have hcount : (A.append P.reverse).edges.count e = 1 := by
          rw [Walk.edges_append, List.count_append, List.count_eq_zero.2 heA',
            Walk.edges_reverse, List.count_reverse,
            List.count_eq_one_of_mem hP_path.isTrail.edges_nodup hPe]
        have hge := edgeGirth_le_length_of_closed_walk hcount
        rw [← hreal, Walk.length_append, Walk.length_reverse, hAlen] at hge
        norm_cast at hge
        omega
    · rcases he_AB with heA | heB
      · have hcount : (P.reverse.append A).edges.count e = 1 := by
          rw [Walk.edges_append, List.count_append, Walk.edges_reverse, List.count_reverse,
            List.count_eq_zero.2 hPe, List.count_eq_one_of_mem hnodup_A heA]
        have hge := edgeGirth_le_length_of_closed_walk hcount
        rw [← hreal, Walk.length_append, Walk.length_reverse, hAlen] at hge
        norm_cast at hge
        omega
      · have hcount : (P.append B).edges.count e = 1 := by
          rw [Walk.edges_append, List.count_append, List.count_eq_zero.2 hPe,
            List.count_eq_one_of_mem hnodup_B heB]
        have hge := edgeGirth_le_length_of_closed_walk hcount
        rw [← hreal, Walk.length_append, hBlen] at hge
        norm_cast at hge
        omega
  omega

/-- Along a realizing cycle `C` of length `g`, for every `k` with `1 ≤ k ≤ g / 2`, there exist
distinct vertices `v₁, v₂` on `C` with `G.dist v₁ v₂ = k` (`prop:realizing_shortest`). -/
theorem exists_dist_eq_of_realizing_cycle {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    {e : Sym2 V} (he : e ∈ C.edges) (hreal : (C.length : ℕ∞) = edgeGirth G e)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ C.length / 2) :
    ∃ v₁ ∈ C.support, ∃ v₂ ∈ C.support, v₁ ≠ v₂ ∧ G.dist v₁ v₂ = k := by
  refine ⟨C.getVert 0, C.getVert_mem_support 0, C.getVert k, C.getVert_mem_support k, ?_, ?_⟩
  · intro heq
    rw [Walk.getVert_zero] at heq
    rcases (hC.getVert_endpoint_iff (by omega : k ≤ C.length)).mp heq.symm with h0 | hlen
    · omega
    · have h3 := hC.three_le_length
      omega
  · have h := dist_getVert_eq_of_realizing_cycle hC he hreal (i := 0) (j := k) (Nat.zero_le _)
      (by omega)
    simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at h
    rw [h]
    omega

/-- Let `C₁, C₂` be two `g`-cycles in a finite simple graph `G`, and suppose some edge
`f ∈ E(C₂) \ E(C₁)` has `edgeGirth G f = g`. Then
`|(C₁.edges.toFinset ∩ C₂.edges.toFinset)| ≤ g / 2` (`prop:overlap`). -/
theorem card_inter_edges_le_half_of_realizing [Finite V] [DecidableEq V]
    {u₁ u₂ : V} {C₁ : G.Walk u₁ u₁} {C₂ : G.Walk u₂ u₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle) {g : ℕ}
    (hlen₁ : C₁.length = g) (hlen₂ : C₂.length = g)
    {f : Sym2 V} (hf₂ : f ∈ C₂.edges) (hf₁ : f ∉ C₁.edges)
    (hfg : edgeGirth G f = g) :
    (C₁.edges.toFinset ∩ C₂.edges.toFinset).card ≤ g / 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E₁ : Finset (Sym2 V) := C₁.edges.toFinset
  let E₂ : Finset (Sym2 V) := C₂.edges.toFinset
  let s := (E₁ ∩ E₂).card
  have hE₁_card : E₁.card = g := by
    rw [List.toFinset_card_of_nodup hC₁.edges_nodup, Walk.length_edges, hlen₁]
  have hE₂_card : E₂.card = g := by
    rw [List.toFinset_card_of_nodup hC₂.edges_nodup, Walk.length_edges, hlen₂]
  have hs_le : s ≤ g := by
    simpa [s, hE₁_card] using Finset.card_le_card (Finset.inter_subset_left (s₁ := E₁) (s₂ := E₂))
  let X : Finset (Sym2 V) := (E₁ \ E₂) ∪ (E₂ \ E₁)
  have hfX : f ∈ X := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hf₂,
    fun h => hf₁ (List.mem_toFinset.1 h)⟩)
  have hX_sub : (X : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at he
    rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
    · exact C₁.edges_subset_edgeSet (List.mem_toFinset.1 he1)
    · exact C₂.edges_subset_edgeSet (List.mem_toFinset.1 he2)
  have hX_card : X.card = 2 * g - 2 * s := by
    have hdisj : Disjoint (E₁ \ E₂) (E₂ \ E₁) := disjoint_sdiff_sdiff
    have h1 : (E₁ \ E₂).card = E₁.card - (E₁ ∩ E₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    have h2 : (E₂ \ E₁).card = E₂.card - (E₁ ∩ E₂).card := by
      rw [Finset.card_sdiff]
    rw [Finset.card_union_of_disjoint hdisj, h1, h2, hE₁_card, hE₂_card]
    change (g - s) + (g - s) = 2 * g - 2 * s
    omega
  induction f using Sym2.ind with
  | _ a b =>
    have hab_adj : G.Adj a b := C₂.adj_of_mem_edges hf₂
    let X' : Finset (Sym2 V) := X.erase s(a, b)
    have hX'_sub : (X' : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact hX_sub (Finset.erase_subset _ _ he)
    let H' : SimpleGraph V := SimpleGraph.fromEdgeSet (X' : Set (Sym2 V))
    have hH'_le : H' ≤ G.deleteEdges {s(a, b)} := by
      intro x y hxy
      rw [fromEdgeSet_adj] at hxy
      rw [deleteEdges_adj]
      have hxX : s(x, y) ∈ X' := hxy.1
      have hne_ab : s(x, y) ≠ s(a, b) := (Finset.mem_erase.1 hxX).1
      exact ⟨hX'_sub hxX, fun h => hne_ab (Set.mem_singleton_iff.1 h)⟩
    have hdeg_cycle : ∀ {u₀ : V} (C : G.Walk u₀ u₀) (hC : C.IsCycle) (x : V),
        Even (C.edges.toFinset.filter (fun e => x ∈ e)).card := by
      intro u₀ C hC x
      have htr := (hC.isTrail.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
      have hcard_eq : (C.edges.toFinset.filter (fun e => x ∈ e)).card =
          C.edges.countP (fun e => decide (x ∈ e)) := by
        rw [List.countP_eq_length_filter]
        have hnd : (C.edges.filter (fun e => decide (x ∈ e))).Nodup :=
          hC.edges_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext e
        simp
      rwa [hcard_eq]
    have hdeg_X : ∀ x : V, Even (X.filter (fun e => x ∈ e)).card := by
      intro x
      have h1 := hdeg_cycle C₁ hC₁ x
      have h2 := hdeg_cycle C₂ hC₂ x
      let A₁ := E₁.filter (fun e => x ∈ e)
      let A₂ := E₂.filter (fun e => x ∈ e)
      have hXA : X.filter (fun e => x ∈ e) = (A₁ \ A₂) ∪ (A₂ \ A₁) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, X, A₁, A₂]
        tauto
      rw [hXA, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Finset.card_sdiff,
        Finset.card_sdiff, Finset.inter_comm A₂ A₁]
      have hle1 : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
      have hle2 : (A₁ ∩ A₂).card ≤ A₂.card := Finset.card_le_card Finset.inter_subset_right
      rcases h1 with ⟨k₁, hk₁⟩
      rcases h2 with ⟨k₂, hk₂⟩
      have hsum_even : Even ((A₁.card - (A₁ ∩ A₂).card) + (A₂.card - (A₁ ∩ A₂).card)) := by
        refine ⟨k₁ + k₂ - (A₁ ∩ A₂).card, ?_⟩
        have hka : A₁.card = k₁ + k₁ := hk₁
        have hkb : A₂.card = k₂ + k₂ := hk₂
        omega
      exact hsum_even
    have hH'_deg : ∀ x : V, H'.degree x = (X'.filter (fun e => x ∈ e)).card := by
      intro x
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset, H']
      constructor
      · rintro ⟨he_adj, hx⟩
        induction e using Sym2.ind with
        | _ u' v' =>
          rw [mem_edgeSet, fromEdgeSet_adj] at he_adj
          exact ⟨he_adj.1, hx⟩
      · rintro ⟨he_X', hx⟩
        have hnotdiag : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet (hX'_sub he_X')
        induction e using Sym2.ind with
        | _ u' v' =>
          have hne : u' ≠ v' := hnotdiag
          exact ⟨by rw [mem_edgeSet, fromEdgeSet_adj]; exact ⟨he_X', hne⟩, hx⟩
    have hX'_filter_eq : ∀ x : V, (X'.filter (fun e => x ∈ e)) =
        if x ∈ s(a, b) then (X.filter (fun e => x ∈ e)).erase s(a, b)
        else X.filter (fun e => x ∈ e) := by
      intro x
      split_ifs with hx
      · ext e; simp only [Finset.mem_filter, Finset.mem_erase, X']; tauto
      · ext e
        simp only [Finset.mem_filter, Finset.mem_erase, X']
        constructor
        · rintro ⟨⟨_, heX⟩, hxe⟩; exact ⟨heX, hxe⟩
        · rintro ⟨heX, hxe⟩
          refine ⟨⟨?_, heX⟩, hxe⟩
          rintro rfl; exact hx hxe
    have hodd_a : Odd (H'.degree a) := by
      have ha_mem : a ∈ s(a, b) := Sym2.mem_mk_left a b
      rw [hH'_deg, hX'_filter_eq a]
      simp only [ha_mem, ↓reduceIte]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hfX, ha_mem⟩)]
      have hpos : 0 < (X.filter (fun e => a ∈ e)).card :=
        Finset.card_pos.2 ⟨s(a, b), Finset.mem_filter.2 ⟨hfX, ha_mem⟩⟩
      rcases hdeg_X a with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    have heven_other : ∀ x : V, x ≠ a → x ≠ b → Even (H'.degree x) := by
      intro x hxa hxb
      have hnot_mem : x ∉ s(a, b) := by simp [Sym2.mem_iff, hxa, hxb]
      rw [hH'_deg, hX'_filter_eq x]
      simp only [hnot_mem, ↓reduceIte]
      exact hdeg_X x
    let K : Set V := (H'.connectedComponentMk a).supp
    have haK : a ∈ K := rfl
    let HK := H'.induce K
    have hHK_deg : ∀ x : K, HK.degree x = H'.degree x.1 := by
      intro x
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro y hy
        rw [mem_neighborFinset] at hy
        have hyK : y ∈ K := by
          change H'.connectedComponentMk y = H'.connectedComponentMk a
          exact (ConnectedComponent.sound hy.symm.reachable).trans x.2
        refine ⟨⟨y, hyK⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact hy
    have hreach : H'.Reachable a b := by
      by_contra hnot
      have hbK : b ∉ K := by
        intro hb
        apply hnot
        exact ConnectedComponent.exact hb.symm
      have heven_all : ∀ x : K, x ≠ ⟨a, haK⟩ → Even (HK.degree x) := by
        intro x hx
        rw [hHK_deg]
        have hxa : x.1 ≠ a := fun h => hx (Subtype.ext h)
        have hxb : x.1 ≠ b := fun h => hbK (h ▸ x.2)
        exact heven_other x.1 hxa hxb
      have hodd_aK : Odd (HK.degree ⟨a, haK⟩) := by
        rw [hHK_deg]
        exact hodd_a
      have hodd_set : ({x : K | Odd (HK.degree x)} : Finset K) = {⟨a, haK⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hodd
          by_contra hx
          exact (Nat.not_odd_iff_even.2 (heven_all x hx)) hodd
        · rintro rfl; exact hodd_aK
      have hev := HK.even_card_odd_degree_vertices
      rw [hodd_set, Finset.card_singleton] at hev
      exact absurd hev (by decide)
    obtain ⟨P, hP_path⟩ := hreach.exists_isPath
    have hP_len : P.length ≤ X'.card := by
      have h1 := hP_path.isTrail.length_le_card_edgeFinset
      have hsub : H'.edgeFinset ⊆ X' := by
        intro e he
        induction e using Sym2.ind with
        | _ u' v' =>
          rw [mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj] at he
          exact he.1
      exact h1.trans (Finset.card_le_card hsub)
    have hX'_card : X'.card = 2 * g - 2 * s - 1 := by
      rw [Finset.card_erase_of_mem hfX, hX_card]
    let Pdel := P.mapLe hH'_le
    have hed : (G.deleteEdges {s(a, b)}).edist a b ≤ Pdel.length := edist_le Pdel
    have hPdel_len : Pdel.length = P.length := Walk.length_mapLe hH'_le P
    have hg_le : (g : ℕ∞) ≤ 1 + (P.length : ℕ∞) := by
      rw [← hfg, edgeGirth_eq_one_add_edist_deleteEdges hab_adj]
      calc 1 + (G.deleteEdges {s(a, b)}).edist a b
          ≤ 1 + (Pdel.length : ℕ∞) := add_le_add_right hed 1
        _ = 1 + (P.length : ℕ∞) := by rw [hPdel_len]
    norm_cast at hg_le
    have hs_half : 2 * s ≤ g := by
      have hpos_X : 1 ≤ X.card := Finset.card_pos.2 ⟨s(a, b), hfX⟩
      omega
    have hs_div : s ≤ g / 2 := Nat.le_div_iff_mul_le (by omega) |>.2 (by omega)
    exact hs_div

end DistanceProps

end Papers.arxiv_2607_25629
