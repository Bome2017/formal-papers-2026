module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_14241.TtOneOpt

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Extremal Trees for `n ≡ 0 [MOD Δ]` (`TT⁰_opt(k)`)

Formalization of the extremal family $TT^0_{\mathrm{opt}}(k)$ and Lemma `\label{lem:TT0opt}` from
Subsection 4.1 of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with given order and
maximum degree* (`main.tex`, `arXiv:2602.14241v1`), together with
the sharp $\sigma$-irregularity upper bound for $n = \Delta(k + 1)$ and boundary/converse analysis
for $k = 1$ ($n = 2\Delta$) and $k = 3, \Delta = 4, n = 16$.

## Main declarations

- **General edge-subdivision and leaf-attachment construction**: `SubdivideAttachVert`,
  `subdivideEdgeAttachLeaves`, `instDecidableRelSubdivideEdgeAttachLeavesAdj`,
  `card_subdivideEdgeAttachLeaves`, `isLeaf_subdivideEdgeAttachLeaves_inr_some`,
  `degree_subdivideEdgeAttachLeaves_inr_some`, `degree_subdivideEdgeAttachLeaves_inr_none`,
  `degree_subdivideEdgeAttachLeaves_inl`, `isTree_subdivideEdgeAttachLeaves`.
- **Extremal family `TT⁰_opt(k)` and forward evaluation (`\label{lem:TT0opt}`)**:
  `TtZeroOptPaperVert`, `ttZeroOptPaper`, `card_ttZeroOptPaper`, `isTree_ttZeroOptPaper`,
  `maxDegree_ttZeroOptPaper`, `ttZeroOptPaper_adj_degree_cases`,
  `edgeDegreePairCount_ttZeroOptPaper_max_max`, `treePenalty_ttZeroOptPaper`,
  `sigmaIndex_ttZeroOptPaper`.
- **Sharp $\sigma$-maximization for $n = \Delta(k + 1)$ and boundary/converse witnesses**:
  `sigmaIndex_le_zeroMod_bound_of_card_eq`,
  `sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq`,
  `sigmaIndex_le_ttZeroOptPaper_of_card_eq`, `sigmaIndex_eq_ttZeroOptPaper_iff_treePenalty_eq`,
  `isEmpty_ttZeroOptPaper_index_one`, `doubleStar_sigmaIndex_eq_zeroMod_bound`,
  `ttZeroOptPendantSubdivExample`, `isTree_ttZeroOptPendantSubdivExample`,
  `ttZeroOptPendantSubdivExample_props`, `isEmpty_ttZeroOptPendantSubdivExample_iso`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Subsection 4.1
(lines 1512–1584):
- Definition of $TT^0_{\mathrm{opt}}(k)$ (lines 1512–1516): `SubdivideAttachVert`,
  `subdivideEdgeAttachLeaves`, `TtZeroOptPaperVert`, `ttZeroOptPaper`.
- `\label{lem:TT0opt}` (lines 1518–1584): forward evaluation (`card_ttZeroOptPaper`,
  `isTree_ttZeroOptPaper`, `maxDegree_ttZeroOptPaper`, `treePenalty_ttZeroOptPaper`,
  `sigmaIndex_ttZeroOptPaper`), `k = 1` (`n = 2Δ`) empty-range and double-star realization
  (`isEmpty_ttZeroOptPaper_index_one`, `doubleStar_sigmaIndex_eq_zeroMod_bound`), and the
  `k = 3, Δ = 4, n = 16` pendant-edge subdivision witness (`ttZeroOptPendantSubdivExample`,
  `isEmpty_ttZeroOptPendantSubdivExample_iso`).

## Mathematical notes

In `arXiv:2602.14241v1` (Subsection 4.1, lines 1512–1583), $TT^0_{\mathrm{opt}}(k)$ is defined for
all $k \ge 1$ by subdividing an edge $v_i v_{i+1}$ with odd $3 \le i \le 2k - 1$ of
$TT^1_{\mathrm{opt}}(k)$ and attaching $\Delta - 2$ pendant leaves, and Lemma `\label{lem:TT0opt}`
asserts $P(T) = F(\Delta, \Delta) \iff T \in TT^0_{\mathrm{opt}}(k)$ for all $k \ge 1$:
1. At $k = 1$ ($n = 2\Delta$), the index range $3 \le i \le 2k - 1 = 1$ is empty
   (`isEmpty_ttZeroOptPaper_index_one`), while the double star `doubleStar (Δ - 1) (Δ - 1)`
   attains $P(T) = F(\Delta, \Delta)$ (`doubleStar_sigmaIndex_eq_zeroMod_bound`).
2. For $k \ge 3$, subdividing a pendant $(1, \Delta)$ edge of a degree-$\Delta$ vertex that already
   has two degree-$2$ neighbors also yields a tree with $P(T) = F(\Delta, \Delta)$ that is not in
   $TT^0_{\mathrm{opt}}(k)$: at $k = 3, \Delta = 4, n = 16$, `ttZeroOptPendantSubdivExample`
   satisfies $P(T) = F(4, 4)$ yet has a degree-$4$ vertex with one leaf neighbor and two degree-$2$
   neighbors, so it is not isomorphic to `ttZeroOptPaper 4 3 r` for either `r : Fin 2`
   (`ttZeroOptPendantSubdivExample_props`, `isEmpty_ttZeroOptPendantSubdivExample_iso`).
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

/-! ### 1. Edge Subdivision with Pendant Leaf Attachment -/

section SubdivideAttach

/-- Vertex type obtained from `V` by subdividing one edge with a new vertex `.inr none` and
attaching `m` pendant leaves `.inr (some l)` (`l : Fin m`) to that subdivision vertex. -/
abbrev SubdivideAttachVert (V : Type*) (m : ℕ) : Type _ :=
  V ⊕ Option (Fin m)

/-- Graph obtained from `G` by replacing the edge `{a, b}` with a degree-`m + 2` subdivision
vertex `.inr none` adjacent to `.inl a`, `.inl b`, and `m` new pendant leaves `.inr (some l)`. -/
def subdivideEdgeAttachLeaves {V : Type*} (G : SimpleGraph V) (a b : V) (m : ℕ) :
    SimpleGraph (SubdivideAttachVert V m) where
  Adj
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ≠ s(a, b)
    | .inl u, .inr none => u = a ∨ u = b
    | .inr none, .inl v => v = a ∨ v = b
    | .inr none, .inr (some _) => True
    | .inr (some _), .inr none => True
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    rcases x with u | (_ | l) <;> rcases y with v | (_ | l')
    · refine ⟨h.1.symm, fun heq ↦ h.2 ?_⟩
      rwa [Sym2.eq_swap] at heq
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | (_ | l)
    · exact G.loopless.irrefl u h.1
    · exact h
    · exact h⟩

/-- Decidability of adjacency in `subdivideEdgeAttachLeaves G a b m`. -/
instance instDecidableRelSubdivideEdgeAttachLeavesAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (m : ℕ) :
    DecidableRel (subdivideEdgeAttachLeaves G a b m).Adj
  | .inl u, .inl v => inferInstanceAs <| Decidable (G.Adj u v ∧ s(u, v) ≠ s(a, b))
  | .inl u, .inr none => inferInstanceAs <| Decidable (u = a ∨ u = b)
  | .inr none, .inl v => inferInstanceAs <| Decidable (v = a ∨ v = b)
  | .inr none, .inr (some _) => isTrue trivial
  | .inr (some _), .inr none => isTrue trivial
  | .inl _, .inr (some _) => isFalse id
  | .inr (some _), .inl _ => isFalse id
  | .inr none, .inr none => isFalse id
  | .inr (some _), .inr (some _) => isFalse id

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inl_inl {V : Type*} (G : SimpleGraph V) (a b u v : V) (m : ℕ) :
    (subdivideEdgeAttachLeaves G a b m).Adj (.inl u) (.inl v) ↔
      G.Adj u v ∧ s(u, v) ≠ s(a, b) := Iff.rfl

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inl_inr_none {V : Type*} (G : SimpleGraph V) (a b u : V)
    (m : ℕ) :
    (subdivideEdgeAttachLeaves G a b m).Adj (.inl u) (.inr none) ↔ u = a ∨ u = b := Iff.rfl

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inr_none_inl {V : Type*} (G : SimpleGraph V) (a b v : V)
    (m : ℕ) :
    (subdivideEdgeAttachLeaves G a b m).Adj (.inr none) (.inl v) ↔ v = a ∨ v = b := Iff.rfl

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inr_none_some {V : Type*} (G : SimpleGraph V) (a b : V)
    (m : ℕ) (l : Fin m) :
    (subdivideEdgeAttachLeaves G a b m).Adj (.inr none) (.inr (some l)) := trivial

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inr_some_none {V : Type*} (G : SimpleGraph V) (a b : V)
    (m : ℕ) (l : Fin m) :
    (subdivideEdgeAttachLeaves G a b m).Adj (.inr (some l)) (.inr none) := trivial

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inl_inr_some {V : Type*} (G : SimpleGraph V) (a b u : V)
    (m : ℕ) (l : Fin m) :
    ¬ (subdivideEdgeAttachLeaves G a b m).Adj (.inl u) (.inr (some l)) := id

@[simp]
lemma subdivideEdgeAttachLeaves_adj_inr_some_inl {V : Type*} (G : SimpleGraph V) (a b v : V)
    (m : ℕ) (l : Fin m) :
    ¬ (subdivideEdgeAttachLeaves G a b m).Adj (.inr (some l)) (.inl v) := id

/-- Order of `SubdivideAttachVert V m` equals `Fintype.card V + m + 1`. -/
theorem card_subdivideEdgeAttachLeaves (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (SubdivideAttachVert V m) = Fintype.card V + m + 1 := by
  simp only [SubdivideAttachVert, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  omega

/-- Every new pendant vertex `.inr (some l)` is a leaf. -/
theorem isLeaf_subdivideEdgeAttachLeaves_inr_some {V : Type*} (G : SimpleGraph V) (a b : V)
    (m : ℕ) (l : Fin m) :
    (subdivideEdgeAttachLeaves G a b m).IsLeaf (.inr (some l)) := by
  refine ⟨.inr none, trivial, fun y hy ↦ ?_⟩
  rcases y with u | (_ | l')
  · exact False.elim hy
  · rfl
  · exact False.elim hy

/-- Every new pendant vertex `.inr (some l)` has degree `1`. -/
theorem degree_subdivideEdgeAttachLeaves_inr_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (m : ℕ) (l : Fin m) :
    (subdivideEdgeAttachLeaves G a b m).degree (.inr (some l)) = 1 :=
  isLeaf_iff_degree_eq_one.mp (isLeaf_subdivideEdgeAttachLeaves_inr_some G a b m l)

/-- When `a ≠ b`, the subdivision vertex `.inr none` has degree `m + 2`. -/
theorem degree_subdivideEdgeAttachLeaves_inr_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) (m : ℕ) :
    (subdivideEdgeAttachLeaves G a b m).degree (.inr none) = m + 2 := by
  classical
  have hpart :
      (subdivideEdgeAttachLeaves G a b m).neighborFinset (.inr none) =
        insert (.inl a) (insert (.inl b)
          (Finset.univ.image fun l : Fin m ↦ (Sum.inr (some l) : SubdivideAttachVert V m))) := by
    ext (u | (_ | l))
    · simp only [mem_neighborFinset, subdivideEdgeAttachLeaves_adj_inr_none_inl,
        Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, Finset.mem_univ, true_and,
        reduceCtorEq, exists_false, or_false]
    · simp
    · simp
  have ha_mem :
      (.inl a : SubdivideAttachVert V m) ∉
        insert (.inl b)
          (Finset.univ.image fun l : Fin m ↦ (Sum.inr (some l) : SubdivideAttachVert V m)) := by
    simp [hab]
  have hb_mem :
      (.inl b : SubdivideAttachVert V m) ∉
        (Finset.univ.image fun l : Fin m ↦ (Sum.inr (some l) : SubdivideAttachVert V m)) := by
    simp
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem ha_mem,
    Finset.card_insert_of_notMem hb_mem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj (Sum.inr.inj h)),
    Finset.card_fin]

/-- Subdividing an edge `{a, b}` of `G` and attaching `m` leaves to the new vertex preserves the
degree of every original vertex `.inl u`. -/
theorem degree_subdivideEdgeAttachLeaves_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) (m : ℕ) (u : V) :
    (subdivideEdgeAttachLeaves G a b m).degree (.inl u) = G.degree u := by
  classical
  by_cases hua : u = a
  · subst hua
    have hb_mem : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hab
    have hpart :
        (subdivideEdgeAttachLeaves G u b m).neighborFinset (.inl u) =
          insert (.inr none) (((G.neighborFinset u).erase b).image Sum.inl) := by
      ext (v | (_ | l))
      · simp only [mem_neighborFinset, subdivideEdgeAttachLeaves_adj_inl_inl,
          Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_erase,
          Sum.inl.injEq, exists_eq_right, false_or, ne_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨huv, hne⟩
          refine ⟨fun hvb ↦ hne (Or.inl ⟨trivial, hvb⟩), huv⟩
        · rintro ⟨hvb, huv⟩
          refine ⟨huv, fun h ↦ ?_⟩
          rcases h with ⟨_, hvb'⟩ | ⟨_, hvu⟩
          · exact hvb hvb'
          · exact G.loopless.irrefl u (hvu ▸ huv)
      · simp
      · simp
    have hnot : (.inr none : SubdivideAttachVert V m) ∉
        ((G.neighborFinset u).erase b).image Sum.inl := by
      simp
    rw [← card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_erase_of_mem hb_mem,
      card_neighborFinset_eq_degree]
    have hpos : 1 ≤ G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨b, hab⟩
    omega
  · by_cases hub : u = b
    · subst hub
      have ha_mem : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hab.symm
      have hpart :
          (subdivideEdgeAttachLeaves G a u m).neighborFinset (.inl u) =
            insert (.inr none) (((G.neighborFinset u).erase a).image Sum.inl) := by
        ext (v | (_ | l))
        · simp only [mem_neighborFinset, subdivideEdgeAttachLeaves_adj_inl_inl,
            Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_erase,
            Sum.inl.injEq, exists_eq_right, false_or, ne_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨huv, hne⟩
            refine ⟨fun hva ↦ hne (Or.inr ⟨trivial, hva⟩), huv⟩
          · rintro ⟨hva, huv⟩
            refine ⟨huv, fun h ↦ ?_⟩
            rcases h with ⟨_, hvu⟩ | ⟨_, hva'⟩
            · exact G.loopless.irrefl u (hvu ▸ huv)
            · exact hva hva'
        · simp
        · simp
      have hnot : (.inr none : SubdivideAttachVert V m) ∉
          ((G.neighborFinset u).erase a).image Sum.inl := by
        simp
      rw [← card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_erase_of_mem ha_mem,
        card_neighborFinset_eq_degree]
      have hpos : 1 ≤ G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨a, hab.symm⟩
      omega
    · have hpart :
          (subdivideEdgeAttachLeaves G a b m).neighborFinset (.inl u) =
            (G.neighborFinset u).image Sum.inl := by
        ext (v | (_ | l))
        · simp only [mem_neighborFinset, subdivideEdgeAttachLeaves_adj_inl_inl,
            Finset.mem_image, Sum.inl.injEq, exists_eq_right, ne_eq, Sym2.eq_iff]
          tauto
        · simp [hua, hub]
        · simp
      rw [← card_neighborFinset_eq_degree, hpart,
        Finset.card_image_of_injective _ Sum.inl_injective, card_neighborFinset_eq_degree]

/-- Subdividing an edge `{a, b}` of a finite tree `G` and attaching `m` pendant leaves produces a
tree. -/
theorem isTree_subdivideEdgeAttachLeaves {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} (hab : G.Adj a b) (m : ℕ) :
    (subdivideEdgeAttachLeaves G a b m).IsTree := by
  classical
  have := Fintype.ofFinite V
  let G' := subdivideEdgeAttachLeaves G a b m
  have hconn : G'.Connected := by
    have hreach_inl : ∀ u v : V, G'.Reachable (.inl u) (.inl v) := by
      intro u v
      obtain ⟨w⟩ := hG.connected u v
      induction w with
      | nil => exact .refl _
      | @cons x y z hxy _ ih =>
        by_cases heq : s(x, y) = s(a, b)
        · rw [Sym2.eq_iff] at heq
          have hstep : G'.Reachable (.inl x) (.inl y) := by
            rcases heq with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
            · subst hxa hyb
              have h1 : G'.Adj (.inl x) (.inr none) := Or.inl rfl
              have h2 : G'.Adj (.inr none) (.inl y) := Or.inr rfl
              exact (Adj.reachable h1).trans (Adj.reachable h2)
            · subst hxb hya
              have h1 : G'.Adj (.inl x) (.inr none) := Or.inr rfl
              have h2 : G'.Adj (.inr none) (.inl y) := Or.inl rfl
              exact (Adj.reachable h1).trans (Adj.reachable h2)
          exact hstep.trans ih
        · exact (Adj.reachable (⟨hxy, heq⟩ : G'.Adj (.inl x) (.inl y))).trans ih
    have hto_a : ∀ z : SubdivideAttachVert V m, G'.Reachable z (.inl a) := by
      rintro (u | (_ | l))
      · exact hreach_inl u a
      · have h1 : G'.Adj (.inr none) (.inl a) := Or.inl rfl
        exact Adj.reachable h1
      · have h1 : G'.Adj (.inr (some l)) (.inr none) := trivial
        have h2 : G'.Adj (.inr none) (.inl a) := Or.inl rfl
        exact (Adj.reachable h1).trans (Adj.reachable h2)
    refine ⟨fun x y ↦ (hto_a x).trans (hto_a y).symm⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hG_edges : G.edgeFinset.card + 1 = Fintype.card V := by
    have hc := (isTree_iff_connected_and_card.mp hG).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hc
    exact hc
  have hsum_G : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_G' : ∑ x : SubdivideAttachVert V m, G'.degree x = 2 * G'.edgeFinset.card :=
    G'.sum_degrees_eq_twice_card_edges
  dsimp only [G'] at hsum_G'
  rw [Fintype.sum_sum_type, Fintype.sum_option,
    degree_subdivideEdgeAttachLeaves_inr_none G hab.ne m] at hsum_G'
  simp only [degree_subdivideEdgeAttachLeaves_inl G hab m,
    degree_subdivideEdgeAttachLeaves_inr_some G a b m,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_G'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_subdivideEdgeAttachLeaves]
  omega

end SubdivideAttach

/-! ### 2. The Family `TT⁰_opt(k)` and Forward Evaluation (`\label{lem:TT0opt}`) -/

section TtZeroOptFamily

/-- Vertex type of `TT⁰_opt(k)` obtained by subdividing one `(2, Δ)` spine edge of `TT¹_opt(k)`
and attaching `Δ - 2` pendant leaves to the subdivision vertex. -/
abbrev TtZeroOptPaperVert (Δ k : ℕ) : Type :=
  SubdivideAttachVert (TtOneOptVert Δ k) (Δ - 2)

/-- Members of the paper's extremal family `TT⁰_opt(k)` (`k ≥ 2`), indexed by `r : Fin (k - 1)`
corresponding to subdividing the spine edge `v_{2r+3} v_{2r+4}` (`0`-indexed `2*(r+1)` and
`2*(r+1)+1`) of `TT¹_opt(k)` and attaching `Δ - 2` pendant leaves. -/
def ttZeroOptPaper (Δ k : ℕ) (r : Fin (k - 1)) : SimpleGraph (TtZeroOptPaperVert Δ k) :=
  subdivideEdgeAttachLeaves (ttOneOpt Δ k)
    (.inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩)
    (.inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩)
    (Δ - 2)

/-- Decidability of adjacency in `ttZeroOptPaper Δ k r`. -/
instance instDecidableRelTtZeroOptPaperAdj (Δ k : ℕ) (r : Fin (k - 1)) :
    DecidableRel (ttZeroOptPaper Δ k r).Adj :=
  instDecidableRelSubdivideEdgeAttachLeavesAdj _ _ _ _

@[simp]
lemma ttZeroOptPaper_adj_inl_inl (Δ k : ℕ) (r : Fin (k - 1)) (u v : TtOneOptVert Δ k) :
    (ttZeroOptPaper Δ k r).Adj (.inl u) (.inl v) ↔
      (ttOneOpt Δ k).Adj u v ∧
        s(u, v) ≠ s(.inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩,
          .inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩) :=
  Iff.rfl

@[simp]
lemma ttZeroOptPaper_adj_inl_inr_none (Δ k : ℕ) (r : Fin (k - 1)) (u : TtOneOptVert Δ k) :
    (ttZeroOptPaper Δ k r).Adj (.inl u) (.inr none) ↔
      u = .inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩ ∨
        u = .inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩ :=
  Iff.rfl

@[simp]
lemma ttZeroOptPaper_adj_inr_none_inl (Δ k : ℕ) (r : Fin (k - 1)) (v : TtOneOptVert Δ k) :
    (ttZeroOptPaper Δ k r).Adj (.inr none) (.inl v) ↔
      v = .inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩ ∨
        v = .inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩ :=
  Iff.rfl

@[simp]
lemma ttZeroOptPaper_adj_inr_none_inr_none (Δ k : ℕ) (r : Fin (k - 1)) :
    ¬ (ttZeroOptPaper Δ k r).Adj (.inr none) (.inr none) :=
  (ttZeroOptPaper Δ k r).loopless.irrefl _

/-- Order of `ttZeroOptPaper Δ k r` equals `Δ * (k + 1)` whenever `2 ≤ Δ`. -/
theorem card_ttZeroOptPaper {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) :
    Fintype.card (TtZeroOptPaperVert Δ k) = Δ * (k + 1) := by
  rw [card_subdivideEdgeAttachLeaves, card_ttOneOpt hΔ k]
  have hmul : Δ * k + 1 + (Δ - 2) + 1 = Δ * (k + 1) := by
    calc Δ * k + 1 + (Δ - 2) + 1 = Δ * k + (Δ - 2 + 2) := by omega
      _ = Δ * k + Δ := by rw [Nat.sub_add_cancel hΔ]
      _ = Δ * (k + 1) := by ring
  exact hmul

/-- Every `ttZeroOptPaper Δ k r` (`1 ≤ k`) is a tree. -/
theorem isTree_ttZeroOptPaper (Δ k : ℕ) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).IsTree := by
  have hr := r.2
  refine isTree_subdivideEdgeAttachLeaves (isTree_ttOneOpt Δ k) ?_ (Δ - 2)
  rw [ttOneOpt_adj_inl_inl, pathGraph_adj]
  dsimp
  omega

/-- Maximum degree of `ttZeroOptPaper Δ k r` equals `Δ` for `4 ≤ Δ` and `2 ≤ k`. -/
theorem maxDegree_ttZeroOptPaper {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).maxDegree = Δ := by
  have hr := r.2
  let a : TtOneOptVert Δ k := .inl ⟨2 * (r.1 + 1), by omega⟩
  let b : TtOneOptVert Δ k := .inl ⟨2 * (r.1 + 1) + 1, by omega⟩
  have hadj : (ttOneOpt Δ k).Adj a b := by
    rw [ttOneOpt_adj_inl_inl, pathGraph_adj]
    dsimp [a, b]
    omega
  refine le_antisymm ((ttZeroOptPaper Δ k r).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_) ?_
  · rcases x with u | (_ | l)
    · have hdu : (ttZeroOptPaper Δ k r).degree (.inl u) = (ttOneOpt Δ k).degree u :=
        degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hadj (Δ - 2) u
      rw [hdu]
      exact (ttOneOpt Δ k).degree_le_maxDegree u |>.trans (maxDegree_ttOneOpt hΔ (by omega)).le
    · have hds : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ - 2 + 2 :=
        degree_subdivideEdgeAttachLeaves_inr_none (ttOneOpt Δ k) hadj.ne (Δ - 2)
      omega
    · have hdl : (ttZeroOptPaper Δ k r).degree (.inr (some l)) = 1 :=
        degree_subdivideEdgeAttachLeaves_inr_some (ttOneOpt Δ k) a b (Δ - 2) l
      omega
  · have hle : (ttZeroOptPaper Δ k r).degree (.inr none) ≤ (ttZeroOptPaper Δ k r).maxDegree :=
      (ttZeroOptPaper Δ k r).degree_le_maxDegree (.inr none)
    have hds : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ - 2 + 2 :=
      degree_subdivideEdgeAttachLeaves_inr_none (ttOneOpt Δ k) hadj.ne (Δ - 2)
    omega

private lemma ttZeroOptPaper_spine_edge_adj {Δ k : ℕ} (r : Fin (k - 1)) :
    (ttOneOpt Δ k).Adj
      (.inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩)
      (.inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩) := by
  have hr := r.2
  rw [ttOneOpt_adj_inl_inl, pathGraph_adj]
  dsimp
  omega

private lemma degree_ttZeroOptPaper_inr_none {Δ k : ℕ} (hΔ : 4 ≤ Δ) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).degree (.inr none) = Δ := by
  have hds0 : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ - 2 + 2 :=
    degree_subdivideEdgeAttachLeaves_inr_none (ttOneOpt Δ k)
      (ttZeroOptPaper_spine_edge_adj r).ne (Δ - 2)
  omega

private lemma degree_ttZeroOptPaper_spine_hi {Δ k : ℕ} (hΔ : 4 ≤ Δ) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).degree
      (.inl (.inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩)) = Δ := by
  have hr := r.2
  have hdu : (ttZeroOptPaper Δ k r).degree
      (.inl (.inl ⟨2 * (r.1 + 1) + 1, by omega⟩)) =
      (ttOneOpt Δ k).degree (.inl ⟨2 * (r.1 + 1) + 1, by omega⟩) :=
    degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k)
      (ttZeroOptPaper_spine_edge_adj r) (Δ - 2) _
  rw [hdu]
  exact degree_ttOneOpt_inl_odd (Δ := Δ) (by omega) k ⟨2 * (r.1 + 1) + 1, by omega⟩
    (by dsimp; omega)

/-- Edge-degree profile of `ttZeroOptPaper Δ k r` (`4 ≤ Δ`, `2 ≤ k`): the unique `(Δ, Δ)` edge is
`s(.inr none, .inl (.inl ⟨2 * (r.1 + 1) + 1, _⟩))`, and every other edge has endpoint degrees
`{1, Δ}` or `{2, Δ}`. -/
theorem ttZeroOptPaper_adj_degree_cases {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1))
    {x y : TtZeroOptPaperVert Δ k} (hxy : (ttZeroOptPaper Δ k r).Adj x y) :
    s(x, y) =
        s(.inr none, .inl (.inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩)) ∨
      ((ttZeroOptPaper Δ k r).degree x = 1 ∧ (ttZeroOptPaper Δ k r).degree y = Δ) ∨
      ((ttZeroOptPaper Δ k r).degree x = Δ ∧ (ttZeroOptPaper Δ k r).degree y = 1) ∨
      ((ttZeroOptPaper Δ k r).degree x = 2 ∧ (ttZeroOptPaper Δ k r).degree y = Δ) ∨
      ((ttZeroOptPaper Δ k r).degree x = Δ ∧ (ttZeroOptPaper Δ k r).degree y = 2) := by
  have hr := r.2
  let a : TtOneOptVert Δ k := .inl ⟨2 * (r.1 + 1), by omega⟩
  let b : TtOneOptVert Δ k := .inl ⟨2 * (r.1 + 1) + 1, by omega⟩
  have hab : (ttOneOpt Δ k).Adj a b := ttZeroOptPaper_spine_edge_adj r
  have hda : (ttOneOpt Δ k).degree a = 2 :=
    degree_ttOneOpt_inl_even_internal Δ k ⟨2 * (r.1 + 1), by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hds : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ :=
    degree_ttZeroOptPaper_inr_none hΔ r
  rcases x with u | (_ | l) <;> rcases y with v | (_ | l')
  · dsimp [ttZeroOptPaper] at hxy
    rw [subdivideEdgeAttachLeaves_adj_inl_inl] at hxy
    have hdu : (ttZeroOptPaper Δ k r).degree (.inl u) = (ttOneOpt Δ k).degree u :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) u
    have hdv : (ttZeroOptPaper Δ k r).degree (.inl v) = (ttOneOpt Δ k).degree v :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) v
    rw [hdu, hdv]
    exact Or.inr (ttOneOpt_adj_degree_cases hΔ (by omega) hxy.1)
  · dsimp [ttZeroOptPaper] at hxy
    rw [subdivideEdgeAttachLeaves_adj_inl_inr_none] at hxy
    have hdu : (ttZeroOptPaper Δ k r).degree (.inl u) = (ttOneOpt Δ k).degree u :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) u
    rw [hdu]
    rcases hxy with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hds⟩)))
    · left
      rw [Sym2.eq_swap]
  · exact False.elim hxy
  · dsimp [ttZeroOptPaper] at hxy
    rw [subdivideEdgeAttachLeaves_adj_inr_none_inl] at hxy
    have hdv : (ttZeroOptPaper Δ k r).degree (.inl v) = (ttOneOpt Δ k).degree v :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) v
    rw [hdv]
    rcases hxy with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hds, hda⟩)))
    · exact Or.inl rfl
  · exact False.elim hxy
  · have hdl : (ttZeroOptPaper Δ k r).degree (.inr (some l')) = 1 :=
      degree_subdivideEdgeAttachLeaves_inr_some (ttOneOpt Δ k) a b (Δ - 2) l'
    exact Or.inr (Or.inr (Or.inl ⟨hds, hdl⟩))
  · exact False.elim hxy
  · have hdl : (ttZeroOptPaper Δ k r).degree (.inr (some l)) = 1 :=
      degree_subdivideEdgeAttachLeaves_inr_some (ttOneOpt Δ k) a b (Δ - 2) l
    exact Or.inr (Or.inl ⟨hdl, hds⟩)
  · exact False.elim hxy

/-- `ttZeroOptPaper Δ k r` (`4 ≤ Δ`, `2 ≤ k`) has `edgeDegreePairCount Δ Δ = 1`. -/
theorem edgeDegreePairCount_ttZeroOptPaper_max_max {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).edgeDegreePairCount Δ Δ = 1 := by
  classical
  have hr := r.2
  let b : TtOneOptVert Δ k := .inl ⟨2 * (r.1 + 1) + 1, by omega⟩
  have hdb : (ttZeroOptPaper Δ k r).degree (.inl b) = Δ :=
    degree_ttZeroOptPaper_spine_hi hΔ r
  have hds : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ :=
    degree_ttZeroOptPaper_inr_none hΔ r
  have hfilt :
      ((ttZeroOptPaper Δ k r).edgeFinset.filter fun e ↦
        Sym2.map (fun v ↦ (ttZeroOptPaper Δ k r).degree v) e = s(Δ, Δ)) =
        {s(.inr none, .inl b)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
      change ((ttZeroOptPaper Δ k r).Adj x y ∧
        s((ttZeroOptPaper Δ k r).degree x, (ttZeroOptPaper Δ k r).degree y) = s(Δ, Δ)) ↔
        s(x, y) = s(.inr none, .inl b)
      rw [Sym2.eq_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩⟩
        · rcases ttZeroOptPaper_adj_degree_cases hΔ hk r hxy with
            heq | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
          · exact Sym2.eq_iff.mp heq
          · omega
          · omega
          · omega
          · omega
        · rcases ttZeroOptPaper_adj_degree_cases hΔ hk r hxy with
            heq | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
          · exact Sym2.eq_iff.mp heq
          · omega
          · omega
          · omega
          · omega
      · intro heq
        have hadj : (ttZeroOptPaper Δ k r).Adj (.inr none) (.inl b) := Or.inr rfl
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ⟨hds, hdb⟩⟩
        · exact ⟨hadj.symm, Or.inl ⟨hdb, hds⟩⟩
  rw [edgeDegreePairCount_def, hfilt, Finset.card_singleton]

/-- Forward evaluation of Lemma `\label{lem:TT0opt}`: `treePenalty Δ (ttZeroOptPaper Δ k r) =
sigmaDualSlack Δ Δ Δ` for `4 ≤ Δ` and `2 ≤ k`. -/
theorem treePenalty_ttZeroOptPaper {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1)) :
    treePenalty Δ (ttZeroOptPaper Δ k r) = sigmaDualSlack Δ Δ Δ := by
  have hdvd : Δ ∣ Fintype.card (TtZeroOptPaperVert Δ k) := ⟨k + 1, card_ttZeroOptPaper (by omega) k⟩
  refine (treePenalty_eq_sigmaDualSlack_self_iff hΔ (isTree_ttZeroOptPaper Δ k r)
    (maxDegree_ttZeroOptPaper hΔ hk r) hdvd).mpr ?_
  refine ⟨edgeDegreePairCount_ttZeroOptPaper_max_max hΔ hk r, ?_⟩
  intro i _ j hj h1 h2 hΔΔ
  have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
  rw [edgeDegreePairCount_eq_zero_iff]
  rintro x y hxy ⟨hx, hy⟩
  rcases ttZeroOptPaper_adj_degree_cases hΔ hk r hxy with
    heq | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
  · have hdb := degree_ttZeroOptPaper_spine_hi hΔ r
    have hds := degree_ttZeroOptPaper_inr_none hΔ r
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · omega
  · omega
  · omega
  · omega

/-- Exact $\sigma$-irregularity index of `ttZeroOptPaper Δ k r` for `4 ≤ Δ` and `2 ≤ k`. -/
theorem sigmaIndex_ttZeroOptPaper {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).sigmaIndex =
      ((Δ * (k + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
        ((Δ * (k + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ := by
  have hmax := maxDegree_ttZeroOptPaper hΔ hk r
  have hcard := card_ttZeroOptPaper (by omega : 2 ≤ Δ) k
  rw [sigmaIndex_eq_dual_sub_treePenalty (isTree_ttZeroOptPaper Δ k r) hmax.le,
    treePenalty_ttZeroOptPaper hΔ hk r, hcard]
  have hsub : ((Δ * (k + 1) - 1 : ℕ) : ℝ) = ((Δ * (k + 1) : ℕ) : ℝ) - 1 := by
    have : 1 ≤ Δ * (k + 1) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hsub]

end TtZeroOptFamily

/-! ### 3. Sharp `σ`-Bound for `n = Δ(k + 1)` and Boundary/Converse Counterexamples -/

section ZeroModExtremalityAndCounterexamples

/-- Sharp $\sigma$-irregularity upper bound for finite trees of order `n = Δ * (k + 1)` (`4 ≤ Δ`,
`1 ≤ k`): `T.sigmaIndex ≤ n * λ_Δ + (n - 1) * μ_Δ - F(Δ, Δ)`. -/
theorem sigmaIndex_le_zeroMod_bound_of_card_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex ≤
      ((Δ * (k + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
        ((Δ * (k + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ := by
  have h4 : 4 ≤ Δ * (k + 1) := Nat.mul_le_mul hΔ (by omega : 1 ≤ k + 1)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdvd : Δ ∣ Fintype.card V := ⟨k + 1, hcard⟩
  have hle := sigmaIndex_le_dual_sub_slack_of_dvd hΔ hT hmax hdvd
  rw [hcard] at hle
  have hsub : ((Δ * (k + 1) - 1 : ℕ) : ℝ) = ((Δ * (k + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ * (k + 1)), Nat.cast_one]
  rwa [hsub]

/-- Equality in `sigmaIndex_le_zeroMod_bound_of_card_eq` holds if and only if
`treePenalty Δ T = sigmaDualSlack Δ Δ Δ`. -/
theorem sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex =
        ((Δ * (k + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
          ((Δ * (k + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ ↔
      treePenalty Δ T = sigmaDualSlack Δ Δ Δ := by
  have h4 : 4 ≤ Δ * (k + 1) := Nat.mul_le_mul hΔ (by omega : 1 ≤ k + 1)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdvd : Δ ∣ Fintype.card V := ⟨k + 1, hcard⟩
  have heq := sigmaIndex_eq_dual_sub_slack_iff_of_dvd hΔ hT hmax hdvd
  rw [hcard] at heq
  have hsub : ((Δ * (k + 1) - 1 : ℕ) : ℝ) = ((Δ * (k + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ * (k + 1)), Nat.cast_one]
  rw [hsub, heq, ← treePenalty_eq_sigmaDualSlack_self_iff hΔ hT hmax hdvd]

/-- Sharp $\sigma$-irregularity upper bound against `ttZeroOptPaper Δ k r` for `4 ≤ Δ` and `2 ≤ k`:
`T.sigmaIndex ≤ (ttZeroOptPaper Δ k r).sigmaIndex`. -/
theorem sigmaIndex_le_ttZeroOptPaper_of_card_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ) (r : Fin (k - 1)) :
    T.sigmaIndex ≤ (ttZeroOptPaper Δ k r).sigmaIndex := by
  rw [sigmaIndex_ttZeroOptPaper hΔ hk r]
  exact sigmaIndex_le_zeroMod_bound_of_card_eq hΔ (by omega) hT hcard hmax

/-- Equality `T.sigmaIndex = (ttZeroOptPaper Δ k r).sigmaIndex` holds if and only if
`treePenalty Δ T = sigmaDualSlack Δ Δ Δ`. -/
theorem sigmaIndex_eq_ttZeroOptPaper_iff_treePenalty_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (hT : T.IsTree) (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ)
    (r : Fin (k - 1)) :
    T.sigmaIndex = (ttZeroOptPaper Δ k r).sigmaIndex ↔
      treePenalty Δ T = sigmaDualSlack Δ Δ Δ := by
  rw [sigmaIndex_ttZeroOptPaper hΔ hk r]
  exact sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq hΔ (by omega) hT hcard hmax

/-- At `k = 1` (`n = 2 * Δ`), the index type `Fin (1 - 1)` of `ttZeroOptPaper Δ 1` is empty. -/
theorem isEmpty_ttZeroOptPaper_index_one : IsEmpty (Fin (1 - 1)) :=
  Fin.isEmpty

/-- At `k = 1` (`n = 2 * Δ`), the balanced double star `doubleStar (Δ - 1) (Δ - 1)` attains the
exact maximum $\sigma$-irregularity for `n = Δ * (1 + 1)`. -/
theorem doubleStar_sigmaIndex_eq_zeroMod_bound {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    (doubleStar (Δ - 1) (Δ - 1)).sigmaIndex =
      ((Δ * (1 + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
        ((Δ * (1 + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ := by
  have hcard : Fintype.card (Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1))) = Δ * (1 + 1) := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  have hmax : (doubleStar (Δ - 1) (Δ - 1)).maxDegree = Δ := by
    refine le_antisymm ((doubleStar (Δ - 1) (Δ - 1)).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_)
      ?_
    · rcases x with (_ | i) | (_ | j)
      · rw [degree_doubleStar_inl_none]
        omega
      · rw [degree_doubleStar_inl_some]
        omega
      · rw [degree_doubleStar_inr_none]
        omega
      · rw [degree_doubleStar_inr_some]
        omega
    · have hle := (doubleStar (Δ - 1) (Δ - 1)).degree_le_maxDegree (.inl none)
      rw [degree_doubleStar_inl_none] at hle
      omega
  exact (sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq hΔ le_rfl (isTree_doubleStar _ _) hcard
    hmax).mpr (doubleStar_treePenalty_eq_sigmaDualSlack_self hΔ).2.2.2.2.1

/-- Vertex type of the 16-vertex counterexample `ttZeroOptPendantSubdivExample` (`k = 3, Δ = 4`). -/
abbrev TtZeroOptPendantSubdivVert : Type :=
  TtZeroOptPaperVert 4 3

/-- Explicit 16-vertex tree (`k = 3, Δ = 4, n = 16`) obtained from `TT¹_opt(3)` by subdividing a
pendant `(1, 4)` edge of the central degree-`4` vertex `v_4` (`0`-indexed `.inl 3`) and attaching
`2` pendant leaves: it attains `P(T) = F(4, 4)` yet has a degree-`4` vertex with `1` leaf and `2`
degree-`2` neighbors, so it is not in `TT⁰_opt(3)`. -/
def ttZeroOptPendantSubdivExample : SimpleGraph TtZeroOptPendantSubdivVert :=
  subdivideEdgeAttachLeaves (ttOneOpt 4 3)
    (.inl ⟨3, by decide⟩)
    (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))
    2

instance instDecidableRelTtZeroOptPendantSubdivAdj :
    DecidableRel ttZeroOptPendantSubdivExample.Adj :=
  instDecidableRelSubdivideEdgeAttachLeavesAdj _ _ _ _

/-- `ttZeroOptPendantSubdivExample` is a tree. -/
theorem isTree_ttZeroOptPendantSubdivExample : ttZeroOptPendantSubdivExample.IsTree :=
  have hadj : (ttOneOpt 4 3).Adj
      (.inl ⟨3, by decide⟩) (.inr (⟨1, by decide⟩, ⟨0, by decide⟩)) := rfl
  isTree_subdivideEdgeAttachLeaves (isTree_ttOneOpt 4 3) hadj 2

/-- `ttZeroOptPendantSubdivExample` has order `16`, maximum degree `4`, and
`treePenalty 4 = sigmaDualSlack 4 4 4`. -/
theorem ttZeroOptPendantSubdivExample_props :
    Fintype.card TtZeroOptPendantSubdivVert = 4 * (3 + 1) ∧
      ttZeroOptPendantSubdivExample.maxDegree = 4 ∧
      treePenalty 4 ttZeroOptPendantSubdivExample = sigmaDualSlack 4 4 4 := by
  refine ⟨by decide, by decide, ?_⟩
  have hdvd : 4 ∣ Fintype.card TtZeroOptPendantSubdivVert := ⟨4, by decide⟩
  refine (treePenalty_eq_sigmaDualSlack_self_iff le_rfl isTree_ttZeroOptPendantSubdivExample
    (by decide) hdvd).mpr ?_
  refine ⟨by decide, ?_⟩
  intro i _ j hj h1 h2 h44
  revert i j
  decide

/-- `ttZeroOptPendantSubdivExample` is not isomorphic to `ttZeroOptPaper 4 3 r` for any
`r : Fin 2` (its vertex `.inl (.inl 3)` has degree `4` and only `1` leaf neighbor, whereas every
degree-`4` vertex of `ttZeroOptPaper 4 3 r` has at least `2` leaf neighbors). -/
theorem isEmpty_ttZeroOptPendantSubdivExample_iso (r : Fin 2) :
    IsEmpty (ttZeroOptPendantSubdivExample ≃g ttZeroOptPaper 4 3 r) := by
  refine ⟨fun e ↦ ?_⟩
  let v₀ : TtZeroOptPendantSubdivVert := .inl (.inl ⟨3, by decide⟩)
  have hv₀ : (ttZeroOptPaper 4 3 r).degree (e v₀) = 4 := by
    rw [e.degree_eq]
    decide
  have hleaves_le :
      ((ttZeroOptPaper 4 3 r).neighborFinset (e v₀) |>.filter
        fun u ↦ (ttZeroOptPaper 4 3 r).degree u = 1).card ≤ 1 := by
    have hcard_eq :
        ((ttZeroOptPaper 4 3 r).neighborFinset (e v₀) |>.filter
          fun u ↦ (ttZeroOptPaper 4 3 r).degree u = 1).card =
        (ttZeroOptPendantSubdivExample.neighborFinset v₀ |>.filter
          fun u ↦ ttZeroOptPendantSubdivExample.degree u = 1).card := by
      refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, mem_neighborFinset] at hu ⊢
        refine ⟨?_, ?_⟩
        · rw [← e.map_rel_iff]
          simpa using hu.1
        · rw [e.symm.degree_eq]
          simpa using hu.2
      · intro u₁ _ u₂ _ h
        exact e.symm.injective h
      · intro u hu
        simp only [Finset.mem_filter, mem_neighborFinset] at hu
        refine ⟨e u, ?_, e.symm_apply_apply u⟩
        simp only [Finset.mem_filter, mem_neighborFinset, e.map_rel_iff, e.degree_eq]
        exact hu
    rw [hcard_eq]
    decide
  have hleaves_ge : ∀ (r' : Fin 2) (w : TtZeroOptPaperVert 4 3),
      (ttZeroOptPaper 4 3 r').degree w = 4 →
      2 ≤ ((ttZeroOptPaper 4 3 r').neighborFinset w |>.filter
        fun u ↦ (ttZeroOptPaper 4 3 r').degree u = 1).card := by
    decide
  have hge := hleaves_ge r (e v₀) hv₀
  omega

end ZeroModExtremalityAndCounterexamples

end Papers.arxiv_2602_14241
