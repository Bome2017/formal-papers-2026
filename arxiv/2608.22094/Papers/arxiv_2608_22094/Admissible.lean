module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, "Almost Every Graph Is
   Reconstructible from Its Token Graphs", arXiv:2608.22094, https://arxiv.org/abs/2608.22094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.TokenGraph

import Mathlib.Data.Finset.SymmDiff


/-!
# Admissible Augmentation and Commutation with Token Graphs

This module formalizes the admissible augmentation construction and the commutation lemma from
Yuanming Luo's *"Almost Every Graph Is Reconstructible from Its Token Graphs"* (`arXiv:2608.22094`):

1. **Admissible pairs, admissible augmentation, and token-graph reconstruction**:
   - `Papers.arxiv_2608_22094.admissiblePair` and `Papers.arxiv_2608_22094.admissibleEdgeSet`:
     distinct vertices `u ≠ v` (and unordered pairs `s(u, v)`) with at least `5` common neighbors
     (`5 ≤ G.commonNeighborCount u v`), representing $A(G)$.
   - `Papers.arxiv_2608_22094.admissibleAugment` and
     `Papers.arxiv_2608_22094.edgeSet_admissibleAugment`: the augmented graph
     `C(G) = (V, E(G) ∪ A(G))`.
   - `Papers.arxiv_2608_22094.TokenGraphReconstructible`: `F_k(G) ≃g F_k(H)` implies `G ≃g H`
     for all `1 ≤ k < |V(G)|`.
2. **Commutation Lemma (`lem:commutation`)**:
   - `Papers.arxiv_2608_22094.admissibleAugment_tokenGraph`: `C(F_k(G)) = F_k(C(G))` for every
     finite simple graph `G` and every `k : ℕ`.

## Main declarations

- `Papers.arxiv_2608_22094.admissiblePair`, `Papers.arxiv_2608_22094.admissibleEdgeSet`,
  `Papers.arxiv_2608_22094.admissibleAugment`,
  `Papers.arxiv_2608_22094.edgeSet_admissibleAugment`,
  `Papers.arxiv_2608_22094.admissibleAugmentIso`,
  `Papers.arxiv_2608_22094.TokenGraphReconstructible`
- `Papers.arxiv_2608_22094.admissibleAugment_tokenGraph`

## Source correspondence

Corresponds to `proofread_token_graphs.tex` (`arXiv:2608.22094`):
- Lines 23, 29, 33: `admissiblePair`, `admissibleEdgeSet`, `admissibleAugment`,
  `edgeSet_admissibleAugment`, `TokenGraphReconstructible`.
- `\label{lem:commutation}` (lines 35–47): `admissibleAugment_tokenGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22094

open Finset SimpleGraph
open scoped symmDiff

/-! ### 1. Admissible Pairs, Admissible Augmentation, and Reconstruction Property -/

section Definitions

variable {V W U : Type*}

/-- A pair of vertices `(u, v)` is **admissible** in a finite simple graph `G` if `u ≠ v` and `u`
and `v` have at least `5` common neighbors (`|N_G(u) ∩ N_G(v)| ≥ 5`). -/
def admissiblePair [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Prop :=
  u ≠ v ∧ 5 ≤ G.commonNeighborCount u v

/-- Definitional unfolding of `admissiblePair`. -/
theorem admissiblePair_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    admissiblePair G u v = (u ≠ v ∧ 5 ≤ G.commonNeighborCount u v) := by
  rfl

/-- Membership equivalence for `admissiblePair`. -/
@[simp]
theorem admissiblePair_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    admissiblePair G u v ↔ u ≠ v ∧ 5 ≤ G.commonNeighborCount u v := by
  rfl

/-- `admissiblePair` is symmetric in `u` and `v`. -/
theorem admissiblePair_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : admissiblePair G u v) : admissiblePair G v u :=
  ⟨h.1.symm, by rw [commonNeighborCount_symm]; exact h.2⟩

/-- The set `A(G)` of all unordered admissible vertex pairs `{u, v}` of a finite simple graph `G`,
consisting of pairs `s(u, v)` with `u ≠ v` and at least `5` common neighbors in `G`. -/
def admissibleEdgeSet [Fintype V] (G : SimpleGraph V) : Set (Sym2 V) :=
  {e | ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧
    5 ≤ @commonNeighborCount V G _ (Classical.decRel G.Adj) u v}

/-- Definitional unfolding of `admissibleEdgeSet`. -/
theorem admissibleEdgeSet_def [Fintype V] (G : SimpleGraph V) :
    admissibleEdgeSet G = {e | ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧
      5 ≤ @commonNeighborCount V G _ (Classical.decRel G.Adj) u v} := by
  rfl

private lemma commonNeighborCount_classical_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    @commonNeighborCount V G _ (Classical.decRel G.Adj) u v = G.commonNeighborCount u v := by
  have h1 := @commonNeighborCount_eq_fintype_card V G _ (Classical.decRel G.Adj) u v
  have h2 := G.commonNeighborCount_eq_fintype_card u v
  exact h1.trans ((congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans h2.symm)

/-- Membership of `s(u, v)` in `admissibleEdgeSet G` is equivalent to `admissiblePair G u v`. -/
@[simp]
theorem mk_mem_admissibleEdgeSet_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    s(u, v) ∈ admissibleEdgeSet G ↔ admissiblePair G u v := by
  rw [admissibleEdgeSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, heq, hne, hge⟩
    rw [commonNeighborCount_classical_eq] at hge
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, hge⟩
    · exact admissiblePair_symm ⟨hne, hge⟩
  · rintro ⟨hne, hge⟩
    exact ⟨u, v, rfl, hne, by rwa [commonNeighborCount_classical_eq]⟩

/-- The **admissible augmentation** `C(G) = (V, E(G) ∪ A(G))` of a finite simple graph `G`,
obtained by joining all pairs of distinct vertices with at least `5` common neighbors. -/
def admissibleAugment [Fintype V] (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨
    (u ≠ v ∧ 5 ≤ @commonNeighborCount V G _ (Classical.decRel G.Adj) u v)
  symm.symm _ _ h := by
    classical
    rcases h with hadj | ⟨hne, hc⟩
    · exact Or.inl hadj.symm
    · refine Or.inr ⟨hne.symm, ?_⟩
      rw [commonNeighborCount_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc ⊢
      rwa [G.commonNeighbors_symm] at hc
  loopless.irrefl _ h := h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl

/-- Characterization of `admissibleAugment` adjacency in terms of `admissiblePair`. -/
theorem admissibleAugment_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (admissibleAugment G).Adj u v ↔ G.Adj u v ∨ admissiblePair G u v := by
  change (G.Adj u v ∨
      (u ≠ v ∧ 5 ≤ @commonNeighborCount V G _ (Classical.decRel G.Adj) u v)) ↔
    G.Adj u v ∨ admissiblePair G u v
  rw [commonNeighborCount_classical_eq, admissiblePair_def]

/-- Adjacency characterization of `admissibleAugment`. -/
@[simp]
theorem admissibleAugment_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (admissibleAugment G).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ 5 ≤ G.commonNeighborCount u v) :=
  (admissibleAugment_def G u v).trans (by rw [admissiblePair_iff])

/-- The edge set of `admissibleAugment G` equals `G.edgeSet ∪ admissibleEdgeSet G`. -/
@[simp]
theorem edgeSet_admissibleAugment [Fintype V] (G : SimpleGraph V) :
    (admissibleAugment G).edgeSet = G.edgeSet ∪ admissibleEdgeSet G := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [Set.mem_union, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
      mk_mem_admissibleEdgeSet_iff, admissibleAugment_def]

/-- `G` is a spanning subgraph of `admissibleAugment G`. -/
theorem le_admissibleAugment [Fintype V] (G : SimpleGraph V) : G ≤ admissibleAugment G := by
  exact fun _ _ hadj ↦ Or.inl hadj

/-- `admissibleAugment` of the complete graph is the complete graph. -/
@[simp]
theorem admissibleAugment_top [Fintype V] :
    admissibleAugment (⊤ : SimpleGraph V) = ⊤ := by
  exact top_unique fun _ _ hadj ↦ Or.inl hadj

/-- Every graph isomorphism `e : G ≃g H` induces an isomorphism
`admissibleAugment G ≃g admissibleAugment H` on the same underlying bijection. -/
def admissibleAugmentIso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : admissibleAugment G ≃g admissibleAugment H where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    classical
    have hcount : ∀ a b : V, G.commonNeighborCount a b = H.commonNeighborCount (e a) (e b) := by
      intro a b
      rw [commonNeighborCount_eq_fintype_card, commonNeighborCount_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, by
            rw [mem_commonNeighbors] at hw ⊢
            exact ⟨e.map_rel_iff.mpr hw.1, e.map_rel_iff.mpr hw.2⟩⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
            rw [mem_commonNeighbors] at hw ⊢
            exact ⟨by simpa using e.symm.map_rel_iff.mpr hw.1,
              by simpa using e.symm.map_rel_iff.mpr hw.2⟩⟩
          left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
    rw [admissibleAugment_adj, admissibleAugment_adj]
    simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff, ne_eq, e.injective.eq_iff, hcount]

/-- Pointwise evaluation of `admissibleAugmentIso`. -/
@[simp]
theorem admissibleAugmentIso_apply [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    admissibleAugmentIso e v = e v := by
  rfl

/-- Pointwise evaluation of `(admissibleAugmentIso e).symm`. -/
@[simp]
theorem admissibleAugmentIso_symm_apply [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (w : W) :
    (admissibleAugmentIso e).symm w = e.symm w := by
  rfl

/-- `admissibleAugmentIso` preserves the identity isomorphism. -/
@[simp]
theorem admissibleAugmentIso_refl [Fintype V] (G : SimpleGraph V) :
    admissibleAugmentIso (SimpleGraph.Iso.refl : G ≃g G) = SimpleGraph.Iso.refl := by
  ext v; rfl

/-- `admissibleAugmentIso` respects composition of graph isomorphisms. -/
@[simp]
theorem admissibleAugmentIso_trans [Fintype V] [Fintype W] [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (e₁ : G ≃g H) (e₂ : H ≃g K) :
    admissibleAugmentIso (e₁.trans e₂) =
      (admissibleAugmentIso e₁).trans (admissibleAugmentIso e₂) := by
  ext v; rfl

/-- A finite simple graph `G` satisfies the **token graph reconstruction property** (with target
graphs in universe `v`) if for every `1 ≤ k < |V(G)|` and every finite simple graph `H`,
`F_k(G) ≃g F_k(H)` implies `G ≃g H`. -/
def TokenGraphReconstructible.{u, v} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k < Fintype.card V →
    ∀ {W : Type v} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Nonempty (G.tokenGraph k ≃g H.tokenGraph k) → Nonempty (G ≃g H)

/-- Definitional unfolding of `TokenGraphReconstructible`. -/
theorem tokenGraphReconstructible_def.{u, v} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    TokenGraphReconstructible.{u, v} G =
      (∀ (k : ℕ), 1 ≤ k → k < Fintype.card V →
        ∀ {W : Type v} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
          Nonempty (G.tokenGraph k ≃g H.tokenGraph k) → Nonempty (G ≃g H)) := by
  rfl

/-- Characterization of `TokenGraphReconstructible`. -/
@[simp]
theorem tokenGraphReconstructible_iff.{u, v} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    TokenGraphReconstructible.{u, v} G ↔
      ∀ (k : ℕ), 1 ≤ k → k < Fintype.card V →
        ∀ {W : Type v} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
          Nonempty (G.tokenGraph k ≃g H.tokenGraph k) → Nonempty (G ≃g H) := by
  rfl

end Definitions

/-! ### 2. Commutation Lemma: `C(F_k(G)) = F_k(C(G))` -/

section Commutation

variable {V : Type*}

private lemma insert_sdiff_insert_eq_pair {α : Type*} [DecidableEq α] {R : Finset α}
    {a b : α} (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    (insert a R) ∆ (insert b R) = {a, b} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxR : x ∈ R <;>
    simp_all [hab.symm]

private lemma insert_erase_symmDiff_insert_eq_pair {α : Type*} [DecidableEq α] {R : Finset α}
    {a b w : α} (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) (hw : w ∈ R) :
    (insert a R) ∆ (insert a (insert b (R.erase w))) = {b, w} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  have hwa : w ≠ a := fun h ↦ ha (h ▸ hw)
  have hwb : w ≠ b := fun h ↦ hb (h ▸ hw)
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxw : x = w <;>
    by_cases hxR : x ∈ R <;> simp_all

private lemma adj_of_tokenGraph_adj_of_symmDiff [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {A B : {s : Finset V // s.card = k}} {x y : V} (hxy : x ≠ y)
    (hadj : (G.tokenGraph k).Adj A B) (hsym : A.1 ∆ B.1 = {x, y}) : G.Adj x y := by
  obtain ⟨a, b, hab, h⟩ := (tokenGraph_adj G k A B).mp hadj
  rw [h] at hsym
  have hx : x ∈ ({a, b} : Finset V) := hsym ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({a, b} : Finset V) := hsym ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hab.symm
  · exact (hxy rfl).elim

private lemma card_sdiff_eq_of_tokenGraph_adj [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {A B : {s : Finset V // s.card = k}} (hadj : (G.tokenGraph k).Adj A B) :
    (A.1 ∩ B.1).card + 1 = k ∧ (A.1 \ B.1).card = 1 ∧ (B.1 \ A.1).card = 1 := by
  have hinter := ((tokenGraph_adj_iff_card_inter_and_symmDiff G k A B).mp hadj).1
  have h1 := Finset.card_sdiff_add_card_inter A.1 B.1
  have h2 := Finset.card_sdiff_add_card_inter B.1 A.1
  rw [Finset.inter_comm B.1 A.1, B.2] at h2
  rw [A.2] at h1
  exact ⟨hinter, by omega, by omega⟩

private lemma commonNeighborCount_tokenGraph_eq_of_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {U V_s : {s : Finset V // s.card = k}} {u v : V} (huv : u ≠ v)
    (hu : U.1 \ V_s.1 = {u}) (hv : V_s.1 \ U.1 = {v}) :
    (G.tokenGraph k).commonNeighborCount U V_s = G.commonNeighborCount u v := by
  classical
  let R : Finset V := U.1 ∩ V_s.1
  have hU_eq : U.1 = insert u R := by
    have hs : U.1 \ V_s.1 ∪ U.1 ∩ V_s.1 = U.1 := Finset.sdiff_union_inter U.1 V_s.1
    rw [hu, Finset.singleton_union] at hs
    exact hs.symm
  have hV_eq : V_s.1 = insert v R := by
    have hs : V_s.1 \ U.1 ∪ V_s.1 ∩ U.1 = V_s.1 := Finset.sdiff_union_inter V_s.1 U.1
    rw [hv, Finset.inter_comm, Finset.singleton_union] at hs
    exact hs.symm
  have huR : u ∉ R := fun h ↦ by
    have hmem : u ∈ ({u} : Finset V) := Finset.mem_singleton_self u
    rw [← hu] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_inter.mp h).2
  have hvR : v ∉ R := fun h ↦ by
    have hmem : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
    rw [← hv] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_inter.mp h).1
  have hRk : R.card + 1 = k := by
    have hc := U.2
    rw [hU_eq, Finset.card_insert_of_notMem huR] at hc
    exact hc
  let mapW (w : V) : {s : Finset V // s.card = k} :=
    if hwR : w ∈ R then
      ⟨insert u (insert v (R.erase w)), by
        have h1 : (R.erase w).card + 1 = R.card := Finset.card_erase_add_one hwR
        have hu' : u ∉ insert v (R.erase w) := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact huv rfl
          · exact huR (Finset.erase_subset _ _ h')
        have hv' : v ∉ R.erase w := fun h ↦ hvR (Finset.erase_subset _ _ h)
        rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv']; omega⟩
    else
      ⟨insert w R, by rw [Finset.card_insert_of_notMem hwR, hRk]⟩
  rw [commonNeighborCount_def, commonNeighborCount_def]
  refine (Finset.card_bij (fun w _ ↦ mapW w) ?_ ?_ ?_).symm
  · intro w hw
    rw [mem_commonNeighborFinset] at hw
    obtain ⟨huw, hvw⟩ := hw
    rw [mem_commonNeighborFinset, tokenGraph_adj, tokenGraph_adj]
    by_cases hwR : w ∈ R
    · have hmap : (mapW w).1 = insert u (insert v (R.erase w)) := by
        simp only [mapW, hwR, ↓reduceDIte]
      refine ⟨⟨v, w, hvw, ?_⟩, ⟨u, w, huw, ?_⟩⟩
      · rw [hU_eq, hmap]
        exact insert_erase_symmDiff_insert_eq_pair huR hvR huv hwR
      · rw [hV_eq, hmap, Finset.insert_comm u v (R.erase w)]
        exact insert_erase_symmDiff_insert_eq_pair hvR huR huv.symm hwR
    · have hmap : (mapW w).1 = insert w R := by simp only [mapW, hwR, ↓reduceDIte]
      refine ⟨⟨u, w, huw, ?_⟩, ⟨v, w, hvw, ?_⟩⟩
      · rw [hU_eq, hmap]
        exact insert_sdiff_insert_eq_pair huR hwR huw.ne
      · rw [hV_eq, hmap]
        exact insert_sdiff_insert_eq_pair hvR hwR hvw.ne
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hval := congrArg Subtype.val hEq
    by_cases hw1 : w₁ ∈ R <;> by_cases hw2 : w₂ ∈ R
    · simp only [mapW, hw1, hw2, ↓reduceDIte] at hval
      have hw1n : w₁ ∉ insert u (insert v (R.erase w₁)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h ↦ huR (h ▸ hw1), fun h ↦ hvR (h ▸ hw1), fun h _ ↦ h rfl⟩
      rw [hval] at hw1n
      by_contra hne
      exact hw1n (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne, hw1⟩)))
    · simp only [mapW, hw1, hw2, ↓reduceDIte] at hval
      have hw1n : w₁ ∉ insert u (insert v (R.erase w₁)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h ↦ huR (h ▸ hw1), fun h ↦ hvR (h ▸ hw1), fun h _ ↦ h rfl⟩
      rw [hval] at hw1n
      exact (hw1n (Finset.mem_insert_of_mem hw1)).elim
    · simp only [mapW, hw1, hw2, ↓reduceDIte] at hval
      have hw2n : w₂ ∉ insert u (insert v (R.erase w₂)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h ↦ huR (h ▸ hw2), fun h ↦ hvR (h ▸ hw2), fun h _ ↦ h rfl⟩
      rw [← hval] at hw2n
      exact (hw2n (Finset.mem_insert_of_mem hw2)).elim
    · simp only [mapW, hw1, hw2, ↓reduceDIte] at hval
      have hm : w₁ ∈ insert w₂ R := hval ▸ Finset.mem_insert_self w₁ R
      exact (Finset.mem_insert.mp hm).resolve_right hw1
  · intro W hW
    rw [mem_commonNeighborFinset] at hW
    obtain ⟨hUW, hVW⟩ := hW
    have hcU := card_sdiff_eq_of_tokenGraph_adj hUW
    have hcV := card_sdiff_eq_of_tokenGraph_adj hVW
    by_cases hRW : R ⊆ W.1
    · have hdiff : (W.1 \ R).card = 1 := by
        rw [Finset.card_sdiff_of_subset hRW, W.2]; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
      have hW_eq : W.1 = insert w R := by
        have hs : W.1 \ R ∪ R = W.1 := Finset.sdiff_union_of_subset hRW
        rw [hw, Finset.singleton_union] at hs
        exact hs.symm
      have hwR : w ∉ R := fun h ↦ by
        have hm : w ∈ ({w} : Finset V) := Finset.mem_singleton_self w
        rw [← hw] at hm
        exact (Finset.mem_sdiff.mp hm).2 h
      have hwu : w ≠ u := fun h ↦ hUW.ne (Subtype.ext (by rw [hU_eq, hW_eq, h]))
      have hwv : w ≠ v := fun h ↦ hVW.ne (Subtype.ext (by rw [hV_eq, hW_eq, h]))
      have huw : G.Adj u w := adj_of_tokenGraph_adj_of_symmDiff hwu.symm hUW
        (by rw [hU_eq, hW_eq]; exact insert_sdiff_insert_eq_pair huR hwR hwu.symm)
      have hvw : G.Adj v w := adj_of_tokenGraph_adj_of_symmDiff hwv.symm hVW
        (by rw [hV_eq, hW_eq]; exact insert_sdiff_insert_eq_pair hvR hwR hwv.symm)
      refine ⟨w, (mem_commonNeighborFinset).mpr ⟨huw, hvw⟩, Subtype.ext ?_⟩
      simp only [mapW, hwR, ↓reduceDIte, hW_eq]
    · obtain ⟨w, hwR, hwW⟩ := Finset.not_subset.mp hRW
      have hwU : w ∈ U.1 \ W.1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mp hwR |>.1, hwW⟩
      have hwV : w ∈ V_s.1 \ W.1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mp hwR |>.2, hwW⟩
      obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp hcU.2.1
      obtain ⟨w₂, hw₂⟩ := Finset.card_eq_one.mp hcV.2.1
      have hUsdiff : U.1 \ W.1 = {w} :=
        (Finset.mem_singleton.mp (hw₁ ▸ hwU)) ▸ hw₁
      have hVsdiff : V_s.1 \ W.1 = {w} :=
        (Finset.mem_singleton.mp (hw₂ ▸ hwV)) ▸ hw₂
      have huW : u ∈ W.1 := by
        by_contra hnu
        have hm : u ∈ U.1 \ W.1 := Finset.mem_sdiff.mpr ⟨hU_eq ▸ Finset.mem_insert_self u R, hnu⟩
        rw [hUsdiff, Finset.mem_singleton] at hm
        exact huR (hm ▸ hwR)
      have hvW : v ∈ W.1 := by
        by_contra hnv
        have hm : v ∈ V_s.1 \ W.1 :=
          Finset.mem_sdiff.mpr ⟨hV_eq ▸ Finset.mem_insert_self v R, hnv⟩
        rw [hVsdiff, Finset.mem_singleton] at hm
        exact hvR (hm ▸ hwR)
      have hRsub : R.erase w ⊆ W.1 := by
        intro r hr
        rw [Finset.mem_erase] at hr
        by_contra hnr
        have hm : r ∈ U.1 \ W.1 := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hr.2).1, hnr⟩
        rw [hUsdiff, Finset.mem_singleton] at hm
        exact hr.1 hm
      have hsub : insert u (insert v (R.erase w)) ⊆ W.1 :=
        Finset.insert_subset huW (Finset.insert_subset hvW hRsub)
      have hcard_ins : (insert u (insert v (R.erase w))).card = k := by
        have h1 : (R.erase w).card + 1 = R.card := Finset.card_erase_add_one hwR
        have hu' : u ∉ insert v (R.erase w) := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact huv rfl
          · exact huR (Finset.erase_subset _ _ h')
        have hv' : v ∉ R.erase w := fun h ↦ hvR (Finset.erase_subset _ _ h)
        rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv']; omega
      have hW_eq : W.1 = insert u (insert v (R.erase w)) :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [W.2, hcard_ins])).symm
      have hwa : w ≠ u := fun h ↦ huR (h ▸ hwR)
      have hwb : w ≠ v := fun h ↦ hvR (h ▸ hwR)
      have huw : G.Adj u w := adj_of_tokenGraph_adj_of_symmDiff hwa.symm hVW (by
        rw [hV_eq, hW_eq, Finset.insert_comm u v (R.erase w)]
        exact insert_erase_symmDiff_insert_eq_pair hvR huR huv.symm hwR)
      have hvw : G.Adj v w := adj_of_tokenGraph_adj_of_symmDiff hwb.symm hUW (by
        rw [hU_eq, hW_eq]
        exact insert_erase_symmDiff_insert_eq_pair huR hvR huv hwR)
      refine ⟨w, (mem_commonNeighborFinset).mpr ⟨huw, hvw⟩, Subtype.ext ?_⟩
      simp only [mapW, hwR, ↓reduceDIte, hW_eq]

private lemma commonNeighborCount_tokenGraph_eq_of_symmDiff_eq_pair [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {U V_s : {s : Finset V // s.card = k}} {u v : V} (huv : u ≠ v)
    (hsym : U.1 ∆ V_s.1 = {u, v}) :
    (G.tokenGraph k).commonNeighborCount U V_s = G.commonNeighborCount u v := by
  have h1 := Finset.card_sdiff_add_card_inter U.1 V_s.1
  have h2 := Finset.card_sdiff_add_card_inter V_s.1 U.1
  rw [Finset.inter_comm V_s.1 U.1, V_s.2] at h2
  rw [U.2] at h1
  have hsym_card : (U.1 ∆ V_s.1).card = 2 := by rw [hsym, Finset.card_pair huv]
  have hsum : (U.1 \ V_s.1).card + (V_s.1 \ U.1).card = 2 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← Finset.symmDiff_def, hsym_card]
  have hcU : (U.1 \ V_s.1).card = 1 := by omega
  have hcV : (V_s.1 \ U.1).card = 1 := by omega
  have hu_mem : u ∈ U.1 ∆ V_s.1 := hsym ▸ Finset.mem_insert_self u {v}
  have hv_mem : v ∈ U.1 ∆ V_s.1 := hsym ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  rcases Finset.mem_symmDiff.mp hu_mem with hu1 | hu2 <;>
      rcases Finset.mem_symmDiff.mp hv_mem with hv1 | hv2
  · exfalso
    have hsub : ({u, v} : Finset V) ⊆ U.1 \ V_s.1 := Finset.insert_subset (Finset.mem_sdiff.mpr hu1)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr hv1))
    have hle := (Finset.card_le_card hsub).trans_eq hcU
    rw [Finset.card_pair huv] at hle
    omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcU
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcV
    have hua : u = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr hu1)
    have hvb : v = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr hv2)
    exact commonNeighborCount_tokenGraph_eq_of_sdiff G huv (hua ▸ ha) (hvb ▸ hb)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcV
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcU
    have hua : u = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr hu2)
    have hvb : v = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr hv1)
    rw [commonNeighborCount_symm (G.tokenGraph k)]
    exact commonNeighborCount_tokenGraph_eq_of_sdiff G huv (hua ▸ ha) (hvb ▸ hb)
  · exfalso
    have hsub : ({u, v} : Finset V) ⊆ V_s.1 \ U.1 := Finset.insert_subset (Finset.mem_sdiff.mpr hu2)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr hv2))
    have hle := (Finset.card_le_card hsub).trans_eq hcV
    rw [Finset.card_pair huv] at hle
    omega

private lemma commonNeighborCount_tokenGraph_le_four_of_symmDiff_ne_two [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {U V_s : {s : Finset V // s.card = k}} (hne : U ≠ V_s)
    (hsym : (U.1 ∆ V_s.1).card ≠ 2) :
    (G.tokenGraph k).commonNeighborCount U V_s ≤ 4 := by
  classical
  have h1 := Finset.card_sdiff_add_card_inter U.1 V_s.1
  have h2 := Finset.card_sdiff_add_card_inter V_s.1 U.1
  rw [Finset.inter_comm V_s.1 U.1, V_s.2] at h2
  rw [U.2] at h1
  have hsum : (U.1 ∆ V_s.1).card = (U.1 \ V_s.1).card + (V_s.1 \ U.1).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hsdiff_ne_zero : (U.1 \ V_s.1).card ≠ 0 := by
    intro h0
    have heq : U.1 ⊆ V_s.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le heq (by rw [U.2, V_s.2])))
  have hsdiff_ge_two : 2 ≤ (U.1 \ V_s.1).card := by omega
  by_cases hgt : 3 ≤ (U.1 \ V_s.1).card
  · have hempty : (G.tokenGraph k).commonNeighborFinset U V_s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro W hW
      rw [mem_commonNeighborFinset] at hW
      have hc1 := card_sdiff_eq_of_tokenGraph_adj hW.1
      have hc2 := card_sdiff_eq_of_tokenGraph_adj hW.2
      have hsub : U.1 \ V_s.1 ⊆ U.1 \ W.1 ∪ W.1 \ V_s.1 := fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
        by_cases hxW : x ∈ W.1
        · exact Or.inr ⟨hxW, hx.2⟩
        · exact Or.inl ⟨hx.1, hxW⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcW : (W.1 \ V_s.1).card = 1 := by
        have h3 := Finset.card_sdiff_add_card_inter W.1 V_s.1
        rw [W.2] at h3
        omega
      omega
    rw [commonNeighborCount_def, hempty, Finset.card_empty]
    omega
  · have hsdiff_eq_two : (U.1 \ V_s.1).card = 2 := by omega
    have hsdiff_eq_two' : (V_s.1 \ U.1).card = 2 := by omega
    have hRsub : ∀ W ∈ (G.tokenGraph k).commonNeighborFinset U V_s, U.1 ∩ V_s.1 ⊆ W.1 := by
      intro W hW
      rw [mem_commonNeighborFinset] at hW
      have hc1 := card_sdiff_eq_of_tokenGraph_adj hW.1
      have hc2 := card_sdiff_eq_of_tokenGraph_adj hW.2
      by_contra hnR
      obtain ⟨r, hrI, hrW⟩ := Finset.not_subset.mp hnR
      have hrU : r ∈ U.1 \ W.1 := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hrI).1, hrW⟩
      have hrV : r ∈ V_s.1 \ W.1 := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hrI).2, hrW⟩
      obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hc1.2.1
      obtain ⟨r₂, hr₂⟩ := Finset.card_eq_one.mp hc2.2.1
      have hUsdiff : U.1 \ W.1 = {r} := (Finset.mem_singleton.mp (hr₁ ▸ hrU)) ▸ hr₁
      have hVsdiff : V_s.1 \ W.1 = {r} := (Finset.mem_singleton.mp (hr₂ ▸ hrV)) ▸ hr₂
      have hsubU : U.1 \ V_s.1 ⊆ W.1 := fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        by_contra hxW
        have hx' : x ∈ U.1 \ W.1 := Finset.mem_sdiff.mpr ⟨hx.1, hxW⟩
        rw [hUsdiff, Finset.mem_singleton] at hx'
        exact hx.2 (hx' ▸ (Finset.mem_inter.mp hrI).2)
      have hsubV : V_s.1 \ U.1 ⊆ W.1 := fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        by_contra hxW
        have hx' : x ∈ V_s.1 \ W.1 := Finset.mem_sdiff.mpr ⟨hx.1, hxW⟩
        rw [hVsdiff, Finset.mem_singleton] at hx'
        exact hx.2 (hx' ▸ (Finset.mem_inter.mp hrI).1)
      have hsubR : (U.1 ∩ V_s.1).erase r ⊆ W.1 := fun x hx ↦ by
        rw [Finset.mem_erase] at hx
        by_contra hxW
        have hx' : x ∈ U.1 \ W.1 := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx.2).1, hxW⟩
        rw [hUsdiff, Finset.mem_singleton] at hx'
        exact hx.1 hx'
      have hU_disj : Disjoint (U.1 \ V_s.1) (V_s.1 \ U.1) := disjoint_sdiff_sdiff
      have hUR_disj : Disjoint (U.1 \ V_s.1 ∪ V_s.1 \ U.1) ((U.1 ∩ V_s.1).erase r) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have hxR := Finset.erase_subset _ _ hx2
          rcases Finset.mem_union.mp hx1 with hx | hx
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hxR).2
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hxR).1
      have hcard_big : (U.1 \ V_s.1 ∪ V_s.1 \ U.1 ∪ (U.1 ∩ V_s.1).erase r).card = k + 1 := by
        rw [Finset.card_union_of_disjoint hUR_disj, Finset.card_union_of_disjoint hU_disj,
          hsdiff_eq_two, hsdiff_eq_two']
        have hre : ((U.1 ∩ V_s.1).erase r).card + 1 = (U.1 ∩ V_s.1).card :=
          Finset.card_erase_add_one hrI
        omega
      have hle := Finset.card_le_card
        (Finset.union_subset (Finset.union_subset hsubU hsubV) hsubR)
      rw [hcard_big, W.2] at hle
      omega
    have hcard_inter_UV : ∀ W ∈ (G.tokenGraph k).commonNeighborFinset U V_s,
        (W.1 ∩ (U.1 \ V_s.1)).card = 1 ∧ (W.1 ∩ (V_s.1 \ U.1)).card = 1 := by
      intro W hW
      have hRW := hRsub W hW
      rw [mem_commonNeighborFinset] at hW
      have hc1 := card_sdiff_eq_of_tokenGraph_adj hW.1
      have hc2 := card_sdiff_eq_of_tokenGraph_adj hW.2
      have hsplitU : W.1 ∩ U.1 = W.1 ∩ (U.1 ∩ V_s.1) ∪ W.1 ∩ (U.1 \ V_s.1) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisjU : Disjoint (W.1 ∩ (U.1 ∩ V_s.1)) (W.1 ∩ (U.1 \ V_s.1)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
      have hsplitV : W.1 ∩ V_s.1 = W.1 ∩ (U.1 ∩ V_s.1) ∪ W.1 ∩ (V_s.1 \ U.1) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisjV : Disjoint (W.1 ∩ (U.1 ∩ V_s.1)) (W.1 ∩ (V_s.1 \ U.1)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
      have heqR : W.1 ∩ (U.1 ∩ V_s.1) = U.1 ∩ V_s.1 :=
        Finset.inter_eq_right.mpr hRW
      have hcWU : (W.1 ∩ U.1).card = k - 1 := by rw [Finset.inter_comm]; omega
      have hcWV : (W.1 ∩ V_s.1).card = k - 1 := by rw [Finset.inter_comm]; omega
      rw [hsplitU, Finset.card_union_of_disjoint hdisjU, heqR] at hcWU
      rw [hsplitV, Finset.card_union_of_disjoint hdisjV, heqR] at hcWV
      omega
    have hinj : ∀ W₁ ∈ (G.tokenGraph k).commonNeighborFinset U V_s,
        ∀ W₂ ∈ (G.tokenGraph k).commonNeighborFinset U V_s,
        (∃ x y : V, W₁.1 ∩ (U.1 \ V_s.1) = {x} ∧ W₁.1 ∩ (V_s.1 \ U.1) = {y} ∧
          W₂.1 ∩ (U.1 \ V_s.1) = {x} ∧ W₂.1 ∩ (V_s.1 \ U.1) = {y}) → W₁ = W₂ := by
      rintro W₁ hW1 W₂ hW2 ⟨x, y, h1x, h1y, h2x, h2y⟩
      apply Subtype.ext
      have hdecomp : ∀ W ∈ (G.tokenGraph k).commonNeighborFinset U V_s,
          W.1 = (W.1 ∩ (U.1 \ V_s.1)) ∪ (W.1 ∩ (V_s.1 \ U.1)) ∪ (U.1 ∩ V_s.1) := by
        intro W hW
        have hRW := hRsub W hW
        have hcUV := hcard_inter_UV W hW
        have hsub : (W.1 ∩ (U.1 \ V_s.1)) ∪ (W.1 ∩ (V_s.1 \ U.1)) ∪ (U.1 ∩ V_s.1) ⊆ W.1 :=
          Finset.union_subset (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left) hRW
        have hd1 : Disjoint (W.1 ∩ (U.1 \ V_s.1)) (W.1 ∩ (V_s.1 \ U.1)) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).2).1
        have hd2 : Disjoint ((W.1 ∩ (U.1 \ V_s.1)) ∪ (W.1 ∩ (V_s.1 \ U.1))) (U.1 ∩ V_s.1) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            rcases Finset.mem_union.mp hz1 with hz | hz
            · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2 (Finset.mem_inter.mp hz2).2
            · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2 (Finset.mem_inter.mp hz2).1
        have hcard_d : ((W.1 ∩ (U.1 \ V_s.1)) ∪ (W.1 ∩ (V_s.1 \ U.1)) ∪ (U.1 ∩ V_s.1)).card =
            k := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcUV.1, hcUV.2]
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [W.2, hcard_d])).symm
      rw [hdecomp W₁ hW1, hdecomp W₂ hW2, h1x, h1y, h2x, h2y]
    let f : {W : {s : Finset V // s.card = k} // W ∈ (G.tokenGraph k).commonNeighborFinset U V_s} →
        {p : V × V // p ∈ (U.1 \ V_s.1) ×ˢ (V_s.1 \ U.1)} := fun ⟨W, hW⟩ ↦
      let hcUV := hcard_inter_UV W hW
      let hx := Finset.card_eq_one.mp hcUV.1
      let hy := Finset.card_eq_one.mp hcUV.2
      ⟨(hx.choose, hy.choose), by
        have hmx : hx.choose ∈ ({hx.choose} : Finset V) := Finset.mem_singleton_self _
        have hmy : hy.choose ∈ ({hy.choose} : Finset V) := Finset.mem_singleton_self _
        rw [← hx.choose_spec, Finset.mem_inter] at hmx
        rw [← hy.choose_spec, Finset.mem_inter] at hmy
        exact Finset.mem_product.mpr ⟨hmx.2, hmy.2⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨W₁, hW1⟩ ⟨W₂, hW2⟩ heq
      have h12 : (f ⟨W₁, hW1⟩).1 = (f ⟨W₂, hW2⟩).1 := congrArg Subtype.val heq
      have hpx := congrArg Prod.fst h12
      have hpy := congrArg Prod.snd h12
      dsimp only [f] at hpx hpy
      have hc1 := hcard_inter_UV W₁ hW1
      have hc2 := hcard_inter_UV W₂ hW2
      have hx1 := (Finset.card_eq_one.mp hc1.1).choose_spec
      have hy1 := (Finset.card_eq_one.mp hc1.2).choose_spec
      have hx2 := (Finset.card_eq_one.mp hc2.1).choose_spec
      have hy2 := (Finset.card_eq_one.mp hc2.2).choose_spec
      exact Subtype.ext (hinj W₁ hW1 W₂ hW2 ⟨_, _, hx1, hy1, hpx ▸ hx2, hpy ▸ hy2⟩)
    calc (G.tokenGraph k).commonNeighborCount U V_s
        = ((G.tokenGraph k).commonNeighborFinset U V_s).card := commonNeighborCount_def _ _ _
      _ = Fintype.card
          {W : {s : Finset V // s.card = k} // W ∈ (G.tokenGraph k).commonNeighborFinset U V_s} :=
          (Fintype.card_coe _).symm
      _ ≤ Fintype.card {p : V × V // p ∈ (U.1 \ V_s.1) ×ˢ (V_s.1 \ U.1)} :=
          Fintype.card_le_of_injective f hf_inj
      _ = ((U.1 \ V_s.1) ×ˢ (V_s.1 \ U.1)).card := Fintype.card_coe _
      _ = (U.1 \ V_s.1).card * (V_s.1 \ U.1).card := Finset.card_product _ _
      _ = 4 := by rw [hsdiff_eq_two, hsdiff_eq_two']

/-- Admissible augmentation commutes with taking the `k`-token graph: for every finite simple graph
`G` and every `k : ℕ`, `admissibleAugment (G.tokenGraph k) = (admissibleAugment G).tokenGraph k`. -/
theorem admissibleAugment_tokenGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    admissibleAugment (G.tokenGraph k) = (admissibleAugment G).tokenGraph k := by
  classical
  ext U V_s
  rw [admissibleAugment_adj, tokenGraph_adj]
  by_cases hUV : U = V_s
  · subst hUV
    simp only [SimpleGraph.irrefl, ne_eq, not_true_eq_false, false_and, or_false]
    refine iff_false_intro ?_
    rintro ⟨u, v, _, hsym⟩
    simp only [symmDiff_self, Finset.bot_eq_empty] at hsym
    have hm : u ∈ (∅ : Finset V) := hsym ▸ Finset.mem_insert_self u {v}
    exact Finset.notMem_empty u hm
  · by_cases h2 : (U.1 ∆ V_s.1).card = 2
    · obtain ⟨u, v, huv, hsym⟩ := Finset.card_eq_two.mp h2
      have hcount := commonNeighborCount_tokenGraph_eq_of_symmDiff_eq_pair G huv hsym
      constructor
      · rintro (hadj | ⟨_, hge⟩)
        · obtain ⟨a, b, hab, hsym'⟩ := (tokenGraph_adj G k U V_s).mp hadj
          exact ⟨a, b, (admissibleAugment_adj G a b).mpr (Or.inl hab), hsym'⟩
        · refine ⟨u, v, (admissibleAugment_adj G u v).mpr (Or.inr ⟨huv, ?_⟩), hsym⟩
          omega
      · rintro ⟨a, b, hab, hsym'⟩
        rw [admissibleAugment_adj] at hab
        rcases hab with hab | ⟨hne, hge⟩
        · exact Or.inl ((tokenGraph_adj G k U V_s).mpr ⟨a, b, hab, hsym'⟩)
        · have hcount' := commonNeighborCount_tokenGraph_eq_of_symmDiff_eq_pair G hne hsym'
          exact Or.inr ⟨hUV, by omega⟩
    · have hle4 := commonNeighborCount_tokenGraph_le_four_of_symmDiff_ne_two G hUV h2
      constructor
      · rintro (hadj | ⟨_, hge⟩)
        · exact absurd (card_symmDiff_eq_two_of_tokenGraph_adj hadj) h2
        · omega
      · rintro ⟨u, v, huv, hsym⟩
        exact absurd (hsym ▸ Finset.card_pair huv.ne) h2

end Commutation

end Papers.arxiv_2608_22094
