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

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2608_22094.Admissible

import PaperLib.Combinatorics.SimpleGraph.JohnsonAutomorphism
import Mathlib.Data.Finset.SymmDiff


/-!
# Deterministic Token-Graph Reconstruction Theorem

This module formalizes the deterministic reconstruction theorem (`thm:deterministic`) and
sharpness witnesses from Yuanming Luo's *"Almost Every Graph Is Reconstructible from Its Token
Graphs"* (`arXiv:2608.22094`):

1. **Deterministic Reconstruction Theorem (`thm:deterministic`)**:
   - `Papers.arxiv_2608_22094.tokenGraphReconstructible_of_admissibleAugment_eq_top`: if
     `admissibleAugment G = ⊤`, then `G` satisfies `TokenGraphReconstructible`.
2. **Concrete finite witnesses**:
   - `K_7 - e` has `admissibleAugment = ⊤` and is token-graph reconstructible
     (`Papers.arxiv_2608_22094.tokenGraphReconstructible_seven_minus_edge`), whereas
   - `K_6 - e` has `admissibleAugment ≠ ⊤`
     (`Papers.arxiv_2608_22094.admissibleAugment_six_minus_edge_ne_top`), demonstrating sharpness
     of the `≥ 5` common-neighbor threshold.

## Main declarations

- `Papers.arxiv_2608_22094.tokenGraphReconstructible_of_admissibleAugment_eq_top`
- `Papers.arxiv_2608_22094.tokenGraphReconstructible_seven_minus_edge`
- `Papers.arxiv_2608_22094.admissibleAugment_six_minus_edge_ne_top`

## Source correspondence

Corresponds to `proofread_token_graphs.tex` (`arXiv:2608.22094`):
- `\label{thm:deterministic}` (lines 51–65):
  `Papers.arxiv_2608_22094.tokenGraphReconstructible_of_admissibleAugment_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22094

open Finset SimpleGraph
open scoped symmDiff

/-! ### 1. Deterministic Reconstruction Theorem -/

section Deterministic

private lemma choose_lt_choose_of_le_of_lt {k a b : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.choose_succ_succ]
    have hpos : 0 < a.choose k' := Nat.choose_pos (by omega)
    exact Nat.lt_add_of_pos_left hpos
  | succ m hm ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.choose_succ_succ]
    have hpos : 0 < m.choose k' := Nat.choose_pos (by omega)
    exact ih.trans (Nat.lt_add_of_pos_left hpos)

private lemma card_eq_of_choose_eq {n h k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (heq : n.choose k = h.choose k) : h = n := by
  have hpos : 0 < h.choose k := by rw [← heq]; exact Nat.choose_pos hkn
  have hkh : k ≤ h := by
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos
    omega
  rcases lt_trichotomy h n with hlt | rfl | hgt
  · exact absurd heq (choose_lt_choose_of_le_of_lt hk hkh hlt).ne'
  · rfl
  · exact absurd heq (choose_lt_choose_of_le_of_lt hk hkn hgt).ne

private lemma eq_top_of_edgeFinset_card_ge_top {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hcard : (⊤ : SimpleGraph W).edgeFinset.card ≤ K.edgeFinset.card) :
    K = ⊤ := by
  have hsub : K.edgeFinset ⊆ (⊤ : SimpleGraph W).edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono (le_top : K ≤ ⊤) he
  have heq : K.edgeFinset = (⊤ : SimpleGraph W).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.irrefl]
  · have hmem : s(u, v) ∈ (⊤ : SimpleGraph W).edgeFinset := by
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact huv
    rw [← heq, mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact ⟨fun _ ↦ huv, fun _ ↦ hmem⟩

private lemma insert_sdiff_insert_pair {α : Type*} [DecidableEq α] {R : Finset α}
    {a b : α} (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    (insert a R) ∆ (insert b R) = {a, b} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxR : x ∈ R <;>
    simp_all [hab.symm]

private lemma adj_of_symmDiff_eq_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {U V_s : {s : Finset V // s.card = k}} {u v : V} (huv : u ≠ v)
    (hadj : (G.tokenGraph k).Adj U V_s) (hsym : U.1 ∆ V_s.1 = {u, v}) : G.Adj u v := by
  obtain ⟨a, b, hab, h⟩ := (tokenGraph_adj G k U V_s).mp hadj
  rw [h] at hsym
  have hu : u ∈ ({a, b} : Finset V) := hsym ▸ Finset.mem_insert_self u {v}
  have hv : v ∈ ({a, b} : Finset V) := hsym ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact hab
  · exact hab.symm
  · exact (huv rfl).elim

private def iso_of_tokenGraph_iso_map {V : Type*} {W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V)
    (ψ : V ≃ W)
    (hmap : ∀ (s t : {s : Finset V // s.card = k}),
      (G.tokenGraph k).Adj s t ↔
        (H.tokenGraph k).Adj ⟨s.1.map ψ.toEmbedding, by simp [s.2]⟩
          ⟨t.1.map ψ.toEmbedding, by simp [t.2]⟩) :
    G ≃g H where
  toEquiv := ψ
  map_rel_iff' {u v} := by
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · have hle : k - 1 ≤ (Finset.univ \ ({u, v} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huv]
        omega
      obtain ⟨R, hRsub, hRcard⟩ := (Finset.univ \ ({u, v} : Finset V)).exists_subset_card_eq hle
      have huR : u ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRsub h)).2 (by simp)
      have hvR : v ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRsub h)).2 (by simp)
      let U : {s : Finset V // s.card = k} :=
        ⟨insert u R, by rw [Finset.card_insert_of_notMem huR, hRcard]; omega⟩
      let V_s : {s : Finset V // s.card = k} :=
        ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩
      have hadjU : G.Adj u v ↔ (G.tokenGraph k).Adj U V_s := by
        have hUV_sym : U.1 ∆ V_s.1 = {u, v} := insert_sdiff_insert_pair huR hvR huv
        exact ⟨fun h ↦ (tokenGraph_adj G k U V_s).mpr ⟨u, v, h, hUV_sym⟩,
          fun h ↦ adj_of_symmDiff_eq_pair huv h hUV_sym⟩
      have hadjW : H.Adj (ψ u) (ψ v) ↔
          (H.tokenGraph k).Adj ⟨U.1.map ψ.toEmbedding, by simp [U.2]⟩
            ⟨V_s.1.map ψ.toEmbedding, by simp [V_s.2]⟩ := by
        have hU_map : U.1.map ψ.toEmbedding = insert (ψ u) (R.map ψ.toEmbedding) := by
          simp [U, Finset.map_insert]
        have hV_map : V_s.1.map ψ.toEmbedding = insert (ψ v) (R.map ψ.toEmbedding) := by
          simp [V_s, Finset.map_insert]
        have huR' : ψ u ∉ R.map ψ.toEmbedding := by simpa using huR
        have hvR' : ψ v ∉ R.map ψ.toEmbedding := by simpa using hvR
        have hsym_map :
            (U.1.map ψ.toEmbedding) ∆ (V_s.1.map ψ.toEmbedding) = {ψ u, ψ v} := by
          rw [hU_map, hV_map]
          exact insert_sdiff_insert_pair huR' hvR' (ψ.injective.ne huv)
        exact ⟨fun h ↦ (tokenGraph_adj H k _ _).mpr ⟨ψ u, ψ v, h, hsym_map⟩,
          fun h ↦ adj_of_symmDiff_eq_pair (ψ.injective.ne huv) h hsym_map⟩
      exact hadjW.trans ((hmap U V_s).symm.trans hadjU.symm)

private lemma finset_map_trans_eq_of_eq_image {V W : Type*}
    (π : Equiv.Perm V) (φ₀ : W ≃ V) (A : Finset W) (B : Finset V)
    (h : A.map φ₀.toEmbedding = B.map π.toEmbedding) :
    A = B.map (π.trans φ₀.symm).toEmbedding := by
  ext y
  have hy := Finset.ext_iff.mp h (φ₀ y)
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, φ₀.apply_eq_iff_eq, exists_eq_right,
    Equiv.trans_apply] at hy ⊢
  simpa [φ₀.symm_apply_eq] using hy

private lemma finset_map_trans_eq_of_eq_compl_image {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (π : Equiv.Perm V) (φ₀ : W ≃ V) (A : Finset W) (B : Finset V)
    (h : A.map φ₀.toEmbedding = (B.map π.toEmbedding)ᶜ) :
    Aᶜ = B.map (π.trans φ₀.symm).toEmbedding := by
  ext y
  have hy := Finset.ext_iff.mp h (φ₀ y)
  simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding, φ₀.apply_eq_iff_eq,
    exists_eq_right, Equiv.trans_apply] at hy ⊢
  constructor
  · intro hyA
    rw [hy, not_not] at hyA
    obtain ⟨x, hxB, hπx⟩ := hyA
    exact ⟨x, hxB, φ₀.symm_apply_eq.mpr hπx⟩
  · rintro ⟨x, hxB, hπx⟩
    rw [hy, not_not]
    exact ⟨x, hxB, φ₀.symm_apply_eq.mp hπx⟩

private lemma natCard_edgeSet_eq_card_edgeFinset {X : Type*} [Fintype X]
    (K : SimpleGraph X) [DecidableRel K.Adj] :
    Nat.card K.edgeSet = K.edgeFinset.card := by
  rw [← K.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- If the admissible augmentation `admissibleAugment G` of a finite simple graph `G` is the
complete graph `⊤`, then `G` satisfies `TokenGraphReconstructible`. -/
theorem tokenGraphReconstructible_of_admissibleAugment_eq_top.{u, v}
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hC : admissibleAugment G = ⊤) :
    TokenGraphReconstructible.{u, v} G := by
  classical
  rw [tokenGraphReconstructible_iff]
  intro k hk hkn W _ _ H ⟨α⟩
  have hcard_cho : (Fintype.card V).choose k = (Fintype.card W).choose k := by
    rw [← card_finset_card_eq (V := V) k, ← card_finset_card_eq (V := W) k]
    exact Fintype.card_congr α.toEquiv
  have hcard_eq : Fintype.card W = Fintype.card V :=
    card_eq_of_choose_eq hk hkn.le hcard_cho
  let α_aug : admissibleAugment (G.tokenGraph k) ≃g admissibleAugment (H.tokenGraph k) :=
    admissibleAugmentIso α
  let β_tok : (admissibleAugment G).tokenGraph k ≃g (admissibleAugment H).tokenGraph k :=
    (admissibleAugment_tokenGraph G k) ▸
      (admissibleAugment_tokenGraph H k) ▸ α_aug
  have hβ_val : ∀ s : {s : Finset V // s.card = k}, (β_tok s).1 = (α s).1 := fun s ↦ by
    have hrec : ∀ {A₁ A₂ : SimpleGraph {s : Finset V // s.card = k}}
        {B₁ B₂ : SimpleGraph {t : Finset W // t.card = k}}
        (hA : A₁ = A₂) (hB : B₁ = B₂) (φ : A₁ ≃g B₁) (s : {s : Finset V // s.card = k}),
        ((hA ▸ hB ▸ φ) s).1 = (φ s).1 := by
      rintro A₁ _ B₁ _ rfl rfl φ s; rfl
    rw [hrec (admissibleAugment_tokenGraph G k) (admissibleAugment_tokenGraph H k) α_aug s]
    simp [α_aug]
  have hedge_nat : Nat.card ((admissibleAugment G).tokenGraph k).edgeSet =
      Nat.card ((admissibleAugment H).tokenGraph k).edgeSet :=
    Nat.card_congr β_tok.mapEdgeSet
  have hedge_fin : ((admissibleAugment G).tokenGraph k).edgeFinset.card =
      ((admissibleAugment H).tokenGraph k).edgeFinset.card := by
    rw [← natCard_edgeSet_eq_card_edgeFinset, ← natCard_edgeSet_eq_card_edgeFinset]
    exact hedge_nat
  rw [card_edgeFinset_tokenGraph _ hk, card_edgeFinset_tokenGraph _ hk, hC, hcard_eq] at hedge_fin
  have hcho_pos : 0 < (Fintype.card V - 2).choose (k - 1) := Nat.choose_pos (by omega)
  have hH_edges : Nat.card (⊤ : SimpleGraph V).edgeSet =
      (admissibleAugment H).edgeFinset.card := by
    have hmul := Nat.eq_of_mul_eq_mul_left hcho_pos hedge_fin
    rw [← natCard_edgeSet_eq_card_edgeFinset] at hmul
    exact hmul
  let φ₀ : W ≃ V := Fintype.equivOfCardEq hcard_eq
  have htop_edges : Nat.card (⊤ : SimpleGraph V).edgeSet =
      (⊤ : SimpleGraph W).edgeFinset.card := by
    have htop_nat : Nat.card (⊤ : SimpleGraph V).edgeSet = Nat.card (⊤ : SimpleGraph W).edgeSet :=
      Nat.card_congr (SimpleGraph.Iso.completeGraph φ₀.symm).mapEdgeSet
    rw [htop_nat, natCard_edgeSet_eq_card_edgeFinset]
  have hCH : admissibleAugment H = ⊤ :=
    eq_top_of_edgeFinset_card_ge_top (admissibleAugment H) (by rw [← hH_edges, htop_edges])
  have hG_J : (admissibleAugment G).tokenGraph k = johnsonGraph V k := by
    rw [hC, tokenGraph_top_eq_johnsonGraph]
  have hH_J : (admissibleAugment H).tokenGraph k = johnsonGraph W k := by
    rw [hCH, tokenGraph_top_eq_johnsonGraph]
  let β_J : johnsonGraph V k ≃g johnsonGraph W k := hG_J ▸ hH_J ▸ β_tok
  let αJ : johnsonGraph V k ≃g johnsonGraph V k := β_J.trans (johnsonGraphIso φ₀ k)
  have hαJ_val : ∀ s : {s : Finset V // s.card = k},
      (αJ s).1 = (α s).1.map φ₀.toEmbedding := fun s ↦ by
    have hrec : ∀ {A₁ A₂ : SimpleGraph {s : Finset V // s.card = k}}
        {B₁ B₂ : SimpleGraph {t : Finset W // t.card = k}}
        (hA : A₁ = A₂) (hB : B₁ = B₂) (φ : A₁ ≃g B₁) (s : {s : Finset V // s.card = k}),
        ((hA ▸ hB ▸ φ) s).1 = (φ s).1 := by
      rintro A₁ _ B₁ _ rfl rfl φ s; rfl
    change (johnsonGraphIso φ₀ k (β_J s)).1 = (α s).1.map φ₀.toEmbedding
    rw [johnsonGraphIso_apply_val, hrec hG_J hH_J β_tok s, hβ_val s]
  rcases johnsonGraph_aut_classification hk hkn αJ with ⟨π, hπ⟩ | ⟨h2k, π, hπ⟩
  · refine ⟨iso_of_tokenGraph_iso_map hk hkn (π.trans φ₀.symm) fun s t ↦ ?_⟩
    have hmap : ∀ u : {u : Finset V // u.card = k},
        α u = ⟨u.1.map (π.trans φ₀.symm).toEmbedding, by simp [u.2]⟩ := fun u ↦ by
      apply Subtype.ext
      have h1 : (αJ u).1 = (johnsonGraphIso π k u).1 :=
        congrArg (fun f : johnsonGraph V k ≃g johnsonGraph V k ↦ (f u).1) hπ
      rw [hαJ_val u, johnsonGraphIso_apply_val] at h1
      exact finset_map_trans_eq_of_eq_image π φ₀ (α u).1 u.1 h1
    rw [← hmap s, ← hmap t]
    exact α.map_rel_iff.symm
  · refine ⟨iso_of_tokenGraph_iso_map hk hkn (π.trans φ₀.symm) fun s t ↦ ?_⟩
    have hmap : ∀ u : {u : Finset V // u.card = k},
        (tokenGraphComplIsoSelf H (hcard_eq.trans h2k)) (α u) =
          ⟨u.1.map (π.trans φ₀.symm).toEmbedding, by simp [u.2]⟩ := fun u ↦ by
      apply Subtype.ext
      rw [tokenGraphComplIsoSelf_apply_val]
      have h1 : (αJ u).1 = ((johnsonGraphIso π k u).1)ᶜ := by
        have h := congrArg (fun f : johnsonGraph V k ≃g johnsonGraph V k ↦ (f u).1) hπ
        simpa [RelIso.trans_apply, johnsonGraphComplIsoSelf_apply_val] using h
      rw [hαJ_val u, johnsonGraphIso_apply_val] at h1
      exact finset_map_trans_eq_of_eq_compl_image π φ₀ (α u).1 u.1 h1
    rw [← hmap s, ← hmap t]
    exact ((α.trans (tokenGraphComplIsoSelf H (hcard_eq.trans h2k))).map_rel_iff).symm

end Deterministic

/-! ### 2. Concrete Finite Witnesses -/

section Witnesses

/-- Deleting a single edge from the complete graph on `Fin 7` leaves `5` common neighbors for the
deleted pair, so `admissibleAugment (K_7 - e) = ⊤` and `K_7 - e` is token-graph reconstructible. -/
theorem tokenGraphReconstructible_seven_minus_edge.{v} :
    TokenGraphReconstructible.{0, v} ((⊤ : SimpleGraph (Fin 7)).deleteEdges {s(0, 1)}) := by
  refine tokenGraphReconstructible_of_admissibleAugment_eq_top ?_
  ext u v
  rw [admissibleAugment_adj]
  simp only [top_adj, ne_eq, Set.mem_singleton_iff, deleteEdges_adj]
  constructor
  · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  · intro hne
    by_cases h01 : s(u, v) = s(0, 1)
    · refine Or.inr ⟨hne, ?_⟩
      have hc : ((⊤ : SimpleGraph (Fin 7)).deleteEdges {s(0, 1)}).commonNeighborCount 0 1 = 5 := by
        rw [commonNeighborCount_eq_card_filter]
        simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff]
        decide
      have huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
        simpa [Sym2.eq_iff] using h01
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [commonNeighborCount_symm]; omega
    · exact Or.inl ⟨hne, h01⟩

/-- Deleting a single edge from the complete graph on `Fin 6` leaves only `4` common neighbors for
`(0, 1)`, so `admissibleAugment (K_6 - e) ≠ ⊤`. -/
theorem admissibleAugment_six_minus_edge_ne_top :
    admissibleAugment ((⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)}) ≠ ⊤ := by
  intro h
  have hadj : (admissibleAugment ((⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)})).Adj 0 1 := by
    rw [h]; decide
  rw [admissibleAugment_adj] at hadj
  rcases hadj with h1 | ⟨_, h2⟩
  · simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, not_true_eq_false, and_false] at h1
  · have hc : ((⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)}).commonNeighborCount 0 1 = 4 := by
      rw [commonNeighborCount_eq_card_filter]
      simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff]
      decide
    omega

end Witnesses

end Papers.arxiv_2608_22094
