module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00593.PathCycle
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.Domination.Basic
import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Additivity over Disjoint Unions and Separation Constructions

Formalizes Section 6 (`lem:additivity`, `cor:gap`, `thm:crown`, `thm:Kmn-minus-matching`) of
András London, *Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`),
strictly inside `namespace Papers.arxiv_2603_00593` and under standard Lean axioms.

## Main declarations

- **Section 6.1 (`lem:additivity`)**: `inducedMatchingNumber_sum`, `ferrersPartitionNum_sum`,
  `inducedMatchingNumber_sigmaGraph`, `ferrersPartitionNum_sigmaGraph`.
- **Section 6.2 (`cor:gap`)**: `gapFamily`, `gapFamily_def`, `isBipartite_gapFamily`,
  `inducedMatchingNumber_gapFamily`, `ferrersPartitionNum_gapFamily`,
  `ferrersPartitionNum_sub_inducedMatchingNumber_gapFamily`,
  `ferrersPartitionNum_eq_inducedMatchingNumber_add_gapFamily`.
- **Section 6.3 (`thm:crown`)**: `crownLeft`, `crownRight`, `crownLeft_union_crownRight`,
  `isBipartiteWith_crownGraph`, `isBipartite_crownGraph`, `twoK2GraphEmbeddingCrownGraph`,
  `ferrersPartitionNum_crownGraph_of_two_le`, `ferrersPartitionNum_crownGraph`,
  `inducedMatchingNumber_crownGraph`, `neighborhoodWidth_crownLeft`, `neighborhoodWidth_crownRight`,
  `ferrersPartitionNum_and_neighborhoodWidth_crownGraph`.
- **Section 6.3 (`thm:Kmn-minus-matching`)**: `canonicalMatching`,
  `mem_canonicalMatching_inl_inr_iff`, `card_canonicalMatching`,
  `isEdgeMatching_canonicalMatching`,
  `ferrersPartitionNum_completeBipartiteGraph_deleteEdges_le_one`,
  `ferrersPartitionNum_completeBipartiteGraph_deleteEdges_eq_two`,
  `ferrersPartitionNum_completeBipartiteGraph_deleteEdges`,
  `isMatchingSet_edgeSet_of_subgraph_isMatching`,
  `ferrersPartitionNum_completeBipartiteGraph_deleteEdges_of_subgraph_isMatching`.
- **Non-vacuity witnesses**: `nonvacuity_gapFamily_two`, `nonvacuity_crownGraph_four`,
  `nonvacuity_completeBipartite_three_four_deleteEdges`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 6.1 (`lem:additivity`), Section 6.2 (`cor:gap`), and
  Section 6.3 (`thm:crown`, `thm:Kmn-minus-matching`).

## Formalization notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Additivity over Disjoint Unions (`lem:additivity`) -/

section Additivity

variable {V W : Type*}

private lemma exists_adj_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) : ∃ u v : V, G.Adj u v := by
  by_contra h; push Not at h; exact hG (by ext u v; simp [h u v])

private lemma sum_ne_bot_left {G : SimpleGraph V} (H : SimpleGraph W) (hG : G ≠ ⊥) :
    G ⊕g H ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
  intro hbot; have h1 : (G ⊕g H).Adj (.inl u) (.inl v) := sum_adj_inl.mpr huv
  rw [hbot] at h1; exact h1

/-- The induced matching number is additive over binary disjoint unions for all finite graphs
`G` and `H`. -/
theorem inducedMatchingNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).inducedMatchingNumber = G.inducedMatchingNumber + H.inducedMatchingNumber :=
  SimpleGraph.inducedMatchingNumber_sum G H

private lemma ferrersPartitionNum_le_card_of_embedding {A B : Type*} [Finite A]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ↪g GB) {k' : ℕ}
    {R : Fin k' → SimpleGraph B} (hRle : ∀ i, R i ≤ GB) (hRch : ∀ i, (R i).IsChainGraph)
    (hRdisj : Pairwise fun i j ↦ Disjoint (R i).edgeSet (R j).edgeSet) (hRsup : (⨆ i, R i) = GB)
    {S : Finset (Fin k')} (hSne : 1 ≤ S.card)
    (hScov : ∀ u v i, (R i).Adj (f u) (f v) → i ∈ S) :
    ferrersPartitionNum GA ≤ S.card := by
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let P : Fin S.card → SimpleGraph A := fun a ↦ (R (eS a).1).comap f
  rw [ferrersPartitionNum_le_iff]
  refine hasFerrersPartition_of_edgePartition hSne P
    (fun a _ _ h ↦ f.map_adj_iff.mp (hRle _ h))
    (fun a ↦ (hRch (eS a).1).of_embedding ⟨⟨f, f.injective⟩, fun {_ _} ↦ Iff.rfl⟩) ?_ ?_
  · intro a b hab u v ⟨h1, h2⟩
    have h1' : s(f u, f v) ∈ (R (eS a).1).edgeSet := h1
    exact Set.disjoint_left.mp (hRdisj fun h ↦ hab (eS.injective (Subtype.ext h))) h1' h2
  · intro u v huv
    obtain ⟨i, hi⟩ := iSup_adj.mp (by rw [hRsup]; exact f.map_adj_iff.mpr huv)
    exact ⟨eS.symm ⟨i, hScov u v i hi⟩, by simpa [P] using hi⟩

/-- For finite graphs `G` and `H` each having at least one edge (`G ≠ ⊥` and `H ≠ ⊥`),
`ferrersPartitionNum (G ⊕g H) = ferrersPartitionNum G + ferrersPartitionNum H`. -/
theorem ferrersPartitionNum_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G ≠ ⊥) (hH : H ≠ ⊥) :
    ferrersPartitionNum (G ⊕g H) = ferrersPartitionNum G + ferrersPartitionNum H := by
  classical
  refine le_antisymm ?_ ?_
  · let a := ferrersPartitionNum G; let b := ferrersPartitionNum H
    obtain ⟨ha, P, hPle, hPch, hPdisj, hPsup⟩ := hasFerrersPartition_ferrersPartitionNum G
    obtain ⟨hb, Q, hQle, hQch, hQdisj, hQsup⟩ := hasFerrersPartition_ferrersPartitionNum H
    let R : Fin (a + b) → SimpleGraph (V ⊕ W) := fun i ↦
      if hi : i.1 < a then P ⟨i.1, hi⟩ ⊕g (⊥ : SimpleGraph W)
      else (⊥ : SimpleGraph V) ⊕g Q ⟨i.1 - a, by omega⟩
    rw [ferrersPartitionNum_le_iff]
    refine hasFerrersPartition_of_edgePartition (by omega : 1 ≤ a + b) R ?_ ?_ ?_ ?_
    · intro i x y hxy; dsimp only [R] at hxy
      split_ifs at hxy with hi <;> rcases x with u | u <;> rcases y with v | v <;>
        simp only [sum_adj, bot_adj] at hxy
      · exact sum_adj_inl.mpr (hPle _ hxy)
      · exact sum_adj_inr.mpr (hQle _ hxy)
    · intro i; dsimp only [R]; split_ifs with hi
      exacts [(isChainGraph_sum_bot_iff W).mpr (hPch _), (isChainGraph_bot_sum_iff V).mpr (hQch _)]
    · intro i j hij x y ⟨h1, h2⟩; dsimp only [R] at h1 h2
      split_ifs at h1 h2 with hi hj hj <;> rcases x with u | u <;> rcases y with v | v <;>
        simp only [sum_adj, bot_adj] at h1 h2
      · have h1' : s(u, v) ∈ (P ⟨i.1, hi⟩).edgeSet := h1
        exact Set.disjoint_left.mp (hPdisj fun h ↦ hij (Fin.ext (Fin.mk.inj h))) h1' h2
      · have h1' : s(u, v) ∈ (Q ⟨i.1 - a, by omega⟩).edgeSet := h1
        exact Set.disjoint_left.mp
          (hQdisj fun h ↦ hij (Fin.ext (by have := Fin.mk.inj h; omega))) h1' h2
    · intro x y hxy
      rcases x with u | u <;> rcases y with v | v <;> simp only [sum_adj] at hxy
      · obtain ⟨i, hi⟩ := iSup_adj.mp (hPsup.symm ▸ hxy)
        have hi' : i.1 < a := i.isLt
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        simp only [R, hi', ↓reduceDIte, sum_adj_inl]; exact hi
      · obtain ⟨j, hj⟩ := iSup_adj.mp (hQsup.symm ▸ hxy)
        have hnot : ¬ (a + j.1 < a) := by omega
        refine ⟨⟨a + j.1, by omega⟩, ?_⟩
        simp only [R, hnot, ↓reduceDIte, sum_adj_inr]
        have heq : (⟨a + j.1 - a, by omega⟩ : Fin b) = j := Fin.ext (by simp)
        rwa [heq]
  · obtain ⟨k', hk'_le, -, R, hRle, hRch, -, hRdisj, hRsup⟩ :=
      exists_nonempty_parts_of_hasFerrersPartition (sum_ne_bot_left H hG)
        (hasFerrersPartition_ferrersPartitionNum (G ⊕g H))
    let L : Finset (Fin k') := Finset.univ.filter fun i ↦ ∃ u v : V, (R i).Adj (.inl u) (.inl v)
    let K : Finset (Fin k') := Finset.univ.filter fun i ↦ ∃ u v : W, (R i).Adj (.inr u) (.inr v)
    have hdisjLK : Disjoint L K := Finset.disjoint_left.mpr fun i hiL hiK ↦ by
      obtain ⟨u₁, v₁, h₁⟩ := (Finset.mem_filter.mp hiL).2
      obtain ⟨u₂, v₂, h₂⟩ := (Finset.mem_filter.mp hiK).2
      have hcomp := isChainGraph_edge_components_subsingleton (hRch i)
        (e₁ := s(Sum.inl u₁, Sum.inl v₁)) (e₂ := s(Sum.inr u₂, Sum.inr v₂))
        h₁ h₂ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      exact not_reachable_sum_inl_inr u₁ u₂ ((ConnectedComponent.exact hcomp).mono (hRle i))
    have hL_ne : 1 ≤ L.card := by
      obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
      obtain ⟨i, hi⟩ := iSup_adj.mp (hRsup.symm ▸ (sum_adj_inl.mpr huv : (G ⊕g H).Adj _ _))
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩⟩
    have hK_ne : 1 ≤ K.card := by
      obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hH
      obtain ⟨i, hi⟩ := iSup_adj.mp (hRsup.symm ▸ (sum_adj_inr.mpr huv : (G ⊕g H).Adj _ _))
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩⟩
    have hfpG := ferrersPartitionNum_le_card_of_embedding Embedding.sumInl hRle hRch hRdisj hRsup
      hL_ne fun u v i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩
    have hfpH := ferrersPartitionNum_le_card_of_embedding Embedding.sumInr hRle hRch hRdisj hRsup
      hK_ne fun u v i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩
    have hcard_le : L.card + K.card ≤ k' := by
      rw [← Finset.card_union_of_disjoint hdisjLK]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k')
    exact (Nat.add_le_add hfpG hfpH).trans (hcard_le.trans hk'_le)

private lemma inducedMatchingNumber_sigmaGraph_fin :
    ∀ {n : ℕ} {W : Fin n → Type*} [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)),
      (sigmaGraph G).inducedMatchingNumber = ∑ i : Fin n, (G i).inducedMatchingNumber
  | 0, _, _, G => by
    have hbot : sigmaGraph G = ⊥ := by ext ⟨i, _⟩; exact Fin.elim0 i
    rw [hbot, inducedMatchingNumber_bot _]
    simp
  | n + 1, W, _, G => by
    let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
    let G' : ∀ o : Option (Fin n), SimpleGraph (W (e o)) := fun o ↦ G (e o)
    let iso : sigmaGraph G ≃g G 0 ⊕g sigmaGraph (fun i : Fin n ↦ G i.succ) :=
      (sigmaGraphCongrIso e (fun _ ↦ Iso.refl)).symm.trans (sigmaGraphOptionIso G')
    rw [iso.inducedMatchingNumber_eq, inducedMatchingNumber_sum,
      inducedMatchingNumber_sigmaGraph_fin (fun i : Fin n ↦ G i.succ), Fin.sum_univ_succ]

/-- The induced matching number is additive over finite indexed disjoint unions
`SimpleGraph.sigmaGraph`. -/
theorem inducedMatchingNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).inducedMatchingNumber = ∑ i : ι, (G i).inducedMatchingNumber := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let iso : sigmaGraph (fun k ↦ G (e k)) ≃g sigmaGraph G :=
    sigmaGraphCongrIso e (fun _ ↦ Iso.refl)
  rw [← iso.inducedMatchingNumber_eq, inducedMatchingNumber_sigmaGraph_fin]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma ferrersPartitionNum_sigmaGraph_fin_succ :
    ∀ {n : ℕ} {W : Fin (n + 1) → Type*} [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)),
      (∀ i, G i ≠ ⊥) →
      ferrersPartitionNum (sigmaGraph G) = ∑ i : Fin (n + 1), ferrersPartitionNum (G i)
  | 0, _, _, G, _ => by
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [ferrersPartitionNum_congr (sigmaGraphUniqueIso G), Fin.sum_univ_one]; rfl
  | n + 1, W, _, G, hG => by
    let e : Option (Fin (n + 1)) ≃ Fin (n + 2) := (finSuccEquiv (n + 1)).symm
    let G' : ∀ o : Option (Fin (n + 1)), SimpleGraph (W (e o)) := fun o ↦ G (e o)
    let iso : sigmaGraph G ≃g G 0 ⊕g sigmaGraph (fun i : Fin (n + 1) ↦ G i.succ) :=
      (sigmaGraphCongrIso e (fun _ ↦ Iso.refl)).symm.trans (sigmaGraphOptionIso G')
    have htail : sigmaGraph (fun i : Fin (n + 1) ↦ G i.succ) ≠ ⊥ := by
      obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot (hG (Fin.succ 0))
      intro hbot
      have h1 : (sigmaGraph (fun i : Fin (n + 1) ↦ G i.succ)).Adj ⟨0, u⟩ ⟨0, v⟩ := ⟨rfl, huv⟩
      rw [hbot] at h1; exact h1
    rw [ferrersPartitionNum_congr iso, ferrersPartitionNum_sum (hG 0) htail,
      ferrersPartitionNum_sigmaGraph_fin_succ (fun i : Fin (n + 1) ↦ G i.succ)
        (fun i ↦ hG i.succ)]
    exact (Fin.sum_univ_succ (fun i : Fin (n + 2) ↦ ferrersPartitionNum (G i))).symm

/-- For a nonempty finite family of graphs each having at least one edge (`∀ i, G i ≠ ⊥`),
`ferrersPartitionNum (sigmaGraph G) = ∑ i, ferrersPartitionNum (G i)`. -/
theorem ferrersPartitionNum_sigmaGraph {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Type*}
    [∀ i, Finite (W i)] {G : ∀ i, SimpleGraph (W i)} (hG : ∀ i, G i ≠ ⊥) :
    ferrersPartitionNum (sigmaGraph G) = ∑ i : ι, ferrersPartitionNum (G i) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let e : Fin ((Fintype.card ι - 1) + 1) ≃ ι :=
    (finCongr (by omega)).trans (Fintype.equivFin ι).symm
  let iso : sigmaGraph (fun k ↦ G (e k)) ≃g sigmaGraph G :=
    sigmaGraphCongrIso e (fun _ ↦ Iso.refl)
  rw [← ferrersPartitionNum_congr iso,
    ferrersPartitionNum_sigmaGraph_fin_succ (fun k ↦ G (e k)) (fun k ↦ hG (e k))]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

end Additivity

/-! ### 2. Arbitrarily Large Gap Between `fp` and `ν_ind` (`cor:gap`) -/

section GapFamily

/-- The separation family `F_t`: the disjoint union of `t` copies of the 8-cycle `C_8`. -/
def gapFamily (t : ℕ) : SimpleGraph (Σ _ : Fin t, Fin 8) :=
  sigmaGraph (fun _ : Fin t ↦ cycleGraph 8)

lemma gapFamily_def (t : ℕ) :
    gapFamily t = sigmaGraph (fun _ : Fin t ↦ cycleGraph 8) := rfl

/-- Every graph `F_t` in the gap family is bipartite. -/
theorem isBipartite_gapFamily (t : ℕ) : (gapFamily t).IsBipartite := by
  obtain ⟨c⟩ := IsBipartite.cycleGraph_of_even (⟨4, rfl⟩ : Even 8)
  refine ⟨{ toFun := fun x ↦ c x.2, map_rel' := ?_ }⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
  dsimp only at h hadj; subst h; exact c.valid hadj

/-- `(gapFamily t).inducedMatchingNumber = 2 * t` (since `ν_ind(C_8) = 2`). -/
theorem inducedMatchingNumber_gapFamily (t : ℕ) :
    (gapFamily t).inducedMatchingNumber = 2 * t := by
  rw [gapFamily_def, inducedMatchingNumber_sigmaGraph]
  simp [inducedMatchingNumber_cycleGraph (by decide : 4 ≤ 8), mul_comm]

/-- For `1 ≤ t`, `ferrersPartitionNum (gapFamily t) = 3 * t` (since `fp(C_8) = 3`). -/
theorem ferrersPartitionNum_gapFamily {t : ℕ} (ht : 1 ≤ t) :
    ferrersPartitionNum (gapFamily t) = 3 * t := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hne : cycleGraph 8 ≠ ⊥ := by
    intro hbot
    have h1 : (cycleGraph 8).Adj 0 1 := by decide
    rw [hbot] at h1; exact h1
  rw [gapFamily_def, ferrersPartitionNum_sigmaGraph (fun _ ↦ hne)]
  simp [ferrersPartitionNum_cycleGraph (by decide : 5 ≤ 8), mul_comm]

/-- Unbounded gap (subtraction form): for `1 ≤ t`,
`ferrersPartitionNum (gapFamily t) - (gapFamily t).inducedMatchingNumber = t`. -/
theorem ferrersPartitionNum_sub_inducedMatchingNumber_gapFamily {t : ℕ} (ht : 1 ≤ t) :
    ferrersPartitionNum (gapFamily t) - (gapFamily t).inducedMatchingNumber = t := by
  rw [ferrersPartitionNum_gapFamily ht, inducedMatchingNumber_gapFamily]; omega

/-- Unbounded gap (additive form): for `1 ≤ t`,
`ferrersPartitionNum (gapFamily t) = (gapFamily t).inducedMatchingNumber + t`. -/
theorem ferrersPartitionNum_eq_inducedMatchingNumber_add_gapFamily {t : ℕ} (ht : 1 ≤ t) :
    ferrersPartitionNum (gapFamily t) = (gapFamily t).inducedMatchingNumber + t := by
  rw [ferrersPartitionNum_gapFamily ht, inducedMatchingNumber_gapFamily]; omega

end GapFamily

/-! ### 3. Crown Graphs and Dilworth-Width Separation (`thm:crown`) -/

section CrownGraph

/-- The left color class `U = {0} × Fin n` of `crownGraph n`. -/
def crownLeft (n : ℕ) : Set (Fin 2 × Fin n) := {p | p.1 = 0}

/-- The right color class `V = {1} × Fin n` of `crownGraph n`. -/
def crownRight (n : ℕ) : Set (Fin 2 × Fin n) := {p | p.1 = 1}

@[simp, grind =]
lemma mem_crownLeft {n : ℕ} {p : Fin 2 × Fin n} : p ∈ crownLeft n ↔ p.1 = 0 := Iff.rfl

@[simp, grind =]
lemma mem_crownRight {n : ℕ} {p : Fin 2 × Fin n} : p ∈ crownRight n ↔ p.1 = 1 := Iff.rfl

/-- `crownLeft n` and `crownRight n` cover `Set.univ`. -/
theorem crownLeft_union_crownRight (n : ℕ) : crownLeft n ∪ crownRight n = Set.univ := by
  ext ⟨a, _⟩; fin_cases a <;> simp

/-- `(crownLeft n, crownRight n)` is a bipartition of `crownGraph n`. -/
theorem isBipartiteWith_crownGraph (n : ℕ) :
    (crownGraph n).IsBipartiteWith (crownLeft n) (crownRight n) where
  disjoint := Set.disjoint_left.mpr fun _ h0 h1 ↦ absurd (h0.symm.trans h1) (by decide)
  mem_of_adj := fun {u v} huv ↦ by
    rcases u with ⟨a, _⟩; rcases v with ⟨b, _⟩
    fin_cases a <;> fin_cases b <;> simp_all

/-- Every crown graph `crownGraph n` is bipartite. -/
theorem isBipartite_crownGraph (n : ℕ) : (crownGraph n).IsBipartite :=
  (isBipartiteWith_crownGraph n).isBipartite

/-- Explicit induced `2K₂` embedding into `crownGraph n` for `2 ≤ n`, using edges
`(0, 0)-(1, 1)` and `(0, 1)-(1, 0)`. -/
def twoK2GraphEmbeddingCrownGraph {n : ℕ} (hn : 2 ≤ n) : twoK2Graph ↪g crownGraph n :=
  twoK2GraphEmbedding
    (v₀ := ((0 : Fin 2), ⟨0, by omega⟩)) (v₁ := ((1 : Fin 2), ⟨1, by omega⟩))
    (v₂ := ((0 : Fin 2), ⟨1, by omega⟩)) (v₃ := ((1 : Fin 2), ⟨0, by omega⟩))
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp) (by simp) (by simp) (by simp)

private def crownHalfGraph (n : ℕ) (r : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ r i i) :
    SimpleGraph (Fin 2 × Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1 ∧ r u.2 v.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ r v.2 u.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h3⟩ ↦ hirr _ h3) (fun ⟨_, _, h3⟩ ↦ hirr _ h3)⟩

private lemma isChainGraph_crownHalfGraph {n : ℕ} {r : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ r i i)
    (hcmp : ∀ i j : Fin n, (∀ k, r i k → r j k) ∨ (∀ k, r j k → r i k)) :
    (crownHalfGraph n r hirr).IsChainGraph := by
  have hle : crownHalfGraph n r hirr ≤ crownGraph n := fun _ _ h ↦
    h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], fun heq ↦ hirr _ (heq ▸ h3)⟩)
      (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], fun heq ↦ hirr _ (heq ▸ h3)⟩)
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith
    ⟨(isBipartiteWith_crownGraph n).disjoint,
      fun _ _ h ↦ (isBipartiteWith_crownGraph n).mem_of_adj (hle h)⟩
    (crownLeft_union_crownRight n)]
  intro u₁ hu₁ u₂ hu₂
  rcases hcmp u₁.2 u₂.2 with h12 | h21
  · exact Or.inl fun _ hw ↦ hw.elim (fun ⟨_, hw1, hr⟩ ↦ Or.inl ⟨hu₂, hw1, h12 _ hr⟩)
      (fun ⟨h1, _, _⟩ ↦ absurd (hu₁.symm.trans h1) (by decide))
  · exact Or.inr fun _ hw ↦ hw.elim (fun ⟨_, hw1, hr⟩ ↦ Or.inl ⟨hu₁, hw1, h21 _ hr⟩)
      (fun ⟨h1, _, _⟩ ↦ absurd (hu₂.symm.trans h1) (by decide))

private lemma ferrersPartitionNum_crownGraph_le_two (n : ℕ) :
    ferrersPartitionNum (crownGraph n) ≤ 2 := by
  let Gp := crownHalfGraph n (· < ·) lt_irrefl
  let Gm := crownHalfGraph n (· > ·) lt_irrefl
  have hGp_le : Gp ≤ crownGraph n := fun _ _ h ↦
    h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_lt h3⟩)
      (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_gt h3⟩)
  have hGm_le : Gm ≤ crownGraph n := fun _ _ h ↦
    h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_gt h3⟩)
      (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_lt h3⟩)
  have hGp_ch : Gp.IsChainGraph := isChainGraph_crownHalfGraph lt_irrefl fun i j ↦
    (le_total i j).elim (fun h ↦ Or.inr fun _ ↦ lt_of_le_of_lt h)
      (fun h ↦ Or.inl fun _ ↦ lt_of_le_of_lt h)
  have hGm_ch : Gm.IsChainGraph := isChainGraph_crownHalfGraph (r := (· > ·)) lt_irrefl fun i j ↦
    (le_total i j).elim (fun h ↦ Or.inl fun _ hlt ↦ lt_of_lt_of_le hlt h)
      (fun h ↦ Or.inr fun _ hlt ↦ lt_of_lt_of_le hlt h)
  let H : Fin 2 → SimpleGraph (Fin 2 × Fin n) | 0 => Gp | 1 => Gm
  rw [ferrersPartitionNum_le_iff]
  refine hasFerrersPartition_of_edgePartition (by decide : 1 ≤ 2) H
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption) ?_ ?_
  · intro i j hij u v ⟨h1, h2⟩
    have hcontra : ¬ (Gp.Adj u v ∧ Gm.Adj u v) := fun ⟨hp, hm⟩ ↦ by
      rcases hp with ⟨hu, _, hlt⟩ | ⟨hu, _, hlt⟩ <;> rcases hm with ⟨hu', _, hgt⟩ | ⟨hu', _, hgt⟩
      exacts [lt_asymm hlt hgt, absurd (hu.symm.trans hu') (by decide),
        absurd (hu'.symm.trans hu) (by decide), lt_asymm hlt hgt]
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hcontra ⟨h1, h2⟩, hcontra ⟨h2, h1⟩, absurd rfl hij]
  · intro u v huv
    rcases (isBipartiteWith_crownGraph n).mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases lt_or_gt_of_ne huv.2 with hlt | hgt
    exacts [⟨0, Or.inl ⟨hu, hv, hlt⟩⟩, ⟨1, Or.inl ⟨hu, hv, hgt⟩⟩,
      ⟨1, Or.inr ⟨hu, hv, hlt⟩⟩, ⟨0, Or.inr ⟨hu, hv, hgt⟩⟩]

/-- For every `2 ≤ n`, `ferrersPartitionNum (crownGraph n) = 2`. -/
theorem ferrersPartitionNum_crownGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (crownGraph n) = 2 := by
  refine le_antisymm (ferrersPartitionNum_crownGraph_le_two n) ?_
  have hnot1 : ferrersPartitionNum (crownGraph n) ≠ 1 := fun h1 ↦
    (ferrersPartitionNum_eq_one_iff.mp h1).isEmpty_twoK2Graph_embedding.false
      (twoK2GraphEmbeddingCrownGraph hn)
  have hpos := ferrersPartitionNum_pos (crownGraph n)
  omega

/-- For every `3 ≤ n`, `ferrersPartitionNum (crownGraph n) = 2`. -/
theorem ferrersPartitionNum_crownGraph {n : ℕ} (hn : 3 ≤ n) :
    ferrersPartitionNum (crownGraph n) = 2 :=
  ferrersPartitionNum_crownGraph_of_two_le (by omega)

/-- For every `2 ≤ n`, `(crownGraph n).inducedMatchingNumber = 2`. -/
theorem inducedMatchingNumber_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (crownGraph n).inducedMatchingNumber = 2 := by
  refine le_antisymm
    ((inducedMatchingNumber_le_ferrersPartitionNum (crownGraph n)).trans_eq
      (ferrersPartitionNum_crownGraph_of_two_le hn)) ?_
  obtain ⟨M, hcard, hM⟩ := exists_finset_isInducedMatching_card_two_iff.mpr
    (exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding.mpr
      ⟨twoK2GraphEmbeddingCrownGraph hn⟩)
  exact hcard.symm.le.trans hM.card_le_inducedMatchingNumber

private lemma neighborhoodWidth_crownSide (c : Fin 2) (n : ℕ) :
    neighborhoodWidth (crownGraph n) {p : Fin 2 × Fin n | p.1 = c} = n := by
  let emb : Fin n ↪ Fin 2 × Fin n := ⟨fun i ↦ (c, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let A : Finset (Fin 2 × Fin n) := Finset.univ.map emb
  have hA_eq : (A : Set (Fin 2 × Fin n)) = {p : Fin 2 × Fin n | p.1 = c} := by
    ext ⟨a, i⟩
    simp only [A, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_ofPred_eq, emb]
    exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj h).1.symm, fun hc ↦ ⟨i, Prod.ext hc.symm rfl⟩⟩
  have hA_card : A.card = n := by simp [A]
  refine le_antisymm ?_ ?_
  · calc neighborhoodWidth (crownGraph n) {p | p.1 = c}
        ≤ ({p : Fin 2 × Fin n | p.1 = c}).ncard := neighborhoodWidth_le_ncard _ _
      _ = A.card := by rw [← hA_eq, Set.ncard_coe_finset]
      _ = n := hA_card
  · calc n = A.card := hA_card.symm
      _ ≤ neighborhoodWidth (crownGraph n) {p | p.1 = c} :=
        card_le_neighborhoodWidth hA_eq.subset fun u hu v hv hne hsub ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
          have hij : i ≠ j := fun h ↦ hne (congrArg emb h)
          have hmem : (1 - c, j) ∈ (crownGraph n).neighborSet (c, i) :=
            ⟨by dsimp only; fin_cases c <;> decide, hij⟩
          exact (hsub hmem).2 rfl

/-- For every `n : ℕ`, the neighborhood-inclusion poset on `crownLeft n` in `crownGraph n` is
an antichain of width `n`. -/
theorem neighborhoodWidth_crownLeft (n : ℕ) :
    neighborhoodWidth (crownGraph n) (crownLeft n) = n :=
  neighborhoodWidth_crownSide 0 n

/-- For every `n : ℕ`, the neighborhood-inclusion poset on `crownRight n` in `crownGraph n` is
an antichain of width `n`. -/
theorem neighborhoodWidth_crownRight (n : ℕ) :
    neighborhoodWidth (crownGraph n) (crownRight n) = n :=
  neighborhoodWidth_crownSide 1 n

/-- Combined crown-graph separation: for `3 ≤ n`, `crownGraph n` has `fp(H_n) = 2` while both
neighborhood-poset widths equal `n`. -/
theorem ferrersPartitionNum_and_neighborhoodWidth_crownGraph {n : ℕ} (hn : 3 ≤ n) :
    ferrersPartitionNum (crownGraph n) = 2 ∧
      neighborhoodWidth (crownGraph n) (crownLeft n) = n ∧
      neighborhoodWidth (crownGraph n) (crownRight n) = n :=
  ⟨ferrersPartitionNum_crownGraph hn,
    neighborhoodWidth_crownLeft n, neighborhoodWidth_crownRight n⟩

end CrownGraph

/-! ### 4. Complete Bipartite Graphs Minus a Matching (`thm:Kmn-minus-matching`) -/

section CompleteBipartiteMinusMatching

/-- The canonical matching `{s(.inl k, .inr k) | k < min t (min m n)}` in
`completeBipartiteGraph (Fin m) (Fin n)`. When `t ≤ min m n`, this is a `t`-edge matching. -/
def canonicalMatching (m n t : ℕ) : Finset (Sym2 (Fin m ⊕ Fin n)) :=
  Finset.univ.image fun k : Fin (min t (min m n)) ↦
    s(Sum.inl ⟨k.1, by omega⟩, Sum.inr ⟨k.1, by omega⟩)

/-- Membership criterion in `canonicalMatching m n t` for cross-bipartition pairs. -/
theorem mem_canonicalMatching_inl_inr_iff {m n t : ℕ} (i : Fin m) (j : Fin n) :
    s(Sum.inl i, Sum.inr j) ∈ canonicalMatching m n t ↔ i.1 < t ∧ i.1 = j.1 := by
  simp only [canonicalMatching, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false, Fin.ext_iff]
  exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hlt, heq⟩ ↦ ⟨⟨i.1, by omega⟩, rfl, heq⟩⟩

/-- Cardinality of `canonicalMatching m n t` when `t ≤ m` and `t ≤ n`. -/
theorem card_canonicalMatching {m n t : ℕ} (hm : t ≤ m) (hn : t ≤ n) :
    (canonicalMatching m n t).card = t := by
  have hinj : Function.Injective (fun k : Fin (min t (min m n)) ↦
      s(Sum.inl (⟨k.1, by omega⟩ : Fin m), Sum.inr (⟨k.1, by omega⟩ : Fin n))) := by
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h1))
    · cases h1
  rw [canonicalMatching, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- For `t ≤ m` and `t ≤ n`, `canonicalMatching m n t` is a `t`-edge matching of
`completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem isEdgeMatching_canonicalMatching {m n t : ℕ} (hm : t ≤ m) (hn : t ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching t (canonicalMatching m n t) := by
  rw [isEdgeMatching_iff_isMatchingSet, isMatchingSet_iff]
  refine ⟨⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, card_canonicalMatching hm hn⟩
  · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); simp
  · obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    have hk : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne fun h ↦ hne (by subst h; rfl)
    refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h | h
    · exact hk (by simpa using congrArg Fin.val (Sum.inl.inj h))
    · cases h
    · cases h
    · exact hk (by simpa using congrArg Fin.val (Sum.inr.inj h))

private lemma isBipartiteWith_sum_range {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hle : G ≤ completeBipartiteGraph V W) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.trans h2.symm
  mem_of_adj := fun {x y} hxy ↦ by
    rcases x with u | u <;> rcases y with v | v
    exacts [absurd (hle hxy) (by simp), Or.inl ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩,
      Or.inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, absurd (hle hxy) (by simp)]

private lemma range_inl_union_range_inr (V W : Type*) :
    (Set.range (Sum.inl : V → V ⊕ W)) ∪ Set.range Sum.inr = Set.univ := by
  ext (u | v) <;> simp

private lemma delete_canonicalMatching_adj_inl_inr {m n t : ℕ} (i : Fin m) (j : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t)).Adj
      (.inl i) (.inr j) ↔ ¬ (i.1 < t ∧ i.1 = j.1) := by
  simp [mem_canonicalMatching_inl_inr_iff]

private lemma delete_canonicalMatching_adj_inr_inl {m n t : ℕ} (j : Fin n) (i : Fin m) :
    ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t)).Adj
      (.inr j) (.inl i) ↔ ¬ (i.1 < t ∧ i.1 = j.1) := by
  rw [adj_comm, delete_canonicalMatching_adj_inl_inr]

private lemma ferrersPartitionNum_delete_canonicalMatching_le_one {m n t : ℕ} (ht : t ≤ 1) :
    ferrersPartitionNum
      ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t)) = 1 := by
  rw [ferrersPartitionNum_eq_one_iff,
    isChainGraph_iff_nested_left_of_isBipartiteWith
      (isBipartiteWith_sum_range (deleteEdges_le _)) (range_inl_union_range_inr _ _)]
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
  by_cases h1 : i₁.1 = 0
  · refine Or.inl fun w hw ↦ ?_
    rcases w with j | j
    · simp at hw
    · rw [mem_neighborSet, delete_canonicalMatching_adj_inl_inr] at hw ⊢
      by_cases h2 : i₂.1 = 0 <;> [exact fun ⟨hlt, heq⟩ ↦ hw ⟨by omega, by omega⟩; omega]
  · refine Or.inr fun w hw ↦ ?_
    rcases w with j | j
    · simp at hw
    · rw [mem_neighborSet, delete_canonicalMatching_adj_inl_inr]; omega

private def bipartiteSubgraph {m n : ℕ} (r : Fin m → Fin n → Prop) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj | .inl i, .inr j => r i j | .inr j, .inl i => r i j | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma ferrersPartitionNum_delete_canonicalMatching_eq_two {m n t : ℕ}
    (ht : 2 ≤ t) (hm : t ≤ m) (hn : t ≤ n) :
    ferrersPartitionNum
      ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t)) = 2 := by
  let G := (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t)
  change ferrersPartitionNum G = 2
  refine le_antisymm ?_ ?_
  · let Gp : SimpleGraph (Fin m ⊕ Fin n) := bipartiteSubgraph fun i j ↦ i.1 < t ∧ i.1 < j.1
    let Gm : SimpleGraph (Fin m ⊕ Fin n) := bipartiteSubgraph fun i j ↦ j.1 < i.1 ∨ t ≤ i.1
    have hGp_le : Gp ≤ G := fun x y h ↦ by
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim h
      · rw [delete_canonicalMatching_adj_inl_inr]; exact fun ⟨_, _⟩ ↦ by obtain ⟨_, _⟩ := h; omega
      · rw [delete_canonicalMatching_adj_inr_inl]; exact fun ⟨_, _⟩ ↦ by obtain ⟨_, _⟩ := h; omega
      · exact False.elim h
    have hGm_le : Gm ≤ G := fun x y h ↦ by
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim h
      · rw [delete_canonicalMatching_adj_inl_inr]; rcases h with _ | _ <;> omega
      · rw [delete_canonicalMatching_adj_inr_inl]; rcases h with _ | _ <;> omega
      · exact False.elim h
    have hGp_ch : Gp.IsChainGraph := by
      rw [isChainGraph_iff_nested_left_of_isBipartiteWith
        (isBipartiteWith_sum_range (hGp_le.trans (deleteEdges_le _)))
        (range_inl_union_range_inr _ _)]
      rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
      rcases le_total i₁.1 i₂.1 with hle | hle
      · refine Or.inr fun w hw ↦ ?_
        rcases w with _ | j; exacts [False.elim hw, let ⟨_, _⟩ := hw; ⟨by omega, by omega⟩]
      · refine Or.inl fun w hw ↦ ?_
        rcases w with _ | j; exacts [False.elim hw, let ⟨_, _⟩ := hw; ⟨by omega, by omega⟩]
    have hGm_ch : Gm.IsChainGraph := by
      rw [isChainGraph_iff_nested_right_of_isBipartiteWith
        (isBipartiteWith_sum_range (hGm_le.trans (deleteEdges_le _)))
        (range_inl_union_range_inr _ _)]
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      rcases le_total j₁.1 j₂.1 with hle | hle
      · exact Or.inr fun w hw ↦ by
          rcases w with _ | _; exacts [hw.imp (fun h ↦ by omega) id, False.elim hw]
      · exact Or.inl fun w hw ↦ by
          rcases w with _ | _; exacts [hw.imp (fun h ↦ by omega) id, False.elim hw]
    let H : Fin 2 → SimpleGraph (Fin m ⊕ Fin n) | 0 => Gp | 1 => Gm
    rw [ferrersPartitionNum_le_iff]
    refine hasFerrersPartition_of_edgePartition (by decide : 1 ≤ 2) H
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption) ?_ ?_
    · intro i j hij x y ⟨h1, h2⟩
      have hcontra : ¬ (Gp.Adj x y ∧ Gm.Adj x y) := fun ⟨hp, hm⟩ ↦ by
        rcases x with a | a <;> rcases y with b | b
        exacts [hp, by obtain ⟨_, _⟩ := hp; rcases hm with _ | _ <;> omega,
          by obtain ⟨_, _⟩ := hp; rcases hm with _ | _ <;> omega, hp]
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hcontra ⟨h1, h2⟩, hcontra ⟨h2, h1⟩, absurd rfl hij]
    · intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · simp [G] at hxy
      · rw [delete_canonicalMatching_adj_inl_inr] at hxy
        exact if hp : i.1 < t ∧ i.1 < j'.1 then ⟨0, hp⟩
          else ⟨1, by change j'.1 < i.1 ∨ t ≤ i.1; omega⟩
      · rw [delete_canonicalMatching_adj_inr_inl] at hxy
        exact if hp : i'.1 < t ∧ i'.1 < j.1 then ⟨0, hp⟩
          else ⟨1, by change j.1 < i'.1 ∨ t ≤ i'.1; omega⟩
      · simp [G] at hxy
  · have hemb : twoK2Graph ↪g G :=
      twoK2GraphEmbedding
        (v₀ := Sum.inl ⟨0, by omega⟩) (v₁ := Sum.inr ⟨1, by omega⟩)
        (v₂ := Sum.inl ⟨1, by omega⟩) (v₃ := Sum.inr ⟨0, by omega⟩)
        (by rw [delete_canonicalMatching_adj_inl_inr]; dsimp only; omega)
        (by rw [delete_canonicalMatching_adj_inl_inr]; dsimp only; omega) (by simp [G])
        (by rw [delete_canonicalMatching_adj_inl_inr]; dsimp only; omega)
        (by rw [delete_canonicalMatching_adj_inr_inl]; dsimp only; omega) (by simp [G])
    have hnot1 : ferrersPartitionNum G ≠ 1 := fun h1 ↦
      (ferrersPartitionNum_eq_one_iff.mp h1).isEmpty_twoK2Graph_embedding.false hemb
    have hpos := ferrersPartitionNum_pos G
    omega

private lemma exists_perm_map_eq_castLE {t m : ℕ} (ht : t ≤ m)
    (f : Fin t → Fin m) (hf : Function.Injective f) :
    ∃ σ : Fin m ≃ Fin m, ∀ k : Fin t, σ (f k) = ⟨k.1, by omega⟩ := by
  classical
  let g : Fin t → Fin m := fun k ↦ ⟨k.1, by omega⟩
  have hg : Function.Injective g := fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
  let eS : Fin t ≃ Set.range f := Equiv.ofInjective f hf
  let eT : Fin t ≃ Set.range g := Equiv.ofInjective g hg
  have hcardSc : Fintype.card {x : Fin m // x ∉ Set.range f} =
      Fintype.card {x : Fin m // x ∉ Set.range g} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      ← Fintype.card_congr eS, ← Fintype.card_congr eT]
  let σ : Fin m ≃ Fin m := (Equiv.sumCompl (· ∈ Set.range f)).symm.trans
    ((Equiv.sumCongr (eS.symm.trans eT) (Fintype.equivOfCardEq hcardSc)).trans
      (Equiv.sumCompl (· ∈ Set.range g)))
  refine ⟨σ, fun k ↦ ?_⟩
  have hfk : f k ∈ Set.range f := ⟨k, rfl⟩
  have heS_symm : eS.symm ⟨f k, hfk⟩ = k := eS.symm_apply_eq.mpr rfl
  simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hfk, Equiv.sumCongr_apply,
    Sum.map_inl, heS_symm, Equiv.sumCompl_apply_inl]; rfl

private lemma exists_iso_delete_canonicalMatching {m n t : ℕ}
    {M : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching t M) :
    t ≤ m ∧ t ≤ n ∧
      Nonempty (((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges M) ≃g
        ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (canonicalMatching m n t))) := by
  classical
  have hex : ∀ e : M, ∃ p : Fin m × Fin n, e.1 = s(Sum.inl p.1, Sum.inr p.2) := fun ⟨e, he⟩ ↦ by
    have hedge : e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := hM.1.1 he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with i | j <;> rcases y with i' | j'
      exacts [by simp at hedge, ⟨(i, j'), rfl⟩, ⟨(i', j), Sym2.eq_swap⟩, by simp at hedge]
  let eM : Fin t ≃ M := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM.2])).symm
  let u : Fin t → Fin m := fun k ↦ (hex (eM k)).choose.1
  let v : Fin t → Fin n := fun k ↦ (hex (eM k)).choose.2
  have huv_eq : ∀ k : Fin t, (eM k).1 = s(Sum.inl (u k), Sum.inr (v k)) :=
    fun k ↦ (hex (eM k)).choose_spec
  have hu_inj : Function.Injective u := fun k₁ k₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp
      (hM.1.2 (eM k₁).2 (eM k₂).2 fun h ↦ hne (eM.injective (Subtype.ext h)))
      (by rw [huv_eq k₁]; exact Sym2.mem_mk_left _ _)
      (by rw [huv_eq k₂, heq]; exact Sym2.mem_mk_left _ _)
  have hv_inj : Function.Injective v := fun k₁ k₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp
      (hM.1.2 (eM k₁).2 (eM k₂).2 fun h ↦ hne (eM.injective (Subtype.ext h)))
      (by rw [huv_eq k₁]; exact Sym2.mem_mk_right _ _)
      (by rw [huv_eq k₂, heq]; exact Sym2.mem_mk_right _ _)
  have hm : t ≤ m := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective u hu_inj
  have hn : t ≤ n := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hv_inj
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq_castLE hm u hu_inj
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq_castLE hn v hv_inj
  let iso := completeBipartiteGraphCongr σ τ
  have himg : Sym2.map iso '' (M : Set (Sym2 (Fin m ⊕ Fin n))) =
      (canonicalMatching m n t : Set (Sym2 (Fin m ⊕ Fin n))) := by
    ext e; simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨e', he', rfl⟩
      let k := eM.symm ⟨e', he'⟩
      rw [(show e' = (eM k).1 by simp [k]), huv_eq k]
      change s(Sum.inl (σ (u k)), Sum.inr (τ (v k))) ∈ canonicalMatching m n t
      rw [hσ k, hτ k, mem_canonicalMatching_inl_inr_iff]; exact ⟨k.isLt, rfl⟩
    · intro he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
      let k' : Fin t := ⟨k.1, by omega⟩
      refine ⟨(eM k').1, (eM k').2, ?_⟩
      rw [huv_eq k']
      change s(Sum.inl (σ (u k')), Sum.inr (τ (v k'))) =
        s(Sum.inl ⟨k.1, by omega⟩, Sum.inr ⟨k.1, by omega⟩)
      rw [hσ k', hτ k']
  exact ⟨hm, hn, ⟨himg ▸ iso.deleteEdges (M : Set (Sym2 (Fin m ⊕ Fin n)))⟩⟩

/-- Deleting a matching of size at most `1` from `K_{m,n}` yields a Ferrers (chain) graph, so
its Ferrers partition number is `1`. -/
theorem ferrersPartitionNum_completeBipartiteGraph_deleteEdges_le_one {m n t : ℕ}
    {M : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching t M) (ht : t ≤ 1) :
    ferrersPartitionNum ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges M) = 1 := by
  obtain ⟨_, _, ⟨iso⟩⟩ := exists_iso_delete_canonicalMatching hM
  rw [ferrersPartitionNum_congr iso]; exact ferrersPartitionNum_delete_canonicalMatching_le_one ht

/-- Deleting a matching of size at least `2` from `K_{m,n}` yields a graph with Ferrers
partition number `2`. -/
theorem ferrersPartitionNum_completeBipartiteGraph_deleteEdges_eq_two {m n t : ℕ}
    {M : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching t M) (ht : 2 ≤ t) :
    ferrersPartitionNum ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges M) = 2 := by
  obtain ⟨hm, hn, ⟨iso⟩⟩ := exists_iso_delete_canonicalMatching hM
  rw [ferrersPartitionNum_congr iso]
  exact ferrersPartitionNum_delete_canonicalMatching_eq_two ht hm hn

/-- For any `t`-edge matching `M` of `completeBipartiteGraph (Fin m) (Fin n)`, deleting `M`
gives Ferrers partition number `1` if `t ≤ 1` and `2` if `2 ≤ t`. -/
theorem ferrersPartitionNum_completeBipartiteGraph_deleteEdges {m n t : ℕ}
    {M : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching t M) :
    ferrersPartitionNum ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges M) =
      if t ≤ 1 then 1 else 2 := by
  split_ifs with ht
  · exact ferrersPartitionNum_completeBipartiteGraph_deleteEdges_le_one hM ht
  · exact ferrersPartitionNum_completeBipartiteGraph_deleteEdges_eq_two hM (by omega)

/-- Bridge from Mathlib's `SimpleGraph.Subgraph.IsMatching` to `SimpleGraph.IsMatchingSet`. -/
theorem isMatchingSet_edgeSet_of_subgraph_isMatching {V : Type*} {G : SimpleGraph V}
    {S : G.Subgraph} (hS : S.IsMatching) : G.IsMatchingSet S.edgeSet := by
  rw [isMatchingSet_iff]
  refine ⟨S.edgeSet_subset, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
  induction e₁ using Sym2.ind with
  | _ a b => induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : S.Adj a b := he₁; have hcd : S.Adj c d := he₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv₂ with h | h <;> subst h
      exacts [hne (by rw [hS.eq_of_adj_left hab hcd]),
        hne (by rw [hS.eq_of_adj_left hab hcd.symm, Sym2.eq_swap]),
        hne (by rw [hS.eq_of_adj_left hab.symm hcd, Sym2.eq_swap]),
        hne (by rw [hS.eq_of_adj_right hab hcd])]

/-- For any matching subgraph `S` of `K_{m,n}`, deleting `S.edgeSet` gives Ferrers partition
number `1` if `S.edgeSet.ncard ≤ 1` and `2` otherwise. -/
theorem ferrersPartitionNum_completeBipartiteGraph_deleteEdges_of_subgraph_isMatching
    {m n : ℕ} {S : (completeBipartiteGraph (Fin m) (Fin n)).Subgraph} (hS : S.IsMatching) :
    ferrersPartitionNum ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges S.edgeSet) =
      if S.edgeSet.ncard ≤ 1 then 1 else 2 := by
  classical
  let M : Finset (Sym2 (Fin m ⊕ Fin n)) := (Set.toFinite S.edgeSet).toFinset
  have hM_coe : (M : Set (Sym2 (Fin m ⊕ Fin n))) = S.edgeSet := Set.Finite.coe_toFinset _
  have hM_card : M.card = S.edgeSet.ncard := by rw [← hM_coe, Set.ncard_coe_finset]
  have hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching S.edgeSet.ncard M :=
    ⟨hM_coe.symm ▸ isMatchingSet_edgeSet_of_subgraph_isMatching hS, hM_card⟩
  have h := ferrersPartitionNum_completeBipartiteGraph_deleteEdges hM
  rwa [hM_coe] at h

end CompleteBipartiteMinusMatching

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `gapFamily 2`:
bipartite, `ν_ind(F_2) = 4`, `fp(F_2) = 6`, and `fp(F_2) - ν_ind(F_2) = 2`. -/
theorem nonvacuity_gapFamily_two :
    (gapFamily 2).IsBipartite ∧ (gapFamily 2).inducedMatchingNumber = 4 ∧
      ferrersPartitionNum (gapFamily 2) = 6 ∧
      ferrersPartitionNum (gapFamily 2) - (gapFamily 2).inducedMatchingNumber = 2 :=
  ⟨isBipartite_gapFamily 2, inducedMatchingNumber_gapFamily 2,
    ferrersPartitionNum_gapFamily (by decide),
    ferrersPartitionNum_sub_inducedMatchingNumber_gapFamily (by decide)⟩

/-- Concrete non-vacuity witness on `crownGraph 4`:
bipartite, `fp(H_4) = 2`, `ν_ind(H_4) = 2`, and both neighborhood-poset widths equal `4`. -/
theorem nonvacuity_crownGraph_four :
    (crownGraph 4).IsBipartite ∧ ferrersPartitionNum (crownGraph 4) = 2 ∧
      (crownGraph 4).inducedMatchingNumber = 2 ∧
      neighborhoodWidth (crownGraph 4) (crownLeft 4) = 4 ∧
      neighborhoodWidth (crownGraph 4) (crownRight 4) = 4 :=
  ⟨isBipartite_crownGraph 4, ferrersPartitionNum_crownGraph (by decide),
    inducedMatchingNumber_crownGraph (by decide),
    neighborhoodWidth_crownLeft 4, neighborhoodWidth_crownRight 4⟩

/-- Concrete non-vacuity witness on `K_{3,4}` minus a matching of size `1` (`fp = 1`) and of size
`2` (`fp = 2`). -/
theorem nonvacuity_completeBipartite_three_four_deleteEdges :
    (completeBipartiteGraph (Fin 3) (Fin 4)).IsEdgeMatching 1 (canonicalMatching 3 4 1) ∧
    ferrersPartitionNum
      ((completeBipartiteGraph (Fin 3) (Fin 4)).deleteEdges (canonicalMatching 3 4 1)) = 1 ∧
    (completeBipartiteGraph (Fin 3) (Fin 4)).IsEdgeMatching 2 (canonicalMatching 3 4 2) ∧
    ferrersPartitionNum
      ((completeBipartiteGraph (Fin 3) (Fin 4)).deleteEdges (canonicalMatching 3 4 2)) = 2 :=
  ⟨isEdgeMatching_canonicalMatching (by decide) (by decide),
    ferrersPartitionNum_completeBipartiteGraph_deleteEdges_le_one
      (isEdgeMatching_canonicalMatching (by decide) (by decide)) (by decide),
    isEdgeMatching_canonicalMatching (by decide) (by decide),
    ferrersPartitionNum_completeBipartiteGraph_deleteEdges_eq_two
      (isEdgeMatching_canonicalMatching (by decide) (by decide)) (by decide)⟩

end NonVacuity

end Papers.arxiv_2603_00593
