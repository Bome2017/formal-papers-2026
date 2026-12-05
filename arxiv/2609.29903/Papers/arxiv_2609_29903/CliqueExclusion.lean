module

/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import Papers.arxiv_2609_29903.BipartiteBounds
public import Papers.arxiv_2609_29903.ForbiddenGraphs

import Papers.arxiv_2609_29903.CliqueLinks
import Papers.arxiv_2609_29903.SixVertexLinks

/-!
# Slice Double-Counting, Upper Bound, and Five-Clique Exclusion Under Four-Vertex Deletion

This module establishes the reusable `1`-slice double-counting inequalities over complete `4`-sets
and the upper-bound and $K_5^{(3)}$-exclusion half of the four-vertex deletion engine in Chunqiu
Fang's determination of the exact Turán number of $F^-_{4,3}$ (`arXiv:2609.29903v1`):

1. **Reusable `1`-slice double-counting bounds**: summing the core-weight bound over complete
   `4`-subsets yields `four_mul_card_sliceEdges_one_le_five_mul_gammaBound` around any complete
   `5`-set and `two_mul_card_sliceEdges_one_le_three_mul_gammaBound` around any `6`-set inducing
   at least `19` hyperedges.
2. **Upper bound and $K_5^{(3)}$-exclusion under four-vertex deletion**:
   `card_edges_le_balancedBipartiteCount_of_delete_four` proves
   `#H.edges ≤ balancedBipartiteCount n` for `n ≥ 8` under complete `4`-set deletion, and
   `not_embeds_complete_five_of_card_eq_of_delete_four` excludes embedded copies of
   `complete 3 (Fin 5)` when `#H.edges = balancedBipartiteCount n`.

## Main declarations

- `TauCeti.UniformHypergraph.four_mul_card_sliceEdges_one_le_five_mul_gammaBound`,
  `TauCeti.UniformHypergraph.two_mul_card_sliceEdges_one_le_three_mul_gammaBound`
- `TauCeti.UniformHypergraph.card_edges_le_balancedBipartiteCount_of_delete_four`,
  `TauCeti.UniformHypergraph.not_embeds_complete_five_of_card_eq_of_delete_four`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{lem:engine}` (upper bound, $K_5^{(3)}$-exclusion at equality, and equations
  `\label{eq:delete-assumption}`, and
  `\label{eq:E1-six-lower}`): `four_mul_card_sliceEdges_one_le_five_mul_gammaBound`,
  `card_edges_le_balancedBipartiteCount_of_delete_four`,
  `not_embeds_complete_five_of_card_eq_of_delete_four`.
- `\label{lem:bases}` (six-set and five-set `1`-slice double-counting bounds):
  `two_mul_card_sliceEdges_one_le_three_mul_gammaBound`,
  `four_mul_card_sliceEdges_one_le_five_mul_gammaBound`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Binomial and `gammaBound` arithmetic helpers -/

section ArithmeticHelpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    rcases m with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; ring

private lemma not_five_mul_gammaBound_le_of_even {t E : ℕ} (ht : 3 ≤ t) (heven : Even t)
    (hE : E ≤ 3 * (t - 1).choose 2 + 5 * (t - 1)) (hge : 5 * gammaBound t ≤ 4 * E) :
    False := by
  rcases heven with ⟨k, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  have h1 := two_mul_choose_two (q + 2 + (q + 2))
  have h2 := two_mul_choose_two (q + 2 + (q + 2) - 1)
  rw [gammaBound_def] at hge
  rw [show (q + 2 + (q + 2)) / 2 = q + 2 by omega] at hge
  rw [show q + 2 + (q + 2) - 1 = 2 * q + 3 by omega] at h1 h2 hE
  rw [show 2 * q + 3 - 1 = 2 * q + 2 by omega] at h2
  rw [show q + 2 + (q + 2) = 2 * q + 4 by ring] at h1 hge
  nlinarith

private lemma not_three_mul_gammaBound_le_two_mul {m E : ℕ} (hm : 2 ≤ m)
    (hE : E ≤ 3 * (m - 1).choose 2 + 5 * (m - 1)) (hge : 9 * gammaBound m ≤ 4 + 6 * E) :
    False := by
  have h32 : 3 * gammaBound m ≤ 2 * E := by
    rcases even_gammaBound m with ⟨g, hg⟩
    omega
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have h1 := two_mul_choose_two (d + 2)
  have h2 := two_mul_choose_two (d + 1)
  rw [gammaBound_def] at h32
  rw [show (d + 2) / 2 = d / 2 + 1 by omega] at h32
  rw [show d + 2 - 1 = d + 1 by omega] at h1 hE
  rw [show d + 1 - 1 = d by omega] at h2
  have hcomb : 9 * ((d + 2) * (d + 1)) + 6 ≤ 6 * ((d + 1) * d) + 20 * (d + 1) := by omega
  nlinarith

end ArithmeticHelpers

/-! ### Pair-sum bounds for `coreWeight` -/

section PairCoreWeightSums

private lemma pair_right_injective {V : Type*} [DecidableEq V] (v : V) :
    Function.Injective (fun z : V ↦ ({v, z} : Finset V)) := by
  intro z₁ z₂ hEq
  change ({v, z₁} : Finset V) = {v, z₂} at hEq
  have hz₁ : z₁ ∈ ({v, z₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self z₁)
  rcases mem_insert.mp hz₁ with rfl | hz₁'
  · have hz₂ : z₂ ∈ ({z₁, z₁} : Finset V) :=
      hEq.symm ▸ mem_insert_of_mem (mem_singleton_self z₂)
    exact (by simpa using hz₂ : z₂ = z₁).symm
  · exact mem_singleton.mp hz₁'

private lemma sum_powersetCard_two_insert {V : Type*} [DecidableEq V]
    {A : Finset V} {v : V} (hv : v ∉ A) (f : Finset V → ℕ) :
    ∑ P ∈ (insert v A).powersetCard 2, f P =
      ∑ P ∈ A.powersetCard 2, f P + ∑ z ∈ A, f {v, z} := by
  let E₂ : Finset (Finset V) := A.image fun z ↦ ({v, z} : Finset V)
  have hunion : (insert v A).powersetCard 2 = A.powersetCard 2 ∪ E₂ := by
    ext P; simp only [E₂, mem_union, mem_powersetCard, mem_image]
    refine ⟨fun ⟨hPsub, hP2⟩ ↦ ?_, ?_⟩
    · by_cases hvP : v ∈ P
      · have hcard1 : #(P.erase v) = 1 := by rw [card_erase_of_mem hvP, hP2]
        rcases card_eq_one.mp hcard1 with ⟨z, hzEq⟩
        have hz_er : z ∈ P.erase v := hzEq ▸ mem_singleton_self z
        have hzA : z ∈ A :=
          (mem_insert.mp (hPsub (mem_of_mem_erase hz_er))).resolve_left (ne_of_mem_erase hz_er)
        exact Or.inr ⟨z, hzA, by rw [← hzEq, insert_erase hvP]⟩
      · exact Or.inl ⟨fun x hx ↦ (mem_insert.mp (hPsub hx)).resolve_left fun hxv ↦ hvP (hxv ▸ hx),
          hP2⟩
    · rintro (⟨hPA, hP2⟩ | ⟨z, hzA, rfl⟩)
      · exact ⟨hPA.trans (subset_insert v A), hP2⟩
      · exact ⟨insert_subset (mem_insert_self v A)
          (singleton_subset_iff.mpr (mem_insert_of_mem hzA)),
          card_pair fun hEq ↦ hv (hEq ▸ hzA)⟩
  have hdisj : Disjoint (A.powersetCard 2) E₂ := by
    refine disjoint_left.mpr fun P hP₁ hP₂ ↦ ?_
    rcases mem_image.mp hP₂ with ⟨z, _, rfl⟩
    exact hv ((mem_powersetCard.mp hP₁).1 (mem_insert_self v {z}))
  rw [hunion, sum_union hdisj, sum_image fun z₁ _ z₂ _ hEq ↦ pair_right_injective v hEq]

private lemma sum_coreWeight_le_three_mul_choose_two {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U : Finset V}
    (hpair : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → H.coreWeight S {u, v} ≤ 3) :
    ∑ P ∈ U.powersetCard 2, H.coreWeight S P ≤ 3 * (#U).choose 2 := by
  calc ∑ P ∈ U.powersetCard 2, H.coreWeight S P
      ≤ ∑ _P ∈ U.powersetCard 2, 3 := sum_le_sum fun P hP ↦ by
        rcases mem_powersetCard.mp hP with ⟨hPU, hP2⟩
        rcases card_eq_two.mp hP2 with ⟨u, v, huv, rfl⟩
        exact hpair u (hPU (mem_insert_self u {v}))
          v (hPU (mem_insert_of_mem (mem_singleton_self v))) huv
    _ = 3 * (#U).choose 2 := by rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm]

private lemma sum_coreWeight_le_of_exceptional_vertex {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U : Finset V} {z : V} (hz : z ∈ U)
    (hpair : ∀ u ∈ U.erase z, ∀ v ∈ U.erase z, u ≠ v → H.coreWeight S {u, v} ≤ 3)
    (hzpair : ∀ u ∈ U.erase z, H.coreWeight S {z, u} ≤ 5) :
    ∑ P ∈ U.powersetCard 2, H.coreWeight S P ≤ 3 * (#U - 1).choose 2 + 5 * (#U - 1) := by
  have hins := sum_powersetCard_two_insert (notMem_erase z U) (H.coreWeight S)
  rw [insert_erase hz] at hins
  rw [hins]
  have h1 := sum_coreWeight_le_three_mul_choose_two hpair
  have h2 : ∑ u ∈ U.erase z, H.coreWeight S {z, u} ≤ 5 * #(U.erase z) :=
    calc ∑ u ∈ U.erase z, H.coreWeight S {z, u}
        ≤ ∑ _u ∈ U.erase z, 5 := sum_le_sum hzpair
      _ = 5 * #(U.erase z) := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [card_erase_of_mem hz] at h1 h2
  exact Nat.add_le_add h1 h2

end PairCoreWeightSums

/-! ### Double-counting slices and touching counts over complete `4`-subsets -/

section SliceDoubleCounting

private lemma sum_coreWeight_compl_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Z R : Finset V} (hRZ : R ⊆ Z) :
    ∑ P ∈ (univ \ Z).powersetCard 2, H.coreWeight R P =
      #((H.sliceEdges Z 1).filter fun e ↦ (e ∩ R).Nonempty) := by
  rw [H.sum_coreWeight_eq_card_filter (Disjoint.mono_left hRZ disjoint_sdiff_self_right)]
  congr 1; ext e
  simp only [mem_filter, mem_sliceEdges_iff]
  refine ⟨fun ⟨he, hR1, hU2⟩ ↦ ⟨⟨he, ?_⟩, card_pos.mp (by omega)⟩, fun ⟨⟨he, hZ1⟩, hne⟩ ↦ ?_⟩
  · have hge : 1 ≤ #(e ∩ Z) := hR1 ▸ card_le_card (inter_subset_inter_left hRZ)
    have hdisj : Disjoint (e ∩ Z) (e ∩ (univ \ Z)) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_self_right
    have hle : #(e ∩ Z) + #(e ∩ (univ \ Z)) ≤ 3 :=
      (card_union_of_disjoint hdisj).symm.le.trans
        ((card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq
          (H.edge_card e he))
    omega
  · have hpos : 0 < #(e ∩ R) := card_pos.mpr hne
    have hle : #(e ∩ R) ≤ #(e ∩ Z) := card_le_card (inter_subset_inter_left hRZ)
    have hEq : e ∩ (univ \ Z) = e \ Z := Finset.ext fun x ↦ by
      simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    have hadd := card_sdiff_add_card_inter e Z
    have hc := H.edge_card e he
    exact ⟨he, by omega, by rw [hEq]; omega⟩

private lemma touchingCount_of_subset_eq {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {Z R : Finset V} (hRZ : R ⊆ Z) :
    H.touchingCount R =
      #((H.sliceEdges Z 1).filter fun e ↦ (e ∩ R).Nonempty) +
      #((H.sliceEdges Z 2).filter fun e ↦ (e ∩ R).Nonempty) +
      #((H.sliceEdges Z 3).filter fun e ↦ (e ∩ R).Nonempty) := by
  let F₁ := (H.sliceEdges Z 1).filter fun e ↦ (e ∩ R).Nonempty
  let F₂ := (H.sliceEdges Z 2).filter fun e ↦ (e ∩ R).Nonempty
  let F₃ := (H.sliceEdges Z 3).filter fun e ↦ (e ∩ R).Nonempty
  have hunion : H.edges.filter (fun e ↦ (e ∩ R).Nonempty) = (F₁ ∪ F₂) ∪ F₃ := by
    ext e; simp only [F₁, F₂, F₃, mem_union, mem_filter, mem_sliceEdges_iff]
    refine ⟨fun ⟨he, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hpos : 0 < #(e ∩ Z) :=
        (card_pos.mpr hne).trans_le (card_le_card (inter_subset_inter_left hRZ))
      have hle : #(e ∩ Z) ≤ 3 := (card_le_card inter_subset_left).trans_eq (H.edge_card e he)
      rcases (by omega : #(e ∩ Z) = 1 ∨ #(e ∩ Z) = 2 ∨ #(e ∩ Z) = 3) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨⟨he, h1⟩, hne⟩)
      · exact Or.inl (Or.inr ⟨⟨he, h2⟩, hne⟩)
      · exact Or.inr ⟨⟨he, h3⟩, hne⟩
    · rcases h with (⟨⟨he, _⟩, hne⟩ | ⟨⟨he, _⟩, hne⟩) | ⟨⟨he, _⟩, hne⟩ <;> exact ⟨he, hne⟩
  have hdisj₁₂ : Disjoint F₁ F₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have hc₁ := (mem_sliceEdges_iff.mp (mem_filter.mp h₁).1).2
    have hc₂ := (mem_sliceEdges_iff.mp (mem_filter.mp h₂).1).2; omega
  have hdisj₁₂₃ : Disjoint (F₁ ∪ F₂) F₃ := disjoint_left.mpr fun _ h₁₂ h₃ ↦ by
    have hc₃ := (mem_sliceEdges_iff.mp (mem_filter.mp h₃).1).2
    rcases mem_union.mp h₁₂ with h₁ | h₂ <;>
      [have hc₁ := (mem_sliceEdges_iff.mp (mem_filter.mp h₁).1).2;
        have hc₂ := (mem_sliceEdges_iff.mp (mem_filter.mp h₂).1).2] <;> omega
  rw [touchingCount_def, hunion, card_union_of_disjoint hdisj₁₂₃, card_union_of_disjoint hdisj₁₂]

private lemma card_powersetCard_filter_nonempty {V : Type*} [DecidableEq V]
    {Z T : Finset V} (hTZ : T ⊆ Z) (k : ℕ) :
    #((Z.powersetCard k).filter fun R ↦ (T ∩ R).Nonempty) =
      (#Z).choose k - (#Z - #T).choose k := by
  have hpart := card_filter_add_card_filter_not (s := Z.powersetCard k)
    (p := fun R ↦ (T ∩ R).Nonempty)
  have hnot : (Z.powersetCard k).filter (fun R ↦ ¬ (T ∩ R).Nonempty) =
      (Z \ T).powersetCard k := by
    ext R; simp only [mem_filter, mem_powersetCard, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty, subset_sdiff]
    exact ⟨fun ⟨⟨hRZ, hRk⟩, hd⟩ ↦ ⟨⟨hRZ, hd.symm⟩, hRk⟩,
      fun ⟨⟨hRZ, hd⟩, hRk⟩ ↦ ⟨⟨hRZ, hRk⟩, hd.symm⟩⟩
  rw [hnot, card_powersetCard, card_powersetCard, card_sdiff_of_subset hTZ] at hpart
  omega

private lemma sum_powersetCard_card_sliceEdges_filter {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (Z : Finset V) (j k : ℕ) :
    ∑ R ∈ Z.powersetCard k, #((H.sliceEdges Z j).filter fun e ↦ (e ∩ R).Nonempty) =
      ((#Z).choose k - (#Z - j).choose k) * #(H.sliceEdges Z j) := by
  calc ∑ R ∈ Z.powersetCard k, #((H.sliceEdges Z j).filter fun e ↦ (e ∩ R).Nonempty)
      = ∑ R ∈ Z.powersetCard k, ∑ e ∈ H.sliceEdges Z j,
          if (e ∩ R).Nonempty then 1 else 0 :=
        sum_congr rfl fun _ _ ↦ card_filter _ _
    _ = ∑ e ∈ H.sliceEdges Z j,
          #((Z.powersetCard k).filter fun R ↦ (e ∩ R).Nonempty) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    _ = ∑ _e ∈ H.sliceEdges Z j, ((#Z).choose k - (#Z - j).choose k) := by
        refine sum_congr rfl fun e he ↦ ?_
        have hej : #(e ∩ Z) = j := (mem_sliceEdges_iff.mp he).2
        have hfeq : (Z.powersetCard k).filter (fun R ↦ (e ∩ R).Nonempty) =
            (Z.powersetCard k).filter (fun R ↦ ((e ∩ Z) ∩ R).Nonempty) :=
          filter_congr fun R hR ↦ by
            rw [inter_assoc, inter_eq_right.mpr (mem_powersetCard.mp hR).1]
        rw [hfeq, card_powersetCard_filter_nonempty inter_subset_right k, hej]
    _ = ((#Z).choose k - (#Z - j).choose k) * #(H.sliceEdges Z j) := by
        rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_sdiff_mixed_pair_and_isCompleteSet {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y A B : Finset V}
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B)
    (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A})
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    #(Y \ {a, b}) = 4 ∧ H.IsCompleteSet (Y \ {a, b}) := by
  have hab : a ≠ b := fun hEq ↦ disjoint_left.mp hdisj ha (hEq ▸ hb)
  have haY : a ∈ Y := hYAB ▸ mem_union_left B ha
  have hbY : b ∈ Y := hYAB ▸ mem_union_right A hb
  refine ⟨by rw [card_sdiff_of_subset (insert_subset haY (singleton_subset_iff.mpr hbY)),
      hY, card_pair hab],
    isCompleteSet_iff.mpr fun e he ↦ ?_⟩
  rcases mem_powersetCard.mp he with ⟨heR, he3⟩
  have he_ind : e ∈ (H.induce Y).edges := by
    rw [hind]
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heR.trans sdiff_subset, he3⟩,
      mem_singleton.not.mpr fun hEq ↦ (mem_sdiff.mp (heR (hEq ▸ ha))).2 (mem_insert_self a {b})⟩
  exact (mem_induce_edges_iff.mp he_ind).1

private lemma sum_mixed_card_sliceEdges_one_filter {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {Y A B : Finset V}
    (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3) :
    ∑ p ∈ A ×ˢ B, #((H.sliceEdges Y 1).filter fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) =
      6 * #(H.sliceEdges Y 1) := by
  calc ∑ p ∈ A ×ˢ B, #((H.sliceEdges Y 1).filter fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty)
      = ∑ p ∈ A ×ˢ B, ∑ e ∈ H.sliceEdges Y 1,
          if (e ∩ (Y \ {p.1, p.2})).Nonempty then 1 else 0 :=
        sum_congr rfl fun _ _ ↦ card_filter _ _
    _ = ∑ e ∈ H.sliceEdges Y 1,
          #((A ×ˢ B).filter fun p ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    _ = ∑ _e ∈ H.sliceEdges Y 1, 6 := by
        refine sum_congr rfl fun e he ↦ ?_
        rcases card_eq_one.mp (mem_sliceEdges_iff.mp he).2 with ⟨z, hzEq⟩
        have hzY : z ∈ Y := (mem_inter.mp (hzEq ▸ mem_singleton_self z)).2
        have hfeq1 : (A ×ˢ B).filter (fun p ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) =
            (A ×ˢ B).filter (fun p ↦ z ∉ ({p.1, p.2} : Finset V)) := by
          refine filter_congr fun p _ ↦ ?_
          have hinter : e ∩ (Y \ {p.1, p.2}) = (e ∩ Y) \ {p.1, p.2} := by
            ext w; simp only [mem_inter, mem_sdiff, and_assoc]
          rw [hinter, hzEq]
          exact ⟨fun ⟨w, hw⟩ ↦ (mem_singleton.mp (mem_sdiff.mp hw).1) ▸ (mem_sdiff.mp hw).2,
            fun hznot ↦ ⟨z, mem_sdiff.mpr ⟨mem_singleton_self z, hznot⟩⟩⟩
        rw [hfeq1]
        rcases mem_union.mp (hYAB ▸ hzY) with hzA | hzB
        · have hfeq2 : (A ×ˢ B).filter (fun p ↦ z ∉ ({p.1, p.2} : Finset V)) =
              (A.erase z) ×ˢ B := by
            ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or,
              mem_erase]
            exact ⟨fun ⟨⟨ha, hb⟩, hza, _⟩ ↦ ⟨⟨Ne.symm hza, ha⟩, hb⟩,
              fun ⟨⟨haz, ha⟩, hb⟩ ↦
                ⟨⟨ha, hb⟩, haz.symm, fun hzb ↦ disjoint_left.mp hdisj hzA (hzb ▸ hb)⟩⟩
          rw [hfeq2, card_product, card_erase_of_mem hzA, hA, hB]
        · have hfeq2 : (A ×ˢ B).filter (fun p ↦ z ∉ ({p.1, p.2} : Finset V)) =
              A ×ˢ (B.erase z) := by
            ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or,
              mem_erase]
            exact ⟨fun ⟨⟨ha, hb⟩, _, hzb⟩ ↦ ⟨ha, Ne.symm hzb, hb⟩,
              fun ⟨ha, hbz, hb⟩ ↦
                ⟨⟨ha, hb⟩, fun hza ↦ disjoint_right.mp hdisj hzB (hza ▸ ha), hbz.symm⟩⟩
          rw [hfeq2, card_product, card_erase_of_mem hzB, hA, hB]
    _ = 6 * #(H.sliceEdges Y 1) := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma six_mul_card_sliceEdges_one_le_nine_mul_gammaBound {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {Y A B : Finset V}
    (hfree : ¬ f43Minus.Embeds H) (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B)
    (hA : #A = 3) (hB : #B = 3) (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A}) :
    6 * #(H.sliceEdges Y 1) ≤ 9 * gammaBound (Fintype.card V - 6) := by
  have hUcard : #(univ \ Y) = Fintype.card V - 6 := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
  rw [← sum_mixed_card_sliceEdges_one_filter H hYAB hdisj hA hB]
  calc ∑ p ∈ A ×ˢ B, #((H.sliceEdges Y 1).filter fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty)
      = ∑ p ∈ A ×ˢ B, ∑ P ∈ (univ \ Y).powersetCard 2, H.coreWeight (Y \ {p.1, p.2}) P :=
        sum_congr rfl fun p _ ↦ (sum_coreWeight_compl_sub_eq H sdiff_subset).symm
    _ ≤ ∑ _p ∈ A ×ˢ B, gammaBound (Fintype.card V - 6) := sum_le_sum fun p hp ↦ by
        rcases mem_product.mp hp with ⟨ha, hb⟩
        rcases card_sdiff_mixed_pair_and_isCompleteSet hY hYAB hdisj hind ha hb with ⟨hR4, hRcomp⟩
        exact sum_coreWeight_le_gammaBound_of_card hfree hR4 hRcomp
          (Disjoint.mono_left sdiff_subset disjoint_sdiff_self_right) hUcard
    _ = 9 * gammaBound (Fintype.card V - 6) := by
        rw [sum_const, card_product, hA, hB, smul_eq_mul]

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on a finite vertex type `V`, any complete
`5`-element vertex subset `X` satisfies
`4 * #(H.sliceEdges X 1) ≤ 5 * gammaBound (Fintype.card V - 5)`. -/
theorem four_mul_card_sliceEdges_one_le_five_mul_gammaBound {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {X : Finset V} (hfree : ¬ f43Minus.Embeds H) (hX : #X = 5)
    (hcomp : H.IsCompleteSet X) :
    4 * #(H.sliceEdges X 1) ≤ 5 * gammaBound (Fintype.card V - 5) := by
  have hUcard : #(univ \ X) = Fintype.card V - 5 := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  have hsum := sum_powersetCard_card_sliceEdges_filter H X 1 4
  have hc51 : Nat.choose 5 4 - Nat.choose (5 - 1) 4 = 4 := by decide
  rw [hX, hc51] at hsum
  rw [← hsum]
  calc ∑ R ∈ X.powersetCard 4, #((H.sliceEdges X 1).filter fun e ↦ (e ∩ R).Nonempty)
      = ∑ R ∈ X.powersetCard 4, ∑ P ∈ (univ \ X).powersetCard 2, H.coreWeight R P :=
        sum_congr rfl fun R hR ↦
          (sum_coreWeight_compl_sub_eq H (mem_powersetCard.mp hR).1).symm
    _ ≤ ∑ _R ∈ X.powersetCard 4, gammaBound (Fintype.card V - 5) := sum_le_sum fun R hR ↦ by
        rcases mem_powersetCard.mp hR with ⟨hRX, hR4⟩
        exact sum_coreWeight_le_gammaBound_of_card hfree hR4 (hcomp.mono hRX)
          (Disjoint.mono_left hRX disjoint_sdiff_self_right) hUcard
    _ = 5 * gammaBound (Fintype.card V - 5) := by
        rw [sum_const, card_powersetCard, hX, smul_eq_mul]; rfl

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on a finite vertex type `V`, any `6`-element
vertex subset `Y` inducing at least `19` hyperedges satisfies
`2 * #(H.sliceEdges Y 1) ≤ 3 * gammaBound (Fintype.card V - 6)`. -/
theorem two_mul_card_sliceEdges_one_le_three_mul_gammaBound {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} (hfree : ¬ f43Minus.Embeds H) (hY : #Y = 6)
    (h19 : 19 ≤ #(H.induce Y).edges) :
    2 * #(H.sliceEdges Y 1) ≤ 3 * gammaBound (Fintype.card V - 6) := by
  rcases isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le hY h19 with
    hcomp | ⟨A, B, hYAB, hdisj, hA, hB, hind⟩
  · have hUcard : #(univ \ Y) = Fintype.card V - 6 := by
      rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
    have hsum := sum_powersetCard_card_sliceEdges_filter H Y 1 4
    have hc61 : Nat.choose 6 4 - Nat.choose (6 - 1) 4 = 10 := by decide
    rw [hY, hc61] at hsum
    have h10 : 10 * #(H.sliceEdges Y 1) ≤ 15 * gammaBound (Fintype.card V - 6) := by
      rw [← hsum]
      calc ∑ R ∈ Y.powersetCard 4, #((H.sliceEdges Y 1).filter fun e ↦ (e ∩ R).Nonempty)
          = ∑ R ∈ Y.powersetCard 4, ∑ P ∈ (univ \ Y).powersetCard 2, H.coreWeight R P :=
            sum_congr rfl fun R hR ↦
              (sum_coreWeight_compl_sub_eq H (mem_powersetCard.mp hR).1).symm
        _ ≤ ∑ _R ∈ Y.powersetCard 4, gammaBound (Fintype.card V - 6) := sum_le_sum fun R hR ↦ by
            rcases mem_powersetCard.mp hR with ⟨hRY, hR4⟩
            exact sum_coreWeight_le_gammaBound_of_card hfree hR4 (hcomp.mono hRY)
              (Disjoint.mono_left hRY disjoint_sdiff_self_right) hUcard
        _ = 15 * gammaBound (Fintype.card V - 6) := by
            rw [sum_const, card_powersetCard, hY, smul_eq_mul]; rfl
    omega
  · have h6 := six_mul_card_sliceEdges_one_le_nine_mul_gammaBound hfree hY hYAB hdisj hA hB hind
    omega

end SliceDoubleCounting

/-! ### Four-vertex deletion engine: upper bound and five-clique exclusion -/

section DeletionEngine

private lemma touchingCount_ge_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {δ : ℕ} (hn : 4 ≤ Fintype.card V)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    {R : Finset V} (hR : #R = 4) (hcomp : H.IsCompleteSet R) :
    gammaBound (Fintype.card V - 4) + 5 * (Fintype.card V - 4) + 4 + δ ≤ H.touchingCount R := by
  have hadd := H.touchingCount_add_card_induce_compl R
  have hle := hdel R hR hcomp
  have hb := balancedBipartiteCount_eq_add_gammaBound hn
  omega

private lemma exists_isCompleteSet_five_of_gt_balancedBipartiteCount {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hn : 8 ≤ Fintype.card V)
    (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + 1 ≤ #H.edges) :
    ∃ X : Finset V, #X = 5 ∧ H.IsCompleteSet X := by
  have hn4 : 4 ≤ Fintype.card V := by omega
  have hlt := three_mul_choose_lt_four_mul_balancedBipartiteCount hn4
  rcases exists_complete_four_set_of_three_mul_choose_lt (H := H) hn4 (by omega) with
    ⟨R₀, hR₀4, hR₀comp⟩
  have hpsi := touchingCount_ge_of_delete_four hn4 hdel hedges hR₀4 hR₀comp
  rw [H.touchingCount_eq_sum_sliceEdges R₀, card_sliceEdges_three_of_isCompleteSet hR₀comp, hR₀4,
    show (4 : ℕ).choose 3 = 4 by decide] at hpsi
  have hE₁ := card_sliceEdges_one_le_gammaBound hfree hR₀4 hR₀comp
  have hE₂ : 5 * (Fintype.card V - 4) + 1 ≤ ∑ v ∈ univ \ R₀, #(H.linkEdges v R₀) := by
    rw [H.sum_card_linkEdges_eq_card_sliceEdges_two R₀]; omega
  have hnot_le5 : ¬ ∀ v ∈ univ \ R₀, #(H.linkEdges v R₀) ≤ 5 := fun hall ↦ by
    have hsum_le : ∑ v ∈ univ \ R₀, #(H.linkEdges v R₀) ≤ 5 * (Fintype.card V - 4) :=
      calc ∑ v ∈ univ \ R₀, #(H.linkEdges v R₀)
          ≤ ∑ _v ∈ univ \ R₀, 5 := sum_le_sum hall
        _ = 5 * (Fintype.card V - 4) := by
            rw [sum_const, card_sdiff_of_subset (subset_univ R₀), card_univ, hR₀4, smul_eq_mul,
              mul_comm]
    omega
  push Not at hnot_le5
  rcases hnot_le5 with ⟨v, hv, hgt5⟩
  have hv_not : v ∉ R₀ := (mem_sdiff.mp hv).2
  have hle6 : #(H.linkEdges v R₀) ≤ 6 :=
    (H.card_linkEdges_le_choose_two v R₀).trans_eq (by rw [hR₀4]; decide)
  refine ⟨insert v R₀, by rw [card_insert_of_notMem hv_not, hR₀4],
    card_induce_edges_eq_choose_iff_isCompleteSet.mp ?_⟩
  rw [H.card_induce_insert_eq hv_not, card_induce_edges_eq_choose_iff_isCompleteSet.mpr hR₀comp,
    card_insert_of_notMem hv_not, hR₀4, show (4 : ℕ).choose 3 = 4 by decide,
    show (5 : ℕ).choose 3 = 10 by decide]
  omega

private lemma exists_nine_le_card_linkEdges_of_isCompleteSet_five {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {X : Finset V} {δ : ℕ}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    (hX : #X = 5) (hcomp : H.IsCompleteSet X) :
    ∃ u ∈ univ \ X, 9 ≤ #(H.linkEdges u X) := by
  by_contra hnone; push Not at hnone
  have hall8 : ∀ u ∈ univ \ X, #(H.linkEdges u X) ≤ 8 := fun u hu ↦ by
    have := hnone u hu; omega
  set t := Fintype.card V - 5
  have ht3 : 3 ≤ t := by omega
  have hUcard : #(univ \ X) = t := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  have hsum_psi : 5 * (gammaBound (t + 1) + 5 * t + 9 + δ) ≤
      4 * #(H.sliceEdges X 1) + 5 * #(H.sliceEdges X 2) + 50 := by
    have hlow : 5 * (gammaBound (t + 1) + 5 * t + 9 + δ) ≤
        ∑ R ∈ X.powersetCard 4, H.touchingCount R := by
      calc 5 * (gammaBound (t + 1) + 5 * t + 9 + δ)
          = ∑ _R ∈ X.powersetCard 4, (gammaBound (t + 1) + 5 * t + 9 + δ) := by
              rw [sum_const, card_powersetCard, hX, smul_eq_mul]; rfl
        _ ≤ ∑ R ∈ X.powersetCard 4, H.touchingCount R := sum_le_sum fun R hR ↦ by
            rcases mem_powersetCard.mp hR with ⟨hRX, hR4⟩
            have hpsi := touchingCount_ge_of_delete_four (by omega) hdel hedges hR4
              (hcomp.mono hRX)
            rw [show Fintype.card V - 4 = t + 1 by omega] at hpsi
            omega
    have hdecomp : ∑ R ∈ X.powersetCard 4, H.touchingCount R =
        4 * #(H.sliceEdges X 1) + 5 * #(H.sliceEdges X 2) + 50 := by
      rw [sum_congr rfl fun R hR ↦ touchingCount_of_subset_eq H (mem_powersetCard.mp hR).1,
        sum_add_distrib, sum_add_distrib,
        sum_powersetCard_card_sliceEdges_filter H X 1 4,
        sum_powersetCard_card_sliceEdges_filter H X 2 4,
        sum_powersetCard_card_sliceEdges_filter H X 3 4,
        card_sliceEdges_three_of_isCompleteSet hcomp, hX]
      have hc1 : Nat.choose 5 4 - Nat.choose (5 - 1) 4 = 4 := by decide
      have hc2 : Nat.choose 5 4 - Nat.choose (5 - 2) 4 = 5 := by decide
      have hc3 : (Nat.choose 5 4 - Nat.choose (5 - 3) 4) * Nat.choose 5 3 = 50 := by decide
      rw [hc1, hc2, hc3]
    omega
  have hE₁_le : 4 * #(H.sliceEdges X 1) ≤ 5 * gammaBound t :=
    four_mul_card_sliceEdges_one_le_five_mul_gammaBound hfree hX hcomp
  have hg_succ := gammaBound_succ t
  have hE₂_upper : #(H.sliceEdges X 2) ≤ 8 * t := by
    rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two X]
    calc ∑ u ∈ univ \ X, #(H.linkEdges u X)
        ≤ ∑ _u ∈ univ \ X, 8 := sum_le_sum hall8
      _ = 8 * t := by rw [sum_const, hUcard, smul_eq_mul, mul_comm]
  have hE₂_lower : 8 * t + (if Even t then 0 else 1) + δ ≤ 1 + #(H.sliceEdges X 2) := by
    split_ifs at hg_succ ⊢ <;> omega
  by_cases hE₂_eq : #(H.sliceEdges X 2) = 8 * t
  · have hall_eq8 : ∀ u ∈ univ \ X, #(H.linkEdges u X) = 8 := fun u hu ↦ by
      by_contra hne8
      have hlt8 : #(H.linkEdges u X) ≤ 7 := by have := hall8 u hu; omega
      have her : ∑ w ∈ (univ \ X).erase u, #(H.linkEdges w X) ≤ 8 * (t - 1) :=
        calc ∑ w ∈ (univ \ X).erase u, #(H.linkEdges w X)
            ≤ ∑ _w ∈ (univ \ X).erase u, 8 := sum_le_sum fun w hw ↦ hall8 w (mem_of_mem_erase hw)
          _ = 8 * (t - 1) := by rw [sum_const, card_erase_of_mem hu, hUcard, smul_eq_mul, mul_comm]
      have htot := add_sum_erase (univ \ X) (fun w ↦ #(H.linkEdges w X)) hu
      rw [H.sum_card_linkEdges_eq_card_sliceEdges_two X, hE₂_eq] at htot
      omega
    have hE₁_3 : #(H.sliceEdges X 1) ≤ 3 * t.choose 2 := by
      rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one X, ← hUcard]
      exact sum_coreWeight_le_three_mul_choose_two fun u hu v hv huv ↦
        coreWeight_pair_le_three_of_isCompleteSet_five hfree hX hcomp
          (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2 huv (hall_eq8 u hu) (hall_eq8 v hv)
    have h5g : 5 * gammaBound t ≤ 5 + 4 * #(H.sliceEdges X 1) := by
      split_ifs at hg_succ <;> omega
    have hc2_ge : 3 ≤ t.choose 2 := by
      have h2 := two_mul_choose_two t
      have : 3 * 2 ≤ t * (t - 1) := Nat.mul_le_mul ht3 (by omega)
      omega
    rw [gammaBound_def] at h5g
    omega
  · have hE₂_eq' : #(H.sliceEdges X 2) = 8 * t - 1 := by omega
    have heven : Even t := by
      by_contra hodd; simp only [hodd, ↓reduceIte] at hE₂_lower; omega
    have hex_lt8 : ∃ z ∈ univ \ X, #(H.linkEdges z X) ≤ 7 := by
      by_contra hno; push Not at hno
      have heq : ∑ u ∈ univ \ X, #(H.linkEdges u X) = 8 * t := by
        calc ∑ u ∈ univ \ X, #(H.linkEdges u X)
            = ∑ _u ∈ univ \ X, 8 := sum_congr rfl fun u hu ↦ by
                have := hall8 u hu; have := hno u hu; omega
          _ = 8 * t := by rw [sum_const, hUcard, smul_eq_mul, mul_comm]
      rw [H.sum_card_linkEdges_eq_card_sliceEdges_two X] at heq; omega
    rcases hex_lt8 with ⟨z, hz, hz_le7⟩
    have her_eq8 : ∀ u ∈ (univ \ X).erase z, #(H.linkEdges u X) = 8 := fun u hu ↦ by
      by_contra hne8
      have hlt8 : #(H.linkEdges u X) ≤ 7 := by have := hall8 u (mem_of_mem_erase hu); omega
      have her2 : ∑ w ∈ ((univ \ X).erase z).erase u, #(H.linkEdges w X) ≤ 8 * (t - 2) :=
        calc ∑ w ∈ ((univ \ X).erase z).erase u, #(H.linkEdges w X)
            ≤ ∑ _w ∈ ((univ \ X).erase z).erase u, 8 := sum_le_sum fun w hw ↦
              hall8 w (mem_of_mem_erase (mem_of_mem_erase hw))
          _ = 8 * (t - 2) := by
              rw [sum_const, card_erase_of_mem hu, card_erase_of_mem hz, hUcard, smul_eq_mul,
                mul_comm]
              omega
      have htot1 := add_sum_erase ((univ \ X).erase z) (fun w ↦ #(H.linkEdges w X)) hu
      have htot2 := add_sum_erase (univ \ X) (fun w ↦ #(H.linkEdges w X)) hz
      rw [H.sum_card_linkEdges_eq_card_sliceEdges_two X, hE₂_eq'] at htot2
      omega
    have hE₁_bound : #(H.sliceEdges X 1) ≤ 3 * (t - 1).choose 2 + 5 * (t - 1) := by
      rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one X, ← hUcard]
      exact sum_coreWeight_le_of_exceptional_vertex hz
        (fun u hu v hv huv ↦ coreWeight_pair_le_three_of_isCompleteSet_five hfree hX hcomp
          (mem_sdiff.mp (mem_of_mem_erase hu)).2 (mem_sdiff.mp (mem_of_mem_erase hv)).2 huv
          (her_eq8 u hu) (her_eq8 v hv))
        (fun u _ ↦ (H.coreWeight_le_card X {z, u}).trans_eq hX)
    have h5g : 5 * gammaBound t ≤ 4 * #(H.sliceEdges X 1) := by
      simp only [heven, ↓reduceIte] at hg_succ
      omega
    exact not_five_mul_gammaBound_le_of_even ht3 heven hE₁_bound h5g

private lemma not_isCompleteSet_six_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} {δ : ℕ}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    (hY : #Y = 6) (hcompY : H.IsCompleteSet Y) :
    False := by
  set m := Fintype.card V - 6
  have hm2 : 2 ≤ m := by omega
  have hg2 := gammaBound_add_two m
  have hlow : 15 * (gammaBound m + 11 * m + 18 + δ) ≤
      ∑ R ∈ Y.powersetCard 4, H.touchingCount R := by
    calc 15 * (gammaBound m + 11 * m + 18 + δ)
        = ∑ _R ∈ Y.powersetCard 4, (gammaBound m + 11 * m + 18 + δ) := by
            rw [sum_const, card_powersetCard, hY, smul_eq_mul]; rfl
      _ ≤ ∑ R ∈ Y.powersetCard 4, H.touchingCount R := sum_le_sum fun R hR ↦ by
          rcases mem_powersetCard.mp hR with ⟨hRY, hR4⟩
          have hpsi := touchingCount_ge_of_delete_four (by omega) hdel hedges hR4
            (hcompY.mono hRY)
          rw [show Fintype.card V - 4 = m + 2 by omega] at hpsi
          omega
  have hdecomp : ∑ R ∈ Y.powersetCard 4, H.touchingCount R =
      10 * #(H.sliceEdges Y 1) + 14 * #(H.sliceEdges Y 2) + 300 := by
    rw [sum_congr rfl fun R hR ↦ touchingCount_of_subset_eq H (mem_powersetCard.mp hR).1,
      sum_add_distrib, sum_add_distrib,
      sum_powersetCard_card_sliceEdges_filter H Y 1 4,
      sum_powersetCard_card_sliceEdges_filter H Y 2 4,
      sum_powersetCard_card_sliceEdges_filter H Y 3 4,
      card_sliceEdges_three_of_isCompleteSet hcompY, hY]
    have hc1 : Nat.choose 6 4 - Nat.choose (6 - 1) 4 = 10 := by decide
    have hc2 : Nat.choose 6 4 - Nat.choose (6 - 2) 4 = 14 := by decide
    have hc3 : (Nat.choose 6 4 - Nat.choose (6 - 3) 4) * Nat.choose 6 3 = 300 := by decide
    rw [hc1, hc2, hc3]
  have h19 : 19 ≤ #(H.induce Y).edges := by
    rw [card_induce_edges_eq_choose_iff_isCompleteSet.mpr hcompY, hY]; decide
  have hE₁ : 2 * #(H.sliceEdges Y 1) ≤ 3 * gammaBound m :=
    two_mul_card_sliceEdges_one_le_three_mul_gammaBound hfree hY h19
  have hE₂ : #(H.sliceEdges Y 2) ≤ 10 * m := by
    rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two Y]
    calc ∑ v ∈ univ \ Y, #(H.linkEdges v Y)
        ≤ ∑ _v ∈ univ \ Y, 10 := sum_le_sum fun v hv ↦
            card_linkEdges_le_ten_of_isCompleteSet_six hfree hY hcompY (mem_sdiff.mp hv).2
      _ = 10 * m := by
          rw [sum_const, card_sdiff_of_subset (subset_univ Y), card_univ, hY, smul_eq_mul,
            mul_comm]
  omega

private lemma card_sliceEdges_two_filter_nonempty_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Z R : Finset V} (hRZ : R ⊆ Z) :
    #((H.sliceEdges Z 2).filter fun e ↦ (e ∩ R).Nonempty) =
      ∑ v ∈ univ \ Z, #((H.linkEdges v Z).filter fun P ↦ (P ∩ R).Nonempty) := by
  symm; rw [← card_sigma]
  refine card_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hv, hP⟩
    rcases mem_filter.mp hP with ⟨hPlink, hPR⟩
    rcases mem_linkEdges_iff.mp hPlink with ⟨hPZ, hP2, he⟩
    have hvnotZ : p.1 ∉ Z := (mem_sdiff.mp hv).2
    exact mem_filter.mpr ⟨mem_sliceEdges_iff.mpr
      ⟨he, by rw [insert_inter_of_notMem hvnotZ, inter_eq_left.mpr hPZ, hP2]⟩,
      by rwa [insert_inter_of_notMem (fun h ↦ hvnotZ (hRZ h))]⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hv₁, hP₁⟩; rcases mem_sigma.mp hp₂ with ⟨hv₂, hP₂⟩
    have hP₁Z := (mem_linkEdges_iff.mp (mem_filter.mp hP₁).1).1
    have hP₂Z := (mem_linkEdges_iff.mp (mem_filter.mp hP₂).1).1
    have hPeq : p₁.2 = p₂.2 := by
      have hZ := congrArg (· ∩ Z) hEq
      rwa [insert_inter_of_notMem (mem_sdiff.mp hv₁).2, inter_eq_left.mpr hP₁Z,
        insert_inter_of_notMem (mem_sdiff.mp hv₂).2, inter_eq_left.mpr hP₂Z] at hZ
    have hsdiff_ins : ∀ {v : V} {P : Finset V}, v ∉ Z → P ⊆ Z → insert v P \ Z = {v} :=
      fun {v} {P} hv hP ↦ Finset.ext fun w ↦ by
        simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun ⟨hw, hnotZ⟩ ↦ hw.resolve_right fun hwp ↦ hnotZ (hP hwp),
          fun hw ↦ ⟨Or.inl hw, hw ▸ hv⟩⟩
    have hC := congrArg (· \ Z) hEq
    rw [hsdiff_ins (mem_sdiff.mp hv₁).2 hP₁Z, hsdiff_ins (mem_sdiff.mp hv₂).2 hP₂Z] at hC
    exact Sigma.ext (singleton_injective hC) (heq_of_eq hPeq)
  · intro e he
    rcases mem_filter.mp he with ⟨he2, heR⟩
    rcases mem_sliceEdges_iff.mp he2 with ⟨heH, heZ⟩
    have hsdiff : #(e \ Z) = 1 := by
      have hadd := card_sdiff_add_card_inter e Z; have hc := H.edge_card e heH; omega
    rcases card_eq_one.mp hsdiff with ⟨v, hv⟩
    have hve : v ∈ e ∧ v ∉ Z := mem_sdiff.mp (hv ▸ mem_singleton_self v)
    have hins : insert v (e ∩ Z) = e := by rw [← singleton_union, ← hv, sdiff_union_inter]
    have hinter : (e ∩ Z) ∩ R = e ∩ R := by rw [inter_assoc, inter_eq_right.mpr hRZ]
    exact ⟨⟨v, e ∩ Z⟩, mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hve.2⟩,
      mem_filter.mpr ⟨mem_linkEdges_iff.mpr ⟨inter_subset_right, heZ, hins.symm ▸ heH⟩,
        hinter ▸ heR⟩⟩, hins⟩

private def mixedLinkWeight {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (A B Y : Finset V) (v : V) : ℕ :=
  ∑ p ∈ A ×ˢ B, #((H.linkEdges v Y).filter fun P ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty)

private lemma mixedLinkWeight_eq {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    {A B Y : Finset V} (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (v : V) :
    mixedLinkWeight H A B Y v =
      8 * #(H.linkEdges v Y) + #(H.linkEdges v Y ∩ (A.powersetCard 2 ∪ B.powersetCard 2)) := by
  dsimp only [mixedLinkWeight]
  have hswap : (∑ p ∈ A ×ˢ B,
        #((H.linkEdges v Y).filter fun P ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty)) =
      ∑ P ∈ H.linkEdges v Y,
        #((A ×ˢ B).filter fun p ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty) := by
    calc ∑ p ∈ A ×ˢ B, #((H.linkEdges v Y).filter fun P ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty)
        = ∑ p ∈ A ×ˢ B, ∑ P ∈ H.linkEdges v Y,
            if (P ∩ (Y \ {p.1, p.2})).Nonempty then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ P ∈ H.linkEdges v Y,
            #((A ×ˢ B).filter fun p ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
  have hterm : ∀ P ∈ H.linkEdges v Y,
      #((A ×ˢ B).filter fun p ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty) =
        8 + if P ∈ A.powersetCard 2 ∪ B.powersetCard 2 then 1 else 0 := fun P hP ↦ by
    rcases mem_linkEdges_iff.mp hP with ⟨hPY, hP2, _⟩
    have hfeq : (A ×ˢ B).filter (fun p ↦ (P ∩ (Y \ {p.1, p.2})).Nonempty) =
        (A ×ˢ B).filter (fun p ↦ P ≠ {p.1, p.2}) := by
      refine filter_congr fun p hp ↦ ?_
      rcases mem_product.mp hp with ⟨ha, hb⟩
      have hab : p.1 ≠ p.2 := fun hEq ↦ disjoint_left.mp hdisj ha (hEq ▸ hb)
      have hinter : P ∩ (Y \ {p.1, p.2}) = P \ {p.1, p.2} := by
        ext w; simp only [mem_inter, mem_sdiff]
        exact ⟨fun ⟨hwP, _, hwnot⟩ ↦ ⟨hwP, hwnot⟩, fun ⟨hwP, hwnot⟩ ↦ ⟨hwP, hPY hwP, hwnot⟩⟩
      rw [hinter]
      refine ⟨fun ⟨w, hw⟩ hEq ↦ (mem_sdiff.mp hw).2 (hEq ▸ (mem_sdiff.mp hw).1), fun hne ↦ ?_⟩
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
      exact hne (eq_of_subset_of_card_le hempty (by rw [card_pair hab, hP2]))
    rw [hfeq]
    by_cases hsame : P ∈ A.powersetCard 2 ∪ B.powersetCard 2
    · simp only [hsame, ↓reduceIte]
      rw [filter_true_of_mem fun p hp ↦ ?_, card_product, hA, hB]
      rcases mem_product.mp hp with ⟨ha, hb⟩
      intro hEq
      rcases mem_union.mp hsame with hPA | hPB
      · exact disjoint_left.mp hdisj
          ((mem_powersetCard.mp hPA).1 (hEq ▸ mem_insert_of_mem (mem_singleton_self p.2))) hb
      · exact disjoint_left.mp hdisj ha
          ((mem_powersetCard.mp hPB).1 (hEq ▸ mem_insert_self p.1 {p.2}))
    · simp only [hsame, ↓reduceIte, add_zero]
      have hnotA : ¬ P ⊆ A := fun hsub ↦
        hsame (mem_union_left _ (mem_powersetCard.mpr ⟨hsub, hP2⟩))
      have hnotB : ¬ P ⊆ B := fun hsub ↦
        hsame (mem_union_right _ (mem_powersetCard.mpr ⟨hsub, hP2⟩))
      rcases not_subset.mp hnotB with ⟨a, haP, hanotB⟩
      rcases not_subset.mp hnotA with ⟨b, hbP, hbnotA⟩
      have haA : a ∈ A := (mem_union.mp (hYAB ▸ hPY haP)).resolve_right hanotB
      have hbB : b ∈ B := (mem_union.mp (hYAB ▸ hPY hbP)).resolve_left hbnotA
      have hab : a ≠ b := fun hEq ↦ disjoint_left.mp hdisj haA (hEq ▸ hbB)
      have hPeq : P = {a, b} := (eq_of_subset_of_card_le
        (insert_subset haP (singleton_subset_iff.mpr hbP)) (by rw [hP2, card_pair hab])).symm
      have her : (A ×ˢ B).filter (fun p ↦ P ≠ {p.1, p.2}) = (A ×ˢ B).erase (a, b) := by
        ext ⟨x, y⟩; simp only [mem_filter, mem_erase, mem_product]
        refine ⟨fun ⟨⟨hx, hy⟩, hne⟩ ↦
            ⟨fun hEq ↦ hne (by rw [hPeq, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]),
              hx, hy⟩,
          fun ⟨hne, hx, hy⟩ ↦ ⟨⟨hx, hy⟩, fun hEq ↦ hne ?_⟩⟩
        rw [hPeq] at hEq
        have hx_in : x ∈ ({a, b} : Finset V) := hEq.symm ▸ mem_insert_self x {y}
        have hy_in : y ∈ ({a, b} : Finset V) :=
          hEq.symm ▸ mem_insert_of_mem (mem_singleton_self y)
        exact Prod.ext
          ((mem_insert.mp hx_in).resolve_right fun hxb ↦
            absurd (mem_singleton.mp hxb ▸ hbB) (disjoint_left.mp hdisj hx))
          (mem_singleton.mp ((mem_insert.mp hy_in).resolve_left fun hya ↦
            absurd (hya ▸ haA) (disjoint_right.mp hdisj hy)))
      rw [her, card_erase_of_mem (mem_product.mpr ⟨haA, hbB⟩), card_product, hA, hB]
  rw [hswap, sum_congr rfl hterm, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
    ← card_filter, filter_mem_eq_inter]

private lemma mixedLinkWeight_eq_ninety_nine_of_eq_sdiff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {A B Y : Finset V} {v : V}
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (hlv : H.linkEdges v Y = Y.powersetCard 2 \ A.powersetCard 2) :
    mixedLinkWeight H A B Y v = 99 := by
  have hAY : A ⊆ Y := hYAB ▸ subset_union_left
  have hBY : B ⊆ Y := hYAB ▸ subset_union_right
  have hcard12 : #(Y.powersetCard 2 \ A.powersetCard 2) = 12 := by
    rw [card_sdiff_of_subset (powersetCard_mono hAY), card_powersetCard, card_powersetCard, hY, hA]
    decide
  have hinter : (Y.powersetCard 2 \ A.powersetCard 2) ∩ (A.powersetCard 2 ∪ B.powersetCard 2) =
      B.powersetCard 2 := by
    ext P; simp only [mem_inter, mem_sdiff, mem_union, mem_powersetCard]
    refine ⟨fun ⟨⟨_, hnotA⟩, hPAB⟩ ↦ hPAB.resolve_left hnotA,
      fun ⟨hPB, hP2⟩ ↦ ⟨⟨⟨hPB.trans hBY, hP2⟩, fun ⟨hPA, _⟩ ↦ ?_⟩, Or.inr ⟨hPB, hP2⟩⟩⟩
    rcases card_pos.mp (by omega : 0 < #P) with ⟨b, hbP⟩
    exact disjoint_left.mp hdisj (hPA hbP) (hPB hbP)
  rw [mixedLinkWeight_eq H hYAB hdisj hA hB v, hlv, hcard12, hinter, card_powersetCard, hB]
  decide

private lemma mixedLinkWeight_le_add_six {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {A B Y : Finset V}
    (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3) (v : V) :
    mixedLinkWeight H A B Y v ≤ 8 * #(H.linkEdges v Y) + 6 := by
  rw [mixedLinkWeight_eq H hYAB hdisj hA hB v]
  have hle : #(H.linkEdges v Y ∩ (A.powersetCard 2 ∪ B.powersetCard 2)) ≤ 6 :=
    (card_le_card inter_subset_right).trans
      ((card_union_le _ _).trans_eq (by rw [card_powersetCard, card_powersetCard, hA, hB]; decide))
  omega

private lemma nine_mul_touching_le_add_mixedLinkWeight {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y A B : Finset V} {δ : ℕ}
    (hn : 8 ≤ Fintype.card V)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A}) :
    9 * (gammaBound (Fintype.card V - 6) + 11 * (Fintype.card V - 6) + 18 + δ) ≤
      6 * #(H.sliceEdges Y 1) + (∑ v ∈ univ \ Y, mixedLinkWeight H A B Y v) + 171 := by
  set m := Fintype.card V - 6
  have hg2 := gammaBound_add_two m
  have hlow : 9 * (gammaBound m + 11 * m + 18 + δ) ≤
      ∑ p ∈ A ×ˢ B, H.touchingCount (Y \ {p.1, p.2}) := by
    calc 9 * (gammaBound m + 11 * m + 18 + δ)
        = ∑ _p ∈ A ×ˢ B, (gammaBound m + 11 * m + 18 + δ) := by
            rw [sum_const, card_product, hA, hB, smul_eq_mul]
      _ ≤ ∑ p ∈ A ×ˢ B, H.touchingCount (Y \ {p.1, p.2}) := sum_le_sum fun p hp ↦ by
          rcases mem_product.mp hp with ⟨ha, hb⟩
          rcases card_sdiff_mixed_pair_and_isCompleteSet hY hYAB hdisj hind ha hb with ⟨hR4, hRc⟩
          have hpsi := touchingCount_ge_of_delete_four (by omega) hdel hedges hR4 hRc
          rw [show Fintype.card V - 4 = m + 2 by omega] at hpsi; omega
  have hS₃ : ∑ p ∈ A ×ˢ B,
      #((H.sliceEdges Y 3).filter fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) = 171 := by
    have hcard19 : #(H.sliceEdges Y 3) = 19 := by
      have hAY : A ∈ Y.powersetCard 3 := mem_powersetCard.mpr ⟨hYAB ▸ subset_union_left, hA⟩
      rw [H.sliceEdges_three_eq_induce Y, hind, card_sdiff_of_subset (singleton_subset_iff.mpr hAY),
        card_powersetCard, hY, card_singleton]; decide
    have hfilt_all : ∀ p ∈ A ×ˢ B,
        (H.sliceEdges Y 3).filter (fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) =
          H.sliceEdges Y 3 := fun p _ ↦ filter_true_of_mem fun e he ↦ by
      have heY3 : #(e ∩ Y) = 3 := (mem_sliceEdges_iff.mp he).2
      have hinter : e ∩ (Y \ {p.1, p.2}) = (e ∩ Y) \ {p.1, p.2} := by
        ext w; simp only [mem_inter, mem_sdiff, and_assoc]
      have hadd := card_sdiff_add_card_inter (e ∩ Y) {p.1, p.2}
      have hle2 : #((e ∩ Y) ∩ {p.1, p.2}) ≤ 2 :=
        (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by simp))
      rw [hinter, ← card_pos]; omega
    rw [sum_congr rfl fun p hp ↦ by rw [hfilt_all p hp, hcard19], sum_const, card_product, hA, hB,
      smul_eq_mul]
  have hS₂ : ∑ p ∈ A ×ˢ B, #((H.sliceEdges Y 2).filter fun e ↦ (e ∩ (Y \ {p.1, p.2})).Nonempty) =
      ∑ v ∈ univ \ Y, mixedLinkWeight H A B Y v := by
    rw [sum_congr rfl fun p _ ↦ card_sliceEdges_two_filter_nonempty_eq H sdiff_subset, sum_comm]
    rfl
  rw [sum_congr rfl fun p _ ↦ touchingCount_of_subset_eq H (Z := Y) sdiff_subset, sum_add_distrib,
    sum_add_distrib, sum_mixed_card_sliceEdges_one_filter H hYAB hdisj hA hB, hS₂, hS₃] at hlow
  exact hlow

private lemma not_induce_eq_sdiff_singleton_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y A B : Finset V} {δ : ℕ}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A}) :
    False := by
  set m := Fintype.card V - 6
  have hm2 : 2 ≤ m := by omega
  let U := univ \ Y
  have hUcard : #U = m := by rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
  let ω := ∑ v ∈ U, mixedLinkWeight H A B Y v
  have hnine_inc : 9 * (gammaBound m + 11 * m + 18 + δ) ≤
      6 * #(H.sliceEdges Y 1) + ω + 171 :=
    nine_mul_touching_le_add_mixedLinkWeight hn hdel hedges hY hYAB hdisj hA hB hind
  have hnine_link : 6 * #(H.sliceEdges Y 1) ≤ 9 * gammaBound m :=
    six_mul_card_sliceEdges_one_le_nine_mul_gammaBound hfree hY hYAB hdisj hA hB hind
  let E_eq := U.filter fun v ↦ H.linkEdges v Y = Y.powersetCard 2 \ A.powersetCard 2
  let E_ne := U.filter fun v ↦ ¬ H.linkEdges v Y = Y.powersetCard 2 \ A.powersetCard 2
  let r := #E_ne
  have hpart_r : #E_eq + r = m := (card_filter_add_card_filter_not _).trans hUcard
  have hne_le11 : ∀ v ∈ E_ne, #(H.linkEdges v Y) ≤ 11 := fun v hv ↦ by
    rcases mem_filter.mp hv with ⟨hvU, hvne⟩
    have hvnotY : v ∉ Y := (mem_sdiff.mp hvU).2
    have hle12 := card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton hfree hY hYAB hA hB hind
      hvnotY
    have hne12 : #(H.linkEdges v Y) ≠ 12 := fun h12 ↦
      hvne (eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve hfree hY hYAB hA hB hind hvnotY h12)
    omega
  have hω_part : ω + 5 * r ≤ 99 * m := by
    have hω_split : ω = (∑ v ∈ E_eq, mixedLinkWeight H A B Y v) +
        (∑ v ∈ E_ne, mixedLinkWeight H A B Y v) :=
      (sum_filter_add_sum_filter_not U _ _).symm
    have hω_eq : ∑ v ∈ E_eq, mixedLinkWeight H A B Y v = 99 * #E_eq := by
      calc ∑ v ∈ E_eq, mixedLinkWeight H A B Y v
          = ∑ _v ∈ E_eq, 99 := sum_congr rfl fun v hv ↦
              mixedLinkWeight_eq_ninety_nine_of_eq_sdiff hY hYAB hdisj hA hB (mem_filter.mp hv).2
        _ = 99 * #E_eq := by rw [sum_const, smul_eq_mul, mul_comm]
    have hω_ne : ∑ v ∈ E_ne, mixedLinkWeight H A B Y v ≤ 94 * r :=
      calc ∑ v ∈ E_ne, mixedLinkWeight H A B Y v
          ≤ ∑ _v ∈ E_ne, 94 := sum_le_sum fun v hv ↦ by
              have hle := mixedLinkWeight_le_add_six H hYAB hdisj hA hB v
              have h11 := hne_le11 v hv; omega
        _ = 94 * r := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hE₁_low : 9 * gammaBound m + 9 * δ + 5 * r ≤ 9 + 6 * #(H.sliceEdges Y 1) := by omega
  rcases (by omega : r = 0 ∨ (r = 1 ∧ δ = 0)) with hr0 | ⟨hr1, hδ0⟩
  · have hall_eq : ∀ v ∈ U, H.linkEdges v Y = Y.powersetCard 2 \ A.powersetCard 2 :=
      fun v hvU ↦ by
        by_contra hne
        have hmem : v ∈ E_ne := mem_filter.mpr ⟨hvU, hne⟩
        have hpos : 0 < r := card_pos.mpr ⟨v, hmem⟩
        omega
    have hE₁_3 : #(H.sliceEdges Y 1) ≤ 3 * m.choose 2 := by
      rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one Y, ← hUcard]
      exact sum_coreWeight_le_three_mul_choose_two fun u hu v hv huv ↦
        coreWeight_pair_le_three_of_linkEdges_eq_sdiff hfree hY hYAB hA hB hind
          (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2 huv (hall_eq u hu) (hall_eq v hv)
    have hc2_ge : 1 ≤ m.choose 2 := Nat.choose_pos hm2
    have hm_div : 1 ≤ m / 2 := by omega
    rw [gammaBound_def] at hE₁_low
    omega
  · rcases card_eq_one.mp hr1 with ⟨z, hzEq⟩
    have hz_in : z ∈ E_ne := hzEq ▸ mem_singleton_self z
    have hzU : z ∈ U := (mem_filter.mp hz_in).1
    have her_eq : ∀ u ∈ U.erase z, H.linkEdges u Y = Y.powersetCard 2 \ A.powersetCard 2 :=
      fun u hu ↦ by
        by_contra hne
        have hmem : u ∈ E_ne := mem_filter.mpr ⟨mem_of_mem_erase hu, hne⟩
        exact ne_of_mem_erase hu (mem_singleton.mp (hzEq ▸ hmem))
    have hω_z : 90 ≤ mixedLinkWeight H A B Y z := by
      have htot := add_sum_erase U (mixedLinkWeight H A B Y) hzU
      have her_99 : ∑ u ∈ U.erase z, mixedLinkWeight H A B Y u = 99 * (m - 1) := by
        calc ∑ u ∈ U.erase z, mixedLinkWeight H A B Y u
            = ∑ _u ∈ U.erase z, 99 := sum_congr rfl fun u hu ↦
                mixedLinkWeight_eq_ninety_nine_of_eq_sdiff hY hYAB hdisj hA hB (her_eq u hu)
          _ = 99 * (m - 1) := by
                rw [sum_const, card_erase_of_mem hzU, hUcard, smul_eq_mul, mul_comm]
      change mixedLinkWeight H A B Y z + ∑ u ∈ U.erase z, mixedLinkWeight H A B Y u = ω at htot
      omega
    have hz_gt10 : 11 ≤ #(H.linkEdges z Y) := by
      have hle := mixedLinkWeight_le_add_six H hYAB hdisj hA hB z
      omega
    have hzpair_le5 : ∀ u ∈ U.erase z, H.coreWeight Y {z, u} ≤ 5 := fun u hu ↦ by
      by_contra hgt5
      have hle6 : H.coreWeight Y {z, u} ≤ 6 := (H.coreWeight_le_card Y {z, u}).trans_eq hY
      have hall_Y : ∀ x ∈ Y, ({x, u, z} : Finset V) ∈ H.edges := fun x hxY ↦ by
        have hfilt_eq : Y.filter (fun w ↦ insert w {z, u} ∈ H.edges) = Y :=
          eq_of_subset_of_card_le (filter_subset _ Y) (by rw [← coreWeight_def]; omega)
        have hx_in : x ∈ Y.filter (fun w ↦ insert w {z, u} ∈ H.edges) := by rwa [hfilt_eq]
        have hins : ({x, u, z} : Finset V) = insert x {z, u} := by
          ext q; simp only [mem_insert, mem_singleton]; tauto
        exact hins ▸ (mem_filter.mp hx_in).2
      have hle10 := card_linkEdges_le_ten_of_linkEdges_eq_sdiff hfree hY hYAB hA hB hind
        (mem_sdiff.mp (mem_of_mem_erase hu)).2 (mem_sdiff.mp hzU).2 (ne_of_mem_erase hu)
        (her_eq u hu) hall_Y
      omega
    have hE₁_bound : #(H.sliceEdges Y 1) ≤ 3 * (m - 1).choose 2 + 5 * (m - 1) := by
      rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one Y, ← hUcard]
      exact sum_coreWeight_le_of_exceptional_vertex hzU
        (fun u hu v hv huv ↦ coreWeight_pair_le_three_of_linkEdges_eq_sdiff hfree hY hYAB hA hB
          hind (mem_sdiff.mp (mem_of_mem_erase hu)).2 (mem_sdiff.mp (mem_of_mem_erase hv)).2 huv
          (her_eq u hu) (her_eq v hv))
        hzpair_le5
    exact not_three_mul_gammaBound_le_two_mul hm2 hE₁_bound (by omega)

private lemma not_isCompleteSet_five_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {X : Finset V} {δ : ℕ}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hedges : balancedBipartiteCount (Fintype.card V) + δ ≤ #H.edges)
    (hX : #X = 5) (hcompX : H.IsCompleteSet X) :
    False := by
  rcases exists_nine_le_card_linkEdges_of_isCompleteSet_five hn hfree hdel hedges hX hcompX with
    ⟨u, hu, h9⟩
  have hu_notX : u ∉ X := (mem_sdiff.mp hu).2
  let Y := insert u X
  have hY : #Y = 6 := by rw [card_insert_of_notMem hu_notX, hX]
  have h19 : 19 ≤ #(H.induce Y).edges := by
    rw [H.card_induce_insert_eq hu_notX, card_induce_edges_eq_choose_iff_isCompleteSet.mpr hcompX,
      hX, show (5 : ℕ).choose 3 = 10 by decide]
    omega
  rcases isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le hY h19 with
    hcompY | ⟨A, B, hYAB, hdisj, hA, hB, hind⟩
  · exact not_isCompleteSet_six_of_delete_four hn hfree hdel hedges hY hcompY
  · exact not_induce_eq_sdiff_singleton_of_delete_four hn hfree hdel hedges hY hYAB hdisj hA hB
      hind

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on `n ≥ 8` vertices, if deleting any complete
`4`-element vertex set `R` leaves at most `balancedBipartiteCount (n - 4)` hyperedges, then
`#H.edges ≤ balancedBipartiteCount n`. -/
theorem card_edges_le_balancedBipartiteCount_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4)) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) := by
  by_contra hgt
  have hedges : balancedBipartiteCount (Fintype.card V) + 1 ≤ #H.edges := by omega
  rcases exists_isCompleteSet_five_of_gt_balancedBipartiteCount hn hfree hdel hedges with
    ⟨X, hX, hcompX⟩
  exact not_isCompleteSet_five_of_delete_four hn hfree hdel hedges hX hcompX

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on `n ≥ 8` vertices, if deleting any complete
`4`-element vertex set `R` leaves at most `balancedBipartiteCount (n - 4)` hyperedges and
`#H.edges = balancedBipartiteCount n`, then `complete 3 (Fin 5)` does not embed into `H`. -/
theorem not_embeds_complete_five_of_card_eq_of_delete_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V)) :
    ¬ (complete 3 (Fin 5)).Embeds H := by
  intro hemb
  rcases embeds_complete_iff_exists_isCompleteSet.mp hemb with ⟨X, hX, hcompX⟩
  exact not_isCompleteSet_five_of_delete_four (δ := 0) hn hfree hdel (by omega) hX hcompX

end DeletionEngine

end TauCeti.UniformHypergraph
