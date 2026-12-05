module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import Papers.arxiv_2605_30781.SplitGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
# NF-Orbit and NF-Number of Complete Split Graphs $S_{n,m}$

This module completes the formalization of Section 4 of `arXiv:2605.30781v1`, proving the
closed-form NF-orbit, the NF-number theorem $\mathcal{NF}(S_{n,m}) = n + m + 2$ (`2 ≤ n`, `1 ≤ m`),
and the complete explicit $7$-step orbit for $S_{3,2}$ (`\label{ex:S32}`):

1. **Closed-form NF-orbit and `\label{thm:NFnumber-split}`**:
   `Papers.«arxiv-2605.30781».splitOrbitPred`,
   `Papers.«arxiv-2605.30781».mem_iterate_nfOperator_completeSplitGraph_iff`,
   `Papers.«arxiv-2605.30781».iterate_nfOperator_add_two_completeSplitGraph`,
   `Papers.«arxiv-2605.30781».not_isComplexIso_iterate_completeSplitGraph`,
   `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph`, and
   `Papers.«arxiv-2605.30781».labeledNFPeriod_completeSplitGraph`.
2. **Explicit $7$-step orbit of $S_{3,2}$ (`\label{ex:S32}`) and source discrepancies**:
   `Papers.«arxiv-2605.30781».facetFinset_s32_step0` through
   `Papers.«arxiv-2605.30781».facetFinset_s32_step7`,
   `Papers.«arxiv-2605.30781».minCoverFinset_s32_step0` through
   `Papers.«arxiv-2605.30781».minCoverFinset_s32_step6`,
   `Papers.«arxiv-2605.30781».not_mem_minCoverFinset_s32_step4_prose_sets`, and
   `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph_three_two`.

## Main declarations

- `Papers.«arxiv-2605.30781».splitOrbitPred`,
  `Papers.«arxiv-2605.30781».mem_iterate_nfOperator_completeSplitGraph_iff`,
  `Papers.«arxiv-2605.30781».iterate_nfOperator_add_two_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».not_isComplexIso_iterate_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_completeSplitGraph`.
- `Papers.«arxiv-2605.30781».facetFinset_s32_step0`, ...,
  `Papers.«arxiv-2605.30781».facetFinset_s32_step7`,
  `Papers.«arxiv-2605.30781».minCoverFinset_s32_step0`, ...,
  `Papers.«arxiv-2605.30781».minCoverFinset_s32_step6`,
  `Papers.«arxiv-2605.30781».not_mem_minCoverFinset_s32_step4_prose_sets`,
  `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph_three_two`.

## Source correspondence

Source file: `Nf_number_of_simplicial_complex.tex`.

- `\label{thm:NFnumber-split}` (lines 753–757):
  `Papers.«arxiv-2605.30781».mem_iterate_nfOperator_completeSplitGraph_iff`,
  `Papers.«arxiv-2605.30781».iterate_nfOperator_add_two_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».not_isComplexIso_iterate_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_completeSplitGraph`.
- `\label{ex:S32}` (lines 789–938): `Papers.«arxiv-2605.30781».facetFinset_s32_step0` through
  `Papers.«arxiv-2605.30781».facetFinset_s32_step7`,
  `Papers.«arxiv-2605.30781».minCoverFinset_s32_step0` through
  `Papers.«arxiv-2605.30781».minCoverFinset_s32_step6`,
  `Papers.«arxiv-2605.30781».not_mem_minCoverFinset_s32_step4_prose_sets`,
  `Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph_three_two`.
-/

public section

namespace Papers.arxiv_2605_30781

/-! ### 1. Closed-Form NF-Orbit and Theorem `thm:NFnumber-split` -/

section SplitGraphOrbit

/-- Closed-form face-type membership predicate for the NF-iterates
`nfOperator^[k] (edgeComplex (completeSplitGraph n m))` at `k = r + 3` (`0 ≤ r ≤ n + m - 2`):
`(i, j)` belongs to the iterate iff
`(1 ≤ r ∧ i ≤ n - 1 ∧ i + j ≤ n + m - r) ∨ (r + 2 ≤ m ∧ j ≤ m - 2 - r) ∨
 (m ≤ r ∧ j ≤ 1 ∧ i + j ≤ n + m + 1 - r)`. -/
def splitOrbitPred (n m r i j : ℕ) : Prop :=
  (1 ≤ r ∧ i ≤ n - 1 ∧ i + j ≤ n + m - r) ∨
    (r + 2 ≤ m ∧ j ≤ m - 2 - r) ∨
    (m ≤ r ∧ j ≤ 1 ∧ i + j ≤ n + m + 1 - r)

/-- Definitional formula for `Papers.«arxiv-2605.30781».splitOrbitPred`. -/
lemma splitOrbitPred_def (n m r i j : ℕ) :
    splitOrbitPred n m r i j =
      ((1 ≤ r ∧ i ≤ n - 1 ∧ i + j ≤ n + m - r) ∨
        (r + 2 ≤ m ∧ j ≤ m - 2 - r) ∨
        (m ≤ r ∧ j ≤ 1 ∧ i + j ≤ n + m + 1 - r)) := (rfl)

@[simp, grind =] lemma splitOrbitPred_iff {n m r i j : ℕ} :
    splitOrbitPred n m r i j ↔
      (1 ≤ r ∧ i ≤ n - 1 ∧ i + j ≤ n + m - r) ∨
        (r + 2 ≤ m ∧ j ≤ m - 2 - r) ∨
        (m ≤ r ∧ j ≤ 1 ∧ i + j ≤ n + m + 1 - r) := Iff.rfl

private lemma splitOrbitPred_lower {n m r a b a' b' : ℕ}
    (hle1 : a' ≤ a) (hle2 : b' ≤ b) (h : splitOrbitPred n m r a b) :
    splitOrbitPred n m r a' b' := by
  rw [splitOrbitPred_iff] at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, by omega⟩)
  · exact Or.inr (Or.inr ⟨h1, by omega, by omega⟩)

private lemma faceType_le_of_subset {n m : ℕ} {F G : Finset (Fin n ⊕ Fin m)} (h : F ⊆ G) :
    (faceType F).1 ≤ (faceType G).1 ∧ (faceType F).2 ≤ (faceType G).2 := by
  rw [faceType_fst_eq_card_filter, faceType_fst_eq_card_filter,
    faceType_snd_eq_card_filter, faceType_snd_eq_card_filter]
  exact ⟨Finset.card_le_card fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, h (Finset.mem_filter.mp ha).2⟩,
    Finset.card_le_card fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, h (Finset.mem_filter.mp hb).2⟩⟩

private lemma pair_mem_edgeComplex_iff' {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ({u, v} : Finset V) ∈ edgeComplex G ↔ G.Adj u v := by
  convert pair_mem_edgeComplex_iff hne

private lemma mem_facetFinset_edgeComplex_iff' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset V} :
    F ∈ facetFinset (edgeComplex G) ↔ ∃ u v, G.Adj u v ∧ F = {u, v} := by
  convert mem_facetFinset_edgeComplex_iff

private lemma isComplexCover_iff' {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : LowerSet (Finset V)} {C : Finset V} :
    IsComplexCover Δ C ↔ ∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty := by
  convert isComplexCover_iff

private lemma mem_facetFinset_nfOperator_iff' {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : LowerSet (Finset V)} {F : Finset V} :
    F ∈ facetFinset (nfOperator Δ) ↔ Finset.univ \ F ∈ minCoverFinset Δ := by
  convert mem_facetFinset_nfOperator_iff

private lemma mem_nf2_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ nfOperator^[2] (edgeComplex (completeSplitGraph n m)) ↔
      (faceType F).1 = 0 ∧ (faceType F).2 ≤ m - 1 := by
  rw [mem_iff_exists_subset_facetFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hFG⟩
    obtain ⟨j, rfl⟩ := (mem_facetFinset_nf2_completeSplitGraph_iff hn hm).mp hG
    have ⟨ht1, ht2⟩ := faceType_le_of_subset hFG
    have htG1 : (faceType (Finset.image Sum.inr (Finset.univ.erase j) :
        Finset (Fin n ⊕ Fin m))).1 = 0 := by
      rw [faceType_fst_eq_card_filter]; simp
    have htG2 : (faceType (Finset.image Sum.inr (Finset.univ.erase j) :
        Finset (Fin n ⊕ Fin m))).2 = m - 1 := by
      rw [faceType_snd_eq_card_filter,
        show (Finset.univ.filter fun b : Fin m ↦
          Sum.inr b ∈ (Finset.image Sum.inr (Finset.univ.erase j) :
            Finset (Fin n ⊕ Fin m))) = Finset.univ.erase j from by
          ext b; simp,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin m, Sum.inr j ∉ F := by
      by_contra hall; push Not at hall
      have hcard : (Finset.univ.filter fun j : Fin m ↦ Sum.inr j ∈ F).card = m := by
        rw [Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j⟩,
          Finset.card_univ, Fintype.card_fin]
      rw [← faceType_snd_eq_card_filter] at hcard; omega
    refine ⟨Finset.image Sum.inr (Finset.univ.erase j),
      (mem_facetFinset_nf2_completeSplitGraph_iff hn hm).mpr ⟨j, rfl⟩, fun x hxF ↦ ?_⟩
    rcases x with i | j'
    · have hc : (Finset.univ.filter fun i' : Fin n ↦ Sum.inl i' ∈ F).card = 0 := by
        rw [← faceType_fst_eq_card_filter]; exact h1
      have hmem : i ∈ Finset.univ.filter (fun i' : Fin n ↦ Sum.inl i' ∈ F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxF⟩
      rw [Finset.card_eq_zero.mp hc] at hmem; simp at hmem
    · exact Finset.mem_image.mpr ⟨j', Finset.mem_erase.mpr ⟨fun hjj' ↦ hj (hjj' ▸ hxF),
        Finset.mem_univ j'⟩, rfl⟩

private lemma exists_subset_of_faceType_le {n m i j : ℕ} {C : Finset (Fin n ⊕ Fin m)}
    (hi : i ≤ (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ C).card)
    (hj : j ≤ (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ C).card) :
    ∃ G ⊆ C, faceType G = (i, j) := by
  obtain ⟨sA, hsubA, hsA⟩ := Finset.exists_subset_card_eq hi
  obtain ⟨sB, hsubB, hsB⟩ := Finset.exists_subset_card_eq hj
  refine ⟨sA.image Sum.inl ∪ sB.image Sum.inr, fun x hx ↦ ?_, ?_⟩
  · rcases x with a | b
    · exact (Finset.mem_filter.mp (hsubA (by simpa using hx))).2
    · exact (Finset.mem_filter.mp (hsubB (by simpa using hx))).2
  · ext <;> dsimp
    · rw [faceType_fst_eq_card_filter,
        show (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ sA.image Sum.inl ∪ sB.image Sum.inr) =
          sA from by ext a; simp, hsA]
    · rw [faceType_snd_eq_card_filter,
        show (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ sA.image Sum.inl ∪ sB.image Sum.inr) =
          sB from by ext b; simp, hsB]

private lemma not_next_of_facet_mem {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    {P : ℕ → ℕ → Prop} (hP : ∀ F : Finset (Fin n ⊕ Fin m), F ∈ Δ ↔ P (faceType F).1 (faceType F).2)
    {G : Finset (Fin n ⊕ Fin m)} (hG : G ∈ facetFinset Δ) {a' b' : ℕ}
    (ha' : a' ≤ n) (hb' : b' ≤ m) (hle1 : (faceType G).1 ≤ a') (hle2 : (faceType G).2 ≤ b')
    (hlt : (faceType G).1 + (faceType G).2 < a' + b') :
    ¬ P a' b' := fun hnext ↦ by
  obtain ⟨H, hHt⟩ := typeClass_nonempty_iff.mpr ⟨ha', hb'⟩
  have htH := mem_typeClass_iff.mp hHt
  have htH1 : (faceType H).1 = a' := congrArg Prod.fst htH
  have htH2 : (faceType H).2 = b' := congrArg Prod.snd htH
  have hcA : (faceType G).1 ≤ (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ H).card := by
    rw [← faceType_fst_eq_card_filter, htH1]; exact hle1
  have hcB : (faceType G).2 ≤ (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ H).card := by
    rw [← faceType_snd_eq_card_filter, htH2]; exact hle2
  obtain ⟨G', hG'H, htG'⟩ := exists_subset_of_faceType_le hcA hcB
  have hG't : G' ∈ typeClass n m (faceType G).1 (faceType G).2 :=
    mem_typeClass_iff.mpr htG'
  have hG'_facet := mem_facetFinset_typeClass_of_isSubgroupInvariant hΔ hG
    (mem_typeClass_iff.mpr rfl) hG't
  have hHsub := (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp hG'_facet)).2
    ((hP H).mpr (by rw [htH1, htH2]; exact hnext)) hG'H
  have hcard := Finset.card_le_card hHsub
  rw [card_eq_faceType_add H, card_eq_faceType_add G', htG', htH1, htH2] at hcard
  omega

private lemma facet_of_downwardClosed {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    {P : ℕ → ℕ → Prop} (hP : ∀ F : Finset (Fin n ⊕ Fin m), F ∈ Δ ↔ P (faceType F).1 (faceType F).2)
    (hP_lower : ∀ a b a' b', a' ≤ a → b' ≤ b → P a b → P a' b')
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    (∃ F ∈ facetFinset Δ, faceType F = (i, j)) ↔
      P i j ∧ (i = n ∨ ¬ P (i + 1) j) ∧ (j = m ∨ ¬ P i (j + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, htG⟩
    have ht1 : (faceType G).1 = i := congrArg Prod.fst htG
    have ht2 : (faceType G).2 = j := congrArg Prod.snd htG
    refine ⟨ht1 ▸ ht2 ▸ (hP G).mp (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp hG)).1, ?_, ?_⟩
    · by_cases hin : i = n
      · exact Or.inl hin
      · exact Or.inr (not_next_of_facet_mem hΔ hP hG (by omega) hj (by omega) (by omega) (by omega))
    · by_cases hjm : j = m
      · exact Or.inl hjm
      · exact Or.inr (not_next_of_facet_mem hΔ hP hG hi (by omega) (by omega) (by omega) (by omega))
  · rintro ⟨hPij, h1, h2⟩
    obtain ⟨F, hFt⟩ := typeClass_nonempty_iff.mpr ⟨hi, hj⟩
    have htF := mem_typeClass_iff.mp hFt
    have ht1 : (faceType F).1 = i := congrArg Prod.fst htF
    have ht2 : (faceType F).2 = j := congrArg Prod.snd htF
    refine ⟨F, mem_facetFinset_iff.mpr (isFinsetFacet_iff.mpr
      ⟨(hP F).mpr (by rw [ht1, ht2]; exact hPij), fun G hG hFG ↦ ?_⟩), htF⟩
    have ⟨hle1, hle2⟩ := faceType_le_of_subset hFG
    rw [ht1] at hle1; rw [ht2] at hle2
    have hGP := (hP G).mp hG
    have hG1 : (faceType G).1 = i := by
      rcases h1 with rfl | hnot1
      · exact le_antisymm (faceType_fst_le G) hle1
      · by_contra hne1; exact hnot1 (hP_lower _ _ _ _ (by omega) hle2 hGP)
    have hG2 : (faceType G).2 = j := by
      rcases h2 with rfl | hnot2
      · exact le_antisymm (faceType_snd_le G) hle2
      · by_contra hne2; exact hnot2 (hP_lower _ _ _ _ hle1 (by omega) hGP)
    have hcard : G.card = F.card := by
      rw [card_eq_faceType_add G, card_eq_faceType_add F, hG1, hG2, ht1, ht2]
    exact (Finset.eq_of_subset_of_card_le hFG (le_of_eq hcard)).symm.subset

private lemma nf_step_of_downwardClosed {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    {P : ℕ → ℕ → Prop} (hP : ∀ F : Finset (Fin n ⊕ Fin m), F ∈ Δ ↔ P (faceType F).1 (faceType F).2)
    (hP_lower : ∀ a b a' b', a' ≤ a → b' ≤ b → P a b → P a' b')
    {Q : ℕ → ℕ → Prop}
    (hPQ : ∀ a b, a ≤ n → b ≤ m →
      (Q a b ↔ ¬ ∃ i j, i ≤ a ∧ j ≤ b ∧ P i j ∧
        (i = n ∨ ¬ P (i + 1) j) ∧ (j = m ∨ ¬ P i (j + 1)))) :
    ∀ F : Finset (Fin n ⊕ Fin m), F ∈ nfOperator Δ ↔ Q (faceType F).1 (faceType F).2 := by
  intro F
  rw [mem_nfOperator_iff, hPQ (faceType F).1 (faceType F).2 (faceType_fst_le F) (faceType_snd_le F)]
  refine ⟨fun h ⟨i, j, hia, hjb, hPij, hmax1, hmax2⟩ ↦ ?_, fun hnot G hG hGF ↦ hnot ?_⟩
  · have hcA : i ≤ (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ F).card := by
      rw [← faceType_fst_eq_card_filter]; exact hia
    have hcB : j ≤ (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ F).card := by
      rw [← faceType_snd_eq_card_filter]; exact hjb
    obtain ⟨G, hGF, htG⟩ := exists_subset_of_faceType_le hcA hcB
    obtain ⟨G', hG', htG'⟩ :=
      (facet_of_downwardClosed hΔ hP hP_lower (hia.trans (faceType_fst_le F))
        (hjb.trans (faceType_snd_le F))).mpr ⟨hPij, hmax1, hmax2⟩
    obtain ⟨g, hg, hmap⟩ := exists_mem_splitSymmSubgroup_map_eq (mem_typeClass_iff.mpr htG')
      (mem_typeClass_iff.mpr htG)
    have hinv := isSubgroupInvariant_def _ _ ▸ hΔ
    refine h G ?_ hGF
    rw [← hinv g hg, facetFinset_mapEquiv, ← hmap]
    exact Finset.mem_map_of_mem _ hG'
  · have ⟨hle1, hle2⟩ := faceType_le_of_subset hGF
    obtain ⟨hPij, h1, h2⟩ := (facet_of_downwardClosed hΔ hP hP_lower
      (faceType_fst_le G) (faceType_snd_le G)).mp ⟨G, hG, rfl⟩
    exact ⟨(faceType G).1, (faceType G).2, hle1, hle2, hPij, h1, h2⟩

private lemma splitOrbitPred_step_iff {n m r a b : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hr : r + 1 ≤ n + m - 2) (ha : a ≤ n) (hb : b ≤ m) :
    splitOrbitPred n m (r + 1) a b ↔
      ¬ ∃ i j, i ≤ a ∧ j ≤ b ∧ splitOrbitPred n m r i j ∧
        (i = n ∨ ¬ splitOrbitPred n m r (i + 1) j) ∧
        (j = m ∨ ¬ splitOrbitPred n m r i (j + 1)) := by
  refine ⟨fun hnext ⟨i, j, hia, hjb, hcur, hmax1, hmax2⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · simp only [splitOrbitPred_iff] at hnext hcur hmax1 hmax2; omega
  · by_contra hfail
    apply hnot
    have ha_gt : ¬ splitOrbitPred n m (r + 1) a b := hfail
    simp only [splitOrbitPred_iff] at ha_gt
    by_cases hc1 : a = n ∧ r + 2 ≤ m
    · refine ⟨n, m - 2 - r, hc1.1.symm.le, ?_, Or.inr (Or.inl ⟨hc1.2, le_rfl⟩), Or.inl rfl, ?_⟩
      · by_contra hlt; exact ha_gt (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · by_cases hbm : m - 2 - r = m
        · exact Or.inl hbm
        · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
    · by_cases hc2 : m ≤ r ∧ n + m + 1 - r ≤ a + b ∧ (n + m - r ≤ a ∨ b ≤ 1)
      · let i₀ := min a (n + m + 1 - r)
        refine ⟨i₀, n + m + 1 - r - i₀, min_le_left _ _, by omega,
          by simp only [splitOrbitPred_iff]; omega, ?_, ?_⟩
        · by_cases hin : i₀ = n
          · exact Or.inl hin
          · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
        · by_cases hjm : n + m + 1 - r - i₀ = m
          · exact Or.inl hjm
          · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
      · by_cases hc3 : 1 ≤ r ∧ 2 ≤ b ∧ n + m - r ≤ a + b ∧ 2 ≤ n + m - r
        · let i₀ := min a (min (n - 1) (n + m - r - 2))
          refine ⟨i₀, n + m - r - i₀, min_le_left _ _, by omega,
            by simp only [splitOrbitPred_iff]; omega, ?_, ?_⟩
          · by_cases hin : i₀ = n
            · exact Or.inl hin
            · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
          · by_cases hjm : n + m - r - i₀ = m
            · exact Or.inl hjm
            · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
        · let i₀ := min a (min (n - 1) (n + m - r))
          have hr1 : 1 ≤ r := by
            by_contra hr0; obtain rfl : r = 0 := by omega
            by_cases hm1 : m = 1
            · exact ha_gt (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
            · have han : a < n := by omega
              exact ha_gt (Or.inl ⟨by omega, by omega, by omega⟩)
          have hsum : n + m - r ≤ a + b := by
            by_contra hlt
            by_cases han : a ≤ n - 1
            · exact ha_gt (Or.inl ⟨by omega, han, by omega⟩)
            · have haeq : a = n := by omega
              have hrm : m ≤ r + 1 := by omega
              exact ha_gt (Or.inr (Or.inr ⟨hrm, by omega, by omega⟩))
          have hc4 : i₀ ≤ n - 1 ∧ n + m - r - i₀ ≤ b := by omega
          have hcur : splitOrbitPred n m r i₀ (n + m - r - i₀) := by
            simp only [splitOrbitPred_iff]; exact Or.inl ⟨hr1, hc4.1, by omega⟩
          refine ⟨i₀, n + m - r - i₀, min_le_left _ _, hc4.2, hcur, ?_, ?_⟩
          · by_cases hin : i₀ = n
            · exact Or.inl hin
            · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega
          · by_cases hjm : n + m - r - i₀ = m
            · exact Or.inl hjm
            · refine Or.inr ?_; simp only [splitOrbitPred_iff]; omega

/-- Closed-form face-membership characterization of `nfOperator^[k] (edgeComplex
(completeSplitGraph n m))` for all `2 ≤ n`, `1 ≤ m`, and `3 ≤ k ≤ n + m + 1`. -/
theorem mem_iterate_nfOperator_completeSplitGraph_iff {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hk3 : 3 ≤ k) (hkn : k ≤ n + m + 1) {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ nfOperator^[k] (edgeComplex (completeSplitGraph n m)) ↔
      splitOrbitPred n m (k - 3) (faceType F).1 (faceType F).2 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  have hrmax : r ≤ n + m - 2 := by omega
  clear hk3 hkn
  revert F
  induction r with
  | zero =>
      intro F
      rw [Nat.zero_add, Function.iterate_succ_apply']
      have hiff : ∀ G : Finset (Fin n ⊕ Fin m),
          G ∈ nfOperator^[2] (edgeComplex (completeSplitGraph n m)) ↔
            (fun a b ↦ a = 0 ∧ b ≤ m - 1) (faceType G).1 (faceType G).2 :=
        fun G ↦ mem_nf2_completeSplitGraph_iff hn hm
      refine nf_step_of_downwardClosed (P := fun a b ↦ a = 0 ∧ b ≤ m - 1)
        (isSubgroupInvariant_iterate_nfOperator_completeSplitGraph n m 2)
        hiff (fun a b a' b' _ hbb' ⟨ha0, hb⟩ ↦ ⟨by omega, by omega⟩) (fun a b ha hb ↦ ?_) F
      simp only [splitOrbitPred_iff]
      refine ⟨fun h ⟨i, j, hia, hjb, ⟨hi0, hj⟩, _, hmax2⟩ ↦ by omega, fun hnot ↦ ?_⟩
      by_contra hfail; apply hnot
      refine ⟨0, m - 1, Nat.zero_le a, by omega, ⟨rfl, le_rfl⟩, Or.inr fun h ↦ by omega, ?_⟩
      by_cases hm1 : m - 1 = m
      · exact Or.inl hm1
      · exact Or.inr (by omega)
  | succ r ih =>
      intro F
      have hiff : ∀ G : Finset (Fin n ⊕ Fin m),
          G ∈ nfOperator^[r + 3] (edgeComplex (completeSplitGraph n m)) ↔
            splitOrbitPred n m r (faceType G).1 (faceType G).2 := fun G ↦ by
        have h := ih (by omega) (F := G)
        simpa only [show r + 3 - 3 = r from by omega] using h
      rw [Nat.add_right_comm r 1 3, Function.iterate_succ_apply']
      exact nf_step_of_downwardClosed
        (isSubgroupInvariant_iterate_nfOperator_completeSplitGraph n m (r + 3))
        hiff (fun _ _ _ _ ↦ splitOrbitPred_lower)
        (fun a b ha hb ↦ splitOrbitPred_step_iff hn hm hrmax ha hb) F

/-- Full labeled periodicity of the complete split graph (`2 ≤ n`, `1 ≤ m`):
`nfOperator^[n + m + 2] (edgeComplex (completeSplitGraph n m)) =
edgeComplex (completeSplitGraph n m)`. -/
theorem iterate_nfOperator_add_two_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    nfOperator^[n + m + 2] (edgeComplex (completeSplitGraph n m)) =
      edgeComplex (completeSplitGraph n m) := by
  let r := n + m - 2
  have hstep : ∀ F : Finset (Fin n ⊕ Fin m),
      F ∈ nfOperator^[n + m + 2] (edgeComplex (completeSplitGraph n m)) ↔
        (faceType F).1 + (faceType F).2 ≤ 2 ∧ (faceType F).2 ≤ 1 := by
    rw [show n + m + 2 = (r + 3) + 1 from by omega, Function.iterate_succ_apply']
    have hiff : ∀ G : Finset (Fin n ⊕ Fin m),
        G ∈ nfOperator^[r + 3] (edgeComplex (completeSplitGraph n m)) ↔
          splitOrbitPred n m r (faceType G).1 (faceType G).2 := fun G ↦ by
      have h := mem_iterate_nfOperator_completeSplitGraph_iff (F := G) hn hm (k := r + 3)
        (by omega) (by omega)
      simpa only [show r + 3 - 3 = r from by omega] using h
    refine nf_step_of_downwardClosed (Q := fun a b ↦ a + b ≤ 2 ∧ b ≤ 1)
      (isSubgroupInvariant_iterate_nfOperator_completeSplitGraph n m (r + 3))
      hiff (fun _ _ _ _ ↦ splitOrbitPred_lower) (fun a b ha hb ↦ ?_)
    refine ⟨fun ⟨hab, hb1⟩ ⟨i, j, hia, hjb, hcur, hmax1, hmax2⟩ ↦ by
      simp only [splitOrbitPred_iff, r] at hcur hmax1 hmax2; omega, fun hnot ↦ ?_⟩
    by_contra hfail; apply hnot
    by_cases hb2 : 2 ≤ b
    · refine ⟨0, 2, Nat.zero_le a, hb2, by simp only [splitOrbitPred_iff, r]; omega,
        Or.inr (by simp only [splitOrbitPred_iff, r]; omega), ?_⟩
      by_cases hm2 : (2 : ℕ) = m
      · exact Or.inl hm2
      · refine Or.inr ?_; simp only [splitOrbitPred_iff, r]; omega
    · by_cases hb1 : 1 ≤ b ∧ 2 ≤ a
      · refine ⟨2, 1, hb1.2, hb1.1, by simp only [splitOrbitPred_iff, r]; omega, ?_, ?_⟩
        · by_cases hn2 : (2 : ℕ) = n
          · exact Or.inl hn2
          · refine Or.inr ?_; simp only [splitOrbitPred_iff, r]; omega
        · by_cases hm1 : (1 : ℕ) = m
          · exact Or.inl hm1
          · refine Or.inr ?_; simp only [splitOrbitPred_iff, r]; omega
      · refine ⟨3, 0, by omega, Nat.zero_le b, by simp only [splitOrbitPred_iff, r]; omega, ?_, ?_⟩
        · by_cases hn3 : (3 : ℕ) = n
          · exact Or.inl hn3
          · refine Or.inr ?_; simp only [splitOrbitPred_iff, r]; omega
        · by_cases hm0 : (0 : ℕ) = m
          · exact Or.inl hm0
          · refine Or.inr ?_; simp only [splitOrbitPred_iff, r]; omega
  refine SetLike.ext fun F ↦ ?_
  rw [hstep F]
  refine ⟨fun ⟨hcard, hb1⟩ ↦ ?_, fun hF ↦ ?_⟩
  · have hle : F.card ≤ 2 := by rw [card_eq_faceType_add F]; exact hcard
    have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      exact (edgeComplex _).lower (Finset.empty_subset _)
        ((pair_mem_edgeComplex_iff' (show (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin m) ≠
          Sum.inl ⟨1, by omega⟩ from by simp [Fin.ext_iff])).mpr
          (completeSplitGraph_adj_inl_inl.mpr (by simp [Fin.ext_iff])))
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rcases x with i | j
      · exact (edgeComplex _).lower
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          ((pair_mem_edgeComplex_iff' (by simp)).mpr (completeSplitGraph_adj_inl_inr i ⟨0, hm⟩))
      · exact (edgeComplex _).lower
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          ((pair_mem_edgeComplex_iff' (by simp)).mpr
            (completeSplitGraph_adj_inl_inr ⟨0, by omega⟩ j))
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      rw [pair_mem_edgeComplex_iff' huv]
      rcases u with i | j <;> rcases v with i' | j'
      · exact completeSplitGraph_adj_inl_inl.mpr fun heq ↦ huv (heq ▸ rfl)
      · exact completeSplitGraph_adj_inl_inr i j'
      · exact completeSplitGraph_adj_inr_inl j i'
      · exfalso
        have hf1 := faceType_pair_inr_inr_fst (n := n) (m := m) j j'
        have hcard := card_eq_faceType_add ({Sum.inr j, Sum.inr j'} : Finset (Fin n ⊕ Fin m))
        rw [Finset.card_pair huv, hf1] at hcard; omega
  · obtain ⟨G, hG, hsub⟩ := mem_iff_exists_subset_facetFinset.mp hF
    obtain ⟨x, y, hxy, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp hG
    have hc : F.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [card_eq_faceType_add F] at hc
    refine ⟨hc, (faceType_le_of_subset hsub).2.trans ?_⟩
    rcases x with i | j <;> rcases y with i' | j'
    · rw [faceType_pair_inl_inl (completeSplitGraph_adj_inl_inl.mp hxy)]; decide
    · rw [faceType_pair_inl_inr i j']
    · rw [faceType_pair_inr_inl j i']
    · exact (not_completeSplitGraph_adj_inr_inr j j' hxy).elim

private lemma card_filter_card_two_edgeComplex_completeSplitGraph {n m : ℕ} :
    ((edgeComplex (completeSplitGraph n m)).facesFinset.filter (fun F ↦ F.card = 2)).card =
      n * (n - 1) / 2 + n * m := by
  have heq : (edgeComplex (completeSplitGraph n m)).facesFinset.filter (fun F ↦ F.card = 2) =
      facetFinset (edgeComplex (completeSplitGraph n m)) := by
    ext F; rw [Finset.mem_filter, LowerSet.mem_facesFinset, mem_facetFinset_edgeComplex_iff']
    refine ⟨fun ⟨hF, h2⟩ ↦ ?_, fun ⟨u, v, hadj, hF⟩ ↦ ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨u, v, (pair_mem_edgeComplex_iff' huv).mp hF, rfl⟩
    · refine ⟨hF ▸ (pair_mem_edgeComplex_iff' hadj.ne).mpr hadj, ?_⟩
      subst hF; exact Finset.card_pair hadj.ne
  rw [heq]
  have hunion : facetFinset (edgeComplex (completeSplitGraph n m)) =
      (facetFinset (edgeComplex (completeSplitGraph n m))).filter (fun F ↦ (faceType F).2 = 0) ∪
      (facetFinset (edgeComplex (completeSplitGraph n m))).filter (fun F ↦ (faceType F).2 = 1) := by
    ext F
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_facetFinset_edgeComplex_iff']
    refine ⟨?_, fun h ↦ h.elim And.left And.left⟩
    rintro ⟨u, v, hadj, rfl⟩
    rcases u with i | j <;> rcases v with i' | j'
    · exact Or.inl ⟨⟨Sum.inl i, Sum.inl i', hadj, rfl⟩,
        by rw [faceType_pair_inl_inl (completeSplitGraph_adj_inl_inl.mp hadj)]⟩
    · exact Or.inr ⟨⟨Sum.inl i, Sum.inr j', hadj, rfl⟩, by rw [faceType_pair_inl_inr]⟩
    · exact Or.inr ⟨⟨Sum.inr j, Sum.inl i', hadj, rfl⟩, by rw [faceType_pair_inr_inl]⟩
    · exact (not_completeSplitGraph_adj_inr_inr j j' hadj).elim
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega)]
  have hcA : ((facetFinset (edgeComplex (completeSplitGraph n m))).filter
      (fun F ↦ (faceType F).2 = 0)).card = n * (n - 1) / 2 := by
    have himg : ((Finset.univ : Finset (Fin n)).powersetCard 2).image (fun s ↦ s.image Sum.inl) =
        (facetFinset (edgeComplex (completeSplitGraph n m))).filter
          (fun F ↦ (faceType F).2 = 0) := by
      ext F; rw [Finset.mem_image, Finset.mem_filter, mem_facetFinset_edgeComplex_iff']
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨i, i', hii', hs_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        have hEq : s.image Sum.inl = ({Sum.inl i, Sum.inl i'} : Finset (Fin n ⊕ Fin m)) := by
          rw [hs_eq]; ext x; simp
        refine ⟨⟨Sum.inl i, Sum.inl i', completeSplitGraph_adj_inl_inl.mpr hii', hEq⟩, ?_⟩
        rw [hEq, faceType_pair_inl_inl hii']
      · rintro ⟨⟨u, v, hadj, rfl⟩, h0⟩
        rcases u with i | j <;> rcases v with i' | j'
        · exact ⟨{i, i'}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair (completeSplitGraph_adj_inl_inl.mp hadj)⟩, by ext x; simp⟩
        · rw [faceType_pair_inl_inr] at h0; cases h0
        · rw [faceType_pair_inr_inl] at h0; cases h0
        · exact (not_completeSplitGraph_adj_inr_inr j j' hadj).elim
    rw [← himg, Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hcB : ((facetFinset (edgeComplex (completeSplitGraph n m))).filter
      (fun F ↦ (faceType F).2 = 1)).card = n * m := by
    have himg : ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m))).image
        (fun p ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin n ⊕ Fin m))) =
        (facetFinset (edgeComplex (completeSplitGraph n m))).filter
          (fun F ↦ (faceType F).2 = 1) := by
      ext F; rw [Finset.mem_image, Finset.mem_filter, mem_facetFinset_edgeComplex_iff']
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        refine ⟨⟨Sum.inl i, Sum.inr j, completeSplitGraph_adj_inl_inr i j, rfl⟩, ?_⟩
        rw [faceType_pair_inl_inr]
      · rintro ⟨⟨u, v, hadj, rfl⟩, h1⟩
        rcases u with i | j <;> rcases v with i' | j'
        · rw [faceType_pair_inl_inl (completeSplitGraph_adj_inl_inl.mp hadj)] at h1; cases h1
        · exact ⟨(i, j'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨(i', j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.pair_comm _ _⟩
        · exact (not_completeSplitGraph_adj_inr_inr j j' hadj).elim
    have hinj : Function.Injective
        (fun p : Fin n × Fin m ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin n ⊕ Fin m))) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      dsimp only at heq
      have hi : Sum.inl i₁ ∈ ({Sum.inl i₂, Sum.inr j₂} : Finset (Fin n ⊕ Fin m)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hj : Sum.inr j₁ ∈ ({Sum.inl i₂, Sum.inr j₂} : Finset (Fin n ⊕ Fin m)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at hi hj
      exact Prod.ext hi hj
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [hcA, hcB]

private lemma card_filter_card_two_eq_of_isComplexIso {V W : Type*} [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} (h : IsComplexIso Δ Γ) :
    (Δ.facesFinset.filter (fun F ↦ F.card = 2)).card =
      (Γ.facesFinset.filter (fun F ↦ F.card = 2)).card := by
  classical
  rw [isComplexIso_iff] at h
  obtain ⟨e, he⟩ := h
  have himg : (Δ.facesFinset.filter (fun F ↦ F.card = 2)).image (fun F ↦ F.map e.toEmbedding) =
      (mapEquiv e Δ).facesFinset.filter (fun F ↦ F.card = 2) := by
    ext G; rw [Finset.mem_image, Finset.mem_filter, LowerSet.mem_facesFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF, hEq⟩
      subst hEq
      have h := Finset.mem_filter.mp hF
      exact ⟨mem_mapEquiv_map_iff.mpr (LowerSet.mem_facesFinset.mp h.1),
        by rw [Finset.card_map, h.2]⟩
    · rintro ⟨hG, hc⟩
      exact ⟨G.map e.symm.toEmbedding, Finset.mem_filter.mpr
        ⟨LowerSet.mem_facesFinset.mpr (mem_mapEquiv_iff.mp hG), by rw [Finset.card_map, hc]⟩,
        by ext x; simp [Finset.mem_map_equiv]⟩
  rw [← he, ← himg,
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.map_injective e.toEmbedding h]

/-- For all `2 ≤ n`, `1 ≤ m`, and `1 ≤ k < n + m + 2`, the `k`-th NF-iterate of
`edgeComplex (completeSplitGraph n m)` is not isomorphic to
`edgeComplex (completeSplitGraph n m)`. -/
theorem not_isComplexIso_iterate_completeSplitGraph {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hk0 : 0 < k) (hkl : k < n + m + 2) :
    ¬ IsComplexIso (nfOperator^[k] (edgeComplex (completeSplitGraph n m)))
      (edgeComplex (completeSplitGraph n m)) := by
  have hge_base : 1 ≤ n * (n - 1) / 2 := by
    have hmul : 2 ≤ n * (n - 1) := by
      have : 1 ≤ n - 1 := by omega
      calc 2 = 2 * 1 := rfl
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn this
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
  by_cases hk1 : k = 1
  · subst hk1; rw [Function.iterate_one]; intro hiso
    have hc := card_filter_card_two_edgeComplex_completeSplitGraph (n := n) (m := m)
    rw [← card_filter_card_two_eq_of_isComplexIso hiso] at hc
    by_cases hm3 : 3 ≤ m
    · exact not_isComplexIso_edgeComplex_of_two_le_complexDim (two_le_complexDim_iff.mpr
        ⟨Finset.image Sum.inr Finset.univ,
          (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp
            ((mem_facetFinset_nf1_completeSplitGraph_iff hn hm).mpr (Or.inl rfl)))).1,
          by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]; exact hm3⟩) hiso
    · have hsub : (nfOperator (edgeComplex (completeSplitGraph n m))).facesFinset.filter
          (fun F ↦ F.card = 2) ⊆
          ({(Finset.image Sum.inr Finset.univ : Finset (Fin n ⊕ Fin m))} :
            Finset (Finset (Fin n ⊕ Fin m))) := fun F hF ↦ by
        rw [Finset.mem_filter, LowerSet.mem_facesFinset] at hF
        obtain ⟨G, hG, hFG⟩ := exists_subset_mem_facetFinset hF.1
        rcases (mem_facetFinset_nf1_completeSplitGraph_iff hn hm).mp hG with rfl | ⟨i, rfl⟩
        · have hcard : (Finset.image Sum.inr (Finset.univ : Finset (Fin m)) :
              Finset (Fin n ⊕ Fin m)).card ≤ 2 := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
              Fintype.card_fin]; omega
          exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hFG (by omega))
        · have := Finset.card_le_card hFG; rw [Finset.card_singleton, hF.2] at this; omega
      have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      have hnm : 2 ≤ n * m := Nat.le_mul_of_pos_right n hm |>.trans' hn
      omega
  · by_cases hk2 : k = 2
    · subst hk2; intro hiso
      by_cases hm4 : 4 ≤ m
      · obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        exact not_isComplexIso_edgeComplex_of_two_le_complexDim (two_le_complexDim_iff.mpr
          ⟨Finset.image Sum.inr (Finset.univ.erase j₀),
            (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp
              ((mem_facetFinset_nf2_completeSplitGraph_iff hn hm).mpr ⟨j₀, rfl⟩))).1,
            by rw [Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
              Fintype.card_fin]; omega⟩) hiso
      · have hc := card_filter_card_two_edgeComplex_completeSplitGraph (n := n) (m := m)
        rw [← card_filter_card_two_eq_of_isComplexIso hiso] at hc
        have hsub : (nfOperator^[2] (edgeComplex (completeSplitGraph n m))).facesFinset.filter
            (fun F ↦ F.card = 2) ⊆
            Finset.image (fun j : Fin m ↦ (Finset.image Sum.inr (Finset.univ.erase j) :
              Finset (Fin n ⊕ Fin m))) Finset.univ := fun F hF ↦ by
          rw [Finset.mem_filter, LowerSet.mem_facesFinset] at hF
          obtain ⟨G, hG, hFG⟩ := exists_subset_mem_facetFinset hF.1
          obtain ⟨j, rfl⟩ := (mem_facetFinset_nf2_completeSplitGraph_iff hn hm).mp hG
          have hcard : (Finset.image Sum.inr ((Finset.univ : Finset (Fin m)).erase j) :
              Finset (Fin n ⊕ Fin m)).card ≤ 2 := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin]; omega
          have heq : F = Finset.image Sum.inr (Finset.univ.erase j) :=
            Finset.eq_of_subset_of_card_le hFG (by omega)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩
        have hcardle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at hcardle
        have hnm : m ≤ n * m := Nat.le_mul_of_pos_left m (by omega)
        omega
    · have hk3 : 3 ≤ k := by omega
      have hkn : k ≤ n + m + 1 := by omega
      by_cases hk4 : 4 ≤ k
      · let r := k - 3
        have hr1 : 1 ≤ r := by omega
        have h3 : ∃ i j, i ≤ n ∧ j ≤ m ∧ 3 ≤ i + j ∧ splitOrbitPred n m r i j := by
          by_cases hcase : r ≤ n + m - 3
          · refine ⟨min (n - 1) (n + m - r), n + m - r - min (n - 1) (n + m - r),
              by omega, by omega, by omega, Or.inl ⟨hr1, min_le_left _ _, by omega⟩⟩
          · exact ⟨2, 1, hn, hm, by omega, Or.inr (Or.inr ⟨by omega, le_rfl, by omega⟩)⟩
        obtain ⟨i, j, hi, hj, hij3, hpred⟩ := h3
        obtain ⟨F, hFt⟩ := typeClass_nonempty_iff.mpr ⟨hi, hj⟩
        have htF := mem_typeClass_iff.mp hFt
        exact not_isComplexIso_edgeComplex_of_two_le_complexDim (two_le_complexDim_iff.mpr
          ⟨F, (mem_iterate_nfOperator_completeSplitGraph_iff hn hm hk3 hkn).mpr
            (by rw [htF]; exact hpred), by rw [card_eq_faceType_add F, htF]; exact hij3⟩)
      · obtain rfl : k = 3 := by omega
        intro hiso
        by_cases hm1 : m = 1
        · subst hm1
          have hc := card_filter_card_two_edgeComplex_completeSplitGraph (n := n) (m := 1)
          rw [← card_filter_card_two_eq_of_isComplexIso hiso] at hc
          have hsub : (nfOperator^[3] (edgeComplex (completeSplitGraph n 1))).facesFinset.filter
              (fun F ↦ F.card = 2) = ∅ := by
            ext F; rw [Finset.mem_filter, LowerSet.mem_facesFinset]
            refine ⟨fun ⟨hF, _⟩ ↦ ?_, fun h ↦ by simp at h⟩
            have hp := (mem_iterate_nfOperator_completeSplitGraph_iff hn le_rfl le_rfl
              (by omega)).mp hF
            rw [Nat.sub_self, splitOrbitPred_iff] at hp
            omega
          rw [hsub, Finset.card_empty] at hc
          have hnm : 1 ≤ n * 1 := by omega
          omega
        · by_cases hbig : (m = 2 ∧ 3 ≤ n) ∨ 3 ≤ m
          · obtain ⟨F, hFt⟩ := typeClass_nonempty_iff.mpr ⟨le_rfl, Nat.sub_le m 2⟩
            have htF := mem_typeClass_iff.mp hFt
            exact not_isComplexIso_edgeComplex_of_two_le_complexDim (two_le_complexDim_iff.mpr
              ⟨F, (mem_iterate_nfOperator_completeSplitGraph_iff hn hm le_rfl (by omega)).mpr
                (by rw [htF]; exact Or.inr (Or.inl ⟨by omega, le_rfl⟩)),
                by rw [card_eq_faceType_add F, htF]; omega⟩) hiso
          · obtain ⟨rfl, rfl⟩ : n = 2 ∧ m = 2 := by omega
            have hc := card_filter_card_two_edgeComplex_completeSplitGraph (n := 2) (m := 2)
            rw [← card_filter_card_two_eq_of_isComplexIso hiso] at hc
            have hsub : (nfOperator^[3] (edgeComplex (completeSplitGraph 2 2))).facesFinset.filter
                (fun F ↦ F.card = 2) ⊆
                ({(Finset.image Sum.inl Finset.univ : Finset (Fin 2 ⊕ Fin 2))} :
                  Finset (Finset (Fin 2 ⊕ Fin 2))) := fun F hF ↦ by
              rw [Finset.mem_filter, LowerSet.mem_facesFinset] at hF
              have hp := (mem_iterate_nfOperator_completeSplitGraph_iff (n := 2) (m := 2)
                le_rfl (by decide) le_rfl (by decide)).mp hF.1
              rw [Nat.sub_self, splitOrbitPred_iff] at hp
              have h20 : (faceType F).2 = 0 := by omega
              have hsB : (Finset.univ.filter fun b : Fin 2 ↦ Sum.inr b ∈ F) = ∅ := by
                rw [← Finset.card_eq_zero, ← faceType_snd_eq_card_filter]; exact h20
              have hsubF : F ⊆ Finset.image Sum.inl Finset.univ := fun x hxF ↦ by
                rcases x with a | b
                · exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
                · have hm' : b ∈ Finset.univ.filter (fun b' : Fin 2 ↦ Sum.inr b' ∈ F) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxF⟩
                  rw [hsB] at hm'; simp at hm'
              exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hsubF (by
                rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
                  Fintype.card_fin, hF.2]))
            have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
            have hc5 : 2 * (2 - 1) / 2 + 2 * 2 = 5 := by decide
            omega

/-- Main theorem for complete split graphs: for all `2 ≤ n` and `1 ≤ m`, the NF-number of
`completeSplitGraph n m` equals `n + m + 2`. -/
theorem nfNumber_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    nfNumber (edgeComplex (completeSplitGraph n m)) = n + m + 2 := by
  refine nfNumber_eq_iff.mpr ⟨by omega, ?_, fun k hk0 hkl ↦
    not_isComplexIso_iterate_completeSplitGraph hn hm hk0 hkl⟩
  rw [iterate_nfOperator_add_two_completeSplitGraph hn hm]
  exact isComplexIso_refl _

/-- For all `2 ≤ n` and `1 ≤ m`, the labeled NF-period of `completeSplitGraph n m` on
`Fin n ⊕ Fin m` also equals `n + m + 2`. -/
theorem labeledNFPeriod_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    labeledNFPeriod (edgeComplex (completeSplitGraph n m)) = n + m + 2 :=
  le_antisymm
    (labeledNFPeriod_le_of_eq (by omega) (iterate_nfOperator_add_two_completeSplitGraph hn hm))
    ((nfNumber_completeSplitGraph hn hm) ▸ nfNumber_le_labeledNFPeriod _)

end SplitGraphOrbit

/-! ### 2. Explicit $7$-Step Orbit of $S_{3,2}$ (`\label{ex:S32}`) -/

section ExampleS32

private lemma facetFinset_of_split_types {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    (α : Finset (ℕ × ℕ))
    (hα : ∀ p ∈ rectFinset n m, p ∈ facetTypeSet Δ ↔ p ∈ α) :
    facetFinset Δ = α.biUnion (fun p ↦ typeClass n m p.1 p.2) := by
  rw [facetFinset_eq_biUnion_typeClass hΔ]
  have hts : facetTypeSet Δ = α ∩ rectFinset n m := by
    ext p; rw [Finset.mem_inter]
    exact ⟨fun hp ↦ ⟨(hα p (facetTypeSet_subset_rectFinset Δ hp)).mp hp,
        facetTypeSet_subset_rectFinset Δ hp⟩,
      fun ⟨hp, hrect⟩ ↦ (hα p hrect).mpr hp⟩
  ext F; rw [Finset.mem_biUnion, Finset.mem_biUnion]
  refine ⟨fun ⟨p, hp, hFt⟩ ↦ ⟨p, (Finset.mem_inter.mp (hts ▸ hp)).1, hFt⟩, ?_⟩
  rintro ⟨⟨i, j⟩, hp, hFt⟩
  have hrect : (i, j) ∈ rectFinset n m := by
    rw [← mem_typeClass_iff.mp hFt]; exact faceType_mem_rectFinset F
  exact ⟨(i, j), (hα (i, j) hrect).mpr hp, hFt⟩

private lemma facetFinset_iterate_completeSplitGraph_eq_biUnion {n m k : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hk3 : 3 ≤ k) (hkn : k ≤ n + m + 1) (α : Finset (ℕ × ℕ))
    (hα : ∀ i j, i ≤ n → j ≤ m →
      (splitOrbitPred n m (k - 3) i j ∧
        (i = n ∨ ¬ splitOrbitPred n m (k - 3) (i + 1) j) ∧
        (j = m ∨ ¬ splitOrbitPred n m (k - 3) i (j + 1)) ↔ (i, j) ∈ α)) :
    facetFinset (nfOperator^[k] (edgeComplex (completeSplitGraph n m))) =
      α.biUnion (fun p ↦ typeClass n m p.1 p.2) := by
  refine facetFinset_of_split_types
    (isSubgroupInvariant_iterate_nfOperator_completeSplitGraph n m k) α fun ⟨i, j⟩ hrect ↦ ?_
  obtain ⟨hi, hj⟩ := mem_rectFinset_iff.mp hrect
  rw [← hα i j hi hj, mem_facetTypeSet_iff]
  exact facet_of_downwardClosed
    (isSubgroupInvariant_iterate_nfOperator_completeSplitGraph n m k)
    (fun G ↦ mem_iterate_nfOperator_completeSplitGraph_iff hn hm hk3 hkn)
    (fun _ _ _ _ ↦ splitOrbitPred_lower) hi hj

private lemma minCoverFinset_of_next_facet_types {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} (β : Finset (ℕ × ℕ))
    (hβ : ∀ p ∈ β, p.1 ≤ n ∧ p.2 ≤ m)
    (hnext : facetFinset (nfOperator Δ) = β.biUnion (fun p ↦ typeClass n m (n - p.1) (m - p.2))) :
    minCoverFinset Δ = β.biUnion (fun p ↦ typeClass n m p.1 p.2) := by
  ext C; rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ C),
    ← mem_facetFinset_nfOperator_iff', hnext, Finset.mem_biUnion, Finset.mem_biUnion]
  have hs : Finset.univ \ (Finset.univ \ C) = C := Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)
  refine ⟨fun ⟨p, hp, hFt⟩ ↦ ⟨p, hp, mem_typeClass_iff.mpr ?_⟩,
    fun ⟨p, hp, hCt⟩ ↦ ⟨p, hp, mem_typeClass_iff.mpr ?_⟩⟩
  · have h := mem_typeClass_iff.mp hFt
    have h1 := faceType_fst_le C; have h2 := faceType_snd_le C
    obtain ⟨hp1, hp2⟩ := hβ p hp
    rw [faceType_sdiff_univ] at h
    have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
    dsimp at h1' h2'
    rw [hs]; ext <;> dsimp <;> omega
  · have h := mem_typeClass_iff.mp hCt
    rw [hs] at h
    rw [faceType_sdiff_univ, h]

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 0`: `{A, V \ {x₁}, V \ {x₂},
V \ {x₃}}`. -/
theorem minCoverFinset_s32_step0 :
    minCoverFinset (edgeComplex (completeSplitGraph 3 2)) =
      insert (Finset.image Sum.inl Finset.univ)
        (Finset.image
          (fun i : Fin 3 ↦ (Finset.univ : Finset (Fin 3 ⊕ Fin 2)) \ {Sum.inl i}) Finset.univ) :=
  minCoverFinset_completeSplitGraph (by decide) (by decide)

/-- Facets of `completeSplitGraph 3 2` (`S_{3,2}`) at step `k = 0`: the `9` edges (`3` clique
edges in `A` and `6` cross edges between `A` and `B`). -/
theorem facetFinset_s32_step0 :
    facetFinset (edgeComplex (completeSplitGraph 3 2)) =
      ({(2, 0), (1, 1)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) := by
  refine facetFinset_of_split_types
    (isSubgroupInvariant_edgeComplex_completeSplitGraph 3 2) {(2, 0), (1, 1)} fun p _ ↦ ?_
  rw [mem_facetTypeSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨u, v, hadj, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp hF
    rcases u with i | j <;> rcases v with i' | j'
    · rw [faceType_pair_inl_inl (completeSplitGraph_adj_inl_inl.mp hadj)]
      exact Finset.mem_insert_self _ _
    · rw [faceType_pair_inl_inr i j']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [faceType_pair_inr_inl j i']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact (not_completeSplitGraph_adj_inr_inr j j' hadj).elim
  · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨{Sum.inl 0, Sum.inl 1}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl 0, Sum.inl 1, completeSplitGraph_adj_inl_inl.mpr (by decide), rfl⟩,
        faceType_pair_inl_inl (by decide)⟩
    · refine ⟨{Sum.inl 0, Sum.inr 0}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl 0, Sum.inr 0, completeSplitGraph_adj_inl_inr _ _, rfl⟩,
        faceType_pair_inl_inr 0 0⟩

/-- Facets of `completeSplitGraph 3 2` at step `k = 1`: `{B} ∪ {{x₁}, {x₂}, {x₃}}`. -/
theorem facetFinset_s32_step1 :
    facetFinset (nfOperator (edgeComplex (completeSplitGraph 3 2))) =
      insert (Finset.image Sum.inr Finset.univ)
        (Finset.image (fun i : Fin 3 ↦ ({Sum.inl i} : Finset (Fin 3 ⊕ Fin 2))) Finset.univ) :=
  facetFinset_nf1_completeSplitGraph (by decide) (by decide)

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 1`: `A ∪ {y₁}` and
`A ∪ {y₂}` (type `(3, 1)`). -/
theorem minCoverFinset_s32_step1 :
    minCoverFinset (nfOperator (edgeComplex (completeSplitGraph 3 2))) = typeClass 3 2 3 1 := by
  have h := minCoverFinset_of_next_facet_types (n := 3) (m := 2) {(3, 1)} (by decide) (by
    ext F
    have hf2 := mem_facetFinset_nf2_completeSplitGraph_iff (n := 3) (m := 2) (by decide) (by decide)
      (F := F)
    rw [Function.iterate_succ_apply', Function.iterate_one] at hf2
    rw [hf2]
    simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, mem_typeClass_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hF ↦ ?_⟩
    · rw [hj]; ext <;> dsimp
      · rw [faceType_fst_eq_card_filter]; simp
      · rw [faceType_snd_eq_card_filter,
          show (Finset.univ.filter fun b : Fin 2 ↦
            Sum.inr b ∈ (Finset.image Sum.inr (Finset.univ.erase j) :
              Finset (Fin 3 ⊕ Fin 2))) = Finset.univ.erase j from by
            ext b; simp,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    · obtain ⟨j, hj⟩ : ∃ j : Fin 2, Sum.inr j ∉ F := by
        by_contra hall; push Not at hall
        have hc : (Finset.univ.filter fun b : Fin 2 ↦ Sum.inr b ∈ F).card = 2 := by
          rw [Finset.eq_univ_iff_forall.mpr fun b ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hall b⟩]
          decide
        rw [← faceType_snd_eq_card_filter, hF] at hc; cases hc
      refine ⟨j, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
      · rcases x with a | b
        · have hc : (Finset.univ.filter fun a' : Fin 3 ↦ Sum.inl a' ∈ F).card = 0 := by
            rw [← faceType_fst_eq_card_filter, hF]
          have hm' : a ∈ Finset.univ.filter (fun a' : Fin 3 ↦ Sum.inl a' ∈ F) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hx⟩
          rw [Finset.card_eq_zero.mp hc] at hm'; simp at hm'
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hx),
            Finset.mem_univ b⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_erase_of_mem (Finset.mem_univ j), card_eq_faceType_add F, hF]
        simp)
  simpa using h

/-- Facets of `completeSplitGraph 3 2` at step `k = 2`: `{{y₂}, {y₁}}`. -/
theorem facetFinset_s32_step2 :
    facetFinset (nfOperator^[2] (edgeComplex (completeSplitGraph 3 2))) =
      Finset.image (fun j : Fin 2 ↦ Finset.image Sum.inr (Finset.univ.erase j)) Finset.univ :=
  facetFinset_nf2_completeSplitGraph (by decide) (by decide)

/-- Facets of `completeSplitGraph 3 2` at step `k = 3`: `{A}` (type `(3, 0)`). -/
theorem facetFinset_s32_step3 :
    facetFinset (nfOperator^[3] (edgeComplex (completeSplitGraph 3 2))) = typeClass 3 2 3 0 := by
  simpa using facetFinset_iterate_completeSplitGraph_eq_biUnion (n := 3) (m := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) {(3, 0)} (fun i j hi hj ↦ by
      simp only [Nat.sub_self, splitOrbitPred_iff, Finset.mem_singleton, Prod.mk.injEq]; omega)

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 2`: `{B}` (type `(0, 2)`). -/
theorem minCoverFinset_s32_step2 :
    minCoverFinset (nfOperator^[2] (edgeComplex (completeSplitGraph 3 2))) = typeClass 3 2 0 2 := by
  simpa using minCoverFinset_of_next_facet_types {(0, 2)} (by decide) (by
    change facetFinset (nfOperator^[3] (edgeComplex (completeSplitGraph 3 2))) = _
    rw [facetFinset_s32_step3]; simp)

/-- Facets of `completeSplitGraph 3 2` at step `k = 4`: `{V \ {x₁}, V \ {x₂}, V \ {x₃}}`
(type `(2, 2)`). -/
theorem facetFinset_s32_step4 :
    facetFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) = typeClass 3 2 2 2 := by
  simpa using facetFinset_iterate_completeSplitGraph_eq_biUnion (n := 3) (m := 2) (k := 4)
    (by decide) (by decide) (by decide) (by decide) {(2, 2)} (fun i j hi hj ↦ by
      simp only [show 4 - 3 = 1 from rfl, splitOrbitPred_iff, Finset.mem_singleton, Prod.mk.injEq]
      omega)

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 3`: `{{x₁}, {x₂}, {x₃}}`
(type `(1, 0)`). -/
theorem minCoverFinset_s32_step3 :
    minCoverFinset (nfOperator^[3] (edgeComplex (completeSplitGraph 3 2))) = typeClass 3 2 1 0 := by
  simpa using minCoverFinset_of_next_facet_types {(1, 0)} (by decide) (by
    change facetFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) = _
    rw [facetFinset_s32_step4]; simp)

/-- Facets of `completeSplitGraph 3 2` at step `k = 5`: types `(3, 1)` and `(1, 2)`. -/
theorem facetFinset_s32_step5 :
    facetFinset (nfOperator^[5] (edgeComplex (completeSplitGraph 3 2))) =
      ({(3, 1), (1, 2)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) :=
  facetFinset_iterate_completeSplitGraph_eq_biUnion (n := 3) (m := 2) (k := 5)
    (by decide) (by decide) (by decide) (by decide) {(3, 1), (1, 2)} (fun i j hi hj ↦ by
      simp only [show 5 - 3 = 2 from rfl, splitOrbitPred_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; omega)

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 4`: `{y₁}, {y₂}` (type `(0, 1)`)
and `{xᵢ, xᵢ'}` (type `(2, 0)`). -/
theorem minCoverFinset_s32_step4 :
    minCoverFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) =
      ({(0, 1), (2, 0)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) :=
  minCoverFinset_of_next_facet_types {(0, 1), (2, 0)} (by decide) (by
    change facetFinset (nfOperator^[5] (edgeComplex (completeSplitGraph 3 2))) = _
    rw [facetFinset_s32_step5]; ext F; simp)

/-- Counterexample witness showing that `{x₁, x₂, x₃, y₁}` and `{x₁, y₁, y₂}`
are covers of the fourth NF-iterate of `S_{3,2}` (`IsComplexCover`) that strictly contain the
minimal covers `{y₁}` and `{y₁}`/`{y₂}` respectively, so neither belongs to `minCoverFinset`. -/
theorem not_mem_minCoverFinset_s32_step4_prose_sets :
    ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∉
        minCoverFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) ∧
      ({Sum.inl 0, Sum.inr 0, Sum.inr 1} : Finset (Fin 3 ⊕ Fin 2)) ∉
        minCoverFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) ∧
      IsComplexCover (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2)))
        {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} ∧
      IsComplexCover (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2)))
        {Sum.inl 0, Sum.inr 0, Sum.inr 1} ∧
      ({Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∈
        minCoverFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) := by
  have hc4 := minCoverFinset_s32_step4
  have hcov_sub : ∀ {C D : Finset (Fin 3 ⊕ Fin 2)},
      IsComplexCover (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) C → C ⊆ D →
      IsComplexCover (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) D := by
    intro C D hC hCD
    rw [isComplexCover_iff'] at hC ⊢
    intro F hF
    obtain ⟨x, hx⟩ := hC F hF
    exact ⟨x, Finset.mem_inter.mpr ⟨hCD (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
  have hft_inr0 : faceType ({Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) = (0, 1) := by
    ext <;> dsimp
    · rw [faceType_fst_eq_card_filter]; decide
    · rw [faceType_snd_eq_card_filter]; decide
  have hs0 : ({Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∈
      minCoverFinset (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2))) := by
    rw [hc4]
    exact Finset.mem_biUnion.mpr ⟨(0, 1), by decide, mem_typeClass_iff.mpr hft_inr0⟩
  have hcov0 : IsComplexCover (nfOperator^[4] (edgeComplex (completeSplitGraph 3 2)))
      {Sum.inr 0} := (isMinComplexCover_iff.mp (mem_minCoverFinset_iff.mp hs0)).1
  have hsub1 : ({Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) ⊆
      {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} := by decide
  have hsub2 : ({Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)) ⊆ {Sum.inl 0, Sum.inr 0, Sum.inr 1} := by
    decide
  refine ⟨?_, ?_, hcov_sub hcov0 hsub1, hcov_sub hcov0 hsub2, hs0⟩
  · rw [hc4, Finset.mem_biUnion]
    rintro ⟨p, hp, hpt⟩
    have hcard := card_eq_faceType_add ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} :
      Finset (Fin 3 ⊕ Fin 2))
    rw [mem_typeClass_iff.mp hpt] at hcard
    have hc4' : ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} :
        Finset (Fin 3 ⊕ Fin 2)).card = 4 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  · rw [hc4, Finset.mem_biUnion]
    rintro ⟨p, hp, hpt⟩
    have hcard := card_eq_faceType_add ({Sum.inl 0, Sum.inr 0, Sum.inr 1} :
      Finset (Fin 3 ⊕ Fin 2))
    rw [mem_typeClass_iff.mp hpt] at hcard
    have hc3' : ({Sum.inl 0, Sum.inr 0, Sum.inr 1} : Finset (Fin 3 ⊕ Fin 2)).card = 3 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega

/-- Facets of `completeSplitGraph 3 2` at step `k = 6`: types `(0, 2)`, `(2, 1)`, and `(3, 0)`. -/
theorem facetFinset_s32_step6 :
    facetFinset (nfOperator^[6] (edgeComplex (completeSplitGraph 3 2))) =
      ({(0, 2), (2, 1), (3, 0)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) :=
  facetFinset_iterate_completeSplitGraph_eq_biUnion (n := 3) (m := 2) (k := 6)
    (by decide) (by decide) (by decide) (by decide) {(0, 2), (2, 1), (3, 0)} (fun i j hi hj ↦ by
      simp only [show 6 - 3 = 3 from rfl, splitOrbitPred_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; omega)

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 5`: `A` (type `(3, 0)`),
`B` (type `(0, 2)`), and `{xᵢ, yⱼ}` (type `(1, 1)`). -/
theorem minCoverFinset_s32_step5 :
    minCoverFinset (nfOperator^[5] (edgeComplex (completeSplitGraph 3 2))) =
      ({(3, 0), (1, 1), (0, 2)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) :=
  minCoverFinset_of_next_facet_types {(3, 0), (1, 1), (0, 2)} (by decide) (by
    change facetFinset (nfOperator^[6] (edgeComplex (completeSplitGraph 3 2))) = _
    rw [facetFinset_s32_step6]; ext F; simp)

/-- Facets of `completeSplitGraph 3 2` at step `k = 7`: exact return to the initial edge complex
`edgeComplex (completeSplitGraph 3 2)`. -/
theorem facetFinset_s32_step7 :
    facetFinset (nfOperator^[7] (edgeComplex (completeSplitGraph 3 2))) =
      facetFinset (edgeComplex (completeSplitGraph 3 2)) := by
  rw [iterate_nfOperator_add_two_completeSplitGraph (by decide) (by decide)]

/-- Minimal vertex covers of `completeSplitGraph 3 2` at step `k = 6`: types `(1, 2)` and
`(2, 1)`. -/
theorem minCoverFinset_s32_step6 :
    minCoverFinset (nfOperator^[6] (edgeComplex (completeSplitGraph 3 2))) =
      ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)).biUnion (fun p ↦ typeClass 3 2 p.1 p.2) :=
  minCoverFinset_of_next_facet_types {(1, 2), (2, 1)} (by decide) (by
    change facetFinset (nfOperator^[7] (edgeComplex (completeSplitGraph 3 2))) = _
    rw [facetFinset_s32_step7, facetFinset_s32_step0]; ext F; simp)

/-- The complete split graph `S_{3,2}` has NF-number `7`. -/
theorem nfNumber_completeSplitGraph_three_two :
    nfNumber (edgeComplex (completeSplitGraph 3 2)) = 7 :=
  nfNumber_completeSplitGraph (by decide) (by decide)

end ExampleS32

end Papers.arxiv_2605_30781

end
