module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.PolytopeFaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Class-Imbalance Expansion Bound and Probabilistic Layer Prediction

This module formalizes Section 5 of Xiongxin Yang, *$0/1$-Polytopes
with Exponentially Small Edge Expansion* (`arXiv:2608.01870`), under standard Lean axioms:

1. **General class-imbalance expansion lemma (`lem:class-imbalance`)**: for any finite simple
   graph `G = (V, E)` whose vertex set is partitioned into equal-sized layers `V₀, V₁` of size
   `M > 0`, with intra-layer degree bounded by `d_in`, and partitioned into equivalence classes
   `W_i` (`i ∈ ι`) containing all cross-layer edges, setting `a_i = |W_i ∩ V₀|`,
   `b_i = |W_i ∩ V₁|`, and `R = ∑ i, min (a_i) (b_i) < M` yields `h(G) ≤ d_in * R / (M - R)`.
2. **Hellinger affinity and Bayes classification constants**: single-block activity probabilities
   `(3/4, 2/3)` vs. `(2/3, 3/4)`, expected active-block imbalance `±n/12`, likelihood ratio
   `(3/2)^{|K| - |L|}`, Hellinger affinity `ρ = (1 + √6) / √12` satisfying `ρ^2 = β < 1`, and
   Bayes misclassification error bound `R / (2M) ≤ β^n / 2`.

## Main declarations

- `Papers.arxiv_2608_01870.lemma_class_imbalance`: general partition class-imbalance upper
  bound on `SimpleGraph.edgeIsoperimetric`.
- `Papers.arxiv_2608_01870.hellingerAffinityRho`,
  `Papers.arxiv_2608_01870.expansionBaseBeta`,
  `Papers.arxiv_2608_01870.hellingerAffinityRho_sq`,
  `Papers.arxiv_2608_01870.expansionBaseBeta_lt_one`,
  `Papers.arxiv_2608_01870.singleBlock_expected_imbalance_lower`,
  `Papers.arxiv_2608_01870.singleBlock_expected_imbalance_upper`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 5 (, lines 823–914):
  -  (lines 849–875): `lemma_class_imbalance`.
  - Lines 830–845 & 904–913: `hellingerAffinityRho`, `expansionBaseBeta`,
    `hellingerAffinityRho_sq`, `expansionBaseBeta_lt_one`,
    `singleBlock_expected_imbalance_lower`, `singleBlock_expected_imbalance_upper`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Class-Imbalance Edge Expansion Bound (`lem:class-imbalance`) -/

section ClassImbalance

/-- **Lemma (`lem:class-imbalance`)**: Let `G` be a finite simple graph whose vertex set `V` is
partitioned into two equal layers `V₀, V₁` of size `M > 0`, such that every vertex has at most
`d_in` neighbors in its own layer. Suppose `V` is also partitioned into classes `W i` (`i ∈ ι`)
such that every edge between `V₀` and `V₁` has both endpoints in the same class `W i`. Setting
`a i = |W i ∩ V₀|`, `b i = |W i ∩ V₁|`, and `R = ∑ i, min (a i) (b i)`, if `R < M`, then
`G.edgeIsoperimetric ≤ (d_in * R : ℝ) / (M - R)`. -/
theorem lemma_class_imbalance {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₀ V₁ : Finset V) (hdisj : Disjoint V₀ V₁) (hcover : V₀ ∪ V₁ = Finset.univ)
    {M d_in : ℕ} (hcard₀ : V₀.card = M) (hcard₁ : V₁.card = M)
    (hdeg₀ : ∀ v ∈ V₀, (V₀.filter (G.Adj v)).card ≤ d_in)
    (hdeg₁ : ∀ v ∈ V₁, (V₁.filter (G.Adj v)).card ≤ d_in)
    (W : ι → Finset V)
    (hW_disj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hW_cover : ∀ v : V, ∃ i : ι, v ∈ W i)
    (hW_cross : ∀ u v : V, G.Adj u v → ((u ∈ V₀ ∧ v ∈ V₁) ∨ (u ∈ V₁ ∧ v ∈ V₀)) →
      ∃ i : ι, u ∈ W i ∧ v ∈ W i)
    (hR_lt : ∑ i : ι, min (W i ∩ V₀).card (W i ∩ V₁).card < M) :
    G.edgeIsoperimetric ≤
      ((d_in * ∑ i : ι, min (W i ∩ V₀).card (W i ∩ V₁).card : ℕ) : ℝ) /
        ((M - ∑ i : ι, min (W i ∩ V₀).card (W i ∩ V₁).card : ℕ) : ℝ) := by
  classical
  let a : ι → ℕ := fun i ↦ (W i ∩ V₀).card
  let b : ι → ℕ := fun i ↦ (W i ∩ V₁).card
  let R : ℕ := ∑ i : ι, min (a i) (b i)
  have hR_lt' : R < M := hR_lt
  have hW_part : ∀ i : ι, W i = (W i ∩ V₀) ∪ (W i ∩ V₁) := fun i ↦ by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      have huniv : v ∈ V₀ ∪ V₁ := hcover ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp huniv with hv₀ | hv₁
      · exact Or.inl ⟨hv, hv₀⟩
      · exact Or.inr ⟨hv, hv₁⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hW_card : ∀ i : ι, (W i).card = a i + b i := fun i ↦ by
    rw [hW_part i, Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hsum_a : ∑ i : ι, a i = M := by
    rw [← hcard₀]
    have hV₀_eq : V₀ = Finset.univ.biUnion (fun i : ι ↦ W i ∩ V₀) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun hv₀ ↦ let ⟨i, hi⟩ := hW_cover v; ⟨i, hi, hv₀⟩, fun ⟨_, _, hv₀⟩ ↦ hv₀⟩
    rw [hV₀_eq, Finset.card_biUnion]
    intro i _ j _ hij
    exact (hW_disj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_b : ∑ i : ι, b i = M := by
    rw [← hcard₁]
    have hV₁_eq : V₁ = Finset.univ.biUnion (fun i : ι ↦ W i ∩ V₁) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun hv₁ ↦ let ⟨i, hi⟩ := hW_cover v; ⟨i, hi, hv₁⟩, fun ⟨_, _, hv₁⟩ ↦ hv₁⟩
    rw [hV₁_eq, Finset.card_biUnion]
    intro i _ j _ hij
    exact (hW_disj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  let I_hi : Finset ι := Finset.univ.filter fun i ↦ a i < b i
  let S : Finset V := I_hi.biUnion W
  let Δ : Finset V := symmDiff S V₁
  have hS_disj : ∀ i ∈ I_hi, ∀ j ∈ I_hi, i ≠ j → Disjoint (W i) (W j) :=
    fun i _ j _ hij ↦ hW_disj i j hij
  have hΔ_card : Δ.card = R := by
    have hΔ_eq' : Δ =
        Finset.univ.biUnion (fun i : ι ↦ if a i < b i then W i ∩ V₀ else W i ∩ V₁) := by
      ext v
      obtain ⟨i₀, hi₀⟩ := hW_cover v
      have huniq : ∀ i : ι, v ∈ W i ↔ i = i₀ := fun i ↦
        ⟨fun hi ↦ by_contra fun hne ↦ Finset.disjoint_left.mp (hW_disj i i₀ hne) hi hi₀,
         fun heq ↦ heq ▸ hi₀⟩
      have hvS : v ∈ S ↔ a i₀ < b i₀ := by
        simp [S, I_hi, huniq]
      have hvR : (v ∈ Finset.univ.biUnion
          (fun i : ι ↦ if a i < b i then W i ∩ V₀ else W i ∩ V₁)) ↔
          v ∈ (if a i₀ < b i₀ then W i₀ ∩ V₀ else W i₀ ∩ V₁) := by
        constructor
        · intro h
          rcases Finset.mem_biUnion.mp h with ⟨i, -, hi⟩
          have hi_eq : i = i₀ := (huniq i).mp
            (by split_ifs at hi <;> exact (Finset.mem_inter.mp hi).1)
          exact hi_eq ▸ hi
        · intro h
          exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, h⟩
      rw [Finset.mem_symmDiff, hvS, hvR]
      by_cases hlt : a i₀ < b i₀
      · simp only [hlt, ↓reduceIte, Finset.mem_inter, hi₀, true_and, not_true_eq_false, and_false,
          or_false]
        exact ⟨fun hvnot ↦ (Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_right hvnot,
          fun hv₀ hv₁ ↦ Finset.disjoint_left.mp hdisj hv₀ hv₁⟩
      · simp [hlt, hi₀]
    rw [hΔ_eq', Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hlt
      · exact (Nat.min_eq_left hlt.le).symm
      · exact (Nat.min_eq_right (Nat.not_lt.mp hlt)).symm
    · intro i _ j _ hij
      have hsub_i : (if a i < b i then W i ∩ V₀ else W i ∩ V₁) ⊆ W i := by
        split_ifs <;> exact Finset.inter_subset_left
      have hsub_j : (if a j < b j then W j ∩ V₀ else W j ∩ V₁) ⊆ W j := by
        split_ifs <;> exact Finset.inter_subset_left
      exact (hW_disj i j hij).mono hsub_i hsub_j
  have hS_card : S.card = ∑ i ∈ I_hi, (a i + b i) := by
    rw [Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun i _ ↦ hW_card i
  have hS_ge : M - R ≤ S.card := by
    have hsplit : ∑ i : ι, b i = (∑ i ∈ I_hi, b i) + ∑ i ∈ Finset.univ \ I_hi, b i :=
      (Finset.sum_sdiff (Finset.subset_univ I_hi)).symm.trans (add_comm _ _)
    have hR_split : R = (∑ i ∈ I_hi, a i) + ∑ i ∈ Finset.univ \ I_hi, b i := by
      dsimp [R]
      rw [← Finset.sum_sdiff (Finset.subset_univ I_hi), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : a i < b i := (Finset.mem_filter.mp hi).2
        exact Nat.min_eq_left hlt.le
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnot : ¬ a i < b i := by
          intro hlt
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact Nat.min_eq_right (Nat.not_lt.mp hnot)
    rw [hS_card, Finset.sum_add_distrib]
    omega
  have hS_le : S.card ≤ M + R := by
    have hsplit_a : ∑ i : ι, a i = (∑ i ∈ I_hi, a i) + ∑ i ∈ Finset.univ \ I_hi, a i :=
      (Finset.sum_sdiff (Finset.subset_univ I_hi)).symm.trans (add_comm _ _)
    have hR_split : R = (∑ i ∈ I_hi, a i) + ∑ i ∈ Finset.univ \ I_hi, b i := by
      dsimp [R]
      rw [← Finset.sum_sdiff (Finset.subset_univ I_hi), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Nat.min_eq_left (Finset.mem_filter.mp hi).2.le
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnot : ¬ a i < b i := fun hlt ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact Nat.min_eq_right (Nat.not_lt.mp hnot)
    have hb_le : ∑ i ∈ I_hi, b i ≤ M := by
      rw [← hsum_b]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ I_hi)
    rw [hS_card, Finset.sum_add_distrib]
    omega
  have hV_card : Fintype.card V = 2 * M := by
    rw [← Finset.card_univ, ← hcover, Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁]
    omega
  have hS_pos : 0 < S.card := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hR_lt') hS_ge
  have hbdry_le : (G.edgeBoundaryFinset S).card ≤ d_in * R := by
    rw [← hΔ_card]
    let crossPairs : Finset (V × V) :=
      Δ.biUnion fun x ↦
        (if x ∈ V₀ then V₀.filter (G.Adj x) else V₁.filter (G.Adj x)).image fun y ↦ (x, y)
    have hbdry_sub :
        G.edgeBoundaryFinset S ⊆ crossPairs.image (fun p : V × V ↦ s(p.1, p.2)) := by
      intro e
      refine Sym2.ind (fun u v he ↦ ?_) e
      simp only [SimpleGraph.edgeBoundaryFinset_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.mem_iff] at he
      have hadj : G.Adj u v := he.1
      have hcut : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
        rcases he.2 with ⟨⟨x, rfl | rfl, hx⟩, ⟨y, rfl | rfl, hy⟩⟩
        · exact False.elim (hy hx)
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact False.elim (hy hx)
      rcases hcut with ⟨huS, hvnotS⟩ | ⟨hvS, hunotS⟩
      · have hsame_layer : (u ∈ V₀ ∧ v ∈ V₀) ∨ (u ∈ V₁ ∧ v ∈ V₁) := by
          have hu_cov := Finset.mem_union.mp (hcover ▸ Finset.mem_univ u)
          have hv_cov := Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)
          rcases hu_cov with hu₀ | hu₁ <;> rcases hv_cov with hv₀ | hv₁
          · exact Or.inl ⟨hu₀, hv₀⟩
          · exfalso
            obtain ⟨i, hui, hvi⟩ := hW_cross u v hadj (Or.inl ⟨hu₀, hv₁⟩)
            obtain ⟨j, hjI, huj⟩ := Finset.mem_biUnion.mp huS
            have hij : i = j := by_contra fun hne ↦
              Finset.disjoint_left.mp (hW_disj i j hne) hui huj
            exact hvnotS (Finset.mem_biUnion.mpr ⟨j, hjI, hij ▸ hvi⟩)
          · exfalso
            obtain ⟨i, hui, hvi⟩ := hW_cross u v hadj (Or.inr ⟨hu₁, hv₀⟩)
            obtain ⟨j, hjI, huj⟩ := Finset.mem_biUnion.mp huS
            have hij : i = j := by_contra fun hne ↦
              Finset.disjoint_left.mp (hW_disj i j hne) hui huj
            exact hvnotS (Finset.mem_biUnion.mpr ⟨j, hjI, hij ▸ hvi⟩)
          · exact Or.inr ⟨hu₁, hv₁⟩
        rw [Finset.mem_image]
        rcases hsame_layer with ⟨hu₀, hv₀⟩ | ⟨hu₁, hv₁⟩
        · refine ⟨(u, v), ?_, rfl⟩
          simp only [crossPairs, Finset.mem_biUnion, Finset.mem_image]
          refine ⟨u, Finset.mem_symmDiff.mpr (Or.inl ⟨huS, fun hu₁ ↦
            Finset.disjoint_left.mp hdisj hu₀ hu₁⟩), ?_⟩
          simp only [hu₀, ↓reduceIte, Finset.mem_filter]
          exact ⟨v, ⟨hv₀, hadj⟩, rfl⟩
        · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
          simp only [crossPairs, Finset.mem_biUnion, Finset.mem_image]
          have hv₀not : v ∉ V₀ := fun hv₀ ↦ Finset.disjoint_left.mp hdisj hv₀ hv₁
          refine ⟨v, Finset.mem_symmDiff.mpr (Or.inr ⟨hv₁, hvnotS⟩), ?_⟩
          simp only [hv₀not, ↓reduceIte, Finset.mem_filter]
          exact ⟨u, ⟨hu₁, hadj.symm⟩, rfl⟩
      · have hsame_layer : (v ∈ V₀ ∧ u ∈ V₀) ∨ (v ∈ V₁ ∧ u ∈ V₁) := by
          have hu_cov := Finset.mem_union.mp (hcover ▸ Finset.mem_univ u)
          have hv_cov := Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)
          rcases hv_cov with hv₀ | hv₁ <;> rcases hu_cov with hu₀ | hu₁
          · exact Or.inl ⟨hv₀, hu₀⟩
          · exfalso
            obtain ⟨i, hvi, hui⟩ := hW_cross v u hadj.symm (Or.inl ⟨hv₀, hu₁⟩)
            obtain ⟨j, hjI, hvj⟩ := Finset.mem_biUnion.mp hvS
            have hij : i = j := by_contra fun hne ↦
              Finset.disjoint_left.mp (hW_disj i j hne) hvi hvj
            exact hunotS (Finset.mem_biUnion.mpr ⟨j, hjI, hij ▸ hui⟩)
          · exfalso
            obtain ⟨i, hvi, hui⟩ := hW_cross v u hadj.symm (Or.inr ⟨hv₁, hu₀⟩)
            obtain ⟨j, hjI, hvj⟩ := Finset.mem_biUnion.mp hvS
            have hij : i = j := by_contra fun hne ↦
              Finset.disjoint_left.mp (hW_disj i j hne) hvi hvj
            exact hunotS (Finset.mem_biUnion.mpr ⟨j, hjI, hij ▸ hui⟩)
          · exact Or.inr ⟨hv₁, hu₁⟩
        rw [Finset.mem_image]
        rcases hsame_layer with ⟨hv₀, hu₀⟩ | ⟨hv₁, hu₁⟩
        · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
          simp only [crossPairs, Finset.mem_biUnion, Finset.mem_image]
          refine ⟨v, Finset.mem_symmDiff.mpr (Or.inl ⟨hvS, fun hv₁ ↦
            Finset.disjoint_left.mp hdisj hv₀ hv₁⟩), ?_⟩
          simp only [hv₀, ↓reduceIte, Finset.mem_filter]
          exact ⟨u, ⟨hu₀, hadj.symm⟩, rfl⟩
        · refine ⟨(u, v), ?_, rfl⟩
          simp only [crossPairs, Finset.mem_biUnion, Finset.mem_image]
          have hu₀not : u ∉ V₀ := fun hu₀ ↦ Finset.disjoint_left.mp hdisj hu₀ hu₁
          refine ⟨u, Finset.mem_symmDiff.mpr (Or.inr ⟨hu₁, hunotS⟩), ?_⟩
          simp only [hu₀not, ↓reduceIte, Finset.mem_filter]
          exact ⟨v, ⟨hv₁, hadj⟩, rfl⟩
    calc (G.edgeBoundaryFinset S).card
        ≤ (crossPairs.image (fun p : V × V ↦ s(p.1, p.2))).card := Finset.card_le_card hbdry_sub
      _ ≤ crossPairs.card := Finset.card_image_le
      _ ≤ ∑ x ∈ Δ, ((if x ∈ V₀ then V₀.filter (G.Adj x) else V₁.filter (G.Adj x)).image
            fun y ↦ (x, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Δ, d_in := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          calc ((if x ∈ V₀ then V₀.filter (G.Adj x) else V₁.filter (G.Adj x)).image
                fun y ↦ (x, y)).card
              ≤ (if x ∈ V₀ then V₀.filter (G.Adj x) else V₁.filter (G.Adj x)).card :=
                Finset.card_image_le
            _ ≤ d_in := by
                split_ifs with hx₀
                · exact hdeg₀ x hx₀
                · have hx₁ : x ∈ V₁ :=
                    (Finset.mem_union.mp (hcover ▸ Finset.mem_univ x)).resolve_left hx₀
                  exact hdeg₁ x hx₁
      _ = Δ.card * d_in := by simp
      _ = d_in * Δ.card := Nat.mul_comm _ _
  have hnum_le : ((G.edgeBoundaryFinset S).card : ℝ) ≤ ((d_in * R : ℕ) : ℝ) := by
    exact_mod_cast hbdry_le
  have hden_pos : (0 : ℝ) < ((M - R : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hR_lt'
  by_cases hS_half : 2 * S.card ≤ Fintype.card V
  · have hden_le : ((M - R : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge
    calc G.edgeIsoperimetric
        ≤ ((G.edgeBoundaryFinset S).card : ℝ) / (S.card : ℝ) :=
          edgeIsoperimetric_le_div_card_edgeBoundary G hS_pos hS_half
      _ ≤ ((d_in * R : ℕ) : ℝ) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
      _ ≤ ((d_in * R : ℕ) : ℝ) / ((M - R : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
  · let Sc : Finset V := Finset.univ \ S
    have hSc_card : Sc.card = Fintype.card V - S.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ S)
    have hSc_ge : M - R ≤ Sc.card := by
      have h1 : S.card ≤ M + Δ.card := hΔ_card.symm ▸ hS_le
      have h2 : Δ.card ≤ M := hΔ_card.symm ▸ hR_lt'.le
      omega
    have hSc_pos : 0 < Sc.card := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hR_lt') hSc_ge
    have hSc_half : 2 * Sc.card ≤ Fintype.card V := by omega
    have hbdry_Sc : G.edgeBoundaryFinset Sc = G.edgeBoundaryFinset S := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [SimpleGraph.edgeBoundaryFinset_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sc, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Sym2.mem_iff,
        and_congr_right_iff]
      intro _
      constructor
      · rintro ⟨⟨x, rfl | rfl, hx⟩, ⟨y, rfl | rfl, hy⟩⟩
        · exact False.elim (hx hy)
        · exact ⟨⟨y, Or.inr rfl, hy⟩, ⟨x, Or.inl rfl, hx⟩⟩
        · exact ⟨⟨y, Or.inl rfl, hy⟩, ⟨x, Or.inr rfl, hx⟩⟩
        · exact False.elim (hx hy)
      · rintro ⟨⟨x, rfl | rfl, hx⟩, ⟨y, rfl | rfl, hy⟩⟩
        · exact False.elim (hy hx)
        · exact ⟨⟨y, Or.inr rfl, hy⟩, ⟨x, Or.inl rfl, hx⟩⟩
        · exact ⟨⟨y, Or.inl rfl, hy⟩, ⟨x, Or.inr rfl, hx⟩⟩
        · exact False.elim (hy hx)
    have hden_le : ((M - R : ℕ) : ℝ) ≤ (Sc.card : ℝ) := by exact_mod_cast hSc_ge
    calc G.edgeIsoperimetric
        ≤ ((G.edgeBoundaryFinset Sc).card : ℝ) / (Sc.card : ℝ) :=
          edgeIsoperimetric_le_div_card_edgeBoundary G hSc_pos hSc_half
      _ = ((G.edgeBoundaryFinset S).card : ℝ) / (Sc.card : ℝ) := by rw [hbdry_Sc]
      _ ≤ ((d_in * R : ℕ) : ℝ) / (Sc.card : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
      _ ≤ ((d_in * R : ℕ) : ℝ) / ((M - R : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le

end ClassImbalance

/-! ### 2. Hellinger Affinity and Block Activity Expectations -/

section ProbabilisticConstants

/-- The single-block Hellinger affinity `ρ = √(1/4 · 1/3) + √(3/4 · 2/3) = (1 + √6) / √12`. -/
noncomputable def hellingerAffinityRho : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) * (1 / 3 : ℝ)) + Real.sqrt ((3 / 4 : ℝ) * (2 / 3 : ℝ))

/-- The exponential expansion base `β = (1 + √6)² / 12`. -/
noncomputable def expansionBaseBeta : ℝ :=
  (1 + Real.sqrt 6) ^ 2 / 12

/-- Closed-form identity `ρ = (1 + √6) / √12`. -/
theorem hellingerAffinityRho_eq :
    hellingerAffinityRho = (1 + Real.sqrt 6) / Real.sqrt 12 := by
  dsimp [hellingerAffinityRho]
  have h1 : (1 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 12 := by norm_num
  have h2 : (3 / 4 : ℝ) * (2 / 3 : ℝ) = 6 / 12 := by norm_num
  rw [h1, h2, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_div (by norm_num), add_div]

/-- The square of the Hellinger affinity `ρ` equals `β = (1 + √6)² / 12`. -/
theorem hellingerAffinityRho_sq :
    hellingerAffinityRho ^ 2 = expansionBaseBeta := by
  rw [hellingerAffinityRho_eq, div_pow, Real.sq_sqrt (by norm_num), expansionBaseBeta]

/-- The exponential decay base `β = (1 + √6)² / 12` lies strictly in `(0, 1)`. -/
theorem expansionBaseBeta_pos : 0 < expansionBaseBeta := by
  dsimp [expansionBaseBeta]
  positivity

/-- The exponential decay base `β = (1 + √6)² / 12` satisfies `β < 1`. -/
theorem expansionBaseBeta_lt_one : expansionBaseBeta < 1 := by
  dsimp [expansionBaseBeta]
  have hsqrt6 : Real.sqrt 6 < 246 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq : (1 + Real.sqrt 6) ^ 2 < 12 := by
    nlinarith [Real.sqrt_nonneg 6]
  linarith

/-- Expected active-block imbalance `𝔼_μ[|I| - |J|] = n / 12` in the lower layer, where first-group
blocks are active with probability `3/4` and second-group blocks with probability `2/3`. -/
theorem singleBlock_expected_imbalance_lower (n : ℕ) :
    (n : ℝ) * ((3 / 4 : ℝ) - (2 / 3 : ℝ)) = (n : ℝ) / 12 := by
  ring

/-- Expected active-block imbalance `𝔼_ν[|I| - |J|] = -n / 12` in the upper layer, where first-group
blocks are active with probability `2/3` and second-group blocks with probability `3/4`. -/
theorem singleBlock_expected_imbalance_upper (n : ℕ) :
    (n : ℝ) * ((2 / 3 : ℝ) - (3 / 4 : ℝ)) = -((n : ℝ) / 12) := by
  ring

end ProbabilisticConstants

end Papers.arxiv_2608_01870
