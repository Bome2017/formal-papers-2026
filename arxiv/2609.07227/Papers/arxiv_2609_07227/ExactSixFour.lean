module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu and Yisheng Song,
"New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks",
arXiv:2609.07227 (v1, 2026-09-07), https://arxiv.org/abs/2609.07227.
Original paper copyright (c) 2026 Hanxin Liu and Yisheng Song, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2609_07227.K4tBound

/-!
# Exact Limited Augmented Zarankiewicz Value $z_L(6, 4) = 14$

This module formalizes the exact small-parameter evaluation $z_L(6, 4) = 14$ recalled in
Section 1 of Hanxin Liu and Yisheng Song, *New Bounds for Limited Zarankiewicz Numbers from
$K_{5t}$ Blocks* (`arXiv:2609.07227v1`, Section 1, line 134) in Lean with standard Lean axioms:

1. **Lower bound**: `Papers.arxiv_2609_07227.le_limitedZarankiewicz_six_four` specializes the
   $t = 1$ case of the $K_{4t}$ block construction to obtain `14 ≤ limitedZarankiewicz 6 4`.
2. **Upper bound and exact evaluation**: using extremal uniqueness of $I(K_4)$ and a missing-column
   pigeonhole argument showing that no admissible $2$-edge set on `CompleteEdge (Fin 4) × Fin 4` can
   contain `3` edges, we establish `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four_le`,
   `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four`,
   `Papers.arxiv_2609_07227.limitedZarankiewicz_four_six`, and
   `Papers.arxiv_2609_07227.fourteen_le_maxBiquadraticSosRank_six_four`.

## Main declarations

- `Papers.arxiv_2609_07227.le_limitedZarankiewicz_six_four`
- `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four_le`
- `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four`
- `Papers.arxiv_2609_07227.limitedZarankiewicz_four_six`
- `Papers.arxiv_2609_07227.fourteen_le_maxBiquadraticSosRank_six_four`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`
):

- Section 1 (line 134): `le_limitedZarankiewicz_six_four`, `limitedZarankiewicz_six_four_le`,
  `limitedZarankiewicz_six_four`, `limitedZarankiewicz_four_six`,
  `fourteen_le_maxBiquadraticSosRank_six_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07227

open Finset SimpleGraph

section ExactSixFour

/-- Lower bound `14 ≤ limitedZarankiewicz 6 4`, realized by `t = 1` of the $K_{4t}$ construction. -/
theorem le_limitedZarankiewicz_six_four : 14 ≤ limitedZarankiewicz 6 4 := by
  have h := twenty_mul_sq_sub_six_mul_le_limitedZarankiewicz_k4t (t := 1) le_rfl
  have h6 : (4 * 1).choose 2 = 6 := by decide
  rw [h6] at h
  norm_num at h
  exact h

private lemma fin4_common_endpoint_of_not_opp_in_edges1
    {r₁ r₂ : CompleteEdge (Fin 4)} {c₁ c₂ : Fin 4}
    (hc1 : c₁ ∉ r₁.1) (hc2 : c₂ ∉ r₂.1)
    (hnopp : ¬ (r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ c₂ ∈ r₁.1 ∧ c₁ ∈ r₂.1)) :
    ∃ u : Fin 4, u ∈ r₁.1 ∧ u ∈ r₂.1 ∧ u ≠ c₁ ∧ u ≠ c₂ := by
  by_cases hrr : r₁ = r₂
  · subst hrr
    obtain ⟨⟨u, _⟩, hrep⟩ := Quot.exists_rep r₁.1
    have hu : u ∈ r₁.1 := hrep ▸ Sym2.mem_mk_left _ _
    exact ⟨u, hu, hu, fun h ↦ hc1 (h ▸ hu), fun h ↦ hc2 (h ▸ hu)⟩
  · by_contra hno
    push Not at hno
    have hdisj : Disjoint r₁.1.toFinset r₂.1.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Sym2.mem_toFinset] at hu1 hu2
      exact (fun h : u = c₂ ↦ hc2 (h ▸ hu2)) (hno u hu1 hu2 fun h : u = c₁ ↦ hc1 (h ▸ hu1))
    have huniv : r₁.1.toFinset ∪ r₂.1.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj,
        Sym2.card_toFinset_of_not_isDiag r₁.1 r₁.2,
        Sym2.card_toFinset_of_not_isDiag r₂.1 r₂.2, Fintype.card_fin]
    have hc1_mem : c₁ ∈ r₂.1 := by
      rcases Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ c₁) with h1 | h2
      · exact absurd (Sym2.mem_toFinset.mp h1) hc1
      · exact Sym2.mem_toFinset.mp h2
    have hc2_mem : c₂ ∈ r₁.1 := by
      rcases Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ c₂) with h1 | h2
      · exact Sym2.mem_toFinset.mp h1
      · exact absurd (Sym2.mem_toFinset.mp h2) hc2
    exact hnopp ⟨hrr, fun h ↦ hc1 (h ▸ hc2_mem), hc2_mem, hc1_mem⟩

private lemma fin4_toFinset_eq_sdiff_pair {r : CompleteEdge (Fin 4)} {a b : Fin 4}
    (hab : a ≠ b) (ha : a ∉ r.1) (hb : b ∉ r.1) :
    r.1.toFinset = (Finset.univ : Finset (Fin 4)) \ {a, b} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Sym2.mem_toFinset] at hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ ha (h ▸ hx), fun h ↦ hb (h ▸ hx)⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab, Sym2.card_toFinset_of_not_isDiag r.1 r.2]

private lemma fin4_eq_of_disjoint_pair {r₁ r₂ : CompleteEdge (Fin 4)} {a b : Fin 4}
    (hab : a ≠ b) (ha1 : a ∉ r₁.1) (hb1 : b ∉ r₁.1) (ha2 : a ∉ r₂.1) (hb2 : b ∉ r₂.1) :
    r₁ = r₂ := by
  have htf := (fin4_toFinset_eq_sdiff_pair hab ha1 hb1).trans
    (fin4_toFinset_eq_sdiff_pair hab ha2 hb2).symm
  have hm : ∀ x : Fin 4, x ∈ r₁.1 ↔ x ∈ r₂.1 := fun x ↦ by
    rw [← Sym2.mem_toFinset, htf, Sym2.mem_toFinset]
  obtain ⟨⟨u₁, v₁⟩, hrep₁⟩ := Quot.exists_rep r₁.1
  have hne₁ : u₁ ≠ v₁ := fun h ↦ r₁.2 (hrep₁ ▸ Sym2.mk_isDiag_iff.mpr h)
  exact Subtype.ext (Sym2.eq_of_ne_mem hne₁
    (hrep₁ ▸ Sym2.mem_mk_left _ _) (hrep₁ ▸ Sym2.mem_mk_right _ _)
    ((hm u₁).mp (hrep₁ ▸ Sym2.mem_mk_left _ _)) ((hm v₁).mp (hrep₁ ▸ Sym2.mem_mk_right _ _)))

private lemma fin4_card_filter_not_mem_eq_three (d : Fin 4) :
    #(Finset.univ.filter fun s : CompleteEdge (Fin 4) ↦ d ∉ s.1) = 3 := by
  fin_cases d <;> decide

private def fin4RowHalves (E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4)))
    (r : CompleteEdge (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun v : Fin 4 ↦ ∃ e ∈ E₂, (r, v) ∈ e.1

private lemma fin4_edge_common_of_admissible
    {E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))}
    (hS : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsSimple)
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond2)
    {e : TwoEdge (CompleteEdge (Fin 4)) (Fin 4)} (he : e ∈ E₂)
    {r₁ r₂ : CompleteEdge (Fin 4)} {c₁ c₂ : Fin 4} (heq : e.1 = s((r₁, c₁), (r₂, c₂))) :
    ∃ u : Fin 4, u ∈ r₁.1 ∧ u ∈ r₂.1 ∧ u ≠ c₁ ∧ u ≠ c₂ := by
  have hS1 := ((AugmentedBipartiteGraph.isSimple_iff).mp hS).1
  have hc1 : c₁ ∉ r₁.1 := fun hm ↦
    hS1 e he (r₁, c₁) (heq ▸ Sym2.mem_mk_left _ _) (mem_completeIncidenceEdges1.mpr hm)
  have hc2 : c₂ ∉ r₂.1 := fun hm ↦
    hS1 e he (r₂, c₂) (heq ▸ Sym2.mem_mk_right _ _) (mem_completeIncidenceEdges1.mpr hm)
  refine fin4_common_endpoint_of_not_opp_in_edges1 hc1 hc2 ?_
  rintro ⟨hrr, hcc, hc2_in, hc1_in⟩
  exact hC2 ⟨e, he, r₁, r₂, c₁, c₂, heq, hrr, hcc,
    (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hc2_in),
    (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hc1_in)⟩

private lemma fin4_card_rowHalves_eq_one
    {E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))} (hcard : #E₂ = 3)
    (hS : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsSimple)
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond2)
    (hC3 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond3)
    (r : CompleteEdge (Fin 4)) : #(fin4RowHalves E₂ r) = 1 := by
  let S := CompleteEdge (Fin 4)
  let G := AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂
  have hS_pair := (AugmentedBipartiteGraph.isSimple_iff (G := G)).mp hS
  let H : Finset (S × Fin 4) := E₂.biUnion fun e ↦ e.1.toFinset
  have hmem_H : ∀ c : S × Fin 4, c ∈ H ↔ ∃ e ∈ E₂, c ∈ e.1 := fun c ↦ by
    simp [H, Sym2.mem_toFinset]
  have hH_not_mem : ∀ r' : S, ∀ v ∈ fin4RowHalves E₂ r', v ∉ r'.1 := by
    intro r' v hv hm
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hce⟩
    exact hS_pair.1 e he (r', v) hce (mem_completeIncidenceEdges1.mpr hm)
  have hle_two : ∀ k : S, #(fin4RowHalves E₂ k) ≤ 2 := by
    intro k
    have hsub : fin4RowHalves E₂ k ⊆ (Finset.univ : Finset (Fin 4)) \ k.1.toFinset :=
      fun v hv ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
        fun hm ↦ hH_not_mem k v hv (Sym2.mem_toFinset.mp hm)⟩
    calc
      #(fin4RowHalves E₂ k) ≤ #((Finset.univ : Finset (Fin 4)) \ k.1.toFinset) :=
        Finset.card_le_card hsub
      _ = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Sym2.card_toFinset_of_not_isDiag k.1 k.2]
  have hle_one : ∀ k : S, #(fin4RowHalves E₂ k) ≤ 1 := by
    intro k
    by_contra hk2
    have hk_eq : #(fin4RowHalves E₂ k) = 2 := by have := hle_two k; omega
    have hdisj_k : Disjoint k.1.toFinset (fin4RowHalves E₂ k) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hH_not_mem k v hv2 (Sym2.mem_toFinset.mp hv1)
    have hunion_k : k.1.toFinset ∪ fin4RowHalves E₂ k = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj_k,
        Sym2.card_toFinset_of_not_isDiag k.1 k.2, hk_eq, Fintype.card_fin]
    have hk_full : ∀ v : Fin 4, G.IsOccupied (k, v) := by
      intro v
      rw [AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
      rcases Finset.mem_union.mp (hunion_k.symm ▸ Finset.mem_univ v) with h1 | h2
      · exact Or.inl (Sym2.mem_toFinset.mp h1)
      · exact Or.inr (Finset.mem_filter.mp h2).2
    have hex_avoid : ∃ e ∈ E₂, ∀ c ∈ e.1, c.1 ≠ k := by
      by_contra hall
      push Not at hall
      choose f hf_mem hf_row using hall
      let g : ↥E₂ → ↥(fin4RowHalves E₂ k) := fun e ↦ ⟨(f e.1 e.2).2, by
        have hfe : f e.1 e.2 = (k, (f e.1 e.2).2) := Prod.ext (hf_row e.1 e.2) rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, e.2, hfe ▸ hf_mem e.1 e.2⟩⟩
      have hg_inj : Function.Injective g := by
        intro e₁ e₂ h
        by_contra hne
        have hcell_eq : f e₁.1 e₁.2 = f e₂.1 e₂.2 :=
          Prod.ext ((hf_row e₁.1 e₁.2).trans (hf_row e₂.1 e₂.2).symm) (congrArg Subtype.val h)
        exact hS_pair.2 e₁.1 e₁.2 e₂.1 e₂.2 (fun he ↦ hne (Subtype.ext he))
          (f e₁.1 e₁.2) (hf_mem e₁.1 e₁.2) (hcell_eq ▸ hf_mem e₂.1 e₂.2)
      have hle := Fintype.card_le_of_injective g hg_inj
      rw [Fintype.card_coe, Fintype.card_coe, hcard, hk_eq] at hle
      omega
    obtain ⟨e, he, havoid⟩ := hex_avoid
    obtain ⟨⟨r₁, c₁⟩, ⟨r₂, c₂⟩, hne_c, rfl⟩ := TwoEdge.exists_mkOfNe e
    obtain ⟨u, hu1, hu2, huc1, huc2⟩ := fin4_edge_common_of_admissible hS hC2 he rfl
    exact hC3 ((G.hasCond3_iff).mpr ⟨TwoEdge.mkOfNe hne_c, he, r₁, r₂, k, c₁, c₂, u, rfl,
      (havoid (r₁, c₁) (Sym2.mem_mk_left _ _)).symm,
      (havoid (r₂, c₂) (Sym2.mem_mk_right _ _)).symm,
      huc1, huc2, hk_full u, hk_full c₁, hk_full c₂,
      (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hu1),
      (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hu2)⟩)
  have hH_disj : (E₂ : Set (TwoEdge S (Fin 4))).PairwiseDisjoint (fun e ↦ e.1.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.1.toFinset e₂.1.toFinset
    exact Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
      hS_pair.2 e₁ he₁ e₂ he₂ hne c (Sym2.mem_toFinset.mp hc₁) (Sym2.mem_toFinset.mp hc₂)
  have hH_card : #H = 6 := by
    rw [Finset.card_biUnion hH_disj,
      Finset.sum_congr rfl fun e _ ↦ Sym2.card_toFinset_of_not_isDiag e.1 e.2,
      Finset.sum_const, hcard, smul_eq_mul]
  have hsum : ∑ k : S, #(fin4RowHalves E₂ k) = ∑ _k : S, 1 := by
    have hH_eq : H = Finset.univ.filter (fun c : S × Fin 4 ↦ ∃ e ∈ E₂, c ∈ e.1) := by
      ext c; simp [hmem_H]
    have hsum6 : ∑ k : S, #(fin4RowHalves E₂ k) = #H := by
      rw [hH_eq, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fin4RowHalves, Finset.card_filter]
    have hcardS : Fintype.card S = 6 := (card_completeEdge (Fin 4)).trans (by decide)
    rw [hsum6, hH_card, Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul, mul_one]
  exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle_one k).mp hsum r (Finset.mem_univ r)

private lemma fin4_exists_missing_col
    {E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))} (hcard : #E₂ = 3)
    (hS : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsSimple)
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond2)
    (hC3 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond3) :
    ∃ m : CompleteEdge (Fin 4) → Fin 4, ∀ (r : CompleteEdge (Fin 4)) (v : Fin 4),
      (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsOccupied (r, v) ↔ v ≠ m r := by
  have hS1 := ((AugmentedBipartiteGraph.isSimple_iff).mp hS).1
  have hex : ∀ r : CompleteEdge (Fin 4), ∃ m : Fin 4, ∀ v : Fin 4,
      (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsOccupied (r, v) ↔ v ≠ m := by
    intro r
    have hdisj : Disjoint r.1.toFinset (fin4RowHalves E₂ r) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        rcases (Finset.mem_filter.mp hv2).2 with ⟨e, he, hce⟩
        exact hS1 e he (r, v) hce (mem_completeIncidenceEdges1.mpr (Sym2.mem_toFinset.mp hv1))
    let O := r.1.toFinset ∪ fin4RowHalves E₂ r
    have hO_card : #O = 3 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Sym2.card_toFinset_of_not_isDiag r.1 r.2, fin4_card_rowHalves_eq_one hcard hS hC2 hC3 r]
    have hcomp : #((Finset.univ : Finset (Fin 4)) \ O) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ O), Finset.card_univ, Fintype.card_fin,
        hO_card]
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcomp
    refine ⟨m, fun v ↦ ?_⟩
    have hvO : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsOccupied (r, v) ↔
        v ∈ O := by
      rw [AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence, Finset.mem_union,
        Sym2.mem_toFinset, fin4RowHalves, Finset.mem_filter]
      simp
    rw [hvO]
    exact ⟨fun hv hvm ↦ by
        subst hvm
        have hm_in : v ∈ (Finset.univ : Finset (Fin 4)) \ O := by
          rw [hm]; exact Finset.mem_singleton_self v
        exact (Finset.mem_sdiff.mp hm_in).2 hv,
      fun hne ↦ by
        by_contra hv_not
        have hv_in : v ∈ (Finset.univ : Finset (Fin 4)) \ O :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
        rw [hm, Finset.mem_singleton] at hv_in
        exact hne hv_in⟩
  choose m hm using hex
  exact ⟨m, hm⟩

private lemma fin4_edge_rows_ne_of_rowHalves_one
    {E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))}
    (hrow1 : ∀ r : CompleteEdge (Fin 4), #(fin4RowHalves E₂ r) = 1)
    {e : TwoEdge (CompleteEdge (Fin 4)) (Fin 4)} (he : e ∈ E₂)
    {r₁ r₂ : CompleteEdge (Fin 4)} {c₁ c₂ : Fin 4} (heq : e.1 = s((r₁, c₁), (r₂, c₂))) :
    r₁ ≠ r₂ := by
  intro hrr
  subst hrr
  have hne_c : c₁ ≠ c₂ := fun h ↦ e.2 (heq ▸ Sym2.mk_isDiag_iff.mpr (Prod.ext rfl h))
  have hc1 : c₁ ∈ fin4RowHalves E₂ r₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, heq ▸ Sym2.mem_mk_left _ _⟩
  have hc2 : c₂ ∈ fin4RowHalves E₂ r₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, heq ▸ Sym2.mem_mk_right _ _⟩
  have hle : 2 ≤ #(fin4RowHalves E₂ r₁) := by
    rw [← Finset.card_pair hne_c]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hc1,
      Finset.singleton_subset_iff.mpr hc2⟩)
  rw [hrow1 r₁] at hle
  omega

private lemma fin4_unique_missing_endpoint_of_ne
    {E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))}
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond2)
    (hC3 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond3)
    {m : CompleteEdge (Fin 4) → Fin 4}
    (hm : ∀ r v, (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsOccupied (r, v) ↔
      v ≠ m r)
    {e : TwoEdge (CompleteEdge (Fin 4)) (Fin 4)} (he : e ∈ E₂)
    {ra rb : CompleteEdge (Fin 4)} {ca cb u : Fin 4}
    (heq : e.1 = s((ra, ca), (rb, cb))) (hrab : ra ≠ rb)
    (hua : u ∈ ra.1) (hub : u ∈ rb.1) (huca : u ≠ ca) (hucb : u ≠ cb)
    (hca_not : ca ∉ ra.1) (hcb_not : cb ∉ rb.1)
    (hmra_ca : m ra ≠ ca) (hmrb_u : m rb ≠ u) (hmrb_cb : m rb ≠ cb) (hmrb_ca : m rb ≠ ca)
    (k : CompleteEdge (Fin 4)) (hkrb : k ≠ rb) : m k ≠ m rb := by
  let G := AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂
  have hm_not_mem : ∀ r : CompleteEdge (Fin 4), m r ∉ r.1 := fun r hmr ↦
    ((hm r (m r)).mp
      ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hmr))) rfl
  intro hmk
  by_cases hkra : k = ra
  · subst hkra
    by_cases hcab : ca = cb
    · subst hcab
      exact hrab (fin4_eq_of_disjoint_pair hmra_ca.symm hca_not (hm_not_mem k)
        hcb_not (by rw [hmk]; exact hm_not_mem rb))
    · have h4_card : #({u, ca, cb, m rb} : Finset (Fin 4)) = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hmrb_cb.symm]
        · simp [hcab, hmrb_ca.symm]
        · simp [huca, hucb, hmrb_u.symm]
      have h4_univ : ({u, ca, cb, m rb} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (h4_card.trans (Fintype.card_fin 4).symm)
      have hmem_of_avoid : ∀ {r : CompleteEdge (Fin 4)} {c d : Fin 4},
          ({u, c, d, m rb} : Finset (Fin 4)) = Finset.univ →
          c ∉ r.1 → m rb ∉ r.1 → d ∈ r.1 := by
        intro r c d huniv hc_r hm_r
        by_contra hd_r
        have hsub : r.1.toFinset ⊆ {u} := by
          intro x hx
          rw [Sym2.mem_toFinset] at hx
          have hx4 : x ∈ ({u, c, d, m rb} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
          rcases hx4 with hxu | rfl | rfl | hxm
          · exact Finset.mem_singleton.mpr hxu
          · exact absurd hx hc_r
          · exact absurd hx hd_r
          · exact absurd (hxm ▸ hx) hm_r
        have hle := Finset.card_le_card hsub
        rw [Sym2.card_toFinset_of_not_isDiag r.1 r.2, Finset.card_singleton] at hle
        omega
      have hcb_in_ra : cb ∈ k.1 :=
        hmem_of_avoid h4_univ hca_not (hmk ▸ hm_not_mem k)
      have h4_swap : ({u, cb, ca, m rb} : Finset (Fin 4)) = Finset.univ := by
        rw [← h4_univ]; ext x; simp [or_left_comm]
      have hca_in_rb : ca ∈ rb.1 :=
        hmem_of_avoid h4_swap hcb_not (hm_not_mem rb)
      exact hC2 ⟨e, he, k, rb, ca, cb, heq, hrab, hcab,
        (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hcb_in_ra),
        (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hca_in_rb)⟩
  · exact hC3 ((G.hasCond3_iff).mpr ⟨e, he, ra, rb, k, ca, cb, u,
      heq, hkra, hkrb, huca, hucb,
      (hm k u).mpr (fun h ↦ hmrb_u (hmk.symm.trans h.symm)),
      (hm k ca).mpr (fun h ↦ hmrb_ca (hmk.symm.trans h.symm)),
      (hm k cb).mpr (fun h ↦ hmrb_cb (hmk.symm.trans h.symm)),
      (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hua),
      (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hub)⟩)

private lemma not_admissible_card_eq_three_fin4
    (E₂ : Finset (TwoEdge (CompleteEdge (Fin 4)) (Fin 4))) (hcard : #E₂ = 3)
    (hS : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).IsSimple)
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond2)
    (hC3 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂).HasCond3) : False := by
  let S := CompleteEdge (Fin 4)
  let G := AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) E₂
  have hS_pair := (AugmentedBipartiteGraph.isSimple_iff (G := G)).mp hS
  have hrow1 := fin4_card_rowHalves_eq_one hcard hS hC2 hC3
  obtain ⟨m, hm⟩ := fin4_exists_missing_col hcard hS hC2 hC3
  have hm_not_mem : ∀ r : S, m r ∉ r.1 := fun r hmr ↦
    ((hm r (m r)).mp
      ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hmr))) rfl
  have hedge_unique_row : ∀ e : ↥E₂, ∃ r_e : S,
      (∃ c_e : Fin 4, (r_e, c_e) ∈ e.1.1) ∧ ∀ k : S, k ≠ r_e → m k ≠ m r_e := by
    rintro ⟨e, he⟩
    obtain ⟨⟨r₁, c₁⟩, ⟨r₂, c₂⟩, hne_cell, rfl⟩ := TwoEdge.exists_mkOfNe e
    have hrr : r₁ ≠ r₂ := fin4_edge_rows_ne_of_rowHalves_one hrow1 he rfl
    obtain ⟨u, hu1, hu2, huc1, huc2⟩ := fin4_edge_common_of_admissible hS hC2 he rfl
    have hc1_not : c₁ ∉ r₁.1 := fun h ↦
      hS_pair.1 _ he (r₁, c₁) (Sym2.mem_mk_left _ _) (mem_completeIncidenceEdges1.mpr h)
    have hc2_not : c₂ ∉ r₂.1 := fun h ↦
      hS_pair.1 _ he (r₂, c₂) (Sym2.mem_mk_right _ _) (mem_completeIncidenceEdges1.mpr h)
    have hm1_u : m r₁ ≠ u := fun h ↦
      ((hm r₁ u).mp ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr
        (Or.inl hu1))) h.symm
    have hm2_u : m r₂ ≠ u := fun h ↦
      ((hm r₂ u).mp ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr
        (Or.inl hu2))) h.symm
    have hm1_c1 : m r₁ ≠ c₁ := fun h ↦
      ((hm r₁ c₁).mp ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr
        (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩))) h.symm
    have hm2_c2 : m r₂ ≠ c₂ := fun h ↦
      ((hm r₂ c₂).mp ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr
        (Or.inr ⟨_, he, Sym2.mem_mk_right _ _⟩))) h.symm
    by_cases hm2_c1 : m r₂ = c₁
    · have hm1_c2 : m r₁ ≠ c₂ := fun hm1_eq ↦
        hrr (fin4_eq_of_disjoint_pair (hm1_eq ▸ hm1_c1.symm) hc1_not (hm1_eq ▸ hm_not_mem r₁)
          (hm2_c1 ▸ hm_not_mem r₂) hc2_not)
      exact ⟨r₁, ⟨c₁, Sym2.mem_mk_left _ _⟩,
        fin4_unique_missing_endpoint_of_ne hC2 hC3 hm he Sym2.eq_swap hrr.symm
          hu2 hu1 huc2 huc1 hc2_not hc1_not hm2_c2 hm1_u hm1_c1 hm1_c2⟩
    · exact ⟨r₂, ⟨c₂, Sym2.mem_mk_right _ _⟩,
        fin4_unique_missing_endpoint_of_ne hC2 hC3 hm he rfl hrr
          hu1 hu2 huc1 huc2 hc1_not hc2_not hm1_c1 hm2_u hm2_c2 hm2_c1⟩
  choose rU hrU_mem hrU_uniq using hedge_unique_row
  have hno_share_row : ∀ {e₁ e₂ : TwoEdge S (Fin 4)}, e₁ ∈ E₂ → e₂ ∈ E₂ → e₁ ≠ e₂ →
      ∀ {r : S} {c₁ c₂ : Fin 4}, (r, c₁) ∈ e₁.1 → (r, c₂) ∈ e₂.1 → False := by
    intro e₁ e₂ he₁ he₂ hne r c₁ c₂ hc₁ hc₂
    have hc_ne : c₁ ≠ c₂ := fun hc ↦ hS_pair.2 e₁ he₁ e₂ he₂ hne (r, c₁) hc₁ (hc ▸ hc₂)
    have hle : 2 ≤ #(fin4RowHalves E₂ r) := by
      rw [← Finset.card_pair hc_ne]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, he₁, hc₁⟩,
          Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, he₂, hc₂⟩)⟩)
    rw [hrow1 r] at hle
    omega
  have hrU_inj : Function.Injective rU := fun e₁ e₂ heq ↦ by
    by_contra hne
    obtain ⟨c₁, hc₁⟩ := hrU_mem e₁
    obtain ⟨c₂, hc₂⟩ := hrU_mem e₂
    exact hno_share_row e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h)) hc₁ (heq ▸ hc₂)
  let R₁ : Finset S := Finset.univ.image rU
  have hR₁_card : #R₁ = 3 := by
    rw [Finset.card_image_of_injective _ hrU_inj, Finset.card_univ, Fintype.card_coe, hcard]
  let R₂ : Finset S := Finset.univ \ R₁
  have hR₂_card : #R₂ = 3 := by
    have hcardS : Fintype.card S = 6 := (card_completeEdge (Fin 4)).trans (by decide)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R₁), Finset.card_univ, hcardS, hR₁_card]
  have hm_R₁_inj : Set.InjOn m R₁ := fun x hx y _ hmxy ↦ by
    rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    by_contra hne
    exact hrU_uniq e y (Ne.symm hne) hmxy.symm
  have hcomp_M₁ : #((Finset.univ : Finset (Fin 4)) \ R₁.image m) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hm_R₁_inj, hR₁_card]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcomp_M₁
  have hm_R₂_eq_d : ∀ s ∈ R₂, m s = d := fun s hs ↦ by
    refine Finset.mem_singleton.mp (hd_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨r, hr, hmr⟩
    rcases Finset.mem_image.mp hr with ⟨e, _, rfl⟩
    exact hrU_uniq e s (fun h ↦ (Finset.mem_sdiff.mp hs).2 (h ▸ hr)) hmr.symm
  have hR₂_eq_filter : R₂ = Finset.univ.filter fun s : S ↦ d ∉ s.1 := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hm_R₂_eq_d s hs ▸ hm_not_mem s⟩
    · rw [fin4_card_filter_not_mem_eq_three d, hR₂_card]
  obtain ⟨e₀, he₀⟩ : E₂.Nonempty := Finset.card_pos.mp (by omega)
  let e₀' : ↥E₂ := ⟨e₀, he₀⟩
  obtain ⟨c₂, hc₂_mem⟩ := hrU_mem e₀'
  let sc₁ : S × Fin 4 := Sym2.Mem.other hc₂_mem
  have he₀_eq : e₀.1 = s(sc₁, (rU e₀', c₂)) := (Sym2.other_spec hc₂_mem).symm.trans Sym2.eq_swap
  rcases sc₁ with ⟨s₁, c₁⟩
  have hs₁_ne_rU : s₁ ≠ rU e₀' := fin4_edge_rows_ne_of_rowHalves_one hrow1 he₀ he₀_eq
  have hs₁_R₂ : s₁ ∈ R₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₁, fun hs₁_in ↦ by
    rcases Finset.mem_image.mp hs₁_in with ⟨e₁, _, rfl⟩
    obtain ⟨c₁', hc₁'⟩ := hrU_mem e₁
    exact hno_share_row he₀ e₁.2 (fun h ↦ hs₁_ne_rU (congrArg rU (Subtype.ext h.symm)))
      (he₀_eq ▸ Sym2.mem_mk_left _ _) hc₁'⟩
  have hs₂_nonempty : (R₂.erase s₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hs₁_R₂, hR₂_card]; omega
  obtain ⟨s₂, hs₂_erase⟩ := hs₂_nonempty
  have hs₂_ne_s₁ : s₂ ≠ s₁ := (Finset.mem_erase.mp hs₂_erase).1
  have hs₂_R₂ : s₂ ∈ R₂ := (Finset.mem_erase.mp hs₂_erase).2
  have hs₂_ne_rU : s₂ ≠ rU e₀' := fun h ↦
    (Finset.mem_sdiff.mp hs₂_R₂).2 (h ▸ Finset.mem_image_of_mem rU (Finset.mem_univ e₀'))
  obtain ⟨u, hu1, hu2, huc1, huc2⟩ := fin4_edge_common_of_admissible hS hC2 he₀ he₀_eq
  have hd_ms₁ : m s₁ = d := hm_R₂_eq_d s₁ hs₁_R₂
  have hd_ms₂ : m s₂ = d := hm_R₂_eq_d s₂ hs₂_R₂
  have hdu : d ≠ u := fun h ↦ hm_not_mem s₁ (hd_ms₁.trans h ▸ hu1)
  have hdc1 : d ≠ c₁ := fun h ↦
    ((hm s₁ c₁).mp ((AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr
      (Or.inr ⟨e₀, he₀, he₀_eq ▸ Sym2.mem_mk_left _ _⟩))) (h.symm.trans hd_ms₁.symm)
  have hdc2 : d ≠ c₂ := fun h ↦ by
    have hrU_not_R₂ : rU e₀' ∉ R₂ := fun hmR ↦
      (Finset.mem_sdiff.mp hmR).2 (Finset.mem_image_of_mem rU (Finset.mem_univ e₀'))
    rw [hR₂_eq_filter, Finset.mem_filter] at hrU_not_R₂
    have hd_in_rU : d ∈ (rU e₀').1 := by
      by_contra hnot; exact hrU_not_R₂ ⟨Finset.mem_univ _, hnot⟩
    exact hS_pair.1 e₀ he₀ (rU e₀', c₂) hc₂_mem (mem_completeIncidenceEdges1.mpr (h ▸ hd_in_rU))
  exact hC3 ((G.hasCond3_iff).mpr ⟨e₀, he₀, s₁, rU e₀', s₂, c₁, c₂, u,
    he₀_eq, hs₂_ne_s₁, hs₂_ne_rU, huc1, huc2,
    (hm s₂ u).mpr (hd_ms₂ ▸ hdu.symm),
    (hm s₂ c₁).mpr (hd_ms₂ ▸ hdc1.symm),
    (hm s₂ c₂).mpr (hd_ms₂ ▸ hdc2.symm),
    (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hu1),
    (AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence E₂ _).mpr (Or.inl hu2)⟩)

/-- Upper bound `limitedZarankiewicz 6 4 ≤ 14`: every admissible $2$-edge set on `Fin 4` has
cardinality at most `2`. -/
theorem limitedZarankiewicz_six_four_le : limitedZarankiewicz 6 4 ≤ 14 := by
  have h6 : (4 : ℕ).choose 2 = 6 := by decide
  rw [← h6, limitedZarankiewicz_choose_two_le_iff (Fintype.card_fin 4)]
  intro E₂ hS hC2 hC3
  have hle2 : #E₂ ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ #E₂ := by omega
    obtain ⟨T, hsub, hT⟩ := Finset.exists_subset_card_eq h3
    have hST : (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) T).IsSimple :=
      ⟨fun e he ↦ hS.1 e (hsub he), fun e₁ he₁ e₂ he₂ ↦ hS.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩
    have hC2T : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) T).HasCond2 :=
      fun ⟨e, he, i, k, j, l, heq, hik, hjl, o1, o2⟩ ↦ hC2 ⟨e, hsub he, i, k, j, l, heq, hik, hjl,
        o1.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩),
        o2.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩)⟩
    have hC3T : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 4) T).HasCond3 :=
      fun ⟨e, he, i, p, k, j, q, l, heq, hki, hkp, hlj, hlq, o1, o2, o3, o4, o5⟩ ↦
        hC3 ⟨e, hsub he, i, p, k, j, q, l, heq, hki, hkp, hlj, hlq,
          o1.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩),
          o2.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩),
          o3.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩),
          o4.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩),
          ⟨o5.1.imp id (fun ⟨e', he', hm⟩ ↦ ⟨e', hsub he', hm⟩), o5.2⟩⟩
    exact not_admissible_card_eq_three_fin4 T hT hST hC2T hC3T
  rw [h6]
  omega

/-- Exact limited augmented Zarankiewicz number `limitedZarankiewicz 6 4 = 14`. -/
theorem limitedZarankiewicz_six_four : limitedZarankiewicz 6 4 = 14 :=
  le_antisymm limitedZarankiewicz_six_four_le le_limitedZarankiewicz_six_four

/-- Symmetric exact value `limitedZarankiewicz 4 6 = 14`. -/
theorem limitedZarankiewicz_four_six : limitedZarankiewicz 4 6 = 14 := by
  rw [limitedZarankiewicz_comm, limitedZarankiewicz_six_four]

/-- Maximal biquadratic SOS rank lower bound `14 ≤ maxBiquadraticSosRank 6 4`. -/
theorem fourteen_le_maxBiquadraticSosRank_six_four :
    14 ≤ Optimization.SumOfSquares.maxBiquadraticSosRank 6 4 :=
  limitedZarankiewicz_six_four ▸ limitedZarankiewicz_le_maxBiquadraticSosRank 6 4

end ExactSixFour

end Papers.arxiv_2609_07227
