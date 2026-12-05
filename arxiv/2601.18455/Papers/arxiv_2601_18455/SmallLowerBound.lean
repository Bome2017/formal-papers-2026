module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Partition
public import Papers.arxiv_2601_18455.ExtremalTablesSmall

import Mathlib.Tactic.FinCases

/-!
# Small-Order Saturation Lower Bounds ($n = 7, 8$) and Order-$6$ Classification

This module proves the exact saturation lower bounds $\mathrm{sat}_3(7, \mathrm{Berge}\text{-}K_4)
= 7$ and $\mathrm{sat}_3(8, \mathrm{Berge}\text{-}K_4) = 8$, together with the completeness of the
Order-$6$ classification (every $5$-edge Berge-$K_4$-saturated $3$-graph on `Fin 6` is isomorphic
to `order6No1`), under standard Lean axioms.

## Main declarations

- **Structural `vertX` and `vertA1` bounds**:
  `card_vertX_ge_four_of_isGoodPair_in_vertX`,
  `card_edgesWithinVertX_ge_choose_of_no_good_in_vertX`,
  `card_edgesWithinVertX_ge_two_of_isGoodPair_in_vertX`,
  `vertA1_eq_empty_of_forall_vertX_degree_eq_three`.
- **Order-$6$ completeness**: `tableOrder6List_complete`, `existsUnique_iso_tableOrder6List`.
- **Order-$7$ and Order-$8$ saturation numbers**:
  `seven_le_card_edges_of_isBergeSaturated_seven`, `seven_le_bergeSaturationNumber_seven`,
  `bergeSaturationNumber_seven_eq_seven`, `eight_le_card_edges_of_isBergeSaturated_eight`,
  `eight_le_bergeSaturationNumber_eight`, `bergeSaturationNumber_eight_eq_eight`,
  `bergeSaturationNumber_eq_self_small`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Theorem 1.1 (`n = 5, 6, 7, 8`) and Appendix A
  Table 1 (Order $6$ completeness).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### General structural lemmas on `vertX`, Type 1/Type 2 counts, and `vertA1` -/

section VertXStructural

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_eq_mul_card_aux {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ S, f x = k) : ∑ x ∈ S, f x = k * #S := by
  rw [sum_congr rfl hk, sum_const, smul_eq_mul, mul_comm]

private lemma sum_const_mul_le_aux {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : ∀ x ∈ S, k ≤ f x) : k * #S ≤ ∑ x ∈ S, f x :=
  (by rw [sum_const, smul_eq_mul, mul_comm] : k * #S = ∑ _ ∈ S, k).trans_le (sum_le_sum hk)

private lemma ne_AX_aux {H : UniformHypergraph 3 V} {a x : V} (ha : a ∈ vertA H)
    (hx : x ∈ vertX H) : a ≠ x :=
  fun h ↦ disjoint_left.mp (disjoint_vertX_vertA H) (h ▸ hx) ha

private lemma mem_pair_iff_aux {α : Type*} [DecidableEq α] {e e₁ e₂ : α}
    (he : e ∈ ({e₁, e₂} : Finset α)) : e = e₁ ∨ e = e₂ := by
  simpa using he

private lemma mem_notMem_ne_aux {α : Type*} (x : α) (s t : Finset α)
    (hxs : x ∈ s) (hxt : x ∉ t) : s ≠ t := fun h ↦ hxt (h ▸ hxs)

omit [Fintype V] in
private lemma edge_of_all_bad_aux {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (h1 : IsBadPair H a b) (h2 : IsBadPair H b c) (h3 : IsBadPair H a c) :
    {a, b, c} ∈ H.edges := by_contra fun hn ↦ by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hn with g | g | g
  exacts [h1.not_isGoodPair g, h2.not_isGoodPair g, h3.not_isGoodPair g]

omit [Fintype V] in
private lemma isGood_mid_aux {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hnot : {a, b, c} ∉ H.edges) (h1 : IsBadPair H a b)
    (h2 : IsBadPair H a c) : IsGoodPair H b c := by
  rcases exists_isGoodPair_of_notMem_saturated hsat hab hbc hac hnot with g | g | g
  exacts [absurd g h1.not_isGoodPair, g, absurd g h2.not_isGoodPair]

private lemma type1_type2_counts [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅) :
    let T₁ := (edgesMeetingVertA H).filter (IsType1Edge H)
    let T₂ := (edgesMeetingVertA H).filter (IsType2Edge H)
    Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = edgesMeetingVertA H ∧
      #T₁ + #T₂ = #(edgesMeetingVertA H) ∧ 2 * #T₁ + #T₂ = 2 * #(vertA H) := by
  intro T₁ T₂
  have hdT : Disjoint T₁ T₂ := disjoint_left.mpr fun _ h1 h2 ↦
    not_isType1Edge_and_isType2Edge ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have huT : T₁ ∪ T₂ = edgesMeetingVertA H := by
    ext e; simp only [T₁, T₂, mem_union, mem_filter]
    exact ⟨(·.elim And.left And.left), fun he ↦ (mem_edges_vertA_eq_isType1_or_isType2
      hB (mem_edgesMeetingVertA_iff.mp he).1 (mem_edgesMeetingVertA_iff.mp he).2).elim
        (fun h ↦ Or.inl ⟨he, h⟩) (fun h ↦ Or.inr ⟨he, h⟩)⟩
  have hdc : ∑ e ∈ edgesMeetingVertA H, #(e ∩ vertA H) =
      ∑ a ∈ vertA H, #((edgesMeetingVertA H).filter (a ∈ ·)) := by
    simp_rw [card_filter]; rw [← sum_comm]
    exact sum_congr rfl fun e _ ↦ by
      rw [inter_comm e (vertA H), ← filter_mem_eq_inter, card_filter]
  have hL : ∑ e ∈ edgesMeetingVertA H, #(e ∩ vertA H) = 2 * #T₁ + #T₂ := by
    rw [← huT, sum_union hdT,
      sum_eq_mul_card_aux T₁ _ 2 fun _ h ↦ (isType1Edge_iff.mp (mem_filter.mp h).2).2.1,
      sum_eq_mul_card_aux T₂ _ 1 fun _ h ↦ (isType2Edge_iff.mp (mem_filter.mp h).2).2.1, one_mul]
  have hR : ∑ a ∈ vertA H, #((edgesMeetingVertA H).filter (a ∈ ·)) = 2 * #(vertA H) :=
    sum_eq_mul_card_aux (vertA H) _ 2 fun a ha ↦ by
      have hEq : (edgesMeetingVertA H).filter (a ∈ ·) = H.incEdges a := by
        ext e; simp only [mem_filter, mem_edgesMeetingVertA_iff, mem_incEdges_iff]
        exact ⟨fun ⟨⟨he, _⟩, hae⟩ ↦ ⟨he, hae⟩,
          fun ⟨he, hae⟩ ↦ ⟨⟨he, ⟨a, mem_inter.mpr ⟨hae, ha⟩⟩⟩, hae⟩⟩
      rw [hEq, ← degree_def, degree_eq_two_of_mem_vertA hmin ha]
  exact ⟨hdT, huT, by rw [← card_union_of_disjoint hdT, huT], by omega⟩

private lemma sum_vertX_degree_eq [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅) :
    ∑ x ∈ vertX H, H.degree x + 2 * #(vertA H) = 3 * #H.edges := by
  have hsum := sum_degree_eq_mul_card_edges H
  rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H),
    sum_eq_mul_card_aux (vertA H) H.degree 2 fun _ ha ↦ degree_eq_two_of_mem_vertA hmin ha] at hsum
  exact hsum

private lemma forall_vertX_degree_eq_three [Nonempty V] {H : UniformHypergraph 3 V}
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (heq : 3 * #(vertX H) + 2 * #(vertA H) = 3 * #H.edges) :
    ∀ x ∈ vertX H, H.degree x = 3 := by
  have hsum := sum_vertX_degree_eq hmin hB
  have hzero : ∑ x ∈ vertX H, (H.degree x - 3) = 0 := by
    have hsplit : ∑ x ∈ vertX H, H.degree x = ∑ x ∈ vertX H, (3 + (H.degree x - 3)) :=
      sum_congr rfl fun x hx ↦ (Nat.add_sub_cancel' (mem_vertX_iff.mp hx)).symm
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hsplit; omega
  intro x hx
  have hx3 := mem_vertX_iff.mp hx
  have hle : H.degree x - 3 = 0 := Nat.eq_zero_of_le_zero <|
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans_eq hzero
  omega

/-- Any good pair inside `vertX H` forces at least `4` vertices in `vertX H`. -/
theorem card_vertX_ge_four_of_isGoodPair_in_vertX {H : UniformHypergraph 3 V} {x₁ x₂ : V}
    (hx₁ : x₁ ∈ vertX H) (hx₂ : x₂ ∈ vertX H) (hg : IsGoodPair H x₁ x₂) :
    4 ≤ #(vertX H) := by
  rcases isGoodPair_iff.mp hg with ⟨b, rfl, rfl⟩
  have hd := isGoodPair_core_partner_degree_ge_three b
  have hsub : (univ.image b.toVert : Finset V) ⊆ vertX H := fun _ hz ↦ by
    rcases mem_image.mp hz with ⟨i, _, rfl⟩
    fin_cases i
    · exact hx₁
    · exact hx₂
    · exact mem_vertX_iff.mpr hd.1
    · exact mem_vertX_iff.mpr hd.2
  have hcard : #(univ.image b.toVert : Finset V) = 4 := by
    rw [card_image_of_injective _ b.toVert.injective, card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_card hsub

/-- If no pair of vertices in `vertX H` is good, then every `3`-subset of `vertX H` is a hyperedge
of `H`, so `(#(vertX H)).choose 3 ≤ #(edgesWithinVertX H)`. -/
theorem card_edgesWithinVertX_ge_choose_of_no_good_in_vertX {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph)
    (hno : ∀ x ∈ vertX H, ∀ y ∈ vertX H, ¬ IsGoodPair H x y) :
    (#(vertX H)).choose 3 ≤ #(edgesWithinVertX H) := by
  have hsub : (vertX H).powersetCard 3 ⊆ edgesWithinVertX H := fun e he ↦ by
    rcases mem_powersetCard.mp he with ⟨heX, hcard⟩
    rcases card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    refine mem_edgesWithinVertX_iff.mpr ⟨by_contra fun hnot ↦ ?_, heX⟩
    rcases exists_isGoodPair_of_notMem_saturated hsat hxy hyz hxz hnot with g | g | g
    · exact hno x (heX (by simp)) y (heX (by simp)) g
    · exact hno y (heX (by simp)) z (heX (by simp)) g
    · exact hno x (heX (by simp)) z (heX (by simp)) g
  exact (card_powersetCard 3 (vertX H)) ▸ card_le_card hsub

private lemma card_type2_add_withinVertX_ge_five {H : UniformHypergraph 3 V} (hB : vertB H = ∅)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ vertX H) (hx₂ : x₂ ∈ vertX H) (hg : IsGoodPair H x₁ x₂) :
    5 ≤ #((edgesMeetingVertA H).filter (IsType2Edge H)) + #(edgesWithinVertX H) := by
  rcases isGoodPair_iff.mp hg with ⟨b, rfl, rfl⟩
  have hd := isGoodPair_core_partner_degree_ge_three b
  have hV : ∀ i : Fin 4, b.toVert i ∈ vertX H := fun i ↦ by
    fin_cases i
    · exact hx₁
    · exact hx₂
    · exact mem_vertX_iff.mpr hd.1
    · exact mem_vertX_iff.mpr hd.2
  let T₂ := (edgesMeetingVertA H).filter (IsType2Edge H)
  let B := (univ : Finset bergeK4MinusEdge.edgeSet).image (fun q ↦ (b.toEdge q).1)
  have hsub : B ⊆ T₂ ∪ edgesWithinVertX H := fun e he ↦ by
    rcases mem_image.mp he with ⟨q, _, rfl⟩
    have h2 : 2 ≤ #((b.toEdge q).1 ∩ vertX H) := by
      rcases k4Minus_edge_cases q with rfl | rfl | rfl | rfl | rfl
      · exact (card_pair (bVNe b 0 2)).symm.le.trans (card_le_card fun z hz ↦ by
          rcases mem_pair_iff_aux hz with rfl | rfl
          · exact mem_inter.mpr ⟨bMemL b 0 2, hV 0⟩
          · exact mem_inter.mpr ⟨bMemR b 0 2, hV 2⟩)
      · exact (card_pair (bVNe b 0 3)).symm.le.trans (card_le_card fun z hz ↦ by
          rcases mem_pair_iff_aux hz with rfl | rfl
          · exact mem_inter.mpr ⟨bMemL b 0 3, hV 0⟩
          · exact mem_inter.mpr ⟨bMemR b 0 3, hV 3⟩)
      · exact (card_pair (bVNe b 1 2)).symm.le.trans (card_le_card fun z hz ↦ by
          rcases mem_pair_iff_aux hz with rfl | rfl
          · exact mem_inter.mpr ⟨bMemL b 1 2, hV 1⟩
          · exact mem_inter.mpr ⟨bMemR b 1 2, hV 2⟩)
      · exact (card_pair (bVNe b 1 3)).symm.le.trans (card_le_card fun z hz ↦ by
          rcases mem_pair_iff_aux hz with rfl | rfl
          · exact mem_inter.mpr ⟨bMemL b 1 3, hV 1⟩
          · exact mem_inter.mpr ⟨bMemR b 1 3, hV 3⟩)
      · exact (card_pair (bVNe b 2 3)).symm.le.trans (card_le_card fun z hz ↦ by
          rcases mem_pair_iff_aux hz with rfl | rfl
          · exact mem_inter.mpr ⟨bMemL b 2 3, hV 2⟩
          · exact mem_inter.mpr ⟨bMemR b 2 3, hV 3⟩)
    by_cases hne : ((b.toEdge q).1 ∩ vertA H).Nonempty
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_edgesMeetingVertA_iff.mpr ⟨(b.toEdge q).2, hne⟩,
        (mem_edges_vertA_eq_isType1_or_isType2 hB (b.toEdge q).2 hne).resolve_left fun ht1 ↦ ?_⟩)
      have := (isType1Edge_iff.mp ht1).2.2; omega
    · refine mem_union_right _ (mem_edgesWithinVertX_iff.mpr ⟨(b.toEdge q).2, fun z hz ↦ ?_⟩)
      exact (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ z)).resolve_right
        fun hA ↦ hne ⟨z, mem_inter.mpr ⟨hz, hA⟩⟩
  have hBcard : #B = 5 := by
    rw [card_image_of_injective _ (fun _ _ h ↦ b.toEdge.injective (Subtype.ext h)), card_univ,
      bergeK4MinusEdge_card_edgeSet]
  exact (hBcard ▸ card_le_card hsub).trans (card_union_le T₂ (edgesWithinVertX H))

private lemma bad_pair_of_edge_notMem_withinVertX [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    {e : Finset V} (he : e ∈ H.edges) (hnotX : e ∉ edgesWithinVertX H)
    {u v : V} (huv : u ≠ v) (huX : u ∈ vertX H) (hvX : v ∈ vertX H)
    (hue : u ∈ e) (hve : v ∈ e) : IsBadPair H u v := by
  have hnsub : ¬ e ⊆ vertX H := fun hsub ↦ hnotX (mem_edgesWithinVertX_iff.mpr ⟨he, hsub⟩)
  rw [Finset.not_subset] at hnsub
  rcases hnsub with ⟨a, hae, haX⟩
  have haA : a ∈ vertA H :=
    (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ a)).resolve_left haX
  have hau : a ≠ u := ne_AX_aux haA huX
  have hav : a ≠ v := ne_AX_aux haA hvX
  have heq : {a, u, v} = e := edge_eq_triple_of_mem he hau hav huv hae hue hve
  exact fact1_part2_one hfree hau hav huv (heq.symm ▸ he) (degree_eq_two_of_mem_vertA hmin haA).le

private lemma good_core_step_of_withinVertX_le_one [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hle1 : #(edgesWithinVertX H) ≤ 1) {u v : V} (hu : u ∈ vertX H) (hv : v ∈ vertX H)
    (hg : IsGoodPair H u v) :
    ∃ w₁ w₂ : V, w₁ ∈ vertX H ∧ w₂ ∈ vertX H ∧ w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v ∧ w₁ ≠ w₂ ∧
      IsGoodPair H w₁ w₂ ∧ ∃ e ∈ edgesWithinVertX H, w₁ ∈ e ∧ w₂ ∈ e := by
  have hfree := (isBergeSaturated_iff.mp hsat).1
  rcases isGoodPair_iff.mp hg with ⟨b, rfl, rfl⟩
  have hd := isGoodPair_core_partner_degree_ge_three b
  have hw1X : b.toVert 2 ∈ vertX H := mem_vertX_iff.mpr hd.1
  have hw2X : b.toVert 3 ∈ vertX H := mem_vertX_iff.mpr hd.2
  have huniq : ∀ {e₁ e₂ : Finset V}, e₁ ∈ edgesWithinVertX H → e₂ ∈ edgesWithinVertX H → e₁ = e₂ :=
    fun {e₁ e₂} h1 h2 ↦ Finset.card_le_one.mp hle1 e₁ h1 e₂ h2
  have badE : ∀ {i j : Fin 4} (hij : bergeK4MinusEdge.Adj i j),
      b.toVert i ∈ vertX H → b.toVert j ∈ vertX H →
      (b.toEdge (k4ME i j hij)).1 ∉ edgesWithinVertX H → IsBadPair H (b.toVert i) (b.toVert j) :=
    fun hij hi hj hnot ↦ bad_pair_of_edge_notMem_withinVertX hfree hmin hB (b.toEdge _).2 hnot
      (bVNe b _ _ hij.1) hi hj (bMemL b _ _ hij) (bMemR b _ _ hij)
  have he23_in : (b.toEdge (k4ME 2 3)).1 ∈ edgesWithinVertX H := by
    by_contra h23
    have hb23 := badE (by decide) hw1X hw2X h23
    by_cases h0 : (b.toEdge (k4ME 0 2)).1 ∈ edgesWithinVertX H ∨
        (b.toEdge (k4ME 0 3)).1 ∈ edgesWithinVertX H
    · have h12 : (b.toEdge (k4ME 1 2)).1 ∉ edgesWithinVertX H := fun hm ↦
        h0.elim (fun h ↦ (bENe b (k4ME 0 2) (k4ME 1 2)) (huniq h hm))
          (fun h ↦ (bENe b (k4ME 0 3) (k4ME 1 2)) (huniq h hm))
      have h13 : (b.toEdge (k4ME 1 3)).1 ∉ edgesWithinVertX H := fun hm ↦
        h0.elim (fun h ↦ (bENe b (k4ME 0 2) (k4ME 1 3)) (huniq h hm))
          (fun h ↦ (bENe b (k4ME 0 3) (k4ME 1 3)) (huniq h hm))
      have hev : {b.toVert 1, b.toVert 2, b.toVert 3} ∈ edgesWithinVertX H :=
        mem_edgesWithinVertX_iff.mpr ⟨edge_of_all_bad_aux hsat (bVNe b 1 2) (bVNe b 2 3)
          (bVNe b 1 3) (badE (by decide) hv hw1X h12) hb23 (badE (by decide) hv hw2X h13),
          fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption⟩
      have h0mem : b.toVert 0 ∈ ({b.toVert 1, b.toVert 2, b.toVert 3} : Finset V) :=
        h0.elim (fun h ↦ huniq h hev ▸ bMemL b 0 2) (fun h ↦ huniq h hev ▸ bMemL b 0 3)
      simp [bVNe b 0 1, bVNe b 0 2, bVNe b 0 3] at h0mem
    · push Not at h0
      have heu : {b.toVert 0, b.toVert 2, b.toVert 3} ∈ edgesWithinVertX H :=
        mem_edgesWithinVertX_iff.mpr ⟨edge_of_all_bad_aux hsat (bVNe b 0 2) (bVNe b 2 3)
          (bVNe b 0 3) (badE (by decide) hu hw1X h0.1) hb23 (badE (by decide) hu hw2X h0.2),
          fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption⟩
      have h12 : (b.toEdge (k4ME 1 2)).1 ∉ edgesWithinVertX H := fun hm ↦ by
        have h1m : b.toVert 1 ∈ ({b.toVert 0, b.toVert 2, b.toVert 3} : Finset V) :=
          huniq hm heu ▸ bMemL b 1 2
        simp [bVNe b 1 0, bVNe b 1 2, bVNe b 1 3] at h1m
      have h13 : (b.toEdge (k4ME 1 3)).1 ∉ edgesWithinVertX H := fun hm ↦ by
        have h1m : b.toVert 1 ∈ ({b.toVert 0, b.toVert 2, b.toVert 3} : Finset V) :=
          huniq hm heu ▸ bMemL b 1 3
        simp [bVNe b 1 0, bVNe b 1 2, bVNe b 1 3] at h1m
      have hev : {b.toVert 1, b.toVert 2, b.toVert 3} ∈ edgesWithinVertX H :=
        mem_edgesWithinVertX_iff.mpr ⟨edge_of_all_bad_aux hsat (bVNe b 1 2) (bVNe b 2 3)
          (bVNe b 1 3) (badE (by decide) hv hw1X h12) hb23 (badE (by decide) hv hw2X h13),
          fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption⟩
      have h0m : b.toVert 0 ∈ ({b.toVert 1, b.toVert 2, b.toVert 3} : Finset V) :=
        huniq heu hev ▸ by simp
      simp [bVNe b 0 1, bVNe b 0 2, bVNe b 0 3] at h0m
  have h02 : (b.toEdge (k4ME 0 2)).1 ∉ edgesWithinVertX H := fun hm ↦
    (bENe b (k4ME 0 2) (k4ME 2 3)) (huniq hm he23_in)
  have h03 : (b.toEdge (k4ME 0 3)).1 ∉ edgesWithinVertX H := fun hm ↦
    (bENe b (k4ME 0 3) (k4ME 2 3)) (huniq hm he23_in)
  have h12 : (b.toEdge (k4ME 1 2)).1 ∉ edgesWithinVertX H := fun hm ↦
    (bENe b (k4ME 1 2) (k4ME 2 3)) (huniq hm he23_in)
  have h13 : (b.toEdge (k4ME 1 3)).1 ∉ edgesWithinVertX H := fun hm ↦
    (bENe b (k4ME 1 3) (k4ME 2 3)) (huniq hm he23_in)
  have hg23 : IsGoodPair H (b.toVert 2) (b.toVert 3) := by
    by_cases h0e : {b.toVert 0, b.toVert 2, b.toVert 3} ∈ H.edges
    · have h0X : {b.toVert 0, b.toVert 2, b.toVert 3} ∈ edgesWithinVertX H :=
        mem_edgesWithinVertX_iff.mpr ⟨h0e, fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption⟩
      have h1not : {b.toVert 1, b.toVert 2, b.toVert 3} ∉ H.edges := fun h1e ↦ by
        have h1X : {b.toVert 1, b.toVert 2, b.toVert 3} ∈ edgesWithinVertX H :=
          mem_edgesWithinVertX_iff.mpr ⟨h1e, fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption⟩
        have h0m : b.toVert 0 ∈ ({b.toVert 1, b.toVert 2, b.toVert 3} : Finset V) :=
          huniq h0X h1X ▸ by simp
        simp [bVNe b 0 1, bVNe b 0 2, bVNe b 0 3] at h0m
      exact isGood_mid_aux hsat (bVNe b 1 2) (bVNe b 2 3) (bVNe b 1 3) h1not
        (badE (by decide) hv hw1X h12) (badE (by decide) hv hw2X h13)
    · exact isGood_mid_aux hsat (bVNe b 0 2) (bVNe b 2 3) (bVNe b 0 3) h0e
        (badE (by decide) hu hw1X h02) (badE (by decide) hu hw2X h03)
  exact ⟨b.toVert 2, b.toVert 3, hw1X, hw2X, bVNe b 2 0, bVNe b 2 1, bVNe b 3 0, bVNe b 3 1,
    bVNe b 2 3, hg23, (b.toEdge (k4ME 2 3)).1, he23_in, bMemL b 2 3, bMemR b 2 3⟩

/-- If `vertB H = ∅`, `2 ≤ H.minDegree`, and some pair of vertices in `vertX H` is good in a
Berge-$K_4$-saturated `3`-graph `H`, then at least `2` hyperedges of `H` lie inside `vertX H`. -/
theorem card_edgesWithinVertX_ge_two_of_isGoodPair_in_vertX [Nonempty V]
    {H : UniformHypergraph 3 V} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ vertX H) (hx₂ : x₂ ∈ vertX H) (hg : IsGoodPair H x₁ x₂) :
    2 ≤ #(edgesWithinVertX H) := by
  by_contra hlt
  have hle1 : #(edgesWithinVertX H) ≤ 1 := by omega
  rcases good_core_step_of_withinVertX_le_one hsat hmin hB hle1 hx₁ hx₂ hg with
    ⟨w₁, w₂, hw₁, hw₂, _, _, _, _, hw12, hgw, e₁, he₁, hw1e, hw2e⟩
  rcases good_core_step_of_withinVertX_le_one hsat hmin hB hle1 hw₁ hw₂ hgw with
    ⟨z₁, z₂, _, _, hz1w1, hz1w2, hz2w1, hz2w2, hz12, _, e₂, he₂, hz1e, hz2e⟩
  have heq : e₁ = e₂ := Finset.card_le_one.mp hle1 e₁ he₁ e₂ he₂
  have hsub : ({w₁, w₂, z₁, z₂} : Finset V) ⊆ e₁ := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hw1e
    · exact hw2e
    · exact heq ▸ hz1e
    · exact heq ▸ hz2e
  have hcard4 : #({w₁, w₂, z₁, z₂} : Finset V) = 4 := by
    rw [card_insert_of_notMem (by simp [hw12, hz1w1.symm, hz2w1.symm]),
      card_insert_of_notMem (by simp [hz1w2.symm, hz2w2.symm]), card_pair hz12]
  have hle3 : #e₁ = 3 := H.edge_card e₁ (mem_edgesWithinVertX_iff.mp he₁).1
  have := card_le_card hsub; omega

/-- If every vertex in `vertX H` has degree `3`, then `vertA1 H = ∅`. -/
theorem vertA1_eq_empty_of_forall_vertX_degree_eq_three [Nonempty V]
    {H : UniformHypergraph 3 V} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅) (hNoA : ¬ ExistsCaseA H)
    (hdeg3 : ∀ x ∈ vertX H, H.degree x = 3) : vertA1 H = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro a₁ ha₁
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have ha₁A := (mem_vertA1_iff.mp ha₁).1
  rcases type2_edges_of_adj_vertA1 hsat hmin hB hNoA ha₁ with
    ⟨a₂, a₃, x₁, x₂, ha₂, ha₃, ha21, ha31, ha23, hx₁, hx₂, hx12, hinc1,
      e₃, _, he3_ne, _, hinc2, _, hty3, _, hx2_e3, _⟩
  have ha₂A := (mem_vertA2_iff.mp ha₂).1; have ha₃A := (mem_vertA2_iff.mp ha₃).1
  have hd1 := degree_eq_two_of_mem_vertA hmin ha₁A
  have hd2 := degree_eq_two_of_mem_vertA hmin ha₂A
  have hd3 := degree_eq_two_of_mem_vertA hmin ha₃A
  have he1H : {a₁, a₂, x₁} ∈ H.edges := (mem_incEdges_iff.mp (by rw [hinc1]; simp)).1
  have he2H : {a₁, a₃, x₂} ∈ H.edges := (mem_incEdges_iff.mp (by rw [hinc1]; simp)).1
  have hnot : {a₁, a₂, x₂} ∉ H.edges := fun hm ↦ by
    rcases mem_pair_iff_aux (hinc1 ▸ mem_incEdges_iff.mpr ⟨hm, by simp⟩) with hEq | hEq
    · exact absurd (hEq.symm ▸ by simp : x₁ ∈ ({a₁, a₂, x₂} : Finset V))
        (by simp [(ne_AX_aux ha₁A hx₁).symm, (ne_AX_aux ha₂A hx₁).symm, hx12])
    · exact absurd (hEq.symm ▸ by simp : a₃ ∈ ({a₁, a₂, x₂} : Finset V))
        (by simp [ha31, ha23.symm, ne_AX_aux ha₃A hx₂])
  have hb12 := (fact1_part2_two hfree ha21.symm (ne_AX_aux ha₁A hx₁) (ne_AX_aux ha₂A hx₁)
    he1H hd1.le hd2.le).1
  have hb1x2 := (fact1_part2_two hfree ha31.symm (ne_AX_aux ha₁A hx₂) (ne_AX_aux ha₃A hx₂)
    he2H hd1.le hd3.le).2.1
  rcases isGoodPair_iff.mp (isGood_mid_aux hsat ha21.symm (ne_AX_aux ha₂A hx₂)
    (ne_AX_aux ha₁A hx₂) hnot hb12 hb1x2) with ⟨b, hb0, hb1⟩
  have hdb := isGoodPair_core_partner_degree_ge_three b
  have h02m := mem_pair_iff_aux (hinc2 ▸ hb0 ▸ bIncL b 0 2)
  have h03m := mem_pair_iff_aux (hinc2 ▸ hb0 ▸ bIncL b 0 3)
  have he3_eq : e₃ = (b.toEdge (k4ME 0 2)).1 ∨ e₃ = (b.toEdge (k4ME 0 3)).1 := by
    rcases h02m with h1 | h1 <;> rcases h03m with h2 | h2
    · exact absurd (h1.trans h2.symm) (bENe b (k4ME 0 2) (k4ME 0 3))
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
    · exact absurd (h1.trans h2.symm) (bENe b (k4ME 0 2) (k4ME 0 3))
  have he3_12 : e₃ ≠ (b.toEdge (k4ME 1 2)).1 := he3_eq.elim
    (fun h ↦ h ▸ bENe b (k4ME 0 2) (k4ME 1 2)) (fun h ↦ h ▸ bENe b (k4ME 0 3) (k4ME 1 2))
  have he3_13 : e₃ ≠ (b.toEdge (k4ME 1 3)).1 := he3_eq.elim
    (fun h ↦ h ▸ bENe b (k4ME 0 2) (k4ME 1 3)) (fun h ↦ h ▸ bENe b (k4ME 0 3) (k4ME 1 3))
  have he3_e2 : e₃ ≠ {a₁, a₃, x₂} := fun h ↦ by
    have ht1 : IsType1Edge H {a₁, a₃, x₂} := (mem_vertA1_iff.mp ha₁).2 _ (hinc1 ▸ by simp)
    exact not_isType1Edge_and_isType2Edge ⟨ht1, h ▸ hty3⟩
  have he2_12 : {a₁, a₃, x₂} ≠ (b.toEdge (k4ME 1 2)).1 := fun h ↦ by
    have hm : b.toVert 2 ∈ ({a₁, a₃, x₂} : Finset V) := h ▸ bMemR b 1 2
    simp only [mem_insert, mem_singleton] at hm
    have hwX : b.toVert 2 ∈ vertX H := mem_vertX_iff.mpr hdb.1
    rcases hm with h' | h' | h'
    · exact ne_AX_aux ha₁A hwX h'.symm
    · exact ne_AX_aux ha₃A hwX h'.symm
    · exact (bVNe b 1 2) (hb1.trans h'.symm)
  have he2_13 : {a₁, a₃, x₂} ≠ (b.toEdge (k4ME 1 3)).1 := fun h ↦ by
    have hm : b.toVert 3 ∈ ({a₁, a₃, x₂} : Finset V) := h ▸ bMemR b 1 3
    simp only [mem_insert, mem_singleton] at hm
    have hwX : b.toVert 3 ∈ vertX H := mem_vertX_iff.mpr hdb.2
    rcases hm with h' | h' | h'
    · exact ne_AX_aux ha₁A hwX h'.symm
    · exact ne_AX_aux ha₃A hwX h'.symm
    · exact (bVNe b 1 3) (hb1.trans h'.symm)
  have hsub : ({e₃, {a₁, a₃, x₂}, (b.toEdge (k4ME 1 2)).1, (b.toEdge (k4ME 1 3)).1} :
      Finset (Finset V)) ⊆ H.incEdges x₂ := fun g hg ↦ by
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact mem_incEdges_iff.mpr ⟨(isType2Edge_iff.mp hty3).1, hx2_e3⟩
    · exact mem_incEdges_iff.mpr ⟨he2H, by simp⟩
    · exact hb1 ▸ bIncL b 1 2
    · exact hb1 ▸ bIncL b 1 3
  have hcard4 : #({e₃, {a₁, a₃, x₂}, (b.toEdge (k4ME 1 2)).1, (b.toEdge (k4ME 1 3)).1} :
      Finset (Finset V)) = 4 := by
    rw [card_insert_of_notMem (by simp [he3_e2, he3_12, he3_13]),
      card_insert_of_notMem (by simp [he2_12, he2_13]), card_pair (bENe b (k4ME 1 2) (k4ME 1 3))]
  have hle := card_le_card hsub; rw [hcard4, ← degree_def, hdeg3 x₂ hx₂] at hle; omega

end VertXStructural

/-! ### Order-$6$ classification completeness (`tableOrder6List_complete`) -/

section Order6Complete

private lemma small_fin_partition_summary {n : ℕ} [NeZero n] {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hNoA : ¬ ExistsCaseA H) :
    #(vertX H) + #(vertA H) = n ∧
      #H.edges = #(edgesMeetingVertA H) + #(edgesWithinVertX H) ∧
      4 * #(vertA H) ≤ 3 * #(edgesMeetingVertA H) := by
  have hAX := card_vertX_add_card_vertA_of_vertB_eq_empty hB
  rw [Fintype.card_fin] at hAX
  exact ⟨hAX, card_edges_eq_meetingVertA_add_withinVertX hB,
    claim3_6_card_edges_ge_vertA hsat hmin hB hNoA⟩

private lemma exists_deg_zero_of_order6_card_five {H : UniformHypergraph 3 (Fin 6)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hcard : #H.edges = 5) :
    ∃ v₀ : Fin 6, H.degree v₀ = 0 := by
  by_contra hno; push Not at hno
  have hmin : 2 ≤ H.minDegree := le_minDegree_of_forall_le_degree fun v ↦ by
    have h0 := hno v; have h1 := not_exists_deg_one_of_six hsat (by omega) v; omega
  have hB := lem_vertB_eq_empty hsat hmin (by decide)
  have hNoA := lem_case_a_impossible_of_lt hsat hmin hB (by rw [Fintype.card_fin]; omega)
  have hA_ge3 : 3 ≤ #(vertA H) := by
    by_contra hlt
    have := card_edges_ge_of_card_vertA_le_two hB hmin (by omega)
    rw [Fintype.card_fin] at this; omega
  obtain ⟨hAX, hEsplit, hc36⟩ := small_fin_partition_summary hsat hmin hB hNoA
  have hA3 : #(vertA H) = 3 := by omega
  have hX3 : #(vertX H) = 3 := by omega
  have hdeg3 : ∀ x ∈ vertX H, H.degree x = 3 :=
    forall_vertX_degree_eq_three hmin hB (by omega)
  have hnoGoodX : ∀ x ∈ vertX H, ∀ y ∈ vertX H, ¬ IsGoodPair H x y := fun x hx y hy hg ↦ by
    have := card_vertX_ge_four_of_isGoodPair_in_vertX hx hy hg; omega
  have hEX1 : 1 ≤ #(edgesWithinVertX H) := by
    have := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hnoGoodX
    rw [hX3] at this; exact this
  have hEA4 : #(edgesMeetingVertA H) = 4 := by omega
  have hAparts := card_vertA_eq_sum_parts hsat hmin hB hNoA
  have hA2 := card_vertA2_eq_two_mul_card_vertA1 hsat hmin hB hNoA
  have h2EA := two_mul_card_edgesMeetingVertA_eq hsat hmin hB hNoA
  have hA1_pos : 1 ≤ #(vertA1 H) := by omega
  rw [vertA1_eq_empty_of_forall_vertX_degree_eq_three hsat hmin hB hNoA hdeg3,
    card_empty] at hA1_pos
  omega

private def castSuccEmb5 : Fin 5 ↪ Fin 6 := ⟨Fin.castSucc, Fin.castSucc_injective 5⟩

private def liftPerm5to6 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun := Fin.lastCases 5 (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases 5 (fun i ↦ (σ.symm i).castSucc)
  left_inv x := by refine Fin.lastCases rfl (fun i ↦ by simp) x
  right_inv x := by refine Fin.lastCases rfl (fun i ↦ by simp) x

private lemma mapEmb_iso_of_iso {H₁ H₂ : UniformHypergraph 3 (Fin 5)} (e : H₁.Iso H₂) :
    (H₁.mapEmb castSuccEmb5).IsIso (H₂.mapEmb castSuccEmb5) := by
  let τ := liftPerm5to6 e.toEquiv
  have hτ_cast : ∀ i : Fin 5, τ i.castSucc = (e i).castSucc := fun i ↦ by
    simp [τ, liftPerm5to6]
  have hmap : ∀ f : Finset (Fin 5),
      (f.map castSuccEmb5).map τ.toEmbedding = (f.map e.toEquiv.toEmbedding).map castSuccEmb5 :=
    fun f ↦ by
      ext x; simp only [mem_map, castSuccEmb5, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨e i, ⟨i, hi, rfl⟩, (hτ_cast i).symm⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, hτ_cast i⟩
  refine isIso_iff.mpr ⟨{ toEquiv := τ, mem_edges_iff := fun g _ ↦ ?_ }⟩
  simp only [mem_mapEmb_edges_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.map e.toEquiv.toEmbedding, e.map_mem_edges_iff.mpr hf, (hmap f).symm⟩
  · rintro ⟨f₂, hf₂, hEq⟩
    let f₁ := f₂.map e.symm.toEquiv.toEmbedding
    have hf₁ : f₁ ∈ H₁.edges := e.symm.map_mem_edges_iff.mpr hf₂
    have hf₂_eq : f₁.map e.toEquiv.toEmbedding = f₂ := by
      ext y; simp only [f₁, mem_map, Equiv.coe_toEmbedding, Iso.symm_toEquiv]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by
          rw [Equiv.apply_symm_apply] at hy; exact hy ▸ hz,
        fun hy ↦ ⟨e.toEquiv.symm y, ⟨y, hy, rfl⟩, e.toEquiv.apply_symm_apply y⟩⟩
    exact ⟨f₁, hf₁, Finset.map_injective τ.toEmbedding (by rw [hmap f₁, hf₂_eq, hEq])⟩

private lemma mapEmb_castSucc_mkHypergraphFromTriples (ts : List (Fin 5 × Fin 5 × Fin 5))
    (hts : ts.all (fun t ↦ decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true)
    (hts' : (ts.map fun t ↦ (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc)).all
      (fun t ↦ decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true) :
    (mkHypergraphFromTriples ts hts).mapEmb castSuccEmb5 =
      mkHypergraphFromTriples (ts.map fun t ↦ (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc))
        hts' := by
  ext e
  simp only [mem_mapEmb_edges_iff, mem_mkHypergraphFromTriples_edges_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by simp [castSuccEmb5]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨{t.1, t.2.1, t.2.2}, ⟨t, ht, rfl⟩, by simp [castSuccEmb5]⟩

private lemma not_sat_addIso_order5 (H : UniformHypergraph 3 (Fin 5))
    (hH : H = order5No1 ∨ H = order5No2 ∨ H = order5No3 ∨ H = order5No4 ∨ H = order5No5) :
    ¬ (H.mapEmb castSuccEmb5).IsBergeSaturated bergeK4Graph := by
  have chk : ∀ ts : List (Fin 5 × Fin 5 × Fin 5),
      ∀ hts : ts.all (fun t ↦ decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true,
      ∀ hts' : (ts.map fun t ↦ (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc)).all
        (fun t ↦ decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true,
      decideBergeK4Saturated
        (mkHypergraphFromTriples
          (ts.map fun t ↦ (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc)) hts') = false →
      ¬ ((mkHypergraphFromTriples ts hts).mapEmb castSuccEmb5).IsBergeSaturated bergeK4Graph :=
    fun ts hts hts' hf hs ↦ by
      rw [mapEmb_castSucc_mkHypergraphFromTriples ts hts hts'] at hs
      rw [decideBergeK4Saturated_eq_true_iff.mpr hs] at hf
      exact Bool.noConfusion hf
  rcases hH with rfl | rfl | rfl | rfl | rfl
  · rw [order5No1_def]; exact chk _ _ (by decide) (by decide)
  · rw [order5No2_def]; exact chk _ _ (by decide) (by decide)
  · rw [order5No3_def]; exact chk _ _ (by decide) (by decide)
  · rw [order5No4_def]; exact chk _ _ (by decide) (by decide)
  · rw [order5No5_def]; exact chk _ _ (by decide) (by decide)

/-- Completeness of the Order-$6$ classification: every $5$-edge Berge-$K_4$-saturated $3$-graph
on `Fin 6` is isomorphic to `order6No1`. -/
theorem tableOrder6List_complete (H : UniformHypergraph 3 (Fin 6))
    (hsat : H.IsBergeSaturated bergeK4Graph) (hcard : #H.edges = 5) : H.IsIso order6No1 := by
  rcases exists_deg_zero_of_order6_card_five hsat hcard with ⟨v₀, hv₀⟩
  let H₁ := H.mapEquiv (Equiv.swap v₀ 5)
  have hiso1 : H.IsIso H₁ := isIso_iff.mpr ⟨isoMapEquiv (Equiv.swap v₀ 5) H⟩
  have hsat1 : H₁.IsBergeSaturated bergeK4Graph :=
    (isoMapEquiv (Equiv.swap v₀ 5) H).isBergeSaturated_iff.mp hsat
  have hcard1 : #H₁.edges = 5 := by rw [card_edges_mapEquiv, hcard]
  have hd5 : H₁.degree 5 = 0 := by
    have hEq := (isoMapEquiv (Equiv.swap v₀ 5) H).degree_eq v₀
    rw [isoMapEquiv_apply, Equiv.swap_apply_left] at hEq
    exact hEq.trans hv₀
  have hnot5 : ∀ e ∈ H₁.edges, (5 : Fin 6) ∉ e := fun e he h5 ↦ by
    have hpos : 0 < H₁.degree 5 :=
      degree_def H₁ 5 ▸ card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, h5⟩⟩
    omega
  let pre5 (e : Finset (Fin 6)) : Finset (Fin 5) :=
    (univ : Finset (Fin 5)).filter fun i ↦ i.castSucc ∈ e
  have hmap_pre : ∀ e ∈ H₁.edges, (pre5 e).map castSuccEmb5 = e := fun e he ↦ by
    ext x; simp only [mem_map, pre5, mem_filter, mem_univ, true_and, castSuccEmb5,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ?_⟩
    refine Fin.lastCases (fun h ↦ absurd h (hnot5 e he)) (fun i hi ↦ ⟨i, hi, rfl⟩) x hx
  let H₅ : UniformHypergraph 3 (Fin 5) :=
    { edges := H₁.edges.image pre5
      edge_card := fun f hf ↦ by
        rcases mem_image.mp hf with ⟨e, he, rfl⟩
        rw [← card_map castSuccEmb5, hmap_pre e he, H₁.edge_card e he] }
  have hH1_eq : H₁ = H₅.mapEmb castSuccEmb5 := by
    ext e; rw [mem_mapEmb_edges_iff]; constructor
    · intro he; exact ⟨pre5 e, mem_image_of_mem pre5 he, hmap_pre e he⟩
    · rintro ⟨f, hf, rfl⟩
      rcases mem_image.mp hf with ⟨e', he', rfl⟩
      rwa [hmap_pre e' he']
  have hcard5 : #H₅.edges = 5 := by
    have := card_edges_mapEmb castSuccEmb5 H₅; rw [← hH1_eq, hcard1] at this; exact this.symm
  rcases exists_iso_tableOrder5List H₅ hcard5 with ⟨G, hG, h5iso⟩
  rcases isIso_iff.mp h5iso with ⟨e5⟩
  have hGiso : H₁.IsIso (G.mapEmb castSuccEmb5) := hH1_eq ▸ mapEmb_iso_of_iso e5
  have hGsat : (G.mapEmb castSuccEmb5).IsBergeSaturated bergeK4Graph := by
    rcases isIso_iff.mp hGiso with ⟨e6⟩; exact e6.isBergeSaturated_iff.mp hsat1
  rw [tableOrder5List_def] at hG
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hGsat (not_sat_addIso_order5 _ (Or.inl rfl))
  · exact absurd hGsat (not_sat_addIso_order5 _ (Or.inr (Or.inl rfl)))
  · exact absurd hGsat (not_sat_addIso_order5 _ (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hGsat (not_sat_addIso_order5 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact absurd hGsat (not_sat_addIso_order5 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · have h6eq : order5No6.mapEmb castSuccEmb5 = order6No1 :=
      UniformHypergraph.ext order6No1_isIso_order5No6_addIsolated.1.symm
    exact hiso1.trans (h6eq ▸ hGiso)

/-- Unique isomorphism characterization for `tableOrder6List`. -/
theorem existsUnique_iso_tableOrder6List (H : UniformHypergraph 3 (Fin 6))
    (hsat : H.IsBergeSaturated bergeK4Graph) (hcard : #H.edges = 5) :
    ∃! H', H' ∈ tableOrder6List ∧ H.IsIso H' := by
  refine ⟨order6No1, ⟨by rw [tableOrder6List_def]; simp,
    tableOrder6List_complete H hsat hcard⟩, fun H' ⟨hH', _⟩ ↦ ?_⟩
  rw [tableOrder6List_def, List.mem_singleton] at hH'; exact hH'

end Order6Complete

/-! ### Order-$7$ lower bound and exact saturation number -/

section Order7LowerBound

/-- Every Berge-$K_4$-saturated `3`-graph on `Fin 7` has at least `7` hyperedges. -/
theorem seven_le_card_edges_of_isBergeSaturated_seven {H : UniformHypergraph 3 (Fin 7)}
    (hsat : H.IsBergeSaturated bergeK4Graph) : 7 ≤ #H.edges := by
  by_contra hlt; push Not at hlt
  have hge5 := card_edges_ge_five_of_isBergeSaturated (by decide) hsat
  have hmin := lem2_delta_ge_two_of_card_edges_le (by decide) hsat (by omega)
  have hB := lem_vertB_eq_empty hsat hmin (by decide)
  have hNoA := lem_case_a_impossible_of_lt hsat hmin hB (by rw [Fintype.card_fin]; omega)
  have hA_ge3 : 3 ≤ #(vertA H) := by
    by_contra hA; have := card_edges_ge_of_card_vertA_le_two hB hmin (by omega)
    rw [Fintype.card_fin] at this; omega
  have hAX := card_vertX_add_card_vertA_of_vertB_eq_empty hB
  rw [Fintype.card_fin] at hAX
  have hEsplit := card_edges_eq_meetingVertA_add_withinVertX hB
  have hc36 := claim3_6_card_edges_ge_vertA hsat hmin hB hNoA
  have hsum := sum_vertX_degree_eq hmin hB
  have hXdeg := sum_const_mul_le_aux (vertX H) H.degree 3 fun _ hx ↦ mem_vertX_iff.mp hx
  have hE6 : #H.edges = 6 := by omega
  rcases (by omega : #(vertA H) = 4 ∨ #(vertA H) = 3) with hA4 | hA3
  · have hX3 : #(vertX H) = 3 := by omega
    have hnoG : ∀ x ∈ vertX H, ∀ y ∈ vertX H, ¬ IsGoodPair H x y := fun x hx y hy hg ↦ by
      have := card_vertX_ge_four_of_isGoodPair_in_vertX hx hy hg; omega
    have hEX1 := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hnoG
    have : Nat.choose 3 3 = 1 := by decide
    rw [hX3] at hEX1; omega
  · have hX4 : #(vertX H) = 4 := by omega
    by_cases hex : ∃ x₁ ∈ vertX H, ∃ x₂ ∈ vertX H, IsGoodPair H x₁ x₂
    · rcases hex with ⟨x₁, hx₁, x₂, hx₂, hg⟩
      have hEX2 := card_edgesWithinVertX_ge_two_of_isGoodPair_in_vertX hsat hmin hB hx₁ hx₂ hg
      have hT := type1_type2_counts hmin hB
      have h5 := card_type2_add_withinVertX_ge_five hB hx₁ hx₂ hg
      omega
    · push Not at hex
      have hEX4 := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hex
      have : Nat.choose 4 3 = 4 := by decide
      rw [hX4] at hEX4; omega

/-- Lower bound $7 \le \mathrm{sat}_3(7, \mathrm{Berge}\text{-}K_4)$. -/
theorem seven_le_bergeSaturationNumber_seven :
    7 ≤ bergeSaturationNumber 3 7 bergeK4Graph := by
  rw [bergeSaturationNumber_def]
  rcases exists_isBergeSaturated_of_ne_bot bergeK4Graph_ne_bot 3 7 with ⟨H₀, hsat₀⟩
  refine le_csInf ⟨#H₀.edges, H₀, hsat₀, rfl⟩ ?_
  rintro _ ⟨H, hsat, rfl⟩
  exact seven_le_card_edges_of_isBergeSaturated_seven hsat

/-- Exact saturation number $\mathrm{sat}_3(7, \mathrm{Berge}\text{-}K_4) = 7$. -/
theorem bergeSaturationNumber_seven_eq_seven :
    bergeSaturationNumber 3 7 bergeK4Graph = 7 :=
  le_antisymm (bergeSaturationNumber_le_self (by decide)) seven_le_bergeSaturationNumber_seven

end Order7LowerBound

/-! ### Order-$8$ lower bound: `Fin 5` six-edge reduction and exact saturation number -/

section Order8LowerBound

private def fin5Pairs : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private def fin5Triples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

private def canonEX5 : List ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  [((0,1,2),(0,1,3)), ((0,1,2),(0,3,4)), ((0,1,2),(1,2,3)), ((0,1,2),(2,3,4)), ((1,2,3),(1,2,4))]

private def allSorted4Check (p : List (Fin 10) → Bool) : Bool :=
  let r := List.finRange 10
  r.all fun a₀ ↦ r.all fun a₁ ↦ !decide (a₀ ≤ a₁) ||
    r.all fun a₂ ↦ !decide (a₁ ≤ a₂) ||
      r.all fun a₃ ↦ !decide (a₂ ≤ a₃) || p [a₀, a₁, a₂, a₃]

private lemma allSorted4Check_eq_true {p : List (Fin 10) → Bool}
    (h : allSorted4Check p = true) {s : List (Fin 10)}
    (hlen : s.length = 4) (hs : s.Pairwise (· ≤ ·)) : p s = true := by
  rcases s with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hs
  rcases hs with ⟨⟨h01, _, _⟩, ⟨h12, _⟩, h23, _⟩
  simp only [allSorted4Check, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
  have h1 := (h a₀ a₁).resolve_left (not_lt_of_ge h01)
  have h2 := (h1 a₂).resolve_left (not_lt_of_ge h12)
  exact (h2 a₃).resolve_left (not_lt_of_ge h23)

private def perm5Fix0List : List (Equiv.Perm (Fin 5)) :=
  let rec inserts (x : Fin 5) : List (Fin 5) → List (List (Fin 5))
    | [] => [[x]]
    | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)
  let rec perms : List (Fin 5) → List (List (Fin 5))
    | [] => [[]]
    | x :: xs => (perms xs).flatMap (inserts x)
  (perms [1, 2, 3, 4]).map fun l ↦
    let f (i : Fin 5) : Fin 5 := if i = 0 then 0 else l.getD (i.1 - 1) 0
    let g (x : Fin 5) : Fin 5 :=
      if x = 0 then 0 else ((List.finRange 5).find? fun i ↦ f i == x).getD 0
    if h : (List.finRange 5).all (fun i ↦ decide (g (f i) = i ∧ f (g i) = i)) = true then
      { toFun := f, invFun := g,
        left_inv := fun i ↦ (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))).1,
        right_inv := fun i ↦ (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))).2 }
    else 1

private def tripleToFinset5 (t : Fin 5 × Fin 5 × Fin 5) : Finset (Fin 5) := {t.1, t.2.1, t.2.2}
private def pairToFinset5 (p : Fin 5 × Fin 5) : Finset (Fin 5) := {p.1, p.2}

private lemma exists_perm5_canonEX5 {f₁ f₂ : Finset (Fin 5)} (hc1 : #f₁ = 3) (hc2 : #f₂ = 3)
    (hne : f₁ ≠ f₂) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = 0 ∧
      ∃ c ∈ canonEX5,
        (f₁.map σ.toEmbedding = tripleToFinset5 c.1 ∧
          f₂.map σ.toEmbedding = tripleToFinset5 c.2) ∨
        (f₁.map σ.toEmbedding = tripleToFinset5 c.2 ∧
          f₂.map σ.toEmbedding = tripleToFinset5 c.1) := by
  have hcov : ∀ f : Finset (Fin 5), #f = 3 → ∃ t ∈ fin5Triples, tripleToFinset5 t = f := by
    intro f hf
    have hmem : f ∈ allTriplesList 5 := mem_allTriplesList_iff.mpr hf
    exact (by decide : ∀ g ∈ allTriplesList 5, ∃ t ∈ fin5Triples, tripleToFinset5 t = g) f hmem
  rcases hcov f₁ hc1 with ⟨t₁, ht₁, rfl⟩
  rcases hcov f₂ hc2 with ⟨t₂, ht₂, rfl⟩
  have hchk : fin5Triples.all (fun a ↦ fin5Triples.all fun b ↦
      decide (tripleToFinset5 a = tripleToFinset5 b) ||
      perm5Fix0List.any fun σ ↦ decide (σ 0 = 0) && canonEX5.any fun c ↦
        let fa := (tripleToFinset5 a).image σ; let fb := (tripleToFinset5 b).image σ
        decide ((fa = tripleToFinset5 c.1 ∧ fb = tripleToFinset5 c.2) ∨
          (fa = tripleToFinset5 c.2 ∧ fb = tripleToFinset5 c.1))) = true := by decide
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hchk t₁ ht₁) t₂ ht₂
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hrow
  rcases hrow.resolve_left hne with ⟨σ, _, hσ0, c, hc, hEq⟩
  refine ⟨σ, hσ0, c, hc, ?_⟩
  simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hEq

private def tripleToList (t : Fin 5 × Fin 5 × Fin 5) : List (Fin 5) := [t.1, t.2.1, t.2.2]
private def pairAt (i : Fin 10) : Fin 5 × Fin 5 := fin5Pairs.getD i.1 (0, 1)

private def degCheck5 (c₁ c₂ : Fin 5 × Fin 5 × Fin 5) (idxs : List (Fin 10)) : Bool :=
  let l₁ := tripleToList c₁; let l₂ := tripleToList c₂
  let ps := idxs.map pairAt
  (List.finRange 5).all fun x ↦
    let d := (if l₁.contains x then 1 else 0) + (if l₂.contains x then 1 else 0) +
      (ps.filter fun p ↦ p.1 == x || p.2 == x).length
    d == if x == 0 then 2 else 3

private def has5Match (c0 c1 c2 c3 c4 : List (Fin 6)) : Bool :=
  c0.any fun i0 ↦
  c1.any fun i1 ↦ i1 != i0 &&
  c2.any fun i2 ↦ i2 != i0 && i2 != i1 &&
  c3.any fun i3 ↦ i3 != i0 && i3 != i1 && i3 != i2 &&
  c4.any fun i4 ↦ i4 != i0 && i4 != i1 && i4 != i2 && i4 != i3

private def edge6Contains (c₁ c₂ : Fin 5 × Fin 5 × Fin 5) (idxs : List (Fin 10))
    (i : Fin 6) (x : Fin 5) : Bool :=
  if i.1 = 0 then (tripleToList c₁).contains x
  else if i.1 = 1 then (tripleToList c₂).contains x
  else let p := pairAt (idxs.getD (i.1 - 2) 0); p.1 == x || p.2 == x

private def absGoodBool5 (c₁ c₂ : Fin 5 × Fin 5 × Fin 5) (idxs : List (Fin 10))
    (u v : Fin 5) : Bool :=
  let ps := idxs.map pairAt
  !(ps.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) &&
  (List.finRange 5).any fun w₁ ↦ w₁ != u && w₁ != v &&
  (List.finRange 5).any fun w₂ ↦ w₂ != u && w₂ != v && w₂ != w₁ &&
    let cov (a b : Fin 5) : List (Fin 6) := (List.finRange 6).filter fun i ↦
      edge6Contains c₁ c₂ idxs i a && edge6Contains c₁ c₂ idxs i b
    has5Match (cov u w₁) (cov u w₂) (cov v w₁) (cov v w₂) (cov w₁ w₂)

private def hasMissedTriple5 (c₁ c₂ : Fin 5 × Fin 5 × Fin 5) (idxs : List (Fin 10)) : Bool :=
  fin5Triples.any fun tr ↦
    !(tr == c₁ || tr == c₂) &&
    !absGoodBool5 c₁ c₂ idxs tr.1 tr.2.1 &&
    !absGoodBool5 c₁ c₂ idxs tr.2.1 tr.2.2 &&
    !absGoodBool5 c₁ c₂ idxs tr.1 tr.2.2

private lemma canonEX5_all_have_missed_triple :
    canonEX5.all (fun c ↦ allSorted4Check fun idxs ↦
      !degCheck5 c.1 c.2 idxs || hasMissedTriple5 c.1 c.2 idxs) = true := by decide

private lemma fin5_no_saturated_6edges (f₁ f₂ : Finset (Fin 5)) (t : Fin 4 → Finset (Fin 5))
    (hf1 : #f₁ = 3) (hf2 : #f₂ = 3) (hfne : f₁ ≠ f₂) (ht2 : ∀ i : Fin 4, #(t i) = 2)
    (hdeg : ∀ x : Fin 5, (if x ∈ f₁ then 1 else 0) + (if x ∈ f₂ then 1 else 0) +
      #(univ.filter fun i : Fin 4 ↦ x ∈ t i) = if x = 0 then 2 else 3)
    (good : Fin 5 → Fin 5 → Prop)
    (hgood_not_t : ∀ u v : Fin 5, good u v → ∀ i : Fin 4, t i ≠ {u, v})
    (hgood_match : ∀ u v : Fin 5, good u v → u ≠ v ∧
      ∃ w₁ w₂ : Fin 5, w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v ∧ w₁ ≠ w₂ ∧
        let E : Fin 6 → Finset (Fin 5) := ![f₁, f₂, t 0, t 1, t 2, t 3]
        ∃ g : Fin 5 ↪ Fin 6,
          u ∈ E (g 0) ∧ w₁ ∈ E (g 0) ∧ u ∈ E (g 1) ∧ w₂ ∈ E (g 1) ∧
          v ∈ E (g 2) ∧ w₁ ∈ E (g 2) ∧ v ∈ E (g 3) ∧ w₂ ∈ E (g 3) ∧
          w₁ ∈ E (g 4) ∧ w₂ ∈ E (g 4)) :
    ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ {a, b, c} ≠ f₁ ∧ {a, b, c} ≠ f₂ ∧
      ¬ good a b ∧ ¬ good b c ∧ ¬ good a c := by
  rcases exists_perm5_canonEX5 hf1 hf2 hfne with ⟨σ, hσ0, ⟨c₁, c₂⟩, hc_mem, hcanon⟩
  have hf_map : (f₁.map σ.toEmbedding = tripleToFinset5 c₁ ∧
      f₂.map σ.toEmbedding = tripleToFinset5 c₂) ∨
      (f₁.map σ.toEmbedding = tripleToFinset5 c₂ ∧ f₂.map σ.toEmbedding = tripleToFinset5 c₁) :=
    hcanon
  have hpair_cov : ∀ s : Finset (Fin 5), #s = 2 → ∃ j : Fin 10, pairToFinset5 (pairAt j) = s := by
    intro s hs
    have hmem : s ∈ (univ : Finset (Fin 5)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, hs⟩
    exact (by decide : ∀ s ∈ (univ : Finset (Fin 5)).powersetCard 2,
      ∃ j : Fin 10, pairToFinset5 (pairAt j) = s) s hmem
  have hti2 : ∀ i : Fin 4, #((t i).map σ.toEmbedding) = 2 := fun i ↦ by rw [card_map]; exact ht2 i
  choose idx hidx using fun i : Fin 4 ↦ hpair_cov ((t i).map σ.toEmbedding) (hti2 i)
  let raw : List (Fin 10) := [idx 0, idx 1, idx 2, idx 3]
  let idxs : List (Fin 10) := raw.mergeSort (· ≤ ·)
  have hperm : idxs.Perm raw := List.mergeSort_perm raw (· ≤ ·)
  have hlen_idxs : idxs.length = 4 := by rw [hperm.length_eq]; rfl
  have hsorted : idxs.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) raw
  have hmem_tlist : ∀ (tr : Fin 5 × Fin 5 × Fin 5) (x : Fin 5),
      (tripleToList tr).contains x = true ↔ x ∈ tripleToFinset5 tr := fun tr x ↦ by
    simp [tripleToList, tripleToFinset5]
  have hmem_pairAt : ∀ (j : Fin 10) (x : Fin 5),
      ((pairAt j).1 == x || (pairAt j).2 == x) = true ↔ x ∈ pairToFinset5 (pairAt j) := fun j x ↦ by
    simp only [pairToFinset5, Bool.or_eq_true, beq_iff_eq, mem_insert, mem_singleton]
    exact or_congr eq_comm eq_comm
  have hdeg_idxs : degCheck5 c₁ c₂ idxs = true := by
    rw [degCheck5, List.all_eq_true]; intro x _
    simp only [beq_iff_eq]
    have hcnt_t : ((idxs.map pairAt).filter fun p ↦ p.1 == x || p.2 == x).length =
        #(univ.filter fun i : Fin 4 ↦ σ.symm x ∈ t i) := by
      have hp1 : ((idxs.map pairAt).filter fun p ↦ p.1 == x || p.2 == x).length =
          ((raw.map pairAt).filter fun p ↦ p.1 == x || p.2 == x).length :=
        ((hperm.map pairAt).filter _).length_eq
      rw [hp1]
      have hraw_eq : (raw.map pairAt) = (List.finRange 4).map (fun i ↦ pairAt (idx i)) := by rfl
      rw [hraw_eq, List.filter_map, List.length_map]
      dsimp only [Function.comp_def]
      have hfin : ((List.finRange 4).filter fun i ↦
          (pairAt (idx i)).1 == x || (pairAt (idx i)).2 == x).length =
          #(univ.filter fun i : Fin 4 ↦ (pairAt (idx i)).1 == x || (pairAt (idx i)).2 == x) := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
        congr 1; ext i; simp
      rw [hfin]; congr 1; ext i
      simp only [mem_filter, mem_univ, true_and, hmem_pairAt, hidx i, mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, hEq⟩ ↦ (σ.symm_apply_eq.mpr hEq.symm) ▸ hy,
        fun hy ↦ ⟨σ.symm x, hy, σ.apply_symm_apply x⟩⟩
    have hx_f : ∀ f : Finset (Fin 5), x ∈ f.map σ.toEmbedding ↔ σ.symm x ∈ f := fun f ↦ by
      simp only [mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, hEq⟩ ↦ (σ.symm_apply_eq.mpr hEq.symm) ▸ hy,
        fun hy ↦ ⟨σ.symm x, hy, σ.apply_symm_apply x⟩⟩
    have hsum_f : (if (tripleToList c₁).contains x then 1 else 0) +
        (if (tripleToList c₂).contains x then 1 else 0) =
        (if σ.symm x ∈ f₁ then 1 else 0) + (if σ.symm x ∈ f₂ then 1 else 0) := by
      simp only [hmem_tlist]
      rcases hf_map with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [← h1, ← h2, hx_f]
      · simp only [← h1, ← h2, hx_f, add_comm]
    rw [hsum_f, hcnt_t, hdeg (σ.symm x)]
    have hx_iff : x = 0 ↔ σ.symm x = 0 :=
      ⟨fun h ↦ by subst h; exact σ.symm_apply_eq.mpr hσ0.symm,
       fun h ↦ by rw [← σ.apply_symm_apply x, h, hσ0]⟩
    simp only [hx_iff]
  have hmissed : hasMissedTriple5 c₁ c₂ idxs = true := by
    have hc_ok := allSorted4Check_eq_true
      (List.all_eq_true.mp canonEX5_all_have_missed_triple _ hc_mem) hlen_idxs hsorted
    simp only [Bool.or_eq_true, Bool.not_eq_true', hdeg_idxs, Bool.true_eq_false, false_or] at hc_ok
    exact hc_ok
  simp only [hasMissedTriple5, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hmissed
  rcases hmissed with ⟨tr, htr_mem, ⟨⟨⟨htr_ne1, htr_ne2⟩, hbad12⟩, hbad23⟩, hbad13⟩
  have htr_lt : tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 := by
    have h : fin5Triples.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h tr htr_mem)
  have hcanon_lt : ∀ c ∈ canonEX5, (c.1.1 < c.1.2.1 ∧ c.1.2.1 < c.1.2.2) ∧
      (c.2.1 < c.2.2.1 ∧ c.2.2.1 < c.2.2.2) := by decide
  have hc_lt := hcanon_lt (c₁, c₂) hc_mem
  have htriple_ne : ∀ {s t : Fin 5 × Fin 5 × Fin 5}, s.1 < s.2.1 → s.2.1 < s.2.2 →
      t.1 < t.2.1 → t.2.1 < t.2.2 → s ≠ t → tripleToFinset5 s ≠ tripleToFinset5 t := by
    intro s t hs1 hs2 ht1 ht2 hne hEq
    exact hne (by
      have h1 : ∀ a b c d e f : Fin 5, a < b → b < c → d < e → e < f →
          ({a, b, c} : Finset (Fin 5)) = {d, e, f} → (a, b, c) = (d, e, f) := by decide
      exact h1 s.1 s.2.1 s.2.2 t.1 t.2.1 t.2.2 hs1 hs2 ht1 ht2 hEq)
  have htr_ne_c1 := htriple_ne htr_lt.1 htr_lt.2 hc_lt.1.1 hc_lt.1.2 htr_ne1
  have htr_ne_c2 := htriple_ne htr_lt.1 htr_lt.2 hc_lt.2.1 hc_lt.2.2 htr_ne2
  -- Build a bijection `π : Fin 4 ≃ Fin 4` such that `idxs[π i] = idx i`
  have hex_perm4 : ∃ π : Equiv.Perm (Fin 4), ∀ i : Fin 4, idxs.getD (π i).1 0 = idx i := by
    have hnd_eq : ∀ {n : ℕ} {l₁ l₂ : List (Fin 10)}, l₁.Perm l₂ → l₁.length = n →
        ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, l₁.getD (π i).1 0 = l₂.getD i.1 0 := by
      intro n l₁ l₂ hp
      induction hp generalizing n with
      | nil =>
        intro hn; subst hn; exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
      | @cons x l₁ l₂ _ ih =>
        intro hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
        obtain ⟨π, hπ⟩ := ih (by simp at hn; omega)
        refine ⟨⟨Fin.cases 0 (fun i ↦ (π i).succ), Fin.cases 0 (fun i ↦ (π.symm i).succ),
          fun i ↦ Fin.cases rfl (fun j ↦ by simp) i,
          fun i ↦ Fin.cases rfl (fun j ↦ by simp) i⟩, fun i ↦ ?_⟩
        refine Fin.cases rfl (fun j ↦ ?_) i
        simpa using hπ j
      | @swap x y l =>
        intro hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
        let i₁ : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
        refine ⟨Equiv.swap 0 i₁, fun i ↦ ?_⟩
        rcases i with ⟨_ | _ | k, hk⟩
        · simp [Equiv.swap_apply_left, i₁]
        · have h1 : (⟨1, hk⟩ : Fin (m + 2)) = i₁ := rfl
          rw [h1, Equiv.swap_apply_right]; rfl
        · have hne0 : (⟨k + 2, hk⟩ : Fin (m + 2)) ≠ 0 :=
            Fin.ne_of_val_ne (Nat.succ_ne_zero _)
          have hne1 : (⟨k + 2, hk⟩ : Fin (m + 2)) ≠ i₁ :=
            fun h ↦ Nat.succ_ne_zero k (Nat.succ.inj (Fin.mk.inj h))
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
      | trans _ _ ih1 ih2 =>
        intro hn
        obtain ⟨π₁, hπ₁⟩ := ih1 hn
        obtain ⟨π₂, hπ₂⟩ := ih2 (‹List.Perm _ _›.length_eq.symm.trans hn)
        exact ⟨π₂.trans π₁, fun i ↦ (hπ₁ (π₂ i)).trans (hπ₂ i)⟩
    rcases hnd_eq hperm hlen_idxs with ⟨π, hπ⟩
    refine ⟨π, fun i ↦ (hπ i).trans ?_⟩
    fin_cases i <;> rfl
  rcases hex_perm4 with ⟨π, hπ⟩
  -- Map `Fin 6` edges of `(f₁, f₂, t)` to `Fin 6` edges of `(c₁, c₂, idxs)`
  have hgood_false : ∀ u v : Fin 5, absGoodBool5 c₁ c₂ idxs u v = false →
      ¬ good (σ.symm u) (σ.symm v) := fun u v habs hg ↦ by
    have hnot_t : ∀ i : Fin 4, t i ≠ {σ.symm u, σ.symm v} := hgood_not_t _ _ hg
    rcases hgood_match _ _ hg with ⟨huv', w₁', w₂', hw1u', hw1v', hw2u', hw2v', hw12', g,
      m0l, m0r, m1l, m1r, m2l, m2r, m3l, m3r, m4l, m4r⟩
    let w₁ := σ w₁'; let w₂ := σ w₂'
    have hnot_ps : ((idxs.map pairAt).any fun p ↦
        (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = false := by
      by_contra h; rw [Bool.not_eq_false, List.any_eq_true] at h
      rcases h with ⟨p, hp, hEq⟩
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have hj_raw : j ∈ raw := hperm.subset hj
      simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at hj_raw
      obtain ⟨i, rfl⟩ : ∃ i : Fin 4, j = idx i := by
        rcases hj_raw with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      have hp_eq : pairToFinset5 (pairAt (idx i)) = {u, v} := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [pairToFinset5, h1, h2]
        · simp [pairToFinset5, h1, h2, Finset.pair_comm]
      have hti_eq : (t i).map σ.toEmbedding = ({σ.symm u, σ.symm v} : Finset (Fin 5)).map
          σ.toEmbedding := by
        rw [← hidx i, hp_eq]; ext z; simp [σ.apply_symm_apply]
      exact hnot_t i (Finset.map_injective σ.toEmbedding hti_eq)
    -- Define the injection `ρ : Fin 6 → Fin 6` sending `(f₁, f₂, t 0..3)` to `(c₁, c₂, idxs)`
    let ρ : Fin 6 → Fin 6 := fun k ↦
      if k = 0 then (if f₁.map σ.toEmbedding = tripleToFinset5 c₁ then 0 else 1)
      else if k = 1 then (if f₁.map σ.toEmbedding = tripleToFinset5 c₁ then 1 else 0)
      else ⟨(π ⟨k.1 - 2, by omega⟩).1 + 2, by omega⟩
    have hρ_inj : Function.Injective ρ := by
      intro k₁ k₂ hEq
      have hne01 : ∀ i : Fin 4, (⟨(π i).1 + 2, by omega⟩ : Fin 6) ≠ 0 ∧
          (⟨(π i).1 + 2, by omega⟩ : Fin 6) ≠ 1 :=
        fun i ↦ ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
      by_cases hk1_0 : k₁ = 0 <;> by_cases hk2_0 : k₂ = 0
      · exact hk1_0.trans hk2_0.symm
      · subst hk1_0
        by_cases hk2_1 : k₂ = 1
        · subst hk2_1; simp only [ρ, ↓reduceIte] at hEq
          split_ifs at hEq <;> exact absurd hEq (by decide)
        · simp only [ρ, hk2_0, hk2_1, ↓reduceIte] at hEq
          split_ifs at hEq
          · exact absurd hEq.symm (hne01 _).1
          · exact absurd hEq.symm (hne01 _).2
      · subst hk2_0
        by_cases hk1_1 : k₁ = 1
        · subst hk1_1; simp only [ρ, ↓reduceIte] at hEq
          split_ifs at hEq <;> exact absurd hEq (by decide)
        · simp only [ρ, hk1_0, hk1_1, ↓reduceIte] at hEq
          split_ifs at hEq
          · exact absurd hEq (hne01 _).1
          · exact absurd hEq (hne01 _).2
      · by_cases hk1_1 : k₁ = 1 <;> by_cases hk2_1 : k₂ = 1
        · exact hk1_1.trans hk2_1.symm
        · subst hk1_1; simp only [ρ, hk2_0, hk2_1, ↓reduceIte] at hEq
          split_ifs at hEq
          · exact absurd hEq.symm (hne01 _).2
          · exact absurd hEq.symm (hne01 _).1
        · subst hk2_1; simp only [ρ, hk1_0, hk1_1, ↓reduceIte] at hEq
          split_ifs at hEq
          · exact absurd hEq (hne01 _).2
          · exact absurd hEq (hne01 _).1
        · simp only [ρ, hk1_0, hk1_1, hk2_0, hk2_1, ↓reduceIte, Fin.mk.injEq,
            Nat.add_right_cancel_iff] at hEq
          have hπeq := π.injective (Fin.ext hEq)
          exact Fin.ext (by
            have h1 : 2 ≤ k₁.1 := by omega
            have h2 : 2 ≤ k₂.1 := by omega
            have h3 := congrArg Fin.val hπeq; dsimp at h3; omega)
    let E : Fin 6 → Finset (Fin 5) := ![f₁, f₂, t 0, t 1, t 2, t 3]
    have hE_edge6 : ∀ (k : Fin 6) (y : Fin 5), y ∈ E k →
        edge6Contains c₁ c₂ idxs (ρ k) (σ y) = true := fun k y hy ↦ by
      have h_t : ∀ i : Fin 4, y ∈ t i →
          edge6Contains c₁ c₂ idxs (ρ ⟨i.1 + 2, by omega⟩) (σ y) = true := fun i hyi ↦ by
        have h1 : (⟨i.1 + 2, by omega⟩ : Fin 6) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨i.1 + 2, by omega⟩ : Fin 6) ≠ 1 := Fin.ne_of_val_ne (by dsimp; omega)
        have hρi : ρ ⟨i.1 + 2, by omega⟩ = ⟨(π i).1 + 2, by omega⟩ := by
          simp only [ρ, h1, h2, ↓reduceIte]; rfl
        rw [hρi]
        have h3 : (π i).1 + 2 ≠ 0 := by omega
        have h4 : (π i).1 + 2 ≠ 1 := by omega
        simp only [edge6Contains, h3, h4, ↓reduceIte, Nat.add_sub_cancel, hπ i, hmem_pairAt, hidx i]
        exact mem_map.mpr ⟨y, hyi, rfl⟩
      fin_cases k
      · have hy_map : σ y ∈ f₁.map σ.toEmbedding := mem_map.mpr ⟨y, hy, rfl⟩
        rcases hf_map with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp only [ρ, h1, ↓reduceIte, edge6Contains]
          exact (hmem_tlist c₁ (σ y)).mpr (h1 ▸ hy_map)
        · by_cases heq12 : f₁.map σ.toEmbedding = tripleToFinset5 c₁
          · simp only [ρ, heq12, ↓reduceIte, edge6Contains]
            exact (hmem_tlist c₁ (σ y)).mpr (heq12 ▸ hy_map)
          · simp only [ρ, heq12, ↓reduceIte, edge6Contains]
            exact (hmem_tlist c₂ (σ y)).mpr (h1 ▸ hy_map)
      · have hy_map : σ y ∈ f₂.map σ.toEmbedding := mem_map.mpr ⟨y, hy, rfl⟩
        rcases hf_map with ⟨h1, h2⟩ | ⟨_, h2⟩
        · simp only [ρ, h1, ↓reduceIte, edge6Contains]
          exact (hmem_tlist c₂ (σ y)).mpr (h2 ▸ hy_map)
        · by_cases heq12 : f₁.map σ.toEmbedding = tripleToFinset5 c₁
          · exfalso; exact hfne (Finset.map_injective σ.toEmbedding (heq12.trans h2.symm))
          · simp only [ρ, heq12, ↓reduceIte, edge6Contains]
            exact (hmem_tlist c₁ (σ y)).mpr (h2 ▸ hy_map)
      · exact h_t 0 hy
      · exact h_t 1 hy
      · exact h_t 2 hy
      · exact h_t 3 hy
    have htrue : absGoodBool5 c₁ c₂ idxs u v = true := by
      rw [absGoodBool5, hnot_ps, Bool.not_false, Bool.true_and, List.any_eq_true]
      refine ⟨w₁, List.mem_finRange w₁, ?_⟩
      have hw1u : w₁ ≠ u := fun h ↦ hw1u' (σ.injective (h.trans (σ.apply_symm_apply u).symm))
      have hw1v : w₁ ≠ v := fun h ↦ hw1v' (σ.injective (h.trans (σ.apply_symm_apply v).symm))
      have hw2u : w₂ ≠ u := fun h ↦ hw2u' (σ.injective (h.trans (σ.apply_symm_apply u).symm))
      have hw2v : w₂ ≠ v := fun h ↦ hw2v' (σ.injective (h.trans (σ.apply_symm_apply v).symm))
      have hw12 : w₂ ≠ w₁ := fun h ↦ hw12' (σ.injective h.symm)
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
      refine ⟨⟨hw1u, hw1v⟩, w₂, List.mem_finRange w₂, ⟨⟨hw2u, hw2v⟩, hw12⟩, ?_⟩
      simp only [has5Match, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne]
      have hne_g : ∀ i j : Fin 5, i ≠ j → ρ (g i) ≠ ρ (g j) := fun i j hij ↦
        hρ_inj.ne (g.injective.ne hij)
      have hu_eq : σ (σ.symm u) = u := σ.apply_symm_apply u
      have hv_eq : σ (σ.symm v) = v := σ.apply_symm_apply v
      refine ⟨ρ (g 0), ⟨hu_eq ▸ hE_edge6 _ _ m0l, hE_edge6 _ _ m0r⟩,
        ρ (g 1), ⟨hu_eq ▸ hE_edge6 _ _ m1l, hE_edge6 _ _ m1r⟩, hne_g 1 0 (by decide),
        ρ (g 2), ⟨hv_eq ▸ hE_edge6 _ _ m2l, hE_edge6 _ _ m2r⟩,
          ⟨hne_g 2 0 (by decide), hne_g 2 1 (by decide)⟩,
        ρ (g 3), ⟨hv_eq ▸ hE_edge6 _ _ m3l, hE_edge6 _ _ m3r⟩,
          ⟨⟨hne_g 3 0 (by decide), hne_g 3 1 (by decide)⟩, hne_g 3 2 (by decide)⟩,
        ρ (g 4), ⟨hE_edge6 _ _ m4l, hE_edge6 _ _ m4r⟩,
          ⟨⟨⟨hne_g 4 0 (by decide), hne_g 4 1 (by decide)⟩, hne_g 4 2 (by decide)⟩,
            hne_g 4 3 (by decide)⟩⟩
    rw [htrue] at habs; exact Bool.noConfusion habs
  have htr_map : ({σ.symm tr.1, σ.symm tr.2.1, σ.symm tr.2.2} : Finset (Fin 5)).map
      σ.toEmbedding = tripleToFinset5 tr := by
    ext z; simp only [mem_map, Equiv.coe_toEmbedding, tripleToFinset5, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, hEq⟩ ↦ by rcases hy with rfl | rfl | rfl <;> simp [← hEq],
      fun hz ↦ by rcases hz with rfl | rfl | rfl
                  · exact ⟨σ.symm tr.1, Or.inl rfl, σ.apply_symm_apply _⟩
                  · exact ⟨σ.symm tr.2.1, Or.inr (Or.inl rfl), σ.apply_symm_apply _⟩
                  · exact ⟨σ.symm tr.2.2, Or.inr (Or.inr rfl), σ.apply_symm_apply _⟩⟩
  refine ⟨σ.symm tr.1, σ.symm tr.2.1, σ.symm tr.2.2,
    σ.symm.injective.ne (ne_of_lt htr_lt.1), σ.symm.injective.ne (ne_of_lt htr_lt.2),
    σ.symm.injective.ne (ne_of_lt (htr_lt.1.trans htr_lt.2)), ?_, ?_,
    hgood_false _ _ hbad12, hgood_false _ _ hbad23, hgood_false _ _ hbad13⟩
  · intro hEq; have hm := congrArg (·.map σ.toEmbedding) hEq; rw [htr_map] at hm
    rcases hf_map with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact htr_ne_c1 (hm.trans h1)
    · exact htr_ne_c2 (hm.trans h1)
  · intro hEq; have hm := congrArg (·.map σ.toEmbedding) hEq; rw [htr_map] at hm
    rcases hf_map with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact htr_ne_c2 (hm.trans h2)
    · exact htr_ne_c1 (hm.trans h2)

private lemma order8_last_case_impossible {H : UniformHypergraph 3 (Fin 8)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hX5 : #(vertX H) = 5) (hEX2 : #(edgesWithinVertX H) = 2)
    (hT1_1 : #((edgesMeetingVertA H).filter (IsType1Edge H)) = 1)
    (hT2_4 : #((edgesMeetingVertA H).filter (IsType2Edge H)) = 4)
    (hdeg3 : ∀ x ∈ vertX H, H.degree x = 3) : False := by
  have hfree := (isBergeSaturated_iff.mp hsat).1
  let T₁ := (edgesMeetingVertA H).filter (IsType1Edge H)
  let T₂ := (edgesMeetingVertA H).filter (IsType2Edge H)
  have hT := type1_type2_counts hmin hB
  rcases card_eq_one.mp hT1_1 with ⟨e₁, he₁_eq⟩
  have he₁_T1 : IsType1Edge H e₁ := (mem_filter.mp (he₁_eq ▸ mem_singleton_self e₁)).2
  rcases card_eq_one.mp (isType1Edge_iff.mp he₁_T1).2.2 with ⟨x₁, hx₁_eq⟩
  have hx₁_inter : x₁ ∈ e₁ ∩ vertX H := hx₁_eq ▸ mem_singleton_self x₁
  have hx₁_e1 : x₁ ∈ e₁ := (mem_inter.mp hx₁_inter).1
  have hx₁_X : x₁ ∈ vertX H := (mem_inter.mp hx₁_inter).2
  have hx_not_e1 : ∀ x ∈ vertX H, x ≠ x₁ → x ∉ e₁ := fun x hx hne hxe ↦
    hne (mem_singleton.mp (hx₁_eq ▸ mem_inter.mpr ⟨hxe, hx⟩))
  -- Build equivalence `φ : Fin 5 ≃ vertX H` with `φ 0 = ⟨x₁, hx₁_X⟩`
  have hcard_subX : Fintype.card (vertX H) = 5 := by rw [Fintype.card_coe, hX5]
  let φ₀ : Fin 5 ≃ vertX H := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_subX]))
  let φ : Fin 5 ≃ vertX H := (Equiv.swap 0 (φ₀.symm ⟨x₁, hx₁_X⟩)).trans φ₀
  have hφ0 : (φ 0).1 = x₁ := by simp [φ]
  let embX : Fin 5 ↪ Fin 8 := ⟨fun i ↦ (φ i).1, fun a b h ↦ φ.injective (Subtype.ext h)⟩
  have hembX : ∀ i : Fin 5, embX i = (φ i).1 := fun _ ↦ rfl
  have hembX_symm : ∀ x : vertX H, embX (φ.symm x) = x.1 :=
    fun x ↦ by rw [hembX, φ.apply_symm_apply]
  -- Pull back `edgesWithinVertX H` (size 2) and `T₂` (size 4) to `Fin 5`
  rcases card_eq_two.mp hEX2 with ⟨F₁, F₂, hF12, hEX_eq⟩
  have hF1X : F₁ ∈ edgesWithinVertX H := hEX_eq ▸ by simp
  have hF2X : F₂ ∈ edgesWithinVertX H := hEX_eq ▸ by simp
  let pull (e : Finset (Fin 8)) : Finset (Fin 5) := univ.filter fun i ↦ embX i ∈ e
  have hpull_mem : ∀ {e : Finset (Fin 8)} {i : Fin 5}, i ∈ pull e ↔ embX i ∈ e := fun {e i} ↦ by
    simp [pull]
  have hpull_card : ∀ e : Finset (Fin 8), #(pull e) = #(e ∩ vertX H) := fun e ↦
    card_bij (fun i _ ↦ embX i)
      (fun i hi ↦ mem_inter.mpr ⟨hpull_mem.mp hi, (φ i).2⟩)
      (fun _ _ _ _ h ↦ embX.injective h)
      (fun x hx ↦ ⟨φ.symm ⟨x, (mem_inter.mp hx).2⟩,
        hpull_mem.mpr (by rw [hembX_symm]; exact (mem_inter.mp hx).1),
        hembX_symm ⟨x, (mem_inter.mp hx).2⟩⟩)
  let f₁ := pull F₁; let f₂ := pull F₂
  have hf1_card : #f₁ = 3 := by
    rw [hpull_card, inter_eq_left.mpr (mem_edgesWithinVertX_iff.mp hF1X).2,
      H.edge_card F₁ (mem_edgesWithinVertX_iff.mp hF1X).1]
  have hf2_card : #f₂ = 3 := by
    rw [hpull_card, inter_eq_left.mpr (mem_edgesWithinVertX_iff.mp hF2X).2,
      H.edge_card F₂ (mem_edgesWithinVertX_iff.mp hF2X).1]
  have hf12 : f₁ ≠ f₂ := fun hEq ↦ hF12 <| by
    ext z; constructor <;> intro hz
    · have hzX := (mem_edgesWithinVertX_iff.mp hF1X).2 hz
      have hmem : φ.symm ⟨z, hzX⟩ ∈ f₁ := hpull_mem.mpr (by rw [hembX_symm]; exact hz)
      have hmem2 := hpull_mem.mp (hEq ▸ hmem); rwa [hembX_symm] at hmem2
    · have hzX := (mem_edgesWithinVertX_iff.mp hF2X).2 hz
      have hmem : φ.symm ⟨z, hzX⟩ ∈ f₂ := hpull_mem.mpr (by rw [hembX_symm]; exact hz)
      have hmem1 := hpull_mem.mp (hEq.symm ▸ hmem); rwa [hembX_symm] at hmem1
  have hcard_T2 : Fintype.card T₂ = 4 := by rw [Fintype.card_coe, hT2_4]
  let ψ : Fin 4 ≃ T₂ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_T2])
  let t : Fin 4 → Finset (Fin 5) := fun i ↦ pull (ψ i).1
  have ht2 : ∀ i : Fin 4, #(t i) = 2 := fun i ↦ by
    rw [hpull_card]; exact (isType2Edge_iff.mp (mem_filter.mp (ψ i).2).2).2.2
  -- Partition `H.edges` into `{e₁}`, `T₂`, and `edgesWithinVertX H`
  have hH_part : H.edges = {e₁} ∪ T₂ ∪ edgesWithinVertX H := by
    ext e; simp only [mem_union, mem_singleton, T₂, mem_filter, mem_edgesMeetingVertA_iff,
      mem_edgesWithinVertX_iff]
    constructor
    · intro he
      by_cases hne : (e ∩ vertA H).Nonempty
      · rcases mem_edges_vertA_eq_isType1_or_isType2 hB he hne with ht1 | ht2'
        · left; left
          exact mem_singleton.mp (he₁_eq ▸ mem_filter.mpr ⟨mem_edgesMeetingVertA_iff.mpr ⟨he, hne⟩,
            ht1⟩)
        · exact Or.inl (Or.inr ⟨⟨he, hne⟩, ht2'⟩)
      · refine Or.inr ⟨he, fun z hz ↦ ?_⟩
        exact (mem_union.mp (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ z)).resolve_right
          fun hA ↦ hne ⟨z, mem_inter.mpr ⟨hz, hA⟩⟩
    · rintro ((rfl | ⟨⟨he, _⟩, _⟩) | ⟨he, _⟩)
      · exact (isType1Edge_iff.mp he₁_T1).1
      · exact he
      · exact he
  have hd_e1_T2 : Disjoint ({e₁} : Finset (Finset (Fin 8))) T₂ := he₁_eq ▸ hT.1
  have hd_A_X : Disjoint (edgesMeetingVertA H) (edgesWithinVertX H) :=
    disjoint_left.mpr fun _ hA hX ↦ by
      rcases (mem_edgesMeetingVertA_iff.mp hA).2 with ⟨a, ha⟩
      exact ne_AX_aux (mem_inter.mp ha).2
        ((mem_edgesWithinVertX_iff.mp hX).2 (mem_inter.mp ha).1) rfl
  have hd_12_X : Disjoint ({e₁} ∪ T₂) (edgesWithinVertX H) := by
    rw [← he₁_eq, hT.2.1]; exact hd_A_X
  -- Degree identity on `Fin 5`
  have hdeg5 : ∀ x : Fin 5, (if x ∈ f₁ then 1 else 0) + (if x ∈ f₂ then 1 else 0) +
      #(univ.filter fun i : Fin 4 ↦ x ∈ t i) = if x = 0 then 2 else 3 := fun x ↦ by
    have hdx : #(H.incEdges (embX x)) = 3 := by rw [← degree_def, hdeg3 (embX x) (φ x).2]
    have hinc_split : H.incEdges (embX x) = ({e₁} : Finset _).filter (embX x ∈ ·) ∪
        T₂.filter (embX x ∈ ·) ∪ (edgesWithinVertX H).filter (embX x ∈ ·) := by
      ext e; simp only [mem_incEdges_iff, mem_union, mem_filter]
      rw [hH_part]; simp only [mem_union]; tauto
    have hcard_inc : #(H.incEdges (embX x)) =
        #(({e₁} : Finset _).filter (embX x ∈ ·)) + #(T₂.filter (embX x ∈ ·)) +
          #((edgesWithinVertX H).filter (embX x ∈ ·)) := by
      have hd1 : Disjoint (({e₁} : Finset _).filter (embX x ∈ ·) ∪ T₂.filter (embX x ∈ ·))
          ((edgesWithinVertX H).filter (embX x ∈ ·)) :=
        disjoint_left.mpr fun e h1 h2 ↦
          disjoint_left.mp hd_12_X ((mem_union.mp h1).elim
            (fun h ↦ mem_union_left _ (mem_filter.mp h).1)
            (fun h ↦ mem_union_right _ (mem_filter.mp h).1)) (mem_filter.mp h2).1
      have hd2 : Disjoint (({e₁} : Finset _).filter (embX x ∈ ·)) (T₂.filter (embX x ∈ ·)) :=
        disjoint_left.mpr fun e h1 h2 ↦
          disjoint_left.mp hd_e1_T2 (mem_filter.mp h1).1 (mem_filter.mp h2).1
      rw [hinc_split, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
    have hc_e1 : #(({e₁} : Finset _).filter (embX x ∈ ·)) = if x = 0 then 1 else 0 := by
      by_cases hx0 : x = 0
      · subst hx0
        have hmem : embX 0 ∈ e₁ := by rw [hembX, hφ0]; exact hx₁_e1
        simp only [filter_singleton, hmem, ↓reduceIte, card_singleton]
      · have hne : embX x ≠ x₁ := fun h ↦ hx0 (embX.injective (h.trans hφ0.symm))
        simp [hx0, hx_not_e1 (embX x) (φ x).2 hne]
    have hc_EX : #((edgesWithinVertX H).filter (embX x ∈ ·)) =
        (if x ∈ f₁ then 1 else 0) + (if x ∈ f₂ then 1 else 0) := by
      rw [hEX_eq, filter_insert, filter_singleton]
      by_cases h1 : embX x ∈ F₁ <;> by_cases h2 : embX x ∈ F₂ <;>
        simp [f₁, f₂, hpull_mem, h1, h2, hF12]
    have hc_T2 : #(T₂.filter (embX x ∈ ·)) = #(univ.filter fun i : Fin 4 ↦ x ∈ t i) :=
      card_bij (fun e _ ↦ ψ.symm ⟨e, (mem_filter.mp ‹_›).1⟩)
        (fun e he ↦ mem_filter.mpr ⟨mem_univ _, hpull_mem.mpr (by
          have := (mem_filter.mp he).2; simpa [t, ψ.apply_symm_apply] using this)⟩)
        (fun _ _ _ _ hEq ↦ congrArg Subtype.val (ψ.symm.injective hEq))
        (fun i hi ↦ ⟨(ψ i).1, mem_filter.mpr ⟨(ψ i).2, hpull_mem.mp (mem_filter.mp hi).2⟩, by simp⟩)
    rw [hdx, hc_e1, hc_EX, hc_T2] at hcard_inc
    by_cases hx0 : x = 0 <;> simp [hx0] at hcard_inc ⊢ <;> omega
  -- Apply `fin5_no_saturated_6edges` with `good u v := IsGoodPair H (embX u) (embX v)`
  have hgood_not_t : ∀ u v : Fin 5, IsGoodPair H (embX u) (embX v) → ∀ i : Fin 4, t i ≠ {u, v} := by
    intro u v hg i hEq
    have hti := (mem_filter.mp (ψ i).2).2
    have hnotEX : (ψ i).1 ∉ edgesWithinVertX H := fun hX ↦
      disjoint_left.mp hd_A_X (mem_filter.mp (ψ i).2).1 hX
    have hu_in : embX u ∈ (ψ i).1 := hpull_mem.mp (by change u ∈ t i; rw [hEq]; simp)
    have hv_in : embX v ∈ (ψ i).1 := hpull_mem.mp (by change v ∈ t i; rw [hEq]; simp)
    exact (bad_pair_of_edge_notMem_withinVertX hfree hmin hB (isType2Edge_iff.mp hti).1 hnotEX
      hg.ne (φ u).2 (φ v).2 hu_in hv_in).not_isGoodPair hg
  have hgood_match : ∀ u v : Fin 5, IsGoodPair H (embX u) (embX v) → u ≠ v ∧
      ∃ w₁ w₂ : Fin 5, w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v ∧ w₁ ≠ w₂ ∧
        let E : Fin 6 → Finset (Fin 5) := ![f₁, f₂, t 0, t 1, t 2, t 3]
        ∃ g : Fin 5 ↪ Fin 6,
          u ∈ E (g 0) ∧ w₁ ∈ E (g 0) ∧ u ∈ E (g 1) ∧ w₂ ∈ E (g 1) ∧
          v ∈ E (g 2) ∧ w₁ ∈ E (g 2) ∧ v ∈ E (g 3) ∧ w₂ ∈ E (g 3) ∧
          w₁ ∈ E (g 4) ∧ w₂ ∈ E (g 4) := by
    intro u v hg
    refine ⟨fun h ↦ hg.ne (congrArg embX h), ?_⟩
    rcases isGoodPair_iff.mp hg with ⟨b, hb0, hb1⟩
    have hdb := isGoodPair_core_partner_degree_ge_three b
    let w₁ := φ.symm ⟨b.toVert 2, mem_vertX_iff.mpr hdb.1⟩
    let w₂ := φ.symm ⟨b.toVert 3, mem_vertX_iff.mpr hdb.2⟩
    have hw1_eq : embX w₁ = b.toVert 2 := hembX_symm ⟨b.toVert 2, mem_vertX_iff.mpr hdb.1⟩
    have hw2_eq : embX w₂ = b.toVert 3 := hembX_symm ⟨b.toVert 3, mem_vertX_iff.mpr hdb.2⟩
    have hEdge_ne_e1 : ∀ q : bergeK4MinusEdge.edgeSet, (b.toEdge q).1 ≠ e₁ := fun q hEq ↦ by
      have h2X : 2 ≤ #((b.toEdge q).1 ∩ vertX H) := by
        rcases k4Minus_edge_cases q with rfl | rfl | rfl | rfl | rfl
        · exact (card_pair (bVNe b 0 2)).symm.le.trans (card_le_card fun z hz ↦ by
            rcases mem_pair_iff_aux hz with rfl | rfl
            · exact mem_inter.mpr ⟨bMemL b 0 2, hb0 ▸ (φ u).2⟩
            · exact mem_inter.mpr ⟨bMemR b 0 2, mem_vertX_iff.mpr hdb.1⟩)
        · exact (card_pair (bVNe b 0 3)).symm.le.trans (card_le_card fun z hz ↦ by
            rcases mem_pair_iff_aux hz with rfl | rfl
            · exact mem_inter.mpr ⟨bMemL b 0 3, hb0 ▸ (φ u).2⟩
            · exact mem_inter.mpr ⟨bMemR b 0 3, mem_vertX_iff.mpr hdb.2⟩)
        · exact (card_pair (bVNe b 1 2)).symm.le.trans (card_le_card fun z hz ↦ by
            rcases mem_pair_iff_aux hz with rfl | rfl
            · exact mem_inter.mpr ⟨bMemL b 1 2, hb1 ▸ (φ v).2⟩
            · exact mem_inter.mpr ⟨bMemR b 1 2, mem_vertX_iff.mpr hdb.1⟩)
        · exact (card_pair (bVNe b 1 3)).symm.le.trans (card_le_card fun z hz ↦ by
            rcases mem_pair_iff_aux hz with rfl | rfl
            · exact mem_inter.mpr ⟨bMemL b 1 3, hb1 ▸ (φ v).2⟩
            · exact mem_inter.mpr ⟨bMemR b 1 3, mem_vertX_iff.mpr hdb.2⟩)
        · exact (card_pair (bVNe b 2 3)).symm.le.trans (card_le_card fun z hz ↦ by
            rcases mem_pair_iff_aux hz with rfl | rfl
            · exact mem_inter.mpr ⟨bMemL b 2 3, mem_vertX_iff.mpr hdb.1⟩
            · exact mem_inter.mpr ⟨bMemR b 2 3, mem_vertX_iff.mpr hdb.2⟩)
      rw [hEq, (isType1Edge_iff.mp he₁_T1).2.2] at h2X; omega
    let E : Fin 6 → Finset (Fin 5) := ![f₁, f₂, t 0, t 1, t 2, t 3]
    let Eorig : Fin 6 → Finset (Fin 8) := ![F₁, F₂, (ψ 0).1, (ψ 1).1, (ψ 2).1, (ψ 3).1]
    have hE_pull : ∀ k : Fin 6, E k = pull (Eorig k) := fun k ↦ by fin_cases k <;> rfl
    have hEorig_j : ∀ j : Fin 4, Eorig ⟨j.1 + 2, by omega⟩ = (ψ j).1 := fun j ↦ by
      fin_cases j <;> rfl
    have hEorig_inj : Function.Injective Eorig := fun a b hEq ↦ by
      have hFX : ∀ i : Fin 4, F₁ ≠ (ψ i).1 ∧ F₂ ≠ (ψ i).1 := fun i ↦
        ⟨fun h ↦ disjoint_left.mp hd_A_X (mem_filter.mp (ψ i).2).1 (h ▸ hF1X),
         fun h ↦ disjoint_left.mp hd_A_X (mem_filter.mp (ψ i).2).1 (h ▸ hF2X)⟩
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hEq hF12 | exact absurd hEq.symm hF12
              | exact absurd hEq (hFX _).1 | exact absurd hEq.symm (hFX _).1
              | exact absurd hEq (hFX _).2 | exact absurd hEq.symm (hFX _).2
              | (have := ψ.injective (Subtype.ext hEq); simp at this)
    have hex_idx : ∀ q : bergeK4MinusEdge.edgeSet, ∃ k : Fin 6, Eorig k = (b.toEdge q).1 :=
      fun q ↦ by
      have hmem : (b.toEdge q).1 ∈ {e₁} ∪ T₂ ∪ edgesWithinVertX H := hH_part ▸ (b.toEdge q).2
      simp only [mem_union, mem_singleton] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact absurd h1 (hEdge_ne_e1 q)
      · exact ⟨⟨(ψ.symm ⟨(b.toEdge q).1, h2⟩).1 + 2, by omega⟩,
          (hEorig_j _).trans (by simp)⟩
      · rw [hEX_eq, mem_insert, mem_singleton] at h3
        rcases h3 with h3 | h3
        · exact ⟨0, h3.symm⟩
        · exact ⟨1, h3.symm⟩
    choose idxQ hidxQ using hex_idx
    let qVec : Fin 5 → bergeK4MinusEdge.edgeSet :=
      ![k4ME 0 2, k4ME 0 3, k4ME 1 2, k4ME 1 3, k4ME 2 3]
    have hqVec_inj : Function.Injective qVec := fun i j hEq ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hEq (by decide)
    let gFun : Fin 5 → Fin 6 := fun i ↦ idxQ (qVec i)
    have hg_inj : Function.Injective gFun := fun i j hEq ↦ hqVec_inj <| b.toEdge.injective <|
      Subtype.ext ((hidxQ (qVec i)).symm.trans ((congrArg Eorig hEq).trans (hidxQ (qVec j))))
    have hmem_g : ∀ (i : Fin 5) (z : Fin 5), embX z ∈ (b.toEdge (qVec i)).1 → z ∈ E (gFun i) :=
      fun i z hz ↦ by rw [hE_pull, hpull_mem, hidxQ]; exact hz
    refine ⟨w₁, w₂, fun h ↦ (bVNe b 2 0) (hw1_eq.symm.trans ((congrArg embX h).trans hb0.symm)),
      fun h ↦ (bVNe b 2 1) (hw1_eq.symm.trans ((congrArg embX h).trans hb1.symm)),
      fun h ↦ (bVNe b 3 0) (hw2_eq.symm.trans ((congrArg embX h).trans hb0.symm)),
      fun h ↦ (bVNe b 3 1) (hw2_eq.symm.trans ((congrArg embX h).trans hb1.symm)),
      fun h ↦ (bVNe b 2 3) (hw1_eq.symm.trans ((congrArg embX h).trans hw2_eq)),
      ⟨gFun, hg_inj⟩,
      hmem_g 0 u (hb0 ▸ bMemL b 0 2), hmem_g 0 w₁ (hw1_eq ▸ bMemR b 0 2),
      hmem_g 1 u (hb0 ▸ bMemL b 0 3), hmem_g 1 w₂ (hw2_eq ▸ bMemR b 0 3),
      hmem_g 2 v (hb1 ▸ bMemL b 1 2), hmem_g 2 w₁ (hw1_eq ▸ bMemR b 1 2),
      hmem_g 3 v (hb1 ▸ bMemL b 1 3), hmem_g 3 w₂ (hw2_eq ▸ bMemR b 1 3),
      hmem_g 4 w₁ (hw1_eq ▸ bMemL b 2 3), hmem_g 4 w₂ (hw2_eq ▸ bMemR b 2 3)⟩
  rcases fin5_no_saturated_6edges f₁ f₂ t hf1_card hf2_card hf12 ht2 hdeg5
      (fun u v ↦ IsGoodPair H (embX u) (embX v)) hgood_not_t hgood_match with
    ⟨a, b, c, hab, hbc, hac, hne1, hne2, hnb12, hnb23, hnb13⟩
  have hnot_edge : {embX a, embX b, embX c} ∉ H.edges := fun hm ↦ by
    have hX : {embX a, embX b, embX c} ∈ edgesWithinVertX H :=
      mem_edgesWithinVertX_iff.mpr ⟨hm, fun z hz ↦ by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact (φ _).2⟩
    have hpull_abc : pull {embX a, embX b, embX c} = {a, b, c} := by
      ext z; simp [hpull_mem, embX.injective.eq_iff]
    rw [hEX_eq, mem_insert, mem_singleton] at hX
    rcases hX with hEq | hEq
    · exact hne1 (hpull_abc.symm.trans (congrArg pull hEq))
    · exact hne2 (hpull_abc.symm.trans (congrArg pull hEq))
  rcases exists_isGoodPair_of_notMem_saturated hsat (embX.injective.ne hab)
      (embX.injective.ne hbc) (embX.injective.ne hac) hnot_edge with g | g | g
  exacts [hnb12 g, hnb23 g, hnb13 g]

/-- Every Berge-$K_4$-saturated `3`-graph on `Fin 8` has at least `8` hyperedges. -/
theorem eight_le_card_edges_of_isBergeSaturated_eight {H : UniformHypergraph 3 (Fin 8)}
    (hsat : H.IsBergeSaturated bergeK4Graph) : 8 ≤ #H.edges := by
  by_contra hlt; push Not at hlt
  have hge5 := card_edges_ge_five_of_isBergeSaturated (by decide) hsat
  have hmin := lem2_delta_ge_two_of_card_edges_le (by decide) hsat (by omega)
  have hB := lem_vertB_eq_empty hsat hmin (by decide)
  have hNoA := lem_case_a_impossible_of_lt hsat hmin hB (by rw [Fintype.card_fin]; omega)
  have hA_ge3 : 3 ≤ #(vertA H) := by
    by_contra hA; have := card_edges_ge_of_card_vertA_le_two hB hmin (by omega)
    rw [Fintype.card_fin] at this; omega
  have hAX := card_vertX_add_card_vertA_of_vertB_eq_empty hB
  rw [Fintype.card_fin] at hAX
  have hEsplit := card_edges_eq_meetingVertA_add_withinVertX hB
  have hc36 := claim3_6_card_edges_ge_vertA hsat hmin hB hNoA
  have hsum := sum_vertX_degree_eq hmin hB
  have hXdeg := sum_const_mul_le_aux (vertX H) H.degree 3 fun _ hx ↦ mem_vertX_iff.mp hx
  have hE7 : #H.edges = 7 := by omega
  rcases (by omega : #(vertA H) = 5 ∨ #(vertA H) = 4 ∨ #(vertA H) = 3) with hA5 | hA4 | hA3
  · have hX3 : #(vertX H) = 3 := by omega
    have hnoG : ∀ x ∈ vertX H, ∀ y ∈ vertX H, ¬ IsGoodPair H x y := fun x hx y hy hg ↦ by
      have := card_vertX_ge_four_of_isGoodPair_in_vertX hx hy hg; omega
    have hEX1 := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hnoG
    have : Nat.choose 3 3 = 1 := by decide
    rw [hX3] at hEX1; omega
  · have hX4 : #(vertX H) = 4 := by omega
    by_cases hex : ∃ x₁ ∈ vertX H, ∃ x₂ ∈ vertX H, IsGoodPair H x₁ x₂
    · rcases hex with ⟨x₁, hx₁, x₂, hx₂, hg⟩
      have hEX2 := card_edgesWithinVertX_ge_two_of_isGoodPair_in_vertX hsat hmin hB hx₁ hx₂ hg
      omega
    · push Not at hex
      have hEX4 := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hex
      have : Nat.choose 4 3 = 4 := by decide
      rw [hX4] at hEX4; omega
  · have hX5 : #(vertX H) = 5 := by omega
    have hdeg3 : ∀ x ∈ vertX H, H.degree x = 3 :=
      forall_vertX_degree_eq_three hmin hB (by omega)
    have hA1_0 : #(vertA1 H) = 0 := by
      rw [vertA1_eq_empty_of_forall_vertX_degree_eq_three hsat hmin hB hNoA hdeg3, card_empty]
    have hAparts := card_vertA_eq_sum_parts hsat hmin hB hNoA
    have hA2 := card_vertA2_eq_two_mul_card_vertA1 hsat hmin hB hNoA
    have h2EA := two_mul_card_edgesMeetingVertA_eq hsat hmin hB hNoA
    have hT := type1_type2_counts hmin hB
    by_cases hex : ∃ x₁ ∈ vertX H, ∃ x₂ ∈ vertX H, IsGoodPair H x₁ x₂
    · rcases hex with ⟨x₁, hx₁, x₂, hx₂, hg⟩
      have hEX2 := card_edgesWithinVertX_ge_two_of_isGoodPair_in_vertX hsat hmin hB hx₁ hx₂ hg
      have h5 := card_type2_add_withinVertX_ge_five hB hx₁ hx₂ hg
      -- `hA1_0` gives `3 * #A3 + 4 * #A4 = 2 * #E_A` with `#A3 + #A4 = 3`, so `#E_A ≥ 5`,
      -- forcing `#E_A = 5`, `#E_X = 2`, `#T₁ = 1`, `#T₂ = 4`!
      exact order8_last_case_impossible hsat hmin hB hX5 (by omega) (by omega) (by omega) hdeg3
    · push Not at hex
      have hEX10 := card_edgesWithinVertX_ge_choose_of_no_good_in_vertX hsat hex
      have : Nat.choose 5 3 = 10 := by decide
      rw [hX5] at hEX10; omega

/-- Lower bound $8 \le \mathrm{sat}_3(8, \mathrm{Berge}\text{-}K_4)$. -/
theorem eight_le_bergeSaturationNumber_eight :
    8 ≤ bergeSaturationNumber 3 8 bergeK4Graph := by
  rw [bergeSaturationNumber_def]
  rcases exists_isBergeSaturated_of_ne_bot bergeK4Graph_ne_bot 3 8 with ⟨H₀, hsat₀⟩
  refine le_csInf ⟨#H₀.edges, H₀, hsat₀, rfl⟩ ?_
  rintro _ ⟨H, hsat, rfl⟩
  exact eight_le_card_edges_of_isBergeSaturated_eight hsat

/-- Exact saturation number $\mathrm{sat}_3(8, \mathrm{Berge}\text{-}K_4) = 8$. -/
theorem bergeSaturationNumber_eight_eq_eight :
    bergeSaturationNumber 3 8 bergeK4Graph = 8 :=
  le_antisymm (bergeSaturationNumber_le_self (by decide)) eight_le_bergeSaturationNumber_eight

/-- Combined small-order exact saturation values $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) = n$
for $n \in \{5, 7, 8\}$. -/
theorem bergeSaturationNumber_eq_self_small {n : ℕ} (hn : n = 5 ∨ n = 7 ∨ n = 8) :
    bergeSaturationNumber 3 n bergeK4Graph = n := by
  rcases hn with rfl | rfl | rfl
  · exact bergeSaturationNumber_five_eq_five
  · exact bergeSaturationNumber_seven_eq_seven
  · exact bergeSaturationNumber_eight_eq_eight

end Order8LowerBound

end Papers.arxiv_2601_18455
