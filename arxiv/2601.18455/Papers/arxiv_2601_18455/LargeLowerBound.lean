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

public import Papers.arxiv_2601_18455.LargeLowerBoundAux
public import Papers.arxiv_2601_18455.Gadget

/-!
# Large-Order Lower Bound $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) = n$ for $n \ge 96$

Formalizes the remainder of Section 3.2 and Section 3.3 of `arXiv:2601.18455v1`
(`saturation_numbers_for_Berge_K4-260126.tex`, lines 473–523) on top of
`Papers.arxiv_2601_18455.LargeLowerBoundAux` and `Papers.arxiv_2601_18455.Gadget` under
standard Lean axioms:
- Bad-pair case in `vertA H`: `card_edges_ge_of_exists_bad_pair_in_vertA`.
- All-good-pairs case in `vertA H`: `card_edges_ge_of_forall_good_pair_in_vertA`.
- Main lower bound and exact saturation number for `n ≥ 96`:
  `card_edges_ge_of_card_ge_ninetySix`, `card_edges_ge_of_ninetySix`,
  `ninetySix_le_bergeSaturationNumber`, `bergeSaturationNumber_eq_self_of_ge_ninetySix`.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Case 1: Bad pair in `vertA H` -/

section BadPairCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma badPair_good_witness_edges {H : UniformHypergraph 3 V} {a a' v : V}
    (X₁ : Finset V) (hX₁ : (incNeighbors H a ∪ incNeighbors H a') ∩ vertX H = X₁)
    (hg : IsGoodPair H a v ∨ IsGoodPair H a' v) :
    2 ≤ #(H.edges.filter fun e ↦ v ∈ e ∧ (e ∩ X₁).Nonempty) := by
  obtain ⟨u, hu, hguv⟩ : ∃ u, (u = a ∨ u = a') ∧ IsGoodPair H u v :=
    hg.elim (fun h ↦ ⟨a, Or.inl rfl, h⟩) (fun h ↦ ⟨a', Or.inr rfl, h⟩)
  rcases isGoodPair_iff.mp hguv with ⟨b, rfl, rfl⟩
  have hdeg3 := isGoodPair_core_partner_degree_ge_three b
  have mkX₁ : ∀ {j : Fin 4} (hj : bergeK4MinusEdge.Adj 0 j),
      3 ≤ H.degree (b.toVert j) → b.toVert j ∈ X₁ := fun hj hd ↦ by
    rw [← hX₁, mem_inter, mem_vertX_iff]
    exact ⟨hu.elim (fun h ↦ mem_union_left _ (h ▸ bNei b 0 _ hj))
      (fun h ↦ mem_union_right _ (h ▸ bNei b 0 _ hj)), hd⟩
  refine (card_pair (bENe b (k4ME 1 2) (k4ME 1 3))).symm.le.trans (card_le_card fun e he ↦ ?_)
  rw [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact mem_filter.mpr ⟨(b.toEdge _).2, bMemL b 1 2,
      ⟨b.toVert 2, mem_inter.mpr ⟨bMemR b 1 2, mkX₁ (by decide) hdeg3.1⟩⟩⟩
  · exact mem_filter.mpr ⟨(b.toEdge _).2, bMemL b 1 3,
      ⟨b.toVert 3, mem_inter.mpr ⟨bMemR b 1 3, mkX₁ (by decide) hdeg3.2⟩⟩⟩

/-- If `vertB H = ∅`, `2 ≤ H.minDegree`, `24 ≤ #(vertX H)`, and `vertA H` contains a bad pair,
then `Fintype.card V ≤ #H.edges`. -/
theorem card_edges_ge_of_exists_bad_pair_in_vertA [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hX24 : 24 ≤ #(vertX H))
    (hBad : ∃ a ∈ vertA H, ∃ a' ∈ vertA H, a ≠ a' ∧ IsBadPair H a a') :
    Fintype.card V ≤ #H.edges := by
  rcases hBad with ⟨a, ha, a', ha', haa', hbad_aa'⟩
  let X₁ : Finset V := (incNeighbors H a ∪ incNeighbors H a') ∩ vertX H
  let W : Finset V := univ \ ({a, a'} ∪ X₁)
  have hdisj_aa'X₁ : Disjoint ({a, a'} : Finset V) X₁ :=
    disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzX := (mem_inter.mp hz2).2; rw [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl <;> [exact ne_AX ha hzX rfl; exact ne_AX ha' hzX rfl]
  have hW_card : #W + #X₁ + 2 = Fintype.card V := by
    have h1 := card_sdiff_add_card_inter (univ : Finset V) ({a, a'} ∪ X₁)
    rw [univ_inter, card_union_of_disjoint hdisj_aa'X₁, card_pair haa', card_univ] at h1
    change #W + (2 + #X₁) = Fintype.card V at h1; omega
  let S₀ : Finset (Finset V) := H.incEdges a ∪ H.incEdges a'
  let S₁ : Finset (Finset V) := H.edges \ S₀
  have hS₀_sub : S₀ ⊆ H.edges := union_subset
    (fun _ he ↦ (mem_incEdges_iff.mp he).1) (fun _ he ↦ (mem_incEdges_iff.mp he).1)
  have hS₀_card : #S₀ ≤ 4 := by
    have h1 := card_union_le (H.incEdges a) (H.incEdges a')
    rwa [← degree_def, ← degree_def, degree_eq_two_of_mem_vertA hmin ha,
      degree_eq_two_of_mem_vertA hmin ha'] at h1
  have hdisj_X₁W : Disjoint X₁ W :=
    disjoint_left.mpr fun z hzX hzW ↦ (mem_sdiff.mp hzW).2 (mem_union_right _ hzX)
  have hS₀_bound : ∀ e ∈ S₀, #(e ∩ X₁) + #(e ∩ W) ≤ 2 := fun e he ↦ by
    have hsub : (e ∩ X₁) ∪ (e ∩ W) ⊆ e \ {a, a'} := fun z hz ↦ by
      rcases mem_union.mp hz with hz1 | hz2
      · exact mem_sdiff.mpr ⟨(mem_inter.mp hz1).1,
          fun hm ↦ disjoint_left.mp hdisj_aa'X₁ hm (mem_inter.mp hz1).2⟩
      · exact mem_sdiff.mpr ⟨(mem_inter.mp hz2).1,
          fun hm ↦ (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_union_left _ hm)⟩
    have hle1 : #(e ∩ X₁) + #(e ∩ W) ≤ #(e \ {a, a'}) := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj_X₁W)]
      exact card_le_card hsub
    have hmeet : 1 ≤ #(e ∩ {a, a'}) := card_pos.mpr <| by
      rcases mem_union.mp he with h1 | h2
      · exact ⟨a, mem_inter.mpr ⟨(mem_incEdges_iff.mp h1).2, by simp⟩⟩
      · exact ⟨a', mem_inter.mpr ⟨(mem_incEdges_iff.mp h2).2, by simp⟩⟩
    have hsplit := card_sdiff_add_card_inter e ({a, a'} : Finset V)
    rw [H.edge_card e (hS₀_sub he)] at hsplit; omega
  let N₀ : ℕ := ∑ e ∈ S₀, #(e ∩ X₁)
  let M₀ : ℕ := ∑ e ∈ S₀, #(e ∩ W)
  have hN₀M₀ : N₀ + M₀ ≤ 8 := by
    have hsum_add : N₀ + M₀ = ∑ e ∈ S₀, (#(e ∩ X₁) + #(e ∩ W)) := by rw [← sum_add_distrib]
    have hle := (sum_le_sum hS₀_bound).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  have hX₁_le_N₀ : #X₁ ≤ N₀ := by
    have hsub : X₁ ⊆ S₀.biUnion (fun e ↦ e ∩ X₁) := fun x hx ↦ by
      rcases mem_inter.mp hx with ⟨hxN, _⟩
      obtain ⟨u, hu_mem, hxe⟩ : ∃ u, u ∈ S₀ ∧ x ∈ u := by
        rcases mem_union.mp hxN with h1 | h2
        · rcases mem_incNeighbors_iff.mp h1 with ⟨_, e, heH, hae, hxe⟩
          exact ⟨e, mem_union_left _ (mem_incEdges_iff.mpr ⟨heH, hae⟩), hxe⟩
        · rcases mem_incNeighbors_iff.mp h2 with ⟨_, e, heH, ha'e, hxe⟩
          exact ⟨e, mem_union_right _ (mem_incEdges_iff.mpr ⟨heH, ha'e⟩), hxe⟩
      exact mem_biUnion.mpr ⟨u, hu_mem, mem_inter.mpr ⟨hxe, hx⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  let F : Finset (Finset V) := H.edges.filter (fun e ↦ (e ∩ X₁).Nonempty)
  let N₁ : ℕ := ∑ e ∈ S₁, #(e ∩ X₁)
  have hW_bound : 2 * #W ≤ M₀ + 2 * N₁ := by
    have hfor_W : ∀ v ∈ W, 2 ≤ #(F.filter (v ∈ ·)) := fun v hv ↦ by
      have hv_not := (mem_sdiff.mp hv).2
      simp only [mem_union, mem_insert, mem_singleton, not_or] at hv_not
      rcases hv_not with ⟨⟨hva, hva'⟩, hvX₁⟩
      have hnot : {a, a', v} ∉ H.edges := fun heH ↦ by
        rcases (mem_vertA_iff_vertX.mp ha).2 _ heH (by simp) with ⟨x, hxX, hxm⟩
        rw [mem_insert, mem_insert, mem_singleton] at hxm
        rcases hxm with rfl | rfl | rfl
        · exact ne_AX ha hxX rfl
        · exact ne_AX ha' hxX rfl
        · exact hvX₁ (mem_inter.mpr ⟨mem_union_left _
            (mem_incNeighbors_iff.mpr ⟨hva, _, heH, by simp, by simp⟩), hxX⟩)
      have hgood : IsGoodPair H a v ∨ IsGoodPair H a' v :=
        (exists_isGoodPair_of_notMem_saturated hsat haa' (Ne.symm hva')
          (Ne.symm hva) hnot).elim (fun h ↦ absurd h hbad_aa'.not_isGoodPair)
          (·.elim Or.inr Or.inl)
      have hEqF : H.edges.filter (fun e ↦ v ∈ e ∧ (e ∩ X₁).Nonempty) = F.filter (v ∈ ·) := by
        ext e; simp only [F, mem_filter]; tauto
      rw [← hEqF]; exact badPair_good_witness_edges X₁ rfl hgood
    have h2W : 2 * #W ≤ ∑ e ∈ F, #(e ∩ W) :=
      (sum_const_mul_le W (fun v ↦ #(F.filter (v ∈ ·))) 2 hfor_W).trans_eq
        (sum_card_filter_mem_eq_sum_card_inter F W)
    have hF_part : F = (F ∩ S₀) ∪ (F ∩ S₁) := by
      ext e; simp only [F, S₁, mem_union, mem_inter, mem_filter, mem_sdiff]; tauto
    have hFS₁ : ∑ e ∈ F ∩ S₁, #(e ∩ W) ≤ 2 * N₁ := by
      have h1 : ∀ e ∈ F ∩ S₁, #(e ∩ W) ≤ 2 * #(e ∩ X₁) := fun e he ↦ by
        rcases mem_filter.mp (mem_inter.mp he).1 with ⟨heH, hneX₁⟩
        have hpos : 1 ≤ #(e ∩ X₁) := card_pos.mpr hneX₁
        have hle3 : #(e ∩ W) + #(e ∩ X₁) ≤ 3 := by
          rw [← card_union_of_disjoint
            (Disjoint.mono inter_subset_right inter_subset_right hdisj_X₁W.symm)]
          exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq
            (H.edge_card e heH)
        omega
      have h2 := (sum_le_sum h1).trans
        (sum_le_sum_of_subset (inter_subset_right : F ∩ S₁ ⊆ S₁))
      rwa [← mul_sum] at h2
    have hFS₀ : ∑ e ∈ F ∩ S₀, #(e ∩ W) ≤ M₀ := sum_le_sum_of_subset inter_subset_right
    rw [hF_part, sum_union (Disjoint.mono inter_subset_right inter_subset_right
      disjoint_sdiff_self_right)] at h2W; omega
  have hX₁_deg : ∑ x ∈ X₁, H.degree x = N₀ + N₁ := by
    rw [sum_degree_eq_sum_card_inter H X₁, ← union_sdiff_of_subset hS₀_sub,
      sum_union disjoint_sdiff_self_right]
  have hsum_all := sum_degree_eq_mul_card_edges H
  rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H),
    ← sum_sdiff (inter_subset_right : X₁ ⊆ vertX H), hX₁_deg] at hsum_all
  have hsum_all' : ∑ v ∈ vertX H \ X₁, H.degree v + (N₀ + N₁) + ∑ v ∈ vertA H, H.degree v =
      3 * #H.edges := hsum_all
  have hX_rem : 3 * #(vertX H \ X₁) ≤ ∑ v ∈ vertX H \ X₁, H.degree v :=
    sum_const_mul_le _ H.degree 3 fun _ hv ↦ mem_vertX_iff.mp (mem_sdiff.mp hv).1
  have hA_deg : 2 * #(vertA H) ≤ ∑ v ∈ vertA H, H.degree v :=
    sum_const_mul_le _ H.degree 2 fun _ hv ↦ (degree_eq_two_of_mem_vertA hmin hv).symm.le
  have hX_sdiff : #(vertX H \ X₁) + #X₁ = #(vertX H) := by
    have h1 := card_sdiff_add_card_inter (vertX H) X₁
    rwa [inter_eq_right.mpr inter_subset_right] at h1
  have hXA := card_vertX_add_card_vertA_of_vertB_eq_empty hB
  have h3E : 3 * #(vertX H \ X₁) + N₀ + N₁ + 2 * #(vertA H) ≤ 3 * #H.edges := by
    have := hX_rem; have := hA_deg; omega
  omega

end BadPairCase

/-! ### Case 2: Every pair in `vertA H` is good -/

section AllGoodCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma allGood_case_D3 [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hsat : H.IsBergeSaturated bergeK4Graph)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H) (hab : xₐ ≠ x_b) (hcd : x_c ≠ x_d)
    (hxaX : xₐ ∈ vertX H) (hxbX : x_b ∈ vertX H) (hxcX : x_c ∈ vertX H) (hxdX : x_d ∈ vertX H)
    (he812 : ({a₈, xₐ, x_b} : Finset V) ≠ {a₈, x_c, x_d})
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (p₁ p₂ : V → V) (e₁ e₂ e₃ : V → Finset V)
    (hprop : ∀ a ∈ (vertA H).erase a₈,
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      e₁ a ≠ e₂ a ∧ e₁ a ≠ e₃ a ∧ e₂ a ≠ e₃ a ∧
      H.incEdges a = {e₁ a, e₂ a} ∧
      e₁ a ∈ H.edges ∧ e₂ a ∈ H.edges ∧ e₃ a ∈ H.edges ∧
      a ∈ e₁ a ∧ p₁ a ∈ e₁ a ∧ a ∈ e₂ a ∧ p₂ a ∈ e₂ a ∧
      p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a)
    (hD3 : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) = 3)
    (hA3 : 3 ≤ #(vertA H)) : Fintype.card V ≤ #H.edges := by
  set A' := (vertA H).erase a₈; set D := A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)
  have hD_sub4 : D ⊆ {xₐ, x_b, x_c, x_d} := fun z hz ↦ by
    rcases mem_biUnion.mp hz with ⟨a, haA', hza⟩; rw [mem_insert, mem_singleton] at hza
    rcases hza with rfl | rfl
    · have hm := (hprop a haA').1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
    · have hm := (hprop a haA').2.1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
  have hDX : D ⊆ vertX H := fun z hz ↦ by
    have hz4 := hD_sub4 hz; simp only [mem_insert, mem_singleton] at hz4
    rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
  have hpD : ∀ a ∈ A', p₁ a ∈ D ∧ p₂ a ∈ D := fun a haA' ↦
    ⟨mem_biUnion.mpr ⟨a, haA', by simp⟩, mem_biUnion.mpr ⟨a, haA', by simp⟩⟩
  have hinc_a' : ∀ a ∈ A',
      H.incEdges a = {e₁ a, e₂ a} ∧ e₁ a ≠ e₂ a ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a := fun a ha ↦
    ⟨(hprop a ha).2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.1,
      (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rcases allGood_deg_D_identity hfree hmin hB hAllGood ha₈ p₁ p₂ e₁ e₂ hinc_a' hpD with
    ⟨_, _, _, _, hnot8, hc1, hc2, hc3, hsum_deg⟩
  set E₈ := H.incEdges a₈; set E_A' := A'.biUnion H.incEdges; set E_X := edgesWithinVertX H
  have he3_mem : ∀ a ∈ A', e₃ a ∈ E_A' ∪ E_X ∧ 2 ≤ #(e₃ a ∩ D) := fun a ha ↦ by
    rcases hprop a ha with ⟨_, _, hp12, _, _, _, _, _, _, _, _, he3H, _, _, _, _, hp1e3, hp2e3,
      _, ha8_not⟩
    refine ⟨hnot8 _ he3H ha8_not, (card_pair hp12).symm.le.trans (card_le_card
      (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hp1e3, (hpD a ha).1⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2e3, (hpD a ha).2⟩)⟩))⟩
  have he8_ge3 : 3 ≤ ∑ e ∈ E₈, #(e ∩ D) := by
    rw [hinc8, sum_pair he812]
    have hsub : D ⊆ ({a₈, xₐ, x_b} ∩ D) ∪ ({a₈, x_c, x_d} ∩ D) := fun z hz ↦ by
      have hz4 := hD_sub4 hz; simp only [mem_union, mem_inter, mem_insert, mem_singleton] at hz4 ⊢
      tauto
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have hcombined : 6 ≤ (∑ e ∈ E₈, #(e ∩ D)) + ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := by
    by_cases hex3 : ∃ e ∈ E_X, 3 ≤ #(e ∩ D)
    · rcases hex3 with ⟨e, heX, h3⟩
      have := (hc3 e heX h3).trans
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_union_right E_A' heX))
      omega
    · push Not at hex3
      have hle2_all : ∀ e ∈ E_A' ∪ E_X, #(e ∩ D) ≤ 2 := fun e he ↦ by
        rcases mem_union.mp he with heA' | heX
        · rcases mem_biUnion.mp heA' with ⟨b, hbA', heb⟩
          rcases mem_incEdges_iff.mp heb with ⟨heH, hbe⟩
          have hbD : b ∉ D := fun hm ↦ ne_AX (erase_subset _ _ hbA') (hDX hm) rfl
          have hsub : e ∩ D ⊆ e.erase b := fun z hz ↦
            mem_erase.mpr ⟨fun h ↦ hbD (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbe, H.edge_card e heH])
        · have := hex3 e heX; omega
      rcases card_pos.mp (by rw [card_erase_of_mem ha₈]; omega : 0 < #A') with ⟨a₁, ha₁⟩
      obtain ⟨a₂, ha₂, hpair_ne⟩ : ∃ a₂ ∈ A', ({p₁ a₁, p₂ a₁} : Finset V) ≠ {p₁ a₂, p₂ a₂} := by
        by_contra hno; push Not at hno
        have hsub2 : D ⊆ {p₁ a₁, p₂ a₁} := fun z hz ↦ by
          rcases mem_biUnion.mp hz with ⟨a, ha, hza⟩
          exact (hno a ha) ▸ hza
        have hcard2 : #({p₁ a₁, p₂ a₁} : Finset V) ≤ 2 :=
          (card_insert_le _ _).trans (by rw [card_singleton])
        have := (card_le_card hsub2).trans hcard2
        omega
      rcases he3_mem a₁ ha₁ with ⟨hm1, h21⟩; rcases he3_mem a₂ ha₂ with ⟨hm2, h22⟩
      have hne3 : e₃ a₁ ≠ e₃ a₂ := fun hEq ↦ by
        have hsubU : ({p₁ a₁, p₂ a₁} : Finset V) ∪ {p₁ a₂, p₂ a₂} ⊆ e₃ a₁ ∩ D := union_subset
          (insert_subset_iff.mpr ⟨mem_inter.mpr
            ⟨(hprop a₁ ha₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a₁ ha₁).1⟩,
            singleton_subset_iff.mpr (mem_inter.mpr
              ⟨(hprop a₁ ha₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a₁ ha₁).2⟩)⟩)
          (insert_subset_iff.mpr ⟨mem_inter.mpr
            ⟨hEq ▸ (hprop a₂ ha₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a₂ ha₂).1⟩,
            singleton_subset_iff.mpr (mem_inter.mpr
              ⟨hEq ▸ (hprop a₂ ha₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a₂ ha₂).2⟩)⟩)
        have hle2 := (card_le_card hsubU).trans (hle2_all _ hm1)
        exact hpair_ne ((eq_of_subset_of_card_le subset_union_left
          (by rw [card_pair (hprop a₁ ha₁).2.2.1]; exact hle2)).trans
          (eq_of_subset_of_card_le subset_union_right
            (by rw [card_pair (hprop a₂ ha₂).2.2.1]; exact hle2)).symm)
      by_cases h4 : #({xₐ, x_b, x_c, x_d} : Finset V) ≤ 3
      · have hEq4 : D = {xₐ, x_b, x_c, x_d} := eq_of_subset_of_card_le hD_sub4 (by omega)
        have ha8D : a₈ ∉ D := fun hm ↦ ne_AX ha₈ (hDX hm) rfl
        have inter_pair : ∀ u v : V, u ≠ v → u ∈ D → v ∈ D →
            #(({a₈, u, v} : Finset V) ∩ D) = 2 := fun u v huv huD hvD ↦ by
          have hsub : ({u, v} : Finset V) ⊆ {a₈, u, v} ∩ D := insert_subset_iff.mpr
            ⟨mem_inter.mpr ⟨by simp, huD⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp, hvD⟩)⟩
          have hsub' : ({a₈, u, v} ∩ D) ⊆ {u, v} := fun z hz ↦ by
            rcases mem_inter.mp hz with ⟨hz1, hzD⟩
            rw [mem_insert, mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl | rfl
            · exact absurd hzD ha8D
            · simp
            · simp
          rw [eq_of_subset_of_card_le hsub' (card_pair huv ▸ card_le_card hsub),
            card_pair huv]
        rw [hinc8, sum_pair he812,
          inter_pair xₐ x_b hab (hEq4 ▸ by simp) (hEq4 ▸ by simp),
          inter_pair x_c x_d hcd (hEq4 ▸ by simp) (hEq4 ▸ by simp)]
        have hsum2 := sum_le_sum_of_subset (f := edgeContrib E_A' D)
          (insert_subset_iff.mpr ⟨hm1, singleton_subset_iff.mpr hm2⟩)
        rw [sum_pair hne3] at hsum2; have := hc1 _ hm1 h21; have := hc1 _ hm2 h22; omega
      · push Not at h4
        have hdisj_abcd : Disjoint ({xₐ, x_b} : Finset V) {x_c, x_d} := by
          rw [disjoint_left]; intro z hz1 hz2
          have hle : #({xₐ, x_b, x_c, x_d} : Finset V) ≤ 3 := by
            rw [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · rw [insert_eq_of_mem (by simp [hz2])]
              exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
            · rw [show ({xₐ, z, x_c, x_d} : Finset V) = insert z {xₐ, x_c, x_d} by
                ext w; simp [or_comm, or_left_comm], insert_eq_of_mem (by simp [hz2])]
              exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
          omega
        by_cases hX12 : e₃ a₁ ∈ E_X ∨ e₃ a₂ ∈ E_X
        · have hsum2 := sum_le_sum_of_subset (f := edgeContrib E_A' D)
            (insert_subset_iff.mpr ⟨hm1, singleton_subset_iff.mpr hm2⟩)
          rw [sum_pair hne3] at hsum2
          rcases hX12 with hX1 | hX2 <;>
            [have := hc2 _ hX1 h21; have := hc1 _ hm1 h21] <;>
            [have := hc1 _ hm2 h22; have := hc2 _ hX2 h22] <;> omega
        · push Not at hX12
          have ea_bad : ∀ a ∈ A', e₃ a ∈ E_A' → IsBadPair H (p₁ a) (p₂ a) := fun a ha hEA ↦ by
            rcases allGood_ea_prime_edge_props hfree hmin hB hAllGood (erase_subset _ _)
              p₁ p₂ e₁ e₂ (fun a' ha' ↦ ⟨(hinc_a' a' ha').1, (hinc_a' a' ha').2.2.1,
                (hinc_a' a' ha').2.2.2⟩) hDX hpD hEA (he3_mem a ha).2 with
              ⟨_, _, _, _, hc2a, _, _, _, hbad_a⟩
            have hsub : {p₁ a, p₂ a} ⊆ e₃ a ∩ D := insert_subset_iff.mpr
              ⟨mem_inter.mpr ⟨(hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a ha).1⟩,
                singleton_subset_iff.mpr (mem_inter.mpr
                  ⟨(hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a ha).2⟩)⟩
            have hEq := eq_of_subset_of_card_le hsub
              (by rw [hc2a, card_pair (hprop a ha).2.2.1])
            exact hbad_a (p₁ a) (p₂ a) (hprop a ha).2.2.1 hEq.symm
          have hbad1 := ea_bad a₁ ha₁ ((mem_union.mp hm1).resolve_right hX12.1)
          have hbad2 := ea_bad a₂ ha₂ ((mem_union.mp hm2).resolve_right hX12.2)
          have hD_split : #(D ∩ {xₐ, x_b}) + #(D ∩ {x_c, x_d}) = 3 := by
            rw [← card_union_of_disjoint
              (Disjoint.mono inter_subset_right inter_subset_right hdisj_abcd),
              ← inter_union_distrib_left,
              show ({xₐ, x_b} : Finset V) ∪ {x_c, x_d} = {xₐ, x_b, x_c, x_d} by
                ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto,
              inter_eq_left.mpr hD_sub4, hD3]
          have hpos_ab : 1 ≤ #(D ∩ {xₐ, x_b}) := card_pos.mpr
            ⟨p₁ a₁, mem_inter.mpr ⟨(hpD a₁ ha₁).1, (hprop a₁ ha₁).1⟩⟩
          have hpos_cd : 1 ≤ #(D ∩ {x_c, x_d}) := card_pos.mpr
            ⟨p₂ a₁, mem_inter.mpr ⟨(hpD a₁ ha₁).2, (hprop a₁ ha₁).2.1⟩⟩
          have hle_ab : #(D ∩ {xₐ, x_b}) ≤ 2 :=
            (card_le_card inter_subset_right).trans (card_insert_le _ _)
          have hD_edge : D ∈ E_X := by
            rcases (by omega : #(D ∩ {xₐ, x_b}) = 1 ∨ #(D ∩ {xₐ, x_b}) = 2) with hab1 | hab2
            · rcases card_eq_one.mp hab1 with ⟨x, hx_eq⟩
              have hp11 : p₁ a₁ = x := mem_singleton.mp
                (hx_eq ▸ mem_inter.mpr ⟨(hpD a₁ ha₁).1, (hprop a₁ ha₁).1⟩)
              have hp12 : p₁ a₂ = x := mem_singleton.mp
                (hx_eq ▸ mem_inter.mpr ⟨(hpD a₂ ha₂).1, (hprop a₂ ha₂).1⟩)
              have hcd_eq : ({p₂ a₁, p₂ a₂} : Finset V) = {x_c, x_d} := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨(hprop a₁ ha₁).2.1,
                  singleton_subset_iff.mpr (hprop a₂ ha₂).2.1⟩)
                (by rw [card_pair hcd, card_pair (fun hEq ↦ hpair_ne (by rw [hp11, hp12, hEq]))])
              have hbad_p : ∀ y ∈ ({x_c, x_d} : Finset V), IsBadPair H x y := fun y hy ↦ by
                have hm : y ∈ ({p₂ a₁, p₂ a₂} : Finset V) := hcd_eq ▸ hy
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl <;> [exact hp11 ▸ hbad1; exact hp12 ▸ hbad2]
              have hbad_cd : IsBadPair H x_c x_d := fact1_part2_one hfree
                (ne_AX ha₈ hxcX) (ne_AX ha₈ hxdX) hcd
                (mem_incEdges_iff.mp (hinc8 ▸ mem_insert_of_mem (mem_singleton_self _))).1
                (degree_eq_two_of_mem_vertA hmin ha₈).le
              have hx_ab : x ∈ ({xₐ, x_b} : Finset V) :=
                (mem_inter.mp (hx_eq ▸ mem_singleton_self x)).2
              have hxc : x ≠ x_c := fun h ↦ disjoint_left.mp hdisj_abcd hx_ab (h ▸ by simp)
              have hxd : x ≠ x_d := fun h ↦ disjoint_left.mp hdisj_abcd hx_ab (h ▸ by simp)
              have hD_eq : D = {x, x_c, x_d} := by
                have hsub : {x, x_c, x_d} ⊆ D := insert_subset_iff.mpr
                  ⟨(mem_inter.mp (hx_eq ▸ mem_singleton_self x)).1,
                    hcd_eq ▸ insert_subset_iff.mpr
                      ⟨(hpD a₁ ha₁).2, singleton_subset_iff.mpr (hpD a₂ ha₂).2⟩⟩
                exact (eq_of_subset_of_card_le hsub
                  (by rw [card_insert_of_notMem (by simp [hxc, hxd]), card_pair hcd, hD3])).symm
              exact mem_edgesWithinVertX_iff.mpr ⟨hD_eq ▸ edge_of_all_bad hsat hxc hcd hxd
                (hbad_p _ (by simp)) hbad_cd (hbad_p _ (by simp)), hDX⟩
            · have hcd1 : #(D ∩ {x_c, x_d}) = 1 := by omega
              rcases card_eq_one.mp hcd1 with ⟨y, hy_eq⟩
              have hp21 : p₂ a₁ = y := mem_singleton.mp
                (hy_eq ▸ mem_inter.mpr ⟨(hpD a₁ ha₁).2, (hprop a₁ ha₁).2.1⟩)
              have hp22 : p₂ a₂ = y := mem_singleton.mp
                (hy_eq ▸ mem_inter.mpr ⟨(hpD a₂ ha₂).2, (hprop a₂ ha₂).2.1⟩)
              have hab_eq : ({p₁ a₁, p₁ a₂} : Finset V) = {xₐ, x_b} := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨(hprop a₁ ha₁).1,
                  singleton_subset_iff.mpr (hprop a₂ ha₂).1⟩)
                (by rw [card_pair hab, card_pair (fun hEq ↦ hpair_ne (by rw [hp21, hp22, hEq]))])
              have hbad_p : ∀ x ∈ ({xₐ, x_b} : Finset V), IsBadPair H x y := fun x hx ↦ by
                have hm : x ∈ ({p₁ a₁, p₁ a₂} : Finset V) := hab_eq ▸ hx
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl <;> [exact hp21 ▸ hbad1; exact hp22 ▸ hbad2]
              have hbad_ab : IsBadPair H xₐ x_b := fact1_part2_one hfree
                (ne_AX ha₈ hxaX) (ne_AX ha₈ hxbX) hab
                (mem_incEdges_iff.mp (hinc8 ▸ mem_insert_self _ _)).1
                (degree_eq_two_of_mem_vertA hmin ha₈).le
              have hy_cd : y ∈ ({x_c, x_d} : Finset V) :=
                (mem_inter.mp (hy_eq ▸ mem_singleton_self y)).2
              have hay : xₐ ≠ y := fun h ↦ disjoint_right.mp hdisj_abcd hy_cd (h ▸ by simp)
              have hby : x_b ≠ y := fun h ↦ disjoint_right.mp hdisj_abcd hy_cd (h ▸ by simp)
              have hD_eq : D = {xₐ, x_b, y} := by
                have hsub_ab : ({xₐ, x_b} : Finset V) ⊆ D := hab_eq ▸
                  insert_subset_iff.mpr ⟨(hpD a₁ ha₁).1, singleton_subset_iff.mpr (hpD a₂ ha₂).1⟩
                have hsub : {xₐ, x_b, y} ⊆ D := insert_subset_iff.mpr ⟨hsub_ab (by simp),
                  insert_subset_iff.mpr ⟨hsub_ab (by simp), singleton_subset_iff.mpr
                    (mem_inter.mp (hy_eq ▸ mem_singleton_self y)).1⟩⟩
                exact (eq_of_subset_of_card_le hsub
                  (by rw [card_insert_of_notMem (by simp [hab, hay]), card_pair hby, hD3])).symm
              exact mem_edgesWithinVertX_iff.mpr ⟨hD_eq ▸ edge_of_all_bad hsat hab hby hay
                hbad_ab (hbad_p _ (by simp)) (hbad_p _ (by simp)), hDX⟩
          have hS3 := (hc3 D hD_edge (by rw [inter_self, hD3])).trans
            (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_union_right E_A' hD_edge))
          omega
  have hA'_eq : #((vertA H).erase a₈) = #(vertA H) - 1 := card_erase_of_mem ha₈
  exact allGood_card_edges_of_deg_D_ge hmin hB hDX (by omega)

private lemma allGood_case_D4_deg_sum_ge [Nonempty V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hsat : H.IsBergeSaturated bergeK4Graph)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H) (hab : xₐ ≠ x_b) (hcd : x_c ≠ x_d)
    (hxaX : xₐ ∈ vertX H) (hxbX : x_b ∈ vertX H) (hxcX : x_c ∈ vertX H) (hxdX : x_d ∈ vertX H)
    (he812 : ({a₈, xₐ, x_b} : Finset V) ≠ {a₈, x_c, x_d})
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (p₁ p₂ : V → V) (e₁ e₂ e₃ : V → Finset V)
    (hprop : ∀ a ∈ (vertA H).erase a₈,
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      e₁ a ≠ e₂ a ∧ e₁ a ≠ e₃ a ∧ e₂ a ≠ e₃ a ∧
      H.incEdges a = {e₁ a, e₂ a} ∧
      e₁ a ∈ H.edges ∧ e₂ a ∈ H.edges ∧ e₃ a ∈ H.edges ∧
      a ∈ e₁ a ∧ p₁ a ∈ e₁ a ∧ a ∈ e₂ a ∧ p₂ a ∈ e₂ a ∧
      p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a)
    (hD4 : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) = 4) :
    2 * #(vertA H) + 6 ≤
      ∑ x ∈ ((vertA H).erase a₈).biUnion (fun a ↦ ({p₁ a, p₂ a} : Finset V)), H.degree x := by
  set A' := (vertA H).erase a₈; set D := A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)
  have hD_sub4 : D ⊆ {xₐ, x_b, x_c, x_d} := fun z hz ↦ by
    rcases mem_biUnion.mp hz with ⟨a, haA', hza⟩; rw [mem_insert, mem_singleton] at hza
    rcases hza with rfl | rfl
    · have hm := (hprop a haA').1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
    · have hm := (hprop a haA').2.1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
  have hDX : D ⊆ vertX H := fun z hz ↦ by
    have hz4 := hD_sub4 hz; simp only [mem_insert, mem_singleton] at hz4
    rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
  have hpD : ∀ a ∈ A', p₁ a ∈ D ∧ p₂ a ∈ D := fun a haA' ↦
    ⟨mem_biUnion.mpr ⟨a, haA', by simp⟩, mem_biUnion.mpr ⟨a, haA', by simp⟩⟩
  have hcard4 : #({xₐ, x_b, x_c, x_d} : Finset V) = 4 := le_antisymm
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_insert_le _ _))))) (hD4 ▸ card_le_card hD_sub4)
  have hD_eq4 : D = {xₐ, x_b, x_c, x_d} := eq_of_subset_of_card_le hD_sub4 (by omega)
  have hdisj_abcd : Disjoint ({xₐ, x_b} : Finset V) {x_c, x_d} := by
    have hcu := card_union_add_card_inter ({xₐ, x_b} : Finset V) {x_c, x_d}
    rw [show ({xₐ, x_b} : Finset V) ∪ {x_c, x_d} = {xₐ, x_b, x_c, x_d} by
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto,
      hcard4, card_pair hab, card_pair hcd] at hcu
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hinc_a' : ∀ a ∈ A',
      H.incEdges a = {e₁ a, e₂ a} ∧ e₁ a ≠ e₂ a ∧ p₁ a ∈ e₁ a ∧ p₂ a ∈ e₂ a := fun a ha ↦
    ⟨(hprop a ha).2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.1,
      (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rcases allGood_deg_D_identity hfree hmin hB hAllGood ha₈ p₁ p₂ e₁ e₂ hinc_a' hpD with
    ⟨_, _, _, _, hnot8, hc1, hc2, hc3, hsum_deg⟩
  set E₈ := H.incEdges a₈; set E_A' := A'.biUnion H.incEdges; set E_X := edgesWithinVertX H
  have he8_4 : ∑ e ∈ E₈, #(e ∩ D) = 4 := by
    have h1 : ({a₈, xₐ, x_b} : Finset V) ∩ D = {xₐ, x_b} := by
      have ha8 : a₈ ∉ D := fun hm ↦ by
        rw [hD_eq4] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          first | exact ne_AX ha₈ hxaX rfl | exact ne_AX ha₈ hxbX rfl
                | exact ne_AX ha₈ hxcX rfl | exact ne_AX ha₈ hxdX rfl
      ext z; rw [mem_inter, hD_eq4]; simp only [mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun hz ↦ ha8 (hz ▸ hD_eq4 ▸ by simp [h2])),
        fun h ↦ ⟨Or.inr h, by tauto⟩⟩
    have h2 : ({a₈, x_c, x_d} : Finset V) ∩ D = {x_c, x_d} := by
      have ha8 : a₈ ∉ D := fun hm ↦ by
        rw [hD_eq4] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          first | exact ne_AX ha₈ hxaX rfl | exact ne_AX ha₈ hxbX rfl
                | exact ne_AX ha₈ hxcX rfl | exact ne_AX ha₈ hxdX rfl
      ext z; rw [mem_inter, hD_eq4]; simp only [mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun hz ↦ ha8 (hz ▸ hD_eq4 ▸ by simp [h2])),
        fun h ↦ ⟨Or.inr h, by tauto⟩⟩
    rw [hinc8, sum_pair he812, h1, h2, card_pair hab, card_pair hcd]
  have he3_mem : ∀ a ∈ A', e₃ a ∈ E_A' ∪ E_X ∧ 2 ≤ #(e₃ a ∩ D) := fun a ha ↦ by
    rcases hprop a ha with ⟨_, _, hp12, _, _, _, _, _, _, _, _, he3H, _, _, _, _, hp1e3, hp2e3,
      _, ha8_not⟩
    refine ⟨hnot8 _ he3H ha8_not, (card_pair hp12).symm.le.trans (card_le_card
      (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hp1e3, (hpD a ha).1⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2e3, (hpD a ha).2⟩)⟩))⟩
  set E_X2 := E_X.filter fun e ↦ 2 ≤ #(e ∩ D)
  have hS_ge4 : 4 ≤ ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := by
    by_cases hEX2_ge2 : 2 ≤ #E_X2
    · have h1 := sum_const_mul_le E_X2 (edgeContrib E_A' D) 2 fun e he ↦
        hc2 e (mem_filter.mp he).1 (mem_filter.mp he).2
      have h2 : ∑ x ∈ E_X2, edgeContrib E_A' D x ≤
          ∑ e ∈ E_A' ∪ E_X, edgeContrib E_A' D e := sum_le_sum_of_subset
        ((filter_subset (fun e ↦ 2 ≤ #(e ∩ D)) E_X).trans (subset_union_right (s₁ := E_A')))
      omega
    · by_cases hEX2_1 : #E_X2 = 1
      · rcases card_eq_one.mp hEX2_1 with ⟨e_star, he_star_eq⟩
        rcases mem_filter.mp (he_star_eq ▸ mem_singleton_self _) with ⟨he_star_X, he_star_2⟩
        by_cases he_star_3 : 3 ≤ #(e_star ∩ D)
        · obtain ⟨a₁, ha₁, ha₁_not⟩ : ∃ a₁ ∈ A', ¬ ({p₁ a₁, p₂ a₁} ⊆ e_star) := by
            by_contra hno; push Not at hno
            have hsub : D ⊆ e_star ∩ D := fun z hz ↦ by
              rcases mem_biUnion.mp hz with ⟨a, ha, hza⟩; exact mem_inter.mpr ⟨hno a ha hza, hz⟩
            have hle := card_le_card hsub
            have hle3 : #(e_star ∩ D) ≤ 3 := (card_le_card inter_subset_left).trans_eq
              (H.edge_card e_star (mem_edgesWithinVertX_iff.mp he_star_X).1)
            omega
          have hne_star : e₃ a₁ ≠ e_star := fun hEq ↦ ha₁_not (insert_subset_iff.mpr
            ⟨hEq ▸ (hprop a₁ ha₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              singleton_subset_iff.mpr (hEq ▸ (hprop a₁ ha₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩)
          rcases he3_mem a₁ ha₁ with ⟨hm1, h21⟩
          have hsum2 := sum_le_sum_of_subset (f := edgeContrib E_A' D)
            (insert_subset_iff.mpr ⟨mem_union_right _ he_star_X, singleton_subset_iff.mpr hm1⟩)
          rw [sum_pair hne_star.symm] at hsum2
          have := hc3 _ he_star_X he_star_3; have := hc1 _ hm1 h21; omega
        · have he_star_card2 : #(e_star ∩ D) = 2 := by omega
          obtain ⟨a₁, ha₁, hne1⟩ : ∃ a₁ ∈ A', e₃ a₁ ≠ e_star := by
            by_contra hno; push Not at hno
            have hsub : D ⊆ e_star ∩ D := fun z hz ↦ by
              rcases mem_biUnion.mp hz with ⟨a, ha, hza⟩; rw [mem_insert, mem_singleton] at hza
              rcases hza with rfl | rfl <;> exact mem_inter.mpr ⟨hno a ha ▸
                (by first | exact (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
                  exact (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hz⟩
            have := card_le_card hsub; omega
          rcases he3_mem a₁ ha₁ with ⟨hm1, h21⟩
          have hEA1 : e₃ a₁ ∈ E_A' := (mem_union.mp hm1).resolve_right fun hX1 ↦
            hne1 (mem_singleton.mp (he_star_eq ▸ mem_filter.mpr ⟨hX1, h21⟩))
          rcases allGood_ea_prime_edge_props hfree hmin hB hAllGood (erase_subset _ _)
            p₁ p₂ e₁ e₂ (fun a ha ↦ ⟨(hinc_a' a ha).1, (hinc_a' a ha).2.2.1,
              (hinc_a' a ha).2.2.2⟩) hDX hpD hEA1 h21 with
            ⟨b₁, hb₁, hbe1, _, hc2_1, _, _, hmeet_1, _⟩
          have hneb1 : e₃ b₁ ≠ e₃ a₁ := fun hEq ↦
            (hprop b₁ hb₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hEq ▸ hbe1)
          rcases he3_mem b₁ hb₁ with ⟨hmb1, h2b1⟩
          by_cases hneb_star : e₃ b₁ ≠ e_star
          · have hsum3 := sum_le_sum_of_subset (f := edgeContrib E_A' D) (insert_subset_iff.mpr
              ⟨mem_union_right _ he_star_X, insert_subset_iff.mpr ⟨hm1,
                singleton_subset_iff.mpr hmb1⟩⟩)
            rw [sum_insert (by simp [hne1.symm, hneb_star.symm]), sum_pair hneb1.symm] at hsum3
            have := hc2 _ he_star_X he_star_2; have := hc1 _ hm1 h21; have := hc1 _ hmb1 h2b1
            omega
          · push Not at hneb_star
            have pair_inter_eq : ∀ a ∈ A', #(e₃ a ∩ D) = 2 → e₃ a ∩ D = {p₁ a, p₂ a} :=
              fun a ha hc2a ↦ (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_inter.mpr
                ⟨(hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a ha).1⟩,
                singleton_subset_iff.mpr (mem_inter.mpr
                  ⟨(hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpD a ha).2⟩)⟩)
                (by rw [hc2a, card_pair (hprop a ha).2.2.1])).symm
            have he_star_eq_b1 : e_star ∩ D = {p₁ b₁, p₂ b₁} :=
              hneb_star ▸ pair_inter_eq b₁ hb₁ (hneb_star.symm ▸ he_star_card2)
            have he3a1_eq : e₃ a₁ ∩ D = {p₁ a₁, p₂ a₁} := pair_inter_eq a₁ ha₁ hc2_1
            rcases hmeet_1 with ⟨z₀, hz₀⟩; rw [mem_inter, he3a1_eq] at hz₀
            have hU_le3 : #(({p₁ b₁, p₂ b₁} : Finset V) ∪ {p₁ a₁, p₂ a₁}) ≤ 3 := by
              have hcu := card_union_add_card_inter ({p₁ b₁, p₂ b₁} : Finset V) {p₁ a₁, p₂ a₁}
              have hpos_i : 1 ≤ #(({p₁ b₁, p₂ b₁} : Finset V) ∩ {p₁ a₁, p₂ a₁}) :=
                card_pos.mpr ⟨z₀, mem_inter.mpr hz₀⟩
              have := card_insert_le (p₁ b₁) {p₂ b₁}; have := card_insert_le (p₁ a₁) {p₂ a₁}
              simp only [card_singleton] at *
              omega
            obtain ⟨z₁, hz₁D, hz₁_not⟩ :
                ∃ z₁ ∈ D, z₁ ∉ ({p₁ b₁, p₂ b₁} : Finset V) ∪ {p₁ a₁, p₂ a₁} := by
              by_contra hno; push Not at hno
              have := card_le_card (fun z hz ↦ hno z hz); omega
            rcases mem_biUnion.mp hz₁D with ⟨a₂, ha₂, hza₂⟩
            have hz₁_e3a2 : z₁ ∈ e₃ a₂ ∩ D := by
              rw [mem_insert, mem_singleton] at hza₂
              rcases hza₂ with rfl | rfl <;> exact mem_inter.mpr
                ⟨by first | exact (hprop a₂ ha₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
                  exact (hprop a₂ ha₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz₁D⟩
            have hne2_star : e₃ a₂ ≠ e_star := fun hEq ↦ hz₁_not (mem_union_left _
              (he_star_eq_b1 ▸ hEq ▸ hz₁_e3a2))
            have hne2_1 : e₃ a₂ ≠ e₃ a₁ := fun hEq ↦ hz₁_not (mem_union_right _
              (he3a1_eq ▸ hEq ▸ hz₁_e3a2))
            rcases he3_mem a₂ ha₂ with ⟨hm2, h22⟩
            have hsum3 := sum_le_sum_of_subset (f := edgeContrib E_A' D) (insert_subset_iff.mpr
              ⟨mem_union_right _ he_star_X, insert_subset_iff.mpr ⟨hm1,
                singleton_subset_iff.mpr hm2⟩⟩)
            rw [sum_insert (by simp [hne1.symm, hne2_star.symm]), sum_pair hne2_1.symm] at hsum3
            have := hc2 _ he_star_X he_star_2; have := hc1 _ hm1 h21; have := hc1 _ hm2 h22
            omega
      · exact allGood_D4_empty_EX2_surplus hfree hmin hB hsat hAllGood ha₈ hab hcd
          hxaX hxbX hxcX hxdX hinc8 p₁ p₂ e₁ e₂ e₃ (fun a ha ↦ ⟨(hprop a ha).1, (hprop a ha).2.1,
            (hprop a ha).2.2.1, (hprop a ha).2.2.2.1, (hprop a ha).2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (hprop a ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
          hD_eq4 hcard4 hdisj_abcd (by change #E_X2 = 0; omega)
  have hA'_eq : #((vertA H).erase a₈) = #(vertA H) - 1 := card_erase_of_mem ha₈
  omega

private lemma allGood_D4_mem_quad {H : UniformHypergraph 3 V}
    {v a b_v u₁ u₂ u₃ u₄ : V} {e f₁ f₂ f₃ : Finset V}
    (haA : a ∈ vertA H) (hbA : b_v ∈ vertA H) (hincv : H.incEdges v = {f₁, f₂, f₃})
    (hf1 : f₁ ⊆ {a, v, u₁}) (hf2 : f₂ ⊆ {b_v, v, u₂}) (hf3 : f₃ ⊆ {v, u₃, u₄})
    (heH : e ∈ H.edges) (hve : v ∈ e) {y : V} (hye : y ∈ e) (hyv : y ≠ v)
    (hd3 : 3 ≤ H.degree y) : y ∈ ({u₁, u₂, u₃, u₄} : Finset V) := by
  have hm : e ∈ ({f₁, f₂, f₃} : Finset _) := hincv ▸ mem_incEdges_iff.mpr ⟨heH, hve⟩
  have hyX := mem_vertX_iff.mpr hd3
  rw [mem_insert, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · have hy1 := hf1 hye; simp only [mem_insert, mem_singleton] at hy1 ⊢
    rcases hy1 with rfl | rfl | rfl
    · exact absurd rfl (ne_AX haA hyX)
    · exact absurd rfl hyv
    · simp
  · have hy2 := hf2 hye; simp only [mem_insert, mem_singleton] at hy2 ⊢
    rcases hy2 with rfl | rfl | rfl
    · exact absurd rfl (ne_AX hbA hyX)
    · exact absurd rfl hyv
    · simp
  · have hy3 := hf3 hye; simp only [mem_insert, mem_singleton] at hy3 ⊢
    rcases hy3 with rfl | rfl | rfl
    · exact absurd rfl hyv
    · simp
    · simp

private lemma allGood_D4_hy_step {H : UniformHypergraph 3 V}
    {a₈ a₉ a₁₀ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ v₁ v₂ v₃ : V}
    (ha₈ : a₈ ∈ vertA H) (ha₉A : a₉ ∈ vertA H) (ha₁₀A : a₁₀ ∈ vertA H)
    (hx₁₀X : x₁₀ ∈ vertX H) (hx₁₂X : x₁₂ ∈ vertX H)
    (hx710 : x₇ ≠ x₁₀) (hx810 : x₈ ≠ x₁₀)
    (hx11_12 : x₁₁ ≠ x₁₂) (hx12_ne7 : x₁₂ ≠ x₇) (hx12_ne10 : x₁₂ ≠ x₁₀)
    (hv1_11 : v₁ ≠ x₁₁) (hv1_not_71012 : v₁ ∉ ({x₇, x₁₀, x₁₂} : Finset V))
    (hv1_ne8 : v₁ ≠ x₈) (hv1_ne9 : v₁ ≠ x₉)
    (hv1_ne_a8 : v₁ ≠ a₈) (hv1_ne_a9 : v₁ ≠ a₉) (hv1_ne_a10 : v₁ ≠ a₁₀)
    (hinc_x7 : H.incEdges x₇ = {{a₈, x₇, x₈}, {a₉, x₇, x₁₁}, {x₇, x₉, v₂}})
    (hinc_x8 : H.incEdges x₈ = {{a₈, x₇, x₈}, {a₁₀, x₈, x₁₂}, {x₈, x₁₀, v₃}})
    (hinc_x10 : H.incEdges x₁₀ = {{a₈, x₉, x₁₀}, {a₁₀, x₁₀, x₁₁}, {x₈, x₁₀, v₃}})
    (hinc_x11 : H.incEdges x₁₁ = {{a₉, x₇, x₁₁}, {a₁₀, x₁₀, x₁₁}, {x₁₁, x₁₂, v₁}})
    (hinc_x12 : H.incEdges x₁₂ = {{a₉, x₉, x₁₂}, {a₁₀, x₈, x₁₂}, {x₁₁, x₁₂, v₁}})
    (b' : BergeCopy bergeK4MinusEdge H) (hb'0 : b'.toVert 0 = x₈) (hb'1 : b'.toVert 1 = x₁₁)
    {j₁ j₂ : Fin 4} (h02 : bergeK4MinusEdge.Adj 0 j₂)
    (h12 : bergeK4MinusEdge.Adj 1 j₂) (h23 : bergeK4MinusEdge.Adj j₁ j₂)
    (hj1_23 : j₁ = 2 ∨ j₁ = 3) (hj2_23 : j₂ = 2 ∨ j₂ = 3)
    (hj1 : b'.toVert j₁ = v₁) (hj2 : b'.toVert j₂ ∈ ({x₇, x₁₀, x₁₂} : Finset V)) : v₁ = v₂ := by
  have he23_H := (b'.toEdge (k4ME j₁ j₂ h23)).2
  have hv1_23 : v₁ ∈ (b'.toEdge (k4ME j₁ j₂ h23)).1 := hj1 ▸ bMemL b' j₁ j₂ h23
  have hy_23 : b'.toVert j₂ ∈ (b'.toEdge (k4ME j₁ j₂ h23)).1 := bMemR b' j₁ j₂ h23
  rw [mem_insert, mem_insert, mem_singleton] at hj2
  rcases hj2 with hy7 | hy10 | hy12
  · have hEq := eq_third_of_mem_incEdges_triple hinc_x7 he23_H (hy7 ▸ hy_23)
      (ne_triple_of_mem hv1_23 hv1_ne_a8 (fun h ↦ hv1_not_71012 (by simp [h])) hv1_ne8)
      (ne_triple_of_mem hv1_23 hv1_ne_a9 (fun h ↦ hv1_not_71012 (by simp [h])) hv1_11)
    have hv1m : v₁ ∈ ({x₇, x₉, v₂} : Finset V) := hEq ▸ hv1_23
    rw [mem_insert, mem_insert, mem_singleton] at hv1m
    exact (hv1m.resolve_left (fun h ↦ hv1_not_71012 (by simp [h]))).resolve_left hv1_ne9
  · exfalso
    have h23_eq := eq_third_of_mem_incEdges_triple hinc_x10 he23_H (hy10 ▸ hy_23)
      (ne_triple_of_mem hv1_23 hv1_ne_a8 hv1_ne9 (fun h ↦ hv1_not_71012 (by simp [h])))
      (ne_triple_of_mem hv1_23 hv1_ne_a10 (fun h ↦ hv1_not_71012 (by simp [h])) hv1_11)
    have h02_eq := eq_third_of_mem_incEdges_triple hinc_x8 (b'.toEdge (k4ME 0 j₂ h02)).2
      (hb'0 ▸ bMemL b' 0 j₂ h02)
      (ne_triple_of_mem (hy10 ▸ bMemR b' 0 j₂ h02) (ne_AX ha₈ hx₁₀X).symm hx710.symm hx810.symm)
      (ne_triple_of_mem (hy10 ▸ bMemR b' 0 j₂ h02) (ne_AX ha₁₀A hx₁₀X).symm hx810.symm
        hx12_ne10.symm)
    have hj1_0 : j₁ ≠ 0 := by rcases hj1_23 with rfl | rfl <;> decide
    have hj2_0 : j₂ ≠ 0 := by rcases hj2_23 with rfl | rfl <;> decide
    exact bENe b' (k4ME 0 j₂ h02) (k4ME j₁ j₂ h23) (fun h ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact hj1_0 hEq.symm
      · exact hj2_0 hEq.symm) (h02_eq.trans h23_eq.symm)
  · exfalso
    have h23_eq := eq_third_of_mem_incEdges_triple hinc_x12 he23_H (hy12 ▸ hy_23)
      (ne_triple_of_mem hv1_23 hv1_ne_a9 hv1_ne9 (fun h ↦ hv1_not_71012 (by simp [h])))
      (ne_triple_of_mem hv1_23 hv1_ne_a10 hv1_ne8 (fun h ↦ hv1_not_71012 (by simp [h])))
    have h12_eq := eq_third_of_mem_incEdges_triple hinc_x11 (b'.toEdge (k4ME 1 j₂ h12)).2
      (hb'1 ▸ bMemL b' 1 j₂ h12)
      (ne_triple_of_mem (hy12 ▸ bMemR b' 1 j₂ h12) (ne_AX ha₉A hx₁₂X).symm hx12_ne7
        hx11_12.symm)
      (ne_triple_of_mem (hy12 ▸ bMemR b' 1 j₂ h12) (ne_AX ha₁₀A hx₁₂X).symm hx12_ne10
        hx11_12.symm)
    have hj1_1 : j₁ ≠ 1 := by rcases hj1_23 with rfl | rfl <;> decide
    have hj2_1 : j₂ ≠ 1 := by rcases hj2_23 with rfl | rfl <;> decide
    exact bENe b' (k4ME 1 j₂ h12) (k4ME j₁ j₂ h23) (fun h ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact hj1_1 hEq.symm
      · exact hj2_1 hEq.symm) (h12_eq.trans h23_eq.symm)

private lemma allGood_D4_cardA_three_v1_eq {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph)
    {a₈ a₉ a₁₀ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ v₁ v₂ v₃ : V}
    (ha₈ : a₈ ∈ vertA H) (ha₉A : a₉ ∈ vertA H) (ha₁₀A : a₁₀ ∈ vertA H)
    (hx₁₀X : x₁₀ ∈ vertX H) (hx₁₂X : x₁₂ ∈ vertX H)
    (hx78 : x₇ ≠ x₈) (hx710 : x₇ ≠ x₁₀) (hx810 : x₈ ≠ x₁₀)
    (hx11_12 : x₁₁ ≠ x₁₂) (hx11_ne7 : x₁₁ ≠ x₇) (hx11_ne8 : x₁₁ ≠ x₈)
    (hx12_ne7 : x₁₂ ≠ x₇) (hx12_ne8 : x₁₂ ≠ x₈) (hx12_ne10 : x₁₂ ≠ x₁₀)
    (hv1_11 : v₁ ≠ x₁₁) (hv1_not_71012 : v₁ ∉ ({x₇, x₁₀, x₁₂} : Finset V))
    (hv1_ne8 : v₁ ≠ x₈) (hv1_ne9 : v₁ ≠ x₉)
    (hv1_ne_a8 : v₁ ≠ a₈) (hv1_ne_a9 : v₁ ≠ a₉) (hv1_ne_a10 : v₁ ≠ a₁₀)
    (hinc_x7 : H.incEdges x₇ = {{a₈, x₇, x₈}, {a₉, x₇, x₁₁}, {x₇, x₉, v₂}})
    (hinc_x8 : H.incEdges x₈ = {{a₈, x₇, x₈}, {a₁₀, x₈, x₁₂}, {x₈, x₁₀, v₃}})
    (hinc_x10 : H.incEdges x₁₀ = {{a₈, x₉, x₁₀}, {a₁₀, x₁₀, x₁₁}, {x₈, x₁₀, v₃}})
    (hinc_x11 : H.incEdges x₁₁ = {{a₉, x₇, x₁₁}, {a₁₀, x₁₀, x₁₁}, {x₁₁, x₁₂, v₁}})
    (hinc_x12 : H.incEdges x₁₂ = {{a₉, x₉, x₁₂}, {a₁₀, x₈, x₁₂}, {x₁₁, x₁₂, v₁}})
    (hno_7_10 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₀ ∈ e))
    (hno_7_12 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₂ ∈ e))
    (hno_10_12 : ∀ e ∈ H.edges, ¬ (x₁₀ ∈ e ∧ x₁₂ ∈ e))
    (hbad78 : IsBadPair H x₇ x₈) (hbad711 : IsBadPair H x₇ x₁₁)
    (hnot_7811 : ({x₇, x₈, x₁₁} : Finset V) ∉ H.edges) : v₁ = v₂ ∧ v₁ = v₃ := by
  rcases isGoodPair_iff.mp (isGood_mid hsat hx78 hx11_ne8.symm hx11_ne7.symm
    hnot_7811 hbad78 hbad711) with ⟨b', hb'0, hb'1⟩
  have hdeg3_b' := isGoodPair_core_partner_degree_ge_three b'
  have s_a8 : ({a₈, x₇, x₈} : Finset V) ⊆ {a₈, x₈, x₇} := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
  have s_a9 : ({a₉, x₇, x₁₁} : Finset V) ⊆ {a₉, x₁₁, x₇} := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
  have s_a10_11 : ({a₁₀, x₁₀, x₁₁} : Finset V) ⊆ {a₁₀, x₁₁, x₁₀} := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
  have hy2_8 : b'.toVert 2 ∈ ({x₇, x₁₂, x₁₀, v₃} : Finset V) :=
    allGood_D4_mem_quad ha₈ ha₁₀A hinc_x8 s_a8 Subset.rfl Subset.rfl (b'.toEdge (k4ME 0 2)).2
      (hb'0 ▸ bMemL b' 0 2) (bMemR b' 0 2) (hb'0 ▸ bVNe b' 2 0 (by decide)) hdeg3_b'.1
  have hy3_8 : b'.toVert 3 ∈ ({x₇, x₁₂, x₁₀, v₃} : Finset V) :=
    allGood_D4_mem_quad ha₈ ha₁₀A hinc_x8 s_a8 Subset.rfl Subset.rfl (b'.toEdge (k4ME 0 3)).2
      (hb'0 ▸ bMemL b' 0 3) (bMemR b' 0 3) (hb'0 ▸ bVNe b' 3 0 (by decide)) hdeg3_b'.2
  have hy2_11 : b'.toVert 2 ∈ ({x₇, x₁₀, x₁₂, v₁} : Finset V) :=
    allGood_D4_mem_quad ha₉A ha₁₀A hinc_x11 s_a9 s_a10_11 Subset.rfl (b'.toEdge (k4ME 1 2)).2
      (hb'1 ▸ bMemL b' 1 2) (bMemR b' 1 2) (hb'1 ▸ bVNe b' 2 1 (by decide)) hdeg3_b'.1
  have hy3_11 : b'.toVert 3 ∈ ({x₇, x₁₀, x₁₂, v₁} : Finset V) :=
    allGood_D4_mem_quad ha₉A ha₁₀A hinc_x11 s_a9 s_a10_11 Subset.rfl (b'.toEdge (k4ME 1 3)).2
      (hb'1 ▸ bMemL b' 1 3) (bMemR b' 1 3) (hb'1 ▸ bVNe b' 3 1 (by decide)) hdeg3_b'.2
  have no2_71012 : ¬ (b'.toVert 2 ∈ ({x₇, x₁₀, x₁₂} : Finset V) ∧
      b'.toVert 3 ∈ ({x₇, x₁₀, x₁₂} : Finset V)) := fun ⟨h2, h3⟩ ↦ by
    have he23 := (b'.toEdge (k4ME 2 3)).2
    have m2 := bMemL b' 2 3; have m3 := bMemR b' 2 3; have h23 := bVNe b' 2 3
    rw [mem_insert, mem_insert, mem_singleton] at h2 h3
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
    · exact h23 (h2.trans h3.symm)
    · exact hno_7_10 _ he23 ⟨h2 ▸ m2, h3 ▸ m3⟩
    · exact hno_7_12 _ he23 ⟨h2 ▸ m2, h3 ▸ m3⟩
    · exact hno_7_10 _ he23 ⟨h3 ▸ m3, h2 ▸ m2⟩
    · exact h23 (h2.trans h3.symm)
    · exact hno_10_12 _ he23 ⟨h2 ▸ m2, h3 ▸ m3⟩
    · exact hno_7_12 _ he23 ⟨h3 ▸ m3, h2 ▸ m2⟩
    · exact hno_10_12 _ he23 ⟨h3 ▸ m3, h2 ▸ m2⟩
    · exact h23 (h2.trans h3.symm)
  have h_one_v1 : (b'.toVert 2 = v₁ ∧ b'.toVert 3 ∈ ({x₇, x₁₀, x₁₂} : Finset V)) ∨
      (b'.toVert 3 = v₁ ∧ b'.toVert 2 ∈ ({x₇, x₁₀, x₁₂} : Finset V)) := by
    have h2' : b'.toVert 2 = v₁ ∨ b'.toVert 2 ∈ ({x₇, x₁₀, x₁₂} : Finset V) := by
      have hm := hy2_11; rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hm
      rcases hm with h | h | h | h <;> simp [h]
    have h3' : b'.toVert 3 = v₁ ∨ b'.toVert 3 ∈ ({x₇, x₁₀, x₁₂} : Finset V) := by
      have hm := hy3_11; rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hm
      rcases hm with h | h | h | h <;> simp [h]
    rcases h2' with h2v | h2s
    · exact Or.inl ⟨h2v, h3'.resolve_left fun h3v ↦ (bVNe b' 2 3) (h2v.trans h3v.symm)⟩
    · exact Or.inr ⟨h3'.resolve_right fun h3s ↦ no2_71012 ⟨h2s, h3s⟩, h2s⟩
  have hv12 : v₁ = v₂ := h_one_v1.elim
    (fun ⟨h1, h2⟩ ↦ allGood_D4_hy_step ha₈ ha₉A ha₁₀A hx₁₀X hx₁₂X hx710 hx810 hx11_12 hx12_ne7
      hx12_ne10 hv1_11 hv1_not_71012 hv1_ne8 hv1_ne9 hv1_ne_a8 hv1_ne_a9 hv1_ne_a10
      hinc_x7 hinc_x8 hinc_x10 hinc_x11 hinc_x12 b' hb'0 hb'1 (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) h1 h2)
    (fun ⟨h1, h2⟩ ↦ allGood_D4_hy_step ha₈ ha₉A ha₁₀A hx₁₀X hx₁₂X hx710 hx810 hx11_12 hx12_ne7
      hx12_ne10 hv1_11 hv1_not_71012 hv1_ne8 hv1_ne9 hv1_ne_a8 hv1_ne_a9 hv1_ne_a10
      hinc_x7 hinc_x8 hinc_x10 hinc_x11 hinc_x12 b' hb'0 hb'1 (by decide) (by decide) (by decide)
      (Or.inr rfl) (Or.inl rfl) h1 h2)
  have hv13 : v₁ = v₃ := by
    rcases h_one_v1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hm := h1 ▸ hy2_8; rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hm
      exact ((hm.resolve_left fun h ↦ hv1_not_71012 (by simp [h])).resolve_left
        fun h ↦ hv1_not_71012 (by simp [h])).resolve_left fun h ↦ hv1_not_71012 (by simp [h])
    · have hm := h1 ▸ hy3_8; rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hm
      exact ((hm.resolve_left fun h ↦ hv1_not_71012 (by simp [h])).resolve_left
        fun h ↦ hv1_not_71012 (by simp [h])).resolve_left fun h ↦ hv1_not_71012 (by simp [h])
  exact ⟨hv12, hv13⟩

private lemma allGood_D4_cardA_three_contradiction {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hB : vertB H = ∅)
    (hn : 96 ≤ Fintype.card V) (hdegX3 : ∀ x ∈ vertX H, H.degree x = 3)
    {a₈ a₉ a₁₀ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ v₁ v₂ v₃ xₐ x_b x_c x_d : V}
    {e₇ e₃_9 e₃_10 : Finset V}
    (ha₈ : a₈ ∈ vertA H) (ha₉A : a₉ ∈ vertA H) (ha₁₀A : a₁₀ ∈ vertA H)
    (hA'_eq : (vertA H).erase a₈ = {a₉, a₁₀})
    (hx₁₀X : x₁₀ ∈ vertX H) (hx₁₂X : x₁₂ ∈ vertX H)
    (hx78 : x₇ ≠ x₈) (hx710 : x₇ ≠ x₁₀) (hx810 : x₈ ≠ x₁₀)
    (hx11_12 : x₁₁ ≠ x₁₂) (hx11_ne7 : x₁₁ ≠ x₇) (hx11_ne8 : x₁₁ ≠ x₈)
    (hx12_ne7 : x₁₂ ≠ x₇) (hx12_ne8 : x₁₂ ≠ x₈) (hx12_ne10 : x₁₂ ≠ x₁₀)
    (he7H : e₇ ∈ H.edges) (he9_3H : e₃_9 ∈ H.edges) (he10_3H : e₃_10 ∈ H.edges)
    (he7_eq : ({x₁₁, x₁₂, v₁} : Finset V) = e₇)
    (he9_3_eq : ({x₇, x₉, v₂} : Finset V) = e₃_9)
    (he10_3_eq : ({x₈, x₁₀, v₃} : Finset V) = e₃_10)
    (hv1_11 : v₁ ≠ x₁₁)
    (hv1_ne_a8 : v₁ ≠ a₈) (hv1_ne_a9 : v₁ ≠ a₉) (hv1_ne_a10 : v₁ ≠ a₁₀)
    (hv1_not_71012 : v₁ ∉ ({x₇, x₁₀, x₁₂} : Finset V))
    (hv1_ne8 : v₁ ≠ x₈) (hv1_ne9 : v₁ ≠ x₉)
    (hx78_eq : ({x₇, x₈} : Finset V) = {xₐ, x_b})
    (hx910_eq : ({x₉, x₁₀} : Finset V) = {x_c, x_d})
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (hinc9_eq : H.incEdges a₉ = {{a₉, x₇, x₁₁}, {a₉, x₉, x₁₂}})
    (hinc10_eq : H.incEdges a₁₀ = {{a₁₀, x₈, x₁₂}, {a₁₀, x₁₀, x₁₁}})
    (hinc_x7 : H.incEdges x₇ = {{a₈, x₇, x₈}, {a₉, x₇, x₁₁}, {x₇, x₉, v₂}})
    (hinc_x8 : H.incEdges x₈ = {{a₈, x₇, x₈}, {a₁₀, x₈, x₁₂}, {x₈, x₁₀, v₃}})
    (hinc_x9 : H.incEdges x₉ = {{a₈, x₉, x₁₀}, {a₉, x₉, x₁₂}, {x₇, x₉, v₂}})
    (hinc_x10 : H.incEdges x₁₀ = {{a₈, x₉, x₁₀}, {a₁₀, x₁₀, x₁₁}, {x₈, x₁₀, v₃}})
    (hinc_x11 : H.incEdges x₁₁ = {{a₉, x₇, x₁₁}, {a₁₀, x₁₀, x₁₁}, {x₁₁, x₁₂, v₁}})
    (hinc_x12 : H.incEdges x₁₂ = {{a₉, x₉, x₁₂}, {a₁₀, x₈, x₁₂}, {x₁₁, x₁₂, v₁}})
    (hno_7_10 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₀ ∈ e))
    (hno_7_12 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₂ ∈ e))
    (hno_10_12 : ∀ e ∈ H.edges, ¬ (x₁₀ ∈ e ∧ x₁₂ ∈ e))
    (hbad78 : IsBadPair H x₇ x₈) (hbad711 : IsBadPair H x₇ x₁₁)
    (hnot_7811 : ({x₇, x₈, x₁₁} : Finset V) ∉ H.edges) : False := by
  obtain ⟨hv12, hv13⟩ := allGood_D4_cardA_three_v1_eq hsat ha₈ ha₉A ha₁₀A hx₁₀X hx₁₂X
    hx78 hx710 hx810 hx11_12 hx11_ne7 hx11_ne8 hx12_ne7 hx12_ne8 hx12_ne10
    hv1_11 hv1_not_71012 hv1_ne8 hv1_ne9 hv1_ne_a8 hv1_ne_a9 hv1_ne_a10
    hinc_x7 hinc_x8 hinc_x10 hinc_x11 hinc_x12 hno_7_10 hno_7_12 hno_10_12
    hbad78 hbad711 hnot_7811
  have hv1X : v₁ ∈ vertX H := (mem_union.mp
    (vertX_union_vertA_of_vertB_eq_empty hB ▸ mem_univ v₁)).resolve_right fun hv1A ↦ by
      have hm : v₁ ∈ ({a₈, a₉, a₁₀} : Finset V) := by
        by_cases h8 : v₁ = a₈; · simp [h8]
        · have hm' : v₁ ∈ (vertA H).erase a₈ := mem_erase.mpr ⟨h8, hv1A⟩
          rw [hA'_eq, mem_insert, mem_singleton] at hm'
          rcases hm' with rfl | rfl <;> simp
      simp [hv1_ne_a8, hv1_ne_a9, hv1_ne_a10] at hm
  have hinc_v1 : H.incEdges v₁ = {{x₇, x₉, v₁}, {x₈, x₁₀, v₁}, {x₁₁, x₁₂, v₁}} :=
    incEdges_triple_eq (hdegX3 v₁ hv1X) _ _ _
      (mem_incEdges_iff.mpr ⟨hv12 ▸ he9_3_eq ▸ he9_3H, by simp⟩)
      (mem_incEdges_iff.mpr ⟨hv13 ▸ he10_3_eq ▸ he10_3H, by simp⟩)
      (mem_incEdges_iff.mpr ⟨he7_eq ▸ he7H, by simp⟩)
      (ne_triple_of_mem (by simp : x₇ ∈ ({x₇, x₉, v₁} : Finset V))
        hx78 hx710 (fun h ↦ hv1_not_71012 (by simp [h])))
      (ne_triple_of_mem (by simp : x₇ ∈ ({x₇, x₉, v₁} : Finset V))
        hx11_ne7.symm hx12_ne7.symm (fun h ↦ hv1_not_71012 (by simp [h])))
      (ne_triple_of_mem (by simp : x₈ ∈ ({x₈, x₁₀, v₁} : Finset V))
        hx11_ne8.symm hx12_ne8.symm hv1_ne8.symm)
  let Z : Finset V := {a₈, a₉, a₁₀, x₇, x₈, x₉, x₁₀, x₁₁, x₁₂, v₁}
  have hZ_card : #Z ≤ 10 := by
    repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ Z := by
    rcases card_pos.mp (by rw [card_sdiff_of_subset (subset_univ Z), card_univ]; omega :
      0 < #(univ \ Z)) with ⟨w, hw⟩
    exact ⟨w, (mem_sdiff.mp hw).2⟩
  have hZ_closed : ∀ z ∈ Z, ∀ e ∈ H.edges, z ∈ e → e ⊆ Z := by
    have z_a8 : a₈ ∈ Z := by simp [Z]
    have z_a9 : a₉ ∈ Z := by simp [Z]
    have z_a10 : a₁₀ ∈ Z := by simp [Z]
    have z_x7 : x₇ ∈ Z := by simp [Z]
    have z_x8 : x₈ ∈ Z := by simp [Z]
    have z_x9 : x₉ ∈ Z := by simp [Z]
    have z_x10 : x₁₀ ∈ Z := by simp [Z]
    have z_x11 : x₁₁ ∈ Z := by simp [Z]
    have z_x12 : x₁₂ ∈ Z := by simp [Z]
    have z_v1 : v₁ ∈ Z := by simp [Z]
    have subZ : ∀ u v w : V, u ∈ Z → v ∈ Z → w ∈ Z → ({u, v, w} : Finset V) ⊆ Z :=
      fun u v w hu hv hw ↦ insert_subset_iff.mpr ⟨hu, insert_subset_iff.mpr
        ⟨hv, singleton_subset_iff.mpr hw⟩⟩
    intro z hz e heH hze
    have hmem : e ∈ H.incEdges z := mem_incEdges_iff.mpr ⟨heH, hze⟩
    simp only [Z, mem_insert, mem_singleton] at hz
    rcases hz with h | h | h | h | h | h | h | h | h | h
    · rw [h, hinc8, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rw [← hx78_eq]; exact subZ _ _ _ z_a8 z_x7 z_x8
      · rw [← hx910_eq]; exact subZ _ _ _ z_a8 z_x9 z_x10
    · rw [h, hinc9_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact subZ _ _ _ z_a9 z_x7 z_x11
      · exact subZ _ _ _ z_a9 z_x9 z_x12
    · rw [h, hinc10_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact subZ _ _ _ z_a10 z_x8 z_x12
      · exact subZ _ _ _ z_a10 z_x10 z_x11
    · rw [h, hinc_x7, ← hv12, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a8 z_x7 z_x8
      · exact subZ _ _ _ z_a9 z_x7 z_x11
      · exact subZ _ _ _ z_x7 z_x9 z_v1
    · rw [h, hinc_x8, ← hv13, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a8 z_x7 z_x8
      · exact subZ _ _ _ z_a10 z_x8 z_x12
      · exact subZ _ _ _ z_x8 z_x10 z_v1
    · rw [h, hinc_x9, ← hv12, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a8 z_x9 z_x10
      · exact subZ _ _ _ z_a9 z_x9 z_x12
      · exact subZ _ _ _ z_x7 z_x9 z_v1
    · rw [h, hinc_x10, ← hv13, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a8 z_x9 z_x10
      · exact subZ _ _ _ z_a10 z_x10 z_x11
      · exact subZ _ _ _ z_x8 z_x10 z_v1
    · rw [h, hinc_x11, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a9 z_x7 z_x11
      · exact subZ _ _ _ z_a10 z_x10 z_x11
      · exact subZ _ _ _ z_x11 z_x12 z_v1
    · rw [h, hinc_x12, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_a9 z_x9 z_x12
      · exact subZ _ _ _ z_a10 z_x8 z_x12
      · exact subZ _ _ _ z_x11 z_x12 z_v1
    · rw [h, hinc_v1, mem_insert, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact subZ _ _ _ z_x7 z_x9 z_v1
      · exact subZ _ _ _ z_x8 z_x10 z_v1
      · exact subZ _ _ _ z_x11 z_x12 z_v1
  have hbad_wZ : ∀ z ∈ Z, IsBadPair H w z := fun z hz ↦
    isBadPair_iff.mpr ⟨fun h ↦ hw (h ▸ hz), fun hg ↦ by
      rcases isGoodPair_iff.mp hg with ⟨bg, hbg0, hbg1⟩
      have huZ : bg.toVert 2 ∈ Z := hZ_closed z hz _ (bg.toEdge (k4ME 1 2)).2
        (hbg1 ▸ bMemL bg 1 2) (bMemR bg 1 2)
      exact hw (hZ_closed (bg.toVert 2) huZ _ (bg.toEdge (k4ME 0 2)).2
        (bMemR bg 0 2) (hbg0 ▸ bMemL bg 0 2))⟩
  have hx7Z : x₇ ∈ Z := by simp [Z]
  have hx8Z : x₈ ∈ Z := by simp [Z]
  have hnot_wx78 : ({w, x₇, x₈} : Finset V) ∉ H.edges := fun heH ↦
    hw (hZ_closed x₇ hx7Z _ heH (by simp) (by simp))
  exact hnot_wx78 (edge_of_all_bad hsat (fun h ↦ hw (by rw [h]; exact hx7Z)) hx78
    (fun h ↦ hw (by rw [h]; exact hx8Z)) (hbad_wZ x₇ hx7Z) hbad78 (hbad_wZ x₈ hx8Z))

private lemma allGood_case_D4_cardA_three [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a')
    (hEdges : #H.edges < Fintype.card V) (hn : 96 ≤ Fintype.card V) (hA3 : #(vertA H) = 3)
    {a₈ xₐ x_b x_c x_d : V} (ha₈ : a₈ ∈ vertA H) (hab : xₐ ≠ x_b) (hcd : x_c ≠ x_d)
    (hinc8 : H.incEdges a₈ = {{a₈, xₐ, x_b}, {a₈, x_c, x_d}})
    (p₁ p₂ : V → V) (e₁ e₂ e₃ : V → Finset V)
    (hprop : ∀ a ∈ (vertA H).erase a₈,
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      e₁ a ≠ e₂ a ∧ e₁ a ≠ e₃ a ∧ e₂ a ≠ e₃ a ∧
      H.incEdges a = {e₁ a, e₂ a} ∧
      e₁ a ∈ H.edges ∧ e₂ a ∈ H.edges ∧ e₃ a ∈ H.edges ∧
      a ∈ e₁ a ∧ p₁ a ∈ e₁ a ∧ a ∈ e₂ a ∧ p₂ a ∈ e₂ a ∧
      p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a)
    (hD4 : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) = 4) : False := by
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have hdegX3 : ∀ x ∈ vertX H, H.degree x = 3 := fun x hx ↦ by
    by_contra hne
    have hx4 : 4 ≤ H.degree x := by have := mem_vertX_iff.mp hx; omega
    have hsum := sum_degree_eq_mul_card_edges H
    rw [← vertX_union_vertA_of_vertB_eq_empty hB, sum_union (disjoint_vertX_vertA H),
      ← insert_erase hx, sum_insert (notMem_erase _ _)] at hsum
    have hX_er : 3 * #((vertX H).erase x) ≤ ∑ y ∈ (vertX H).erase x, H.degree y :=
      sum_const_mul_le _ H.degree 3 fun _ hy ↦ mem_vertX_iff.mp (mem_erase.mp hy).2
    have hA_deg : 2 * #(vertA H) ≤ ∑ a ∈ vertA H, H.degree a :=
      sum_const_mul_le _ H.degree 2 fun _ ha ↦ (degree_eq_two_of_mem_vertA hmin ha).symm.le
    have hcard_er : #((vertX H).erase x) + 1 = #(vertX H) := by
      rw [card_erase_of_mem hx]; exact Nat.sub_add_cancel (card_pos.mpr ⟨x, hx⟩)
    have hXA := card_vertX_add_card_vertA_of_vertB_eq_empty hB; omega
  have mkInc3 : ∀ {x : V} {f₁ f₂ f₃ : Finset V}, x ∈ vertX H →
      f₁ ∈ H.edges → x ∈ f₁ → f₂ ∈ H.edges → x ∈ f₂ → f₃ ∈ H.edges → x ∈ f₃ →
      f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ → H.incEdges x = {f₁, f₂, f₃} :=
    fun {x f₁ f₂ f₃} hx h1 hx1 h2 hx2 h3 hx3 d12 d13 d23 ↦ incEdges_triple_eq (hdegX3 x hx) f₁ f₂ f₃
      (mem_incEdges_iff.mpr ⟨h1, hx1⟩) (mem_incEdges_iff.mpr ⟨h2, hx2⟩)
      (mem_incEdges_iff.mpr ⟨h3, hx3⟩) d12 d13 d23
  let A' := (vertA H).erase a₈
  rcases card_eq_two.mp (by rw [card_erase_of_mem ha₈, hA3] : #A' = 2) with
    ⟨a₉, a₁₀, ha910, hA'_eq⟩
  have ha₉A' : a₉ ∈ A' := hA'_eq ▸ mem_insert_self _ _
  have ha₁₀A' : a₁₀ ∈ A' := hA'_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have ha₉A : a₉ ∈ vertA H := (mem_erase.mp ha₉A').2
  have ha₁₀A : a₁₀ ∈ vertA H := (mem_erase.mp ha₁₀A').2
  have ha98 : a₉ ≠ a₈ := (mem_erase.mp ha₉A').1
  have ha108 : a₁₀ ≠ a₈ := (mem_erase.mp ha₁₀A').1
  rcases hprop a₉ ha₉A' with ⟨hx7_ab, hx9_cd, hx79, hx₇X, hx₉X, _, he9_13, _, hinc9,
    he9_1H, he9_2H, he9_3H, ha9_e1, hx7_e1, ha9_e2, hx9_e2, hx7_e3, hx9_e3, ha9_not3, ha8_not3⟩
  rcases hprop a₁₀ ha₁₀A' with ⟨hx8_ab, hx10_cd, hx810, hx₈X, hx₁₀X, _, he10_13, _, hinc10,
    he10_1H, he10_2H, he10_3H, ha10_e1, hx8_e1, ha10_e2, hx10_e2, hx8_e3, hx10_e3,
    ha10_not3, ha8_not3'⟩
  generalize hx7_def : p₁ a₉ = x₇ at *
  generalize hx8_def : p₁ a₁₀ = x₈ at *
  generalize hx9_def : p₂ a₉ = x₉ at *
  generalize hx10_def : p₂ a₁₀ = x₁₀ at *
  have hD_eq_u : A'.biUnion (fun a ↦ ({p₁ a, p₂ a} : Finset V)) =
      ({x₇, x₉} : Finset V) ∪ {x₈, x₁₀} := by
    simp [hA'_eq, hx7_def, hx8_def, hx9_def, hx10_def]
  have hx78 : x₇ ≠ x₈ := fun hEq ↦ by
    have hsub : ({x₇, x₉} : Finset V) ∪ {x₈, x₁₀} ⊆ {x₇, x₉, x₁₀} := by
      rw [hEq]; intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢; tauto
    have hle : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) ≤ 3 := by
      change #(A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) ≤ 3
      rw [hD_eq_u]
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
    omega
  have hx910 : x₉ ≠ x₁₀ := fun hEq ↦ by
    have hsub : ({x₇, x₉} : Finset V) ∪ {x₈, x₁₀} ⊆ {x₇, x₈, x₉} := by
      rw [hEq]; intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢; tauto
    have hle : #(((vertA H).erase a₈).biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) ≤ 3 := by
      change #(A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)) ≤ 3
      rw [hD_eq_u]
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
    omega
  have hdisj_78_910 : Disjoint ({x₇, x₈} : Finset V) {x₉, x₁₀} := by
    have hu : ({x₇, x₈} : Finset V) ∪ {x₉, x₁₀} = A'.biUnion (fun a ↦ {p₁ a, p₂ a}) := by
      ext z; rw [hD_eq_u]; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hcu := card_union_add_card_inter ({x₇, x₈} : Finset V) {x₉, x₁₀}
    rw [hu, hD4, card_pair hx78, card_pair hx910] at hcu
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hx710 : x₇ ≠ x₁₀ := fun h ↦
    disjoint_left.mp hdisj_78_910 (mem_insert_self x₇ {x₈})
      (h.symm ▸ mem_insert_of_mem (mem_singleton_self x₁₀))
  have hx89 : x₈ ≠ x₉ := fun h ↦
    disjoint_left.mp hdisj_78_910 (mem_insert_of_mem (mem_singleton_self x₈))
      (h ▸ mem_insert_self x₉ {x₁₀})
  have hx78_eq : ({x₇, x₈} : Finset V) = {xₐ, x_b} := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hx7_ab, singleton_subset_iff.mpr hx8_ab⟩)
    (by rw [card_pair hx78, card_pair hab])
  have hx910_eq : ({x₉, x₁₀} : Finset V) = {x_c, x_d} := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hx9_cd, singleton_subset_iff.mpr hx10_cd⟩)
    (by rw [card_pair hx910, card_pair hcd])
  have he8_78 : ({a₈, x₇, x₈} : Finset V) ∈ H.edges := by
    rw [hx78_eq]; exact (mem_incEdges_iff.mp (hinc8 ▸ mem_insert_self _ _)).1
  have he8_910 : ({a₈, x₉, x₁₀} : Finset V) ∈ H.edges := by
    rw [hx910_eq]; exact (mem_incEdges_iff.mp (hinc8 ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hinc_x7_0 : H.incEdges x₇ = {{a₈, x₇, x₈}, e₁ a₉, e₃ a₉} := mkInc3 hx₇X he8_78 (by simp)
    he9_1H hx7_e1 he9_3H hx7_e3
    (fun h ↦ ha98 (allGood_mem_vertA_unique hfree hmin hB hAllGood he9_1H ha₉A ha₈ ha9_e1
      (h ▸ by simp))) (fun h ↦ ha8_not3 (h ▸ by simp)) he9_13
  have hinc_x8_0 : H.incEdges x₈ = {{a₈, x₇, x₈}, e₁ a₁₀, e₃ a₁₀} := mkInc3 hx₈X he8_78 (by simp)
    he10_1H hx8_e1 he10_3H hx8_e3
    (fun h ↦ ha108 (allGood_mem_vertA_unique hfree hmin hB hAllGood he10_1H ha₁₀A ha₈ ha10_e1
      (h ▸ by simp))) (fun h ↦ ha8_not3' (h ▸ by simp)) he10_13
  have hinc_x9_0 : H.incEdges x₉ = {{a₈, x₉, x₁₀}, e₂ a₉, e₃ a₉} := mkInc3 hx₉X he8_910 (by simp)
    he9_2H hx9_e2 he9_3H hx9_e3
    (fun h ↦ ha98 (allGood_mem_vertA_unique hfree hmin hB hAllGood he9_2H ha₉A ha₈ ha9_e2
      (h ▸ by simp))) (fun h ↦ ha8_not3 (h ▸ by simp)) (fun h ↦ ha9_not3 (h ▸ ha9_e2))
  have hinc_x10_0 : H.incEdges x₁₀ = {{a₈, x₉, x₁₀}, e₂ a₁₀, e₃ a₁₀} := mkInc3 hx₁₀X he8_910
    (by simp) he10_2H hx10_e2 he10_3H hx10_e3
    (fun h ↦ ha108 (allGood_mem_vertA_unique hfree hmin hB hAllGood he10_2H ha₁₀A ha₈ ha10_e2
      (h ▸ by simp))) (fun h ↦ ha8_not3' (h ▸ by simp)) (fun h ↦ ha10_not3 (h ▸ ha10_e2))
  have ha10_not_e3_9 : a₁₀ ∉ e₃ a₉ := fun ha10_e3 ↦ by
    have hEq3 := edge_eq_triple_of_mem he9_3H (ne_AX ha₁₀A hx₇X) (ne_AX ha₁₀A hx₉X) hx79
      ha10_e3 hx7_e3 hx9_e3
    have hm : e₃ a₉ ∈ ({e₁ a₁₀, e₂ a₁₀} : Finset (Finset V)) :=
      hinc10 ▸ mem_incEdges_iff.mpr ⟨he9_3H, ha10_e3⟩
    rw [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact absurd (hEq3 ▸ h1 ▸ hx8_e1) (by simp [(ne_AX ha₁₀A hx₈X).symm, hx78.symm, hx89])
    · exact absurd (hEq3 ▸ h2 ▸ hx10_e2) (by simp [(ne_AX ha₁₀A hx₁₀X).symm, hx710.symm,
      hx910.symm])
  have ha9_not_e3_10 : a₉ ∉ e₃ a₁₀ := fun ha9_e3 ↦ by
    have hEq3 := edge_eq_triple_of_mem he10_3H (ne_AX ha₉A hx₈X) (ne_AX ha₉A hx₁₀X) hx810
      ha9_e3 hx8_e3 hx10_e3
    have hm : e₃ a₁₀ ∈ ({e₁ a₉, e₂ a₉} : Finset (Finset V)) :=
      hinc9 ▸ mem_incEdges_iff.mpr ⟨he10_3H, ha9_e3⟩
    rw [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact absurd (hEq3 ▸ h1 ▸ hx7_e1) (by simp [(ne_AX ha₉A hx₇X).symm, hx78, hx710])
    · exact absurd (hEq3 ▸ h2 ▸ hx9_e2) (by simp [(ne_AX ha₉A hx₉X).symm, hx89.symm, hx910])
  rcases isGoodPair_iff.mp (hAllGood a₉ ha₉A a₁₀ ha₁₀A ha910) with ⟨b, hb0, hb1⟩
  have hdeg3_b := isGoodPair_core_partner_degree_ge_three b
  obtain ⟨x₁₁, x₁₂, hx11_12, hx11X, hx12X, hx11_e91, hx12_e92, h10_cases, e₇, he7H,
      hx11_e7, hx12_e7, ha9_not_e7, ha10_not_e7⟩ :
      ∃ x₁₁ x₁₂ : V, x₁₁ ≠ x₁₂ ∧ x₁₁ ∈ vertX H ∧ x₁₂ ∈ vertX H ∧
        x₁₁ ∈ e₁ a₉ ∧ x₁₂ ∈ e₂ a₉ ∧
        ((x₁₁ ∈ e₁ a₁₀ ∧ x₁₂ ∈ e₂ a₁₀) ∨ (x₁₁ ∈ e₂ a₁₀ ∧ x₁₂ ∈ e₁ a₁₀)) ∧
        ∃ e₇ ∈ H.edges, x₁₁ ∈ e₇ ∧ x₁₂ ∈ e₇ ∧ a₉ ∉ e₇ ∧ a₁₀ ∉ e₇ := by
    have h02_m : (b.toEdge (k4ME 0 2)).1 ∈ ({e₁ a₉, e₂ a₉} : Finset (Finset V)) :=
      hinc9 ▸ hb0 ▸ bIncL b 0 2
    have h03_m : (b.toEdge (k4ME 0 3)).1 ∈ ({e₁ a₉, e₂ a₉} : Finset (Finset V)) :=
      hinc9 ▸ hb0 ▸ bIncL b 0 3
    have h12_m : (b.toEdge (k4ME 1 2)).1 ∈ ({e₁ a₁₀, e₂ a₁₀} : Finset (Finset V)) :=
      hinc10 ▸ hb1 ▸ bIncL b 1 2
    have h13_m : (b.toEdge (k4ME 1 3)).1 ∈ ({e₁ a₁₀, e₂ a₁₀} : Finset (Finset V)) :=
      hinc10 ▸ hb1 ▸ bIncL b 1 3
    rw [mem_insert, mem_singleton] at h02_m h03_m h12_m h13_m
    have not23 : ∀ {v : V} {f₁ f₂ : Finset V} {i : Fin 4}
        (hi2 : bergeK4MinusEdge.Adj i 2) (hi3 : bergeK4MinusEdge.Adj i 3),
        b.toVert i = v → H.incEdges v = {f₁, f₂} →
        (b.toEdge (k4ME i 2 hi2)).1 = f₁ ∨ (b.toEdge (k4ME i 2 hi2)).1 = f₂ →
        (b.toEdge (k4ME i 3 hi3)).1 = f₁ ∨ (b.toEdge (k4ME i 3 hi3)).1 = f₂ →
        i ≠ 2 → i ≠ 3 → v ∉ (b.toEdge (k4ME 2 3)).1 :=
      fun {v f₁ f₂ i} hi2 hi3 hiv hincv m2 m3 hi2_ne hi3_ne hm ↦ by
        have hmem : (b.toEdge (k4ME 2 3)).1 ∈ ({f₁, f₂} : Finset (Finset V)) :=
          hincv ▸ mem_incEdges_iff.mpr ⟨(b.toEdge _).2, hm⟩
        have d2 : k4ME i 2 hi2 ≠ k4ME 2 3 := fun h ↦ by
          rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
            first | exact hi2_ne hEq | exact hi3_ne hEq
        have d3 : k4ME i 3 hi3 ≠ k4ME 2 3 := fun h ↦ by
          rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
            first | exact hi2_ne hEq | exact hi3_ne hEq
        rw [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · rcases m2 with h | h; · exact bENe b _ _ d2 (h.trans h1.symm)
          rcases m3 with h' | h'; · exact bENe b _ _ d3 (h'.trans h1.symm)
          exact bENe b _ _ (fun h0 ↦ by
            rcases Sym2.eq_iff.mp (Subtype.mk.inj h0) with ⟨_, h23⟩ | ⟨hi3, _⟩
            · exact absurd h23 (by decide)
            · exact hi3_ne hi3) (h.trans h'.symm)
        · rcases m2 with h | h; swap; · exact bENe b _ _ d2 (h.trans h2.symm)
          rcases m3 with h' | h'; swap; · exact bENe b _ _ d3 (h'.trans h2.symm)
          exact bENe b _ _ (fun h0 ↦ by
            rcases Sym2.eq_iff.mp (Subtype.mk.inj h0) with ⟨_, h23⟩ | ⟨hi3, _⟩
            · exact absurd h23 (by decide)
            · exact hi3_ne hi3) (h.trans h'.symm)
    have ha9_not23 := not23 (by decide) (by decide) hb0 hinc9 h02_m h03_m (by decide) (by decide)
    have ha10_not23 := not23 (by decide) (by decide) hb1 hinc10 h12_m h13_m (by decide) (by decide)
    rcases pair_ne_mem_cases (bENe b (k4ME 0 2) (k4ME 0 3)) h02_m h03_m with ⟨h02, h03⟩ | ⟨h02,
      h03⟩ <;>
      rcases pair_ne_mem_cases (bENe b (k4ME 1 2) (k4ME 1 3)) h12_m h13_m with ⟨h12, h13⟩ | ⟨h12,
        h13⟩
    · exact ⟨b.toVert 2, b.toVert 3, bVNe b 2 3, mem_vertX_iff.mpr hdeg3_b.1,
        mem_vertX_iff.mpr hdeg3_b.2, h02 ▸ bMemR b 0 2, h03 ▸ bMemR b 0 3,
        Or.inl ⟨h12 ▸ bMemR b 1 2, h13 ▸ bMemR b 1 3⟩, _, (b.toEdge _).2,
        bMemL b 2 3, bMemR b 2 3, ha9_not23, ha10_not23⟩
    · exact ⟨b.toVert 2, b.toVert 3, bVNe b 2 3, mem_vertX_iff.mpr hdeg3_b.1,
        mem_vertX_iff.mpr hdeg3_b.2, h02 ▸ bMemR b 0 2, h03 ▸ bMemR b 0 3,
        Or.inr ⟨h12 ▸ bMemR b 1 2, h13 ▸ bMemR b 1 3⟩, _, (b.toEdge _).2,
        bMemL b 2 3, bMemR b 2 3, ha9_not23, ha10_not23⟩
    · exact ⟨b.toVert 3, b.toVert 2, (bVNe b 2 3).symm, mem_vertX_iff.mpr hdeg3_b.2,
        mem_vertX_iff.mpr hdeg3_b.1, h03 ▸ bMemR b 0 3, h02 ▸ bMemR b 0 2,
        Or.inr ⟨h13 ▸ bMemR b 1 3, h12 ▸ bMemR b 1 2⟩, _, (b.toEdge _).2,
        bMemR b 2 3, bMemL b 2 3, ha9_not23, ha10_not23⟩
    · exact ⟨b.toVert 3, b.toVert 2, (bVNe b 2 3).symm, mem_vertX_iff.mpr hdeg3_b.2,
        mem_vertX_iff.mpr hdeg3_b.1, h03 ▸ bMemR b 0 3, h02 ▸ bMemR b 0 2,
        Or.inl ⟨h13 ▸ bMemR b 1 3, h12 ▸ bMemR b 1 2⟩, _, (b.toEdge _).2,
        bMemR b 2 3, bMemL b 2 3, ha9_not23, ha10_not23⟩
  have hnot_in_78910 : ∀ z : V, (z ∈ e₁ a₉ ∨ z ∈ e₂ a₉) → (z ∈ e₁ a₁₀ ∨ z ∈ e₂ a₁₀) →
      z ∉ ({x₇, x₈, x₉, x₁₀} : Finset V) := fun z hz9 hz10 hm ↦ by
    have no_a10 : ∀ e ∈ H.incEdges x₇ ∪ H.incEdges x₉, a₁₀ ∉ e := fun e he ha10_e ↦ by
      rw [mem_union, hinc_x7_0, hinc_x9_0] at he
      rcases he with h | h <;> rw [mem_insert, mem_insert, mem_singleton] at h
      · rcases h with rfl | rfl | rfl
        · simp [ha108, ne_AX ha₁₀A hx₇X, ne_AX ha₁₀A hx₈X] at ha10_e
        · exact ha910.symm (allGood_mem_vertA_unique hfree hmin hB hAllGood he9_1H ha₁₀A ha₉A
            ha10_e ha9_e1)
        · exact ha10_not_e3_9 ha10_e
      · rcases h with rfl | rfl | rfl
        · simp [ha108, ne_AX ha₁₀A hx₉X, ne_AX ha₁₀A hx₁₀X] at ha10_e
        · exact ha910.symm (allGood_mem_vertA_unique hfree hmin hB hAllGood he9_2H ha₁₀A ha₉A
            ha10_e ha9_e2)
        · exact ha10_not_e3_9 ha10_e
    have no_a9 : ∀ e ∈ H.incEdges x₈ ∪ H.incEdges x₁₀, a₉ ∉ e := fun e he ha9_e ↦ by
      rw [mem_union, hinc_x8_0, hinc_x10_0] at he
      rcases he with h | h <;> rw [mem_insert, mem_insert, mem_singleton] at h
      · rcases h with rfl | rfl | rfl
        · simp [ha98, ne_AX ha₉A hx₇X, ne_AX ha₉A hx₈X] at ha9_e
        · exact ha910 (allGood_mem_vertA_unique hfree hmin hB hAllGood he10_1H ha₉A ha₁₀A
            ha9_e ha10_e1)
        · exact ha9_not_e3_10 ha9_e
      · rcases h with rfl | rfl | rfl
        · simp [ha98, ne_AX ha₉A hx₉X, ne_AX ha₉A hx₁₀X] at ha9_e
        · exact ha910 (allGood_mem_vertA_unique hfree hmin hB hAllGood he10_2H ha₉A ha₁₀A
            ha9_e ha10_e2)
        · exact ha9_not_e3_10 ha9_e
    obtain ⟨e9, he9H, hze9, ha9e9⟩ : ∃ e9 ∈ H.edges, z ∈ e9 ∧ a₉ ∈ e9 :=
      hz9.elim (fun h ↦ ⟨e₁ a₉, he9_1H, h, ha9_e1⟩) (fun h ↦ ⟨e₂ a₉, he9_2H, h, ha9_e2⟩)
    obtain ⟨e10, he10H, hze10, ha10e10⟩ : ∃ e10 ∈ H.edges, z ∈ e10 ∧ a₁₀ ∈ e10 :=
      hz10.elim (fun h ↦ ⟨e₁ a₁₀, he10_1H, h, ha10_e1⟩) (fun h ↦ ⟨e₂ a₁₀, he10_2H, h, ha10_e2⟩)
    rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact no_a10 e10 (mem_union_left _ (mem_incEdges_iff.mpr ⟨he10H, hze10⟩)) ha10e10
    · exact no_a9 e9 (mem_union_left _ (mem_incEdges_iff.mpr ⟨he9H, hze9⟩)) ha9e9
    · exact no_a10 e10 (mem_union_right _ (mem_incEdges_iff.mpr ⟨he10H, hze10⟩)) ha10e10
    · exact no_a9 e9 (mem_union_right _ (mem_incEdges_iff.mpr ⟨he9H, hze9⟩)) ha9e9
  have hx11_not : x₁₁ ∉ ({x₇, x₈, x₉, x₁₀} : Finset V) :=
    hnot_in_78910 x₁₁ (Or.inl hx11_e91) (h10_cases.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have hx12_not : x₁₂ ∉ ({x₇, x₈, x₉, x₁₀} : Finset V) :=
    hnot_in_78910 x₁₂ (Or.inr hx12_e92) (h10_cases.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
  have hx11_ne7 : x₁₁ ≠ x₇ := fun h ↦ hx11_not (h ▸ by simp)
  have hx11_ne8 : x₁₁ ≠ x₈ := fun h ↦ hx11_not (h ▸ by simp)
  have hx11_ne9 : x₁₁ ≠ x₉ := fun h ↦ hx11_not (h ▸ by simp)
  have hx11_ne10 : x₁₁ ≠ x₁₀ := fun h ↦ hx11_not (h ▸ by simp)
  have hx12_ne7 : x₁₂ ≠ x₇ := fun h ↦ hx12_not (h ▸ by simp)
  have hx12_ne8 : x₁₂ ≠ x₈ := fun h ↦ hx12_not (h ▸ by simp)
  have hx12_ne9 : x₁₂ ≠ x₉ := fun h ↦ hx12_not (h ▸ by simp)
  have hx12_ne10 : x₁₂ ≠ x₁₀ := fun h ↦ hx12_not (h ▸ by simp)
  have he9_1_eq : e₁ a₉ = {a₉, x₇, x₁₁} := (edge_eq_triple_of_mem he9_1H
    (ne_AX ha₉A hx₇X) (ne_AX ha₉A hx11X) hx11_ne7.symm ha9_e1 hx7_e1 hx11_e91).symm
  have he9_2_eq : e₂ a₉ = {a₉, x₉, x₁₂} := (edge_eq_triple_of_mem he9_2H
    (ne_AX ha₉A hx₉X) (ne_AX ha₉A hx12X) hx12_ne9.symm ha9_e2 hx9_e2 hx12_e92).symm
  have h10_good_order : x₁₂ ∈ e₁ a₁₀ ∧ x₁₁ ∈ e₂ a₁₀ := h10_cases.elim (fun ⟨hx11_1, _⟩ ↦ by
    exfalso
    have he10_1_eq : e₁ a₁₀ = {a₁₀, x₈, x₁₁} := (edge_eq_triple_of_mem he10_1H
      (ne_AX ha₁₀A hx₈X) (ne_AX ha₁₀A hx11X) hx11_ne8.symm ha10_e1 hx8_e1 hx11_1).symm
    have hbad78 : IsBadPair H x₇ x₈ := fact1_part2_one hfree (ne_AX ha₈ hx₇X)
      (ne_AX ha₈ hx₈X) hx78 he8_78 (degree_eq_two_of_mem_vertA hmin ha₈).le
    have hbad711 : IsBadPair H x₇ x₁₁ := fact1_part2_one hfree (ne_AX ha₉A hx₇X)
      (ne_AX ha₉A hx11X) hx11_ne7.symm (he9_1_eq ▸ he9_1H)
      (degree_eq_two_of_mem_vertA hmin ha₉A).le
    have hbad811 : IsBadPair H x₈ x₁₁ := fact1_part2_one hfree (ne_AX ha₁₀A hx₈X)
      (ne_AX ha₁₀A hx11X) hx11_ne8.symm (he10_1_eq ▸ he10_1H)
      (degree_eq_two_of_mem_vertA hmin ha₁₀A).le
    have hnot : ({x₇, x₈, x₁₁} : Finset V) ∉ H.edges := fun heH ↦ by
      have hm : ({x₇, x₈, x₁₁} : Finset V) ∈ ({{a₈, x₇, x₈}, e₁ a₉, e₃ a₉} : Finset _) :=
        hinc_x7_0 ▸ mem_incEdges_iff.mpr ⟨heH, by simp⟩
      rw [mem_insert, mem_insert, mem_singleton, he9_1_eq] at hm
      rcases hm with h1 | h2 | h3
      · exact absurd (h1 ▸ by simp : a₈ ∈ ({x₇, x₈, x₁₁} : Finset V))
          (by simp [ne_AX ha₈ hx₇X, ne_AX ha₈ hx₈X, ne_AX ha₈ hx11X])
      · exact absurd (h2 ▸ by simp : a₉ ∈ ({x₇, x₈, x₁₁} : Finset V))
          (by simp [ne_AX ha₉A hx₇X, ne_AX ha₉A hx₈X, ne_AX ha₉A hx11X])
      · exact absurd (h3 ▸ hx9_e3 : x₉ ∈ ({x₇, x₈, x₁₁} : Finset V))
          (by simp [hx79.symm, hx89.symm, hx11_ne9.symm])
    exact hnot (edge_of_all_bad hsat hx78 hx11_ne8.symm hx11_ne7.symm hbad78 hbad811 hbad711))
    fun ⟨hx11_2, hx12_1⟩ ↦ ⟨hx12_1, hx11_2⟩
  have he10_1_eq : e₁ a₁₀ = {a₁₀, x₈, x₁₂} := (edge_eq_triple_of_mem he10_1H
    (ne_AX ha₁₀A hx₈X) (ne_AX ha₁₀A hx12X) hx12_ne8.symm ha10_e1 hx8_e1 h10_good_order.1).symm
  have he10_2_eq : e₂ a₁₀ = {a₁₀, x₁₀, x₁₁} := (edge_eq_triple_of_mem he10_2H
    (ne_AX ha₁₀A hx₁₀X) (ne_AX ha₁₀A hx11X) hx11_ne10.symm ha10_e2 hx10_e2 h10_good_order.2).symm
  rcases edge_split_third he7H hx11_12 hx11_e7 hx12_e7 with
    ⟨v₁, hv1_11, hv1_12, hv1_e7, he7_eq⟩
  rcases edge_split_third he9_3H hx79 hx7_e3 hx9_e3 with
    ⟨v₂, hv2_7, hv2_9, hv2_e3, he9_3_eq⟩
  rcases edge_split_third he10_3H hx810 hx8_e3 hx10_e3 with
    ⟨v₃, hv3_8, hv3_10, hv3_e3, he10_3_eq⟩
  have hv1_ne_a8 : v₁ ≠ a₈ := fun h ↦ by
    have hm : ({x₁₁, x₁₂, v₁} : Finset V) ∈
        ({({a₈, xₐ, x_b} : Finset V), {a₈, x_c, x_d}} : Finset _) :=
      hinc8 ▸ mem_incEdges_iff.mpr ⟨he7_eq ▸ he7H, by simp [h]⟩
    rw [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · have : x₁₁ ∈ ({a₈, xₐ, x_b} : Finset V) := h1 ▸ by simp
      rw [← hx78_eq] at this; simp [(ne_AX ha₈ hx11X).symm, hx11_ne7, hx11_ne8] at this
    · have : x₁₁ ∈ ({a₈, x_c, x_d} : Finset V) := h2 ▸ by simp
      rw [← hx910_eq] at this; simp [(ne_AX ha₈ hx11X).symm, hx11_ne9, hx11_ne10] at this
  have hv1_ne_a9 : v₁ ≠ a₉ := fun h ↦ ha9_not_e7 (he7_eq ▸ by simp [h])
  have hv1_ne_a10 : v₁ ≠ a₁₀ := fun h ↦ ha10_not_e7 (he7_eq ▸ by simp [h])
  have hinc_x7 : H.incEdges x₇ = {{a₈, x₇, x₈}, {a₉, x₇, x₁₁}, {x₇, x₉, v₂}} := by
    rw [hinc_x7_0, he9_1_eq, he9_3_eq]
  have hinc_x8 : H.incEdges x₈ = {{a₈, x₇, x₈}, {a₁₀, x₈, x₁₂}, {x₈, x₁₀, v₃}} := by
    rw [hinc_x8_0, he10_1_eq, he10_3_eq]
  have hinc_x9 : H.incEdges x₉ = {{a₈, x₉, x₁₀}, {a₉, x₉, x₁₂}, {x₇, x₉, v₂}} := by
    rw [hinc_x9_0, he9_2_eq, he9_3_eq]
  have hinc_x10 : H.incEdges x₁₀ = {{a₈, x₉, x₁₀}, {a₁₀, x₁₀, x₁₁}, {x₈, x₁₀, v₃}} := by
    rw [hinc_x10_0, he10_2_eq, he10_3_eq]
  have hinc_x11 : H.incEdges x₁₁ = {{a₉, x₇, x₁₁}, {a₁₀, x₁₀, x₁₁}, {x₁₁, x₁₂, v₁}} :=
    mkInc3 hx11X (he9_1_eq ▸ he9_1H) (by simp) (he10_2_eq ▸ he10_2H) (by simp)
      (he7_eq ▸ he7H) (by simp)
      (ne_triple_of_mem (by simp : a₉ ∈ ({a₉, x₇, x₁₁} : Finset V))
        ha910 (ne_AX ha₉A hx₁₀X) (ne_AX ha₉A hx11X))
      (ne_triple_of_mem (by simp : a₉ ∈ ({a₉, x₇, x₁₁} : Finset V))
        (ne_AX ha₉A hx11X) (ne_AX ha₉A hx12X) hv1_ne_a9.symm)
      (ne_triple_of_mem (by simp : a₁₀ ∈ ({a₁₀, x₁₀, x₁₁} : Finset V))
        (ne_AX ha₁₀A hx11X) (ne_AX ha₁₀A hx12X) hv1_ne_a10.symm)
  have hinc_x12 : H.incEdges x₁₂ = {{a₉, x₉, x₁₂}, {a₁₀, x₈, x₁₂}, {x₁₁, x₁₂, v₁}} :=
    mkInc3 hx12X (he9_2_eq ▸ he9_2H) (by simp) (he10_1_eq ▸ he10_1H) (by simp)
      (he7_eq ▸ he7H) (by simp)
      (ne_triple_of_mem (by simp : a₉ ∈ ({a₉, x₉, x₁₂} : Finset V))
        ha910 (ne_AX ha₉A hx₈X) (ne_AX ha₉A hx12X))
      (ne_triple_of_mem (by simp : a₉ ∈ ({a₉, x₉, x₁₂} : Finset V))
        (ne_AX ha₉A hx11X) (ne_AX ha₉A hx12X) hv1_ne_a9.symm)
      (ne_triple_of_mem (by simp : a₁₀ ∈ ({a₁₀, x₈, x₁₂} : Finset V))
        (ne_AX ha₁₀A hx11X) (ne_AX ha₁₀A hx12X) hv1_ne_a10.symm)
  have neAX : ∀ {a x : V}, a ∈ vertA H → x ∈ vertX H → a ≠ x :=
    fun ha hx h ↦ disjoint_left.mp (disjoint_vertX_vertA H) (h ▸ hx) ha
  have hno_7_10 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₀ ∈ e) := fun e heH ⟨h7, h10⟩ ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x7 heH h7
      (ne_triple_of_mem h10 (neAX ha₈ hx₁₀X).symm hx710.symm hx810.symm)
      (ne_triple_of_mem h10 (neAX ha₉A hx₁₀X).symm hx710.symm hx11_ne10.symm)
    rcases (by simpa [hEq, hx710.symm, hx910.symm] using h10 : x₁₀ = v₂) with rfl
    have hEq2 := eq_third_of_mem_incEdges_triple hinc_x10 heH h10
      (ne_triple_of_mem h7 (neAX ha₈ hx₇X).symm hx79 hx710)
      (ne_triple_of_mem h7 (neAX ha₁₀A hx₇X).symm hx710 hx11_ne7.symm)
    exact absurd (hEq2 ▸ by simp : x₈ ∈ e) (by simp [hEq, hx78.symm, hx89, hx810])
  have hno_7_12 : ∀ e ∈ H.edges, ¬ (x₇ ∈ e ∧ x₁₂ ∈ e) := fun e heH ⟨h7, h12⟩ ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x7 heH h7
      (ne_triple_of_mem h12 (neAX ha₈ hx12X).symm hx12_ne7 hx12_ne8)
      (ne_triple_of_mem h12 (neAX ha₉A hx12X).symm hx12_ne7 hx11_12.symm)
    rcases (by simpa [hEq, hx12_ne7, hx12_ne9] using h12 : x₁₂ = v₂) with rfl
    have hEq2 := eq_third_of_mem_incEdges_triple hinc_x12 heH h12
      (ne_triple_of_mem h7 (neAX ha₉A hx₇X).symm hx79 hx12_ne7.symm)
      (ne_triple_of_mem h7 (neAX ha₁₀A hx₇X).symm hx78 hx12_ne7.symm)
    exact absurd (hEq2 ▸ by simp : x₁₁ ∈ e) (by simp [hEq, hx11_ne7, hx11_ne9, hx11_12])
  have hno_10_12 : ∀ e ∈ H.edges, ¬ (x₁₀ ∈ e ∧ x₁₂ ∈ e) := fun e heH ⟨h10, h12⟩ ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x10 heH h10
      (ne_triple_of_mem h12 (neAX ha₈ hx12X).symm hx12_ne9 hx12_ne10)
      (ne_triple_of_mem h12 (neAX ha₁₀A hx12X).symm hx12_ne10 hx11_12.symm)
    rcases (by simpa [hEq, hx12_ne8, hx12_ne10] using h12 : x₁₂ = v₃) with rfl
    have h8 : x₈ ∈ e := by rw [hEq]; simp
    have hEq2 := eq_third_of_mem_incEdges_triple hinc_x12 heH h12
      (ne_triple_of_mem h8 (neAX ha₉A hx₈X).symm hx89 hx12_ne8.symm)
      (ne_triple_of_mem h10 (neAX ha₁₀A hx₁₀X).symm hx810.symm hx12_ne10.symm)
    exact absurd (hEq2 ▸ by simp : x₁₁ ∈ e) (by simp [hEq, hx11_ne8, hx11_ne10, hx11_12])
  have hv1_not_71012 : v₁ ∉ ({x₇, x₁₀, x₁₂} : Finset V) := fun hm ↦ by
    rw [mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hno_7_12 _ (he7_eq ▸ he7H) ⟨by simp, by simp⟩
    · exact hno_10_12 _ (he7_eq ▸ he7H) ⟨by simp, by simp⟩
    · exact hv1_12 rfl
  have hv1_ne8 : v₁ ≠ x₈ := fun h ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x8 (he7_eq ▸ he7H)
      (by simp [h] : x₈ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
      (ne_triple_of_mem (by simp : x₁₁ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
        (neAX ha₈ hx11X).symm hx11_ne7 hx11_ne8)
      (ne_triple_of_mem (by simp : x₁₁ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
        (neAX ha₁₀A hx11X).symm hx11_ne8 hx11_12)
    have h10m : x₁₀ ∈ ({x₁₁, x₁₂, v₁} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at h10m
    rcases h10m with h' | h' | h'
    · exact hx11_ne10 h'.symm
    · exact hx12_ne10 h'.symm
    · exact hv1_not_71012 (by simp [h'])
  have hv1_ne9 : v₁ ≠ x₉ := fun h ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x9 (he7_eq ▸ he7H)
      (by simp [h] : x₉ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
      (ne_triple_of_mem (by simp : x₁₁ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
        (neAX ha₈ hx11X).symm hx11_ne9 hx11_ne10)
      (ne_triple_of_mem (by simp : x₁₁ ∈ ({x₁₁, x₁₂, v₁} : Finset V))
        (neAX ha₉A hx11X).symm hx11_ne9 hx11_12)
    have h7m : x₇ ∈ ({x₁₁, x₁₂, v₁} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at h7m
    rcases h7m with h' | h' | h'
    · exact hx11_ne7 h'.symm
    · exact hx12_ne7 h'.symm
    · exact hv1_not_71012 (by simp [h'])
  have hbad78 : IsBadPair H x₇ x₈ := fact1_part2_one hfree (neAX ha₈ hx₇X)
    (neAX ha₈ hx₈X) hx78 he8_78 (degree_eq_two_of_mem_vertA hmin ha₈).le
  have hbad711 : IsBadPair H x₇ x₁₁ := fact1_part2_one hfree (neAX ha₉A hx₇X)
    (neAX ha₉A hx11X) hx11_ne7.symm (he9_1_eq ▸ he9_1H)
    (degree_eq_two_of_mem_vertA hmin ha₉A).le
  have hnot_7811 : ({x₇, x₈, x₁₁} : Finset V) ∉ H.edges := fun heH ↦ by
    have hEq := eq_third_of_mem_incEdges_triple hinc_x7 heH (by simp)
      (ne_triple_of_mem (by simp : x₁₁ ∈ ({x₇, x₈, x₁₁} : Finset V))
        (neAX ha₈ hx11X).symm hx11_ne7 hx11_ne8)
      (ne_triple_of_mem (by simp : x₈ ∈ ({x₇, x₈, x₁₁} : Finset V))
        (neAX ha₉A hx₈X).symm hx78.symm hx11_ne8.symm)
    exact absurd (hEq ▸ by simp : x₉ ∈ ({x₇, x₈, x₁₁} : Finset V))
      (by simp [hx79.symm, hx89.symm, hx11_ne9.symm])
  have hinc9_eq : H.incEdges a₉ = {{a₉, x₇, x₁₁}, {a₉, x₉, x₁₂}} := by
    rw [hinc9, he9_1_eq, he9_2_eq]
  have hinc10_eq : H.incEdges a₁₀ = {{a₁₀, x₈, x₁₂}, {a₁₀, x₁₀, x₁₁}} := by
    rw [hinc10, he10_1_eq, he10_2_eq]
  refine allGood_D4_cardA_three_contradiction hsat hB hn hdegX3 (a₈ := a₈)
    (a₉ := a₉) (a₁₀ := a₁₀) (x₇ := x₇) (x₈ := x₈) (x₉ := x₉) (x₁₀ := x₁₀)
    (x₁₁ := x₁₁) (x₁₂ := x₁₂) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    (xₐ := xₐ) (x_b := x_b) (x_c := x_c) (x_d := x_d)
    (e₇ := e₇) (e₃_9 := e₃ a₉) (e₃_10 := e₃ a₁₀)
    ha₈ ha₉A ha₁₀A hA'_eq hx₁₀X hx12X hx78 hx710 hx810
    hx11_12 hx11_ne7 hx11_ne8 hx12_ne7 hx12_ne8 hx12_ne10
    he7H he9_3H he10_3H he7_eq he9_3_eq he10_3_eq
    hv1_11 hv1_ne_a8 hv1_ne_a9 hv1_ne_a10 hv1_not_71012 hv1_ne8 hv1_ne9
    hx78_eq hx910_eq hinc8 hinc9_eq hinc10_eq
    hinc_x7 hinc_x8 hinc_x9 hinc_x10 hinc_x11 hinc_x12
    hno_7_10 hno_7_12 hno_10_12 hbad78 hbad711 hnot_7811

/-- If `vertB H = ∅`, `2 ≤ H.minDegree`, `3 ≤ #(vertA H)`, `96 ≤ Fintype.card V`, and every
pair of distinct vertices in `vertA H` is good, then `Fintype.card V ≤ #H.edges`. -/
theorem card_edges_ge_of_forall_good_pair_in_vertA [Nonempty V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hmin : 2 ≤ H.minDegree) (hB : vertB H = ∅)
    (hA3 : 3 ≤ #(vertA H)) (hn : 96 ≤ Fintype.card V)
    (hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a') :
    Fintype.card V ≤ #H.edges := by
  by_contra hlt; push Not at hlt
  have hfree := (isBergeSaturated_iff.mp hsat).1
  rcases card_pos.mp (by omega : 0 < #(vertA H)) with ⟨a₈, ha₈⟩
  rcases allGood_incEdges_a8 hfree hmin hB hAllGood ha₈ with
    ⟨xₐ, x_b, x_c, x_d, hab, _, _, hcd, _, _, hxaX, hxbX, hxcX, hxdX, he812, hinc8⟩
  let A' := (vertA H).erase a₈
  have hex : ∀ a : V, ∃ p₁ p₂ : V, ∃ e₁ e₂ e₃ : Finset V, a ∈ A' →
      p₁ ∈ ({xₐ, x_b} : Finset V) ∧ p₂ ∈ ({x_c, x_d} : Finset V) ∧ p₁ ≠ p₂ ∧
      p₁ ∈ vertX H ∧ p₂ ∈ vertX H ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      H.incEdges a = {e₁, e₂} ∧
      e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₃ ∈ H.edges ∧
      a ∈ e₁ ∧ p₁ ∈ e₁ ∧ a ∈ e₂ ∧ p₂ ∈ e₂ ∧ p₁ ∈ e₃ ∧ p₂ ∈ e₃ ∧ a ∉ e₃ ∧ a₈ ∉ e₃ := fun a ↦ by
    by_cases ha : a ∈ A'
    · rcases allGood_partner_exists hmin hAllGood ha₈ hinc8 ha with
        ⟨p₁, p₂, e₁, e₂, e₃, hrest⟩
      exact ⟨p₁, p₂, e₁, e₂, e₃, fun _ ↦ hrest⟩
    · exact ⟨xₐ, x_c, ∅, ∅, ∅, fun h ↦ absurd h ha⟩
  choose p₁ p₂ e₁ e₂ e₃ hprop_all using hex
  have hprop : ∀ a ∈ A',
      p₁ a ∈ ({xₐ, x_b} : Finset V) ∧ p₂ a ∈ ({x_c, x_d} : Finset V) ∧ p₁ a ≠ p₂ a ∧
      p₁ a ∈ vertX H ∧ p₂ a ∈ vertX H ∧
      e₁ a ≠ e₂ a ∧ e₁ a ≠ e₃ a ∧ e₂ a ≠ e₃ a ∧
      H.incEdges a = {e₁ a, e₂ a} ∧
      e₁ a ∈ H.edges ∧ e₂ a ∈ H.edges ∧ e₃ a ∈ H.edges ∧
      a ∈ e₁ a ∧ p₁ a ∈ e₁ a ∧ a ∈ e₂ a ∧ p₂ a ∈ e₂ a ∧
      p₁ a ∈ e₃ a ∧ p₂ a ∈ e₃ a ∧ a ∉ e₃ a ∧ a₈ ∉ e₃ a := fun a ha ↦ hprop_all a ha
  let D := A'.biUnion fun a ↦ ({p₁ a, p₂ a} : Finset V)
  have hD_ge2 : 2 ≤ #D := by
    rcases card_pos.mp (by rw [card_erase_of_mem ha₈]; omega : 0 < #A') with ⟨a₀, ha₀⟩
    exact (card_pair (hprop a₀ ha₀).2.2.1).symm.le.trans
      (card_le_card fun z hz ↦ mem_biUnion.mpr ⟨a₀, ha₀, hz⟩)
  have hD_le4 : #D ≤ 4 := by
    have hsub : D ⊆ {xₐ, x_b, x_c, x_d} := fun z hz ↦ by
      rcases mem_biUnion.mp hz with ⟨a, haA', hza⟩; rw [mem_insert, mem_singleton] at hza
      rcases hza with rfl | rfl
      · have hm := (hprop a haA').1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
      · have hm := (hprop a haA').2.1; simp only [mem_insert, mem_singleton] at hm ⊢; tauto
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))))
  rcases (by omega : #D = 2 ∨ #D = 3 ∨ #D = 4) with hD2 | hD3 | hD4
  · exact absurd (allGood_case_D2 hfree hmin hB hAllGood ha₈ he812 hinc8 p₁ p₂ e₁ e₂ e₃ hprop
      hD2 hA3) (by omega)
  · exact absurd (allGood_case_D3 hfree hmin hB hsat hAllGood ha₈ hab hcd hxaX hxbX hxcX hxdX
      he812 hinc8 p₁ p₂ e₁ e₂ e₃ hprop hD3 hA3) (by omega)
  · by_cases hA4 : 4 ≤ #(vertA H)
    · have hDX : D ⊆ vertX H := fun z hz ↦ by
        rcases mem_biUnion.mp hz with ⟨a, haA', hza⟩; rw [mem_insert, mem_singleton] at hza
        rcases hza with rfl | rfl <;> [exact (hprop a haA').2.2.2.1; exact (hprop a haA').2.2.2.2.1]
      have hdeg := allGood_case_D4_deg_sum_ge hfree hmin hB hsat hAllGood ha₈ hab hcd
        hxaX hxbX hxcX hxdX he812 hinc8 p₁ p₂ e₁ e₂ e₃ hprop hD4
      change 2 * #(vertA H) + 6 ≤ ∑ x ∈ D, H.degree x at hdeg
      exact absurd (allGood_card_edges_of_deg_D_ge hmin hB hDX (by omega)) (by omega)
    · exact allGood_case_D4_cardA_three hsat hmin hB hAllGood hlt hn (by omega)
        ha₈ hab hcd hinc8 p₁ p₂ e₁ e₂ e₃ hprop hD4

end AllGoodCase

/-! ### Main lower bound and exact saturation number for $n \ge 96$ -/

section MainTheorems

private lemma minDegree_ge_two_of_card_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hcard : 7 ≤ Fintype.card V) {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ Fintype.card V) :
    2 ≤ H.minDegree := by
  let n := Fintype.card V; have : NeZero n := ⟨by omega⟩
  let eV : V ≃ Fin n := Fintype.equivFin V; let φ := H.isoMapEquiv eV
  exact φ.minDegree_eq ▸ lem2_delta_ge_two_of_card_edges_le hcard
    (φ.isBergeSaturated_iff.mp hsat) (φ.card_edges_eq ▸ hEdges)

/-- Every Berge-$K_4$-saturated `3`-uniform hypergraph `H` on a finite vertex type `V` with
`96 ≤ Fintype.card V` satisfies `Fintype.card V ≤ #H.edges`. -/
theorem card_edges_ge_of_card_ge_ninetySix {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hn : 96 ≤ Fintype.card V) : Fintype.card V ≤ #H.edges := by
  by_contra hlt; push Not at hlt
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : 2 ≤ H.minDegree := minDegree_ge_two_of_card_edges_le (by omega) hsat hlt.le
  have hB : vertB H = ∅ := lem_vertB_eq_empty hsat hmin (by omega)
  by_cases hA2 : #(vertA H) ≤ 2
  · exact absurd (card_edges_ge_of_card_vertA_le_two hB hmin hA2) (by omega)
  · have hA3 : 3 ≤ #(vertA H) := by omega
    have hNoA : ¬ ExistsCaseA H := lem_case_a_impossible_of_lt hsat hmin hB hlt
    have hX24 : 24 ≤ #(vertX H) := claim3_7_card_vertX_ge_twentyFour hsat hmin hB hNoA hlt.le hn
    by_cases hAllGood : ∀ a ∈ vertA H, ∀ a' ∈ vertA H, a ≠ a' → IsGoodPair H a a'
    · exact absurd (card_edges_ge_of_forall_good_pair_in_vertA hsat hmin hB hA3 hn hAllGood)
        (by omega)
    · push Not at hAllGood
      rcases hAllGood with ⟨a, ha, a', ha', haa', hnotgood⟩
      exact absurd (card_edges_ge_of_exists_bad_pair_in_vertA hsat hmin hB hX24
        ⟨a, ha, a', ha', haa', isBadPair_iff.mpr ⟨haa', hnotgood⟩⟩) (by omega)

/-- Every Berge-$K_4$-saturated `3`-uniform hypergraph `H` on `Fin n` with `96 ≤ n` satisfies
`n ≤ #H.edges`. -/
theorem card_edges_ge_of_ninetySix {n : ℕ} (hn : 96 ≤ n) {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) : n ≤ #H.edges := by
  simpa using card_edges_ge_of_card_ge_ninetySix hsat (by simpa using hn)

/-- Lower bound $n \le \mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4)$ for all `n ≥ 96`. -/
theorem ninetySix_le_bergeSaturationNumber {n : ℕ} (hn : 96 ≤ n) :
    n ≤ bergeSaturationNumber 3 n bergeK4Graph := by
  rw [bergeSaturationNumber_def]
  refine le_csInf ?_ fun m ⟨H, hsat, hm⟩ ↦ hm ▸ card_edges_ge_of_ninetySix hn hsat
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨_, _, evenExtremalHypergraph_isBergeSaturated n (by omega) heven, rfl⟩
  · exact ⟨_, _, oddExtremalHypergraph_isBergeSaturated n (by omega) hodd, rfl⟩

/-- Exact saturation number $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) = n$ for all `n ≥ 96`
(Theorem 1.1 of `arXiv:2601.18455v1`, Section 3.3). -/
theorem bergeSaturationNumber_eq_self_of_ge_ninetySix {n : ℕ} (hn : 96 ≤ n) :
    bergeSaturationNumber 3 n bergeK4Graph = n :=
  le_antisymm (bergeSaturationNumber_le_self (by omega)) (ninetySix_le_bergeSaturationNumber hn)

end MainTheorems

end Papers.arxiv_2601_18455
